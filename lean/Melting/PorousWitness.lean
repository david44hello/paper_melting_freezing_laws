-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.SobolevFlow
public import Melting.ExampleRB

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff
open Melting.FoamLink
namespace Melting.PorousWitness

open ExampleRB

/-!
# A bottom-heated pure Darcy slab

Use the Neumann solution on the unit cube up to its first complete melt.
The fluid is at rest with positive buoyancy and arbitrary positive permeability.
Porosity, density and both heat capacities are one. The temperature, enthalpy,
conductivity and latent heat are exactly those of the similarity solution.
-/

variable (a : Profile) {κ : ℝ} (hκ : 0 < κ)

def params : Foam.Params where
  H := 1
  A := 1
  Δ := a.D
  ε := 1
  ρ := 1
  L := a.L
  cp := 1
  C := 1
  k := a.k
  μ := 1
  μB := 0
  perm := κ
  gb := 1
  CF := 0
  K₀ := 0
  H_pos := zero_lt_one
  A_pos := zero_lt_one
  Δ_pos := a.D_pos
  ε_pos := zero_lt_one
  ε_le := le_rfl
  ρ_pos := zero_lt_one
  L_pos := a.L_pos
  cp_pos := zero_lt_one
  C_pos := zero_lt_one
  k_pos := a.k_pos
  μ_pos := zero_lt_one
  μB_nn := le_rfl
  perm_pos := hκ
  gb_nn := zero_le_one
  CF_nn := le_rfl
  K₀_nn := le_rfl

def slab : Slab Plane where
  p := params a hκ
  T := 1
  area := a.flow.area
  finite := inferInstance
  mass := a.area
  h := fun t x => a.flow.h a.params (t,x)
  θ := a.flow.θ
  θz := a.flow.θz
  gradθ := a.flow.θgrad
  w := 0
  speed := 0
  velocityDeriv := fun _ => 0
  kin := 0

theorem lambda_zero : (slab a hκ).p.Λ = 0 := zero_div _

theorem vol_eq : (slab a hκ).vol = a.flow.space 1 := by
  change a.flow.area.prod (FoamLink.segment 1) = _
  rw [segment_eq]

theorem cyl_eq (t : ℝ) : (slab a hκ).cyl t = a.flow.cyl t 1 := by
  rw [Slab.cyl, segment_eq, vol_eq]

theorem latent_eq : (slab a hκ).p.latent = a.params.ρ * a.params.L := by
  change 1 * 1 * a.L = 1 * a.L
  rw [one_mul]

theorem initial_solid :
    ∀ᵐ x ∂(slab a hκ).vol,
      (slab a hκ).θ (0,x) = 0 ∧ a.flow.χ (0,x) = 0 ∧ (slab a hκ).h 0 x = 0 := by
  rw [vol_eq]
  exact a.initial_solid

theorem eta_zero : (slab a hκ).flow.η = 0 := by
  change (∫ x, (slab a hκ).h 0 x ∂(slab a hκ).vol) / (slab a hκ).p.E = 0
  rw [integral_eq_zero_of_ae ((initial_solid a hκ).mono fun _ hx => hx.2.2), zero_div]

theorem timeTrace : (slab a hκ).TimeTrace where
  section_L2 := by
    intro t _
    rw [vol_eq]
    change MemLp (fun x => a.flow.h a.params (t,x)) 2 (a.flow.space 1)
    simp_rw [a.flow_h]
    exact MemLp.of_bound ((a.h_meas t).comp measurable_snd).aestronglyMeasurable
      (a.D + a.L) ((Convection.ae_height a.flow 1).mono fun _ hz => a.h_bound t hz.1)
  weak_cont := by
    intro S hS
    rw [vol_eq]
    exact a.canonical S hS

/-- Recover both parts of the vertical line condition from an integrable
derivative and the integral representation on the closed interval. -/
private theorem line_of_primitive {u v : ℝ → ℝ} (hp : Convection.Primitive 1 u v)
    (hi : Integrable v (Convection.seg 1)) : Line 1 u v := by
  have hv : IntervalIntegrable v volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi
  have he : EqOn u (fun z => (∫ r in 0..z, v r) + u 0) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro z hz
    exact sub_eq_iff_eq_add.mp (hp z hz)
  constructor
  · have hc : AbsolutelyContinuousOnInterval (fun _ => u 0) 0 1 :=
      (LipschitzWith.const (u 0)).lipschitzOnWith.absolutelyContinuousOnInterval
    exact ((hv.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).add hc).congr he.symm
  · have hI : ∀ᵐ z ∂FoamLink.segment 1, z ∈ Ioo (0 : ℝ) 1 := by
      rw [FoamLink.segment, ← restrict_Ioo_eq_restrict_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hI, ae_restrict_of_ae hv.ae_hasDerivAt_integral] with z hz hd
    have hn : uIcc (0 : ℝ) 1 ∈ 𝓝 z := by
      rw [uIcc_of_le zero_le_one]
      exact Icc_mem_nhds hz.1 hz.2
    apply ((hd (mem_of_mem_nhds hn) 0 left_mem_uIcc).add_const (u 0)).congr_of_eventuallyEq
    filter_upwards [hn] with y hy
    exact he hy

/-- The derivative supplied with a Lipschitz test is bounded almost everywhere.
Its values on the exceptional set need no modification. -/
private theorem test_data {ψ g : ℝ → ℝ} (hg : Foam.VerticalTest ψ g) (h0 : ψ 0 = 0) :
    Integrable ψ (Convection.seg 1) ∧ MemLp g 2 (Convection.seg 1) ∧
    ∀ z ∈ Icc (0 : ℝ) 1, ψ z = ∫ r in (0 : ℝ)..z, g r := by
  obtain ⟨⟨K,hK⟩,hm,hd⟩ := hg
  have hline : Line 1 ψ g :=
    ⟨hK.lipschitzOnWith.absolutelyContinuousOnInterval, ae_restrict_of_ae hd⟩
  refine ⟨hK.continuous.integrableOn_Icc.mono_set Ioc_subset_Icc_self,
    MemLp.of_bound hm.aestronglyMeasurable K
      (ae_restrict_of_ae (hd.mono fun _ h => h.le_of_lipschitz hK)), ?_⟩
  intro z hz
  simpa only [h0, sub_zero] using hline.primitive z hz

theorem heat {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {ψ g : ℝ → ℝ}
    (hg : Foam.VerticalTest ψ g) (h0 : ψ 0 = 0) :
    (∫ x, ((slab a hκ).h t x - (slab a hκ).h 0 x) * ψ x.2 ∂(slab a hκ).vol) =
      -(∫ q, (slab a hκ).p.k * (slab a hκ).θz q * g q.2.2 ∂(slab a hκ).cyl t) := by
  obtain ⟨hi,hl,hp⟩ := test_data hg h0
  rw [vol_eq, cyl_eq]
  simp only [mul_assoc, integral_const_mul, ← neg_mul]
  exact a.balance_3d ht (hi.comp_snd a.flow.area) (hl.comp_snd a.flow.area)
    (ae_of_all _ fun _ => hp)

theorem enthalpy (q : ℝ × Point Plane) :
    (slab a hκ).h q.1 q.2 =
      (slab a hκ).p.C * (slab a hκ).θ q + (slab a hκ).p.latent * a.flow.χ q := by
  rw [latent_eq]
  change 1 * 1 * a.flow.θ q + _ = 1 * a.flow.θ q + _
  rw [one_mul]

theorem ste_eq : (slab a hκ).p.Ste = a.params.Ste := by
  rw [Foam.Params.Ste, latent_eq, show a.params.ρ = 1 from rfl, one_mul]
  rfl

theorem dissipation {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (slab a hκ).p.k * (∫ q, (slab a hκ).gradθ q ^ 2 ∂(slab a hκ).cyl t) ≤
      (slab a hκ).p.Δ * (slab a hκ).p.E * (slab a hκ).p.thermal := by
  rw [cyl_eq, Foam.Params.thermal, ste_eq, Foam.Params.E, latent_eq]
  exact (Convection.rb_endpoints a.weak ht).1

/-- All the product-slab hypotheses for bottom heating. -/
theorem h3 : (slab a hκ).H3 0 where
  T_pos := zero_lt_one
  initial := by
    filter_upwards [initial_solid a hκ] with x hx
    exact ⟨0, 0, ⟨le_rfl, a.D_pos.le⟩, ⟨le_rfl, zero_le_one⟩, by rw [hx.2.2]; simp⟩
  η_lt := by rw [eta_zero]; exact zero_lt_one
  enthalpy := ae_of_all _ fun q => ⟨a.flow.χ q, Profile.χ_range _ _, enthalpy a hκ q⟩
  temp := by
    rw [cyl_eq]
    exact a.weak.bulk.mono fun _ h => h.1
  velocity := ae_of_all _ fun _ => le_rfl
  vertical := by rw [cyl_eq]; exact a.weak.dz_le
  temp_L2 := by rw [cyl_eq]; exact a.weak.θL2
  θz_L2 := by rw [cyl_eq]; exact a.weak.θzL2
  temp_grad_L2 := by rw [cyl_eq]; exact a.q_L2
  w_L2 := memLp_const (0 : ℝ)
  speed_L2 := memLp_const (0 : ℝ)
  cubic_L3 := fun _ => memLp_const (0 : ℝ)
  temperature := by
    rw [segment_eq, zero_mul]
    filter_upwards [a.weak.fibreθ, a.weak.θz_int.prod_right_ae] with s hs hi
    filter_upwards [hs, hi.prod_right_ae] with x hx hxi
    exact ⟨line_of_primitive hx.1 hxi, hx.2⟩
  brinkman := fun hp => ((lambda_zero a hκ).not_gt hp).elim
  heat := by
    intro t ht ψ g hg h0
    rw [zero_mul] at h0
    have hw : (slab a hκ).w = 0 := rfl
    simp only [hw, Pi.zero_apply, zero_mul, mul_zero, integral_zero, sub_zero]
    exact heat a hκ ht hg h0
  dissipation := by
    rw [segment_eq]
    exact (Convection.ae_seg 1).mono fun _ ht => dissipation a hκ ht
  kinetic := ae_of_all _ fun t => by simp [slab, params]

theorem smooth_no_flux (v : ℝ → ℝ) (_ : ContDiff ℝ ∞ v) :
    ∀ᵐ t ∂FoamLink.segment (slab a hκ).T,
      (∫ x, (slab a hκ).w (t,x) * deriv v x.2 ∂(slab a hκ).vol) = 0 :=
  ae_of_all _ fun _ => by simp [slab]

theorem velocity (hp : 0 < (slab a hκ).p.Λ) :
    ∀ᵐ t ∂FoamLink.segment (slab a hκ).T,
      SobolevFlow.SpatialJacobian (slab a hκ).vol ((slab a hκ).spatialD t) :=
  ((lambda_zero a hκ).not_gt hp).elim

/-- The pressure primitive balances the vertical buoyancy at positive times. -/
theorem hydrostatic {t : ℝ} (ht : 0 < t) (x : Plane) (z : ℝ) :
    HasDerivAt (fun y => ∫ r in (0 : ℝ)..y, (slab a hκ).θ (t,x,r))
      ((slab a hκ).p.ρ * (slab a hκ).p.gb * (slab a hκ).θ (t,x,z)) z :=
  (a.hydrostatic ht x z).1

theorem rayleigh_pos : 0 < (slab a hκ).p.RaD := by
  apply mul_pos (slab a hκ).p.Da_pos
  change 0 < 1 * 1 * a.D * 1 ^ 3 / (1 * (slab a hκ).p.α)
  have := a.D_pos
  have := (slab a hκ).p.α_pos
  positivity

theorem fraction {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫ x, a.flow.χ (t,x) ∂(slab a hκ).vol) = Real.sqrt t := by
  rw [vol_eq]
  exact a.fraction ht.2

/-- Complete melting occurs for the first time at the terminal time. -/
theorem melted : (slab a hκ).flow.melted = {1} := by
  ext t
  change (t ∈ Icc (0 : ℝ) 1 ∧
    ∀ᵐ x ∂(slab a hκ).vol, (slab a hκ).p.latent ≤ (slab a hκ).h t x) ↔ t = 1
  rw [vol_eq, latent_eq]
  constructor
  · rintro ⟨ht,hm⟩
    have hs := (a.liquid_iff ht.2).mp hm
    rw [← Real.sq_sqrt ht.1, ← hs, one_pow]
  · rintro rfl
    exact a.hits

theorem nu_eq : (slab a hκ).flow.Nu = (slab a hκ).p.rate 1 := by
  simp [Foam.Flow.Nu, melted]
  rfl

theorem nu_formula : (slab a hκ).flow.Nu = 2 * a.x ^ 2 / (slab a hκ).p.Ste := by
  have hr := a.attainment.2
  rw [Convection.Flow.Nu, a.attainment.1] at hr
  rw [nu_eq, ste_eq, Foam.Params.rate, Foam.Params.E, latent_eq]
  exact hr

theorem nu_pos : 0 < (slab a hκ).flow.Nu := by
  rw [nu_eq]
  exact (slab a hκ).p.rate_pos zero_lt_one

/-- Apply the product-slab theorem to this solution, including both optimized
ceilings and the pure Darcy estimate at zero initial enthalpy. -/
theorem ceilings :
    ((slab a hκ).flow.Nu : EReal) ≤ min ((slab a hκ).p.ceilingA 0) ((slab a hκ).p.ceilingB 0) ∧
    (slab a hκ).p.ceilingB 0 < ⊤ ∧ (slab a hκ).flow.Nu ≤ (slab a hκ).p.darcyRoot 0 ∧
    (slab a hκ).p.darcyRoot 0 ≤ (slab a hκ).p.darcyAffine 0 := by
  have h := (SobolevFlow.thm_darcy (slab a hκ) (timeTrace a hκ)
    (smooth_no_flux a hκ) (velocity a hκ)).1 (h3 a hκ)
  rw [eta_zero] at h
  obtain ⟨⟨_, hfin⟩, _, hD, _, hmin, _⟩ := h
  exact ⟨hmin, hfin, hD (lambda_zero a hκ)⟩

/-- Joint consistency of the bottom branch for every positive Stefan number
and permeability. The liquid fraction evolves from zero to one and the melt
set is a singleton, so the estimate bounds a strictly positive rate. -/
theorem darcy_witness {S κ : ℝ} (hS : 0 < S) (hκ : 0 < κ) :
    ∃ (F : Slab Plane) (χ : FoamLink.Field Plane),
      F.p.Ste = S ∧ F.p.perm = κ ∧ 0 < F.p.RaD ∧
      F.p.ε = 1 ∧ F.p.C = F.p.fluid ∧ F.p.Λ = 0 ∧ F.p.CF = 0 ∧ F.p.K₀ = 0 ∧
      F.T = 1 ∧ F.area = (Convection.seg 1).prod (Convection.seg 1) ∧
      F.w = 0 ∧ F.speed = 0 ∧ F.kin = 0 ∧
      (∀ᵐ x ∂F.vol, F.θ (0,x) = 0 ∧ χ (0,x) = 0 ∧ F.h 0 x = 0) ∧
      (∀ q, χ q ∈ Icc 0 1 ∧ (0 < F.θ q → χ q = 1) ∧
        F.h q.1 q.2 = F.p.C * F.θ q + F.p.latent * χ q) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (∫ x, χ (t,x) ∂F.vol) = Real.sqrt t) ∧
      F.H3 0 ∧ F.TimeTrace ∧
      (∀ v : ℝ → ℝ, ContDiff ℝ ∞ v → ∀ᵐ t ∂FoamLink.segment F.T,
        (∫ x, F.w (t,x) * deriv v x.2 ∂F.vol) = 0) ∧
      (0 < F.p.Λ → ∀ᵐ t ∂FoamLink.segment F.T,
        SobolevFlow.SpatialJacobian F.vol (F.spatialD t)) ∧
      F.flow.η = 0 ∧ F.flow.melted = {1} ∧ F.flow.Nu = F.p.rate 1 ∧ 0 < F.flow.Nu ∧
      (F.flow.Nu : EReal) ≤ min (F.p.ceilingA 0) (F.p.ceilingB 0) ∧
      F.p.ceilingB 0 < ⊤ ∧ F.flow.Nu ≤ F.p.darcyRoot 0 ∧
      F.p.darcyRoot 0 ≤ F.p.darcyAffine 0 := by
  obtain ⟨a,ha⟩ := Profile.for_stefan hS
  exact ⟨slab a hκ, a.flow.χ, (ste_eq a hκ).trans ha, rfl, rayleigh_pos a hκ,
    rfl, (one_mul 1).symm, lambda_zero a hκ, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    initial_solid a hκ, fun q => ⟨Profile.χ_range _ _, a.graph q.1 q.2.2, enthalpy a hκ q⟩,
    fun _ ht => fraction a hκ ht, h3 a hκ, timeTrace a hκ, smooth_no_flux a hκ,
    velocity a hκ, eta_zero a hκ, melted a hκ, nu_eq a hκ, nu_pos a hκ, ceilings a hκ⟩

end Melting.PorousWitness
end
