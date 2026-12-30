-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions

@[expose] public section

/-!
# Metal-foam melting, Theorem 3 (thm:darcy)

The horizontal section is arbitrary. Spatial measure, physical height and their
marginal on the height axis describe a slab, including a periodic one. The
weak formulation is needed only on vertical, continuous, piecewise affine
tests with one breakpoint. We derive these from the weak form on all
vertical Lipschitz tests. All integrals below use dimensional variables.

The main statement is `thm_darcy`. The fields of `Weak` are the slab data
and the portion of H3.0–H3.2 used here. In particular H3.2 transports only
the fluid sensible heat. No separate latent transport cancellation or
assumption on the geometry of the liquid region is needed.

`AnalysisInputs` records weak continuity of the canonical sections, the
absolutely continuous horizontal temperature integral with its projected
vertical derivative, the normal trace formula and spatial Wirtinger
inequalities, and the half-gradient inequality of lem:incomp. These are
inputs about one solution. A construction of Sobolev solution spaces and
a proof of existence are outside this result. The argument proves the
endpoint bounds, zero layer flux, vertical FTC, and space-time estimates.
-/

noncomputable section

namespace Melting.Foam

open MeasureTheory Set
open scoped Real NNReal Topology

namespace Params
variable (p : Params)
def X (t d : ℝ) := 1 / (2 * d * p.rate t)
def budget := p.K₀ + p.gb / (2 * p.cp) * p.H * p.E * (1 + p.Ste)
def slope := Real.sqrt 2 / (π ^ 2 * Real.sqrt p.Λ) * Real.sqrt (p.driving * p.thermal)
end Params

namespace Params
variable (p : Params)
end Params

/-- Example with Ste = Da = 1, RaD = 4, no initial kinetic energy
and no Brinkman term. The half porosity and L = 2 give unit latent density. -/
def exampleDarcy : Params where
  H := 1
  A := 1
  Δ := 1
  ε := 1 / 2
  ρ := 1
  L := 2
  cp := 1
  C := 1
  k := 1
  μ := 1
  μB := 0
  perm := 1
  gb := 4
  CF := 0
  K₀ := 0
  H_pos := by norm_num
  A_pos := by norm_num
  Δ_pos := by norm_num
  ε_pos := by norm_num
  ε_le := by norm_num
  ρ_pos := by norm_num
  L_pos := by norm_num
  cp_pos := by norm_num
  C_pos := by norm_num
  k_pos := by norm_num
  μ_pos := by norm_num
  μB_nn := by norm_num
  perm_pos := by norm_num
  gb_nn := by norm_num
  CF_nn := by norm_num
  K₀_nn := by norm_num

variable {Ω : Type*} [MeasurableSpace Ω]

namespace Flow
variable (f : Flow Ω)
def face (t d : ℝ) := ∫ s in Icc 0 t, f.sliceθ s (d * f.p.H)
def shifted (t d : ℝ) := ∫ x, f.w x * (f.θ x - f.p.Δ) ∂f.Q t d
def flux (t d : ℝ) := f.p.fluid / (d * f.p.H * f.p.E) * f.shifted t d
def test (d a b z : ℝ) := b + a * min z (d * f.p.H)
def derivative (d a : ℝ) := (Iic (d * f.p.H)).indicator (fun _ => a)
end Flow

/-- External analytic inputs on spatial sections.
Weak time continuity (outside theorem 1), horizontal Sobolev sections,
normal trace (3), mixed Wirtinger (2), and lem:incomp. -/
structure AnalysisInputs (f : Flow Ω) (wall : ℝ) : Prop where
  weak_cont : ∀ s : Set Ω, MeasurableSet s →
    ContinuousOn (fun t => ∫ x in s, f.h t x ∂f.vol) (Icc 0 f.T)
  section_L2 : ∀ t ∈ Icc 0 f.T, MemLp (f.h t) 2 f.vol
  slice_meas : ∀ z ∈ Icc 0 f.p.H,
    AEStronglyMeasurable (fun s => f.sliceθ s z) (volume.restrict (Icc 0 f.T))
  slice_ac : ∀ᵐ s ∂volume.restrict (Icc 0 f.T),
    AbsolutelyContinuousOnInterval (f.sliceθ s) 0 f.p.H
  temperature_slices : ∀ᵐ s ∂volume.restrict (Icc 0 f.T),
    f.projects (fun x => f.θ (s, x)) (f.sliceθ s)
  gradient_slices : ∀ᵐ s ∂volume.restrict (Icc 0 f.T),
    f.projects (fun x => f.θz (s, x)) (deriv (f.sliceθ s))
  normal_trace : ∀ ψ g, VerticalTest ψ g → ∀ᵐ s ∂volume.restrict (Icc 0 f.T),
    (∫ x, f.w (s, x) * g (f.z x) ∂f.vol) = 0
  wirtinger_temp : wall = 0 → ∀ d ∈ Ioc (0 : ℝ) 1, ∀ᵐ s ∂volume.restrict (Icc 0 f.T),
    π * f.spatialNorm (fun x => f.θ x - f.p.Δ) s d ≤
      2 * (d * f.p.H) * f.spatialNorm f.θz s d
  wirtinger_vel : 0 < f.p.Λ → ∀ d ∈ Ioc (0 : ℝ) 1, ∀ᵐ s ∂volume.restrict (Icc 0 f.T),
    π * f.spatialNorm f.w s d ≤ 2 * (d * f.p.H) * f.spatialNorm f.wz s d
  incomp : 0 < f.p.Λ → ∀ᵐ s ∂volume.restrict (Icc 0 f.T),
    f.spatialNorm f.wz s 1 ≤ 1 / 2 * f.spatialNorm f.gradU s 1

/-! ## Scalar identities and signs -/

namespace Params
variable (p : Params)

theorem latent_pos : 0 < p.latent := mul_pos (mul_pos p.ε_pos p.ρ_pos) p.L_pos
theorem E_pos : 0 < p.E := mul_pos (mul_pos p.latent_pos p.A_pos) p.H_pos
theorem fluid_pos : 0 < p.fluid := mul_pos p.ρ_pos p.cp_pos
theorem α_pos : 0 < p.α := div_pos p.k_pos p.fluid_pos
theorem Ste_pos : 0 < p.Ste := div_pos (mul_pos p.C_pos p.Δ_pos) p.latent_pos
theorem Ra_nn : 0 ≤ p.Ra := by
  unfold Ra
  have := p.ρ_pos
  have := p.gb_nn
  have := p.Δ_pos
  have := p.H_pos
  have := p.μ_pos
  have := p.α_pos
  positivity

theorem Da_pos : 0 < p.Da := div_pos p.perm_pos (pow_pos p.H_pos _)
theorem Λ_nn : 0 ≤ p.Λ := div_nonneg p.μB_nn p.μ_pos.le
theorem kinetic_nn : 0 ≤ p.kinetic := by
  unfold kinetic
  have := p.fluid_pos
  have := p.K₀_nn
  have := p.Δ_pos
  have := p.H_pos
  have := p.μ_pos
  have := p.α_pos
  have := p.E_pos
  positivity

theorem rate_pos {t : ℝ} (ht : 0 < t) : 0 < p.rate t := by
  unfold rate
  have := p.E_pos
  have := p.H_pos
  have := p.k_pos
  have := p.A_pos
  have := p.Δ_pos
  positivity

theorem resistance_pos (d : ℝ) : 0 < p.resistance d :=
  add_pos_of_nonneg_of_pos
    (div_nonneg (mul_nonneg (sq_nonneg _) p.Λ_nn) (sq_nonneg _)) (one_div_pos.mpr p.Da_pos)

theorem driving_nn : 0 ≤ p.driving :=
  add_nonneg (mul_nonneg (add_nonneg zero_le_one p.Ste_pos.le) p.Ra_nn) p.kinetic_nn

theorem thermal_pos : 0 < p.thermal := by
  unfold thermal
  linarith [p.Ste_pos]

theorem ADB_nn (d : ℝ) : 0 ≤ p.ADB d :=
  div_nonneg (div_nonneg p.driving_nn (by norm_num)) (p.resistance_pos d).le

theorem BDB_nn (d : ℝ) : 0 ≤ p.BDB d := by
  unfold BDB
  positivity

theorem slope_nn : 0 ≤ p.slope := by
  unfold slope
  positivity

theorem capacity : p.latent * (1 + p.Ste) = p.C * p.Δ + p.latent := by
  unfold Ste
  have := p.latent_pos
  field_simp
  ring

theorem X_eq {t d : ℝ} (ht : 0 < t) (hd : 0 < d) :
    p.X t d = p.k * p.A * p.Δ * t / (d * p.H * p.E) := by
  have := p.E_pos
  have := p.H_pos
  have := p.k_pos
  have := p.A_pos
  have := p.Δ_pos
  unfold X rate
  field_simp

theorem resistance_eq {d : ℝ} (hd : 0 < d) :
    p.resistance d * (p.μ / p.H ^ 2) = π ^ 2 / (d * p.H) ^ 2 * p.μB + p.μ / p.perm := by
  have := p.μ_pos
  have := p.H_pos
  have := p.perm_pos
  unfold resistance Λ Da
  field_simp

/-- Normalizing the dimensional energy budget involves no inverse buoyancy. -/
theorem driving_eq :
    p.driving / 2 = p.fluid ^ 2 * p.Δ / (p.k * p.E) * (p.H ^ 2 / p.μ) * p.budget := by
  unfold driving Ra kinetic α budget fluid
  have := p.ρ_pos
  have := p.cp_pos
  have := p.H_pos
  have := p.μ_pos
  have := p.k_pos
  have := p.E_pos
  field_simp
  ring

theorem BDB_sq (d : ℝ) : p.BDB d ^ 2 = (2 / π) ^ 2 * p.ADB d * p.thermal := by
  have h := div_nonneg (mul_nonneg p.driving_nn p.thermal_pos.le)
    (mul_pos (by norm_num : (0 : ℝ) < 2) (p.resistance_pos d)).le
  rw [BDB, mul_pow, Real.sq_sqrt h, ADB]
  ring

end Params

/-! ## Product measures, Cauchy–Schwarz and endpoint passage -/

theorem integral_CS_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {u v : α → ℝ}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (∫ x, u x * v x ∂μ) ^ 2 ≤ (∫ x, u x ^ 2 ∂μ) * (∫ x, v x ^ 2 ∂μ) := by
  have uv : Integrable (fun x => u x * v x) μ := hu.integrable_mul hv
  have h : ∀ r : ℝ, 0 ≤ (∫ x, u x ^ 2 ∂μ) * (r * r) +
      (-2 * ∫ x, u x * v x ∂μ) * r + ∫ x, v x ^ 2 ∂μ := by
    intro r
    have hn : 0 ≤ ∫ x, (u x ^ 2 * (r * r) + (-2 * r) * (u x * v x)) + v x ^ 2 ∂μ := by
      apply integral_nonneg
      intro x
      change (0 : ℝ) ≤ _
      nlinarith only [sq_nonneg (r * u x - v x)]
    have h₁ := hu.integrable_sq.mul_const (r * r)
    have h₂ := uv.const_mul (-2 * r)
    rw [integral_add (h₁.fun_add h₂) hv.integrable_sq, integral_add h₁ h₂,
      integral_mul_const, integral_const_mul] at hn
    linarith only [hn]
  have h' := discrim_le_zero h
  unfold discrim at h'
  linarith only [h']

theorem continuous_accumulated {μ : Measure Ω} [IsFiniteMeasure μ]
    {g : ℝ × Ω → ℝ} {T : ℝ}
    (hg : Integrable g ((volume.restrict (Icc (0 : ℝ) T)).prod μ)) :
    ContinuousOn (fun t => ∫ x, g x ∂(volume.restrict (Icc (0 : ℝ) t)).prod μ) (Icc 0 T) := by
  refine (intervalIntegral.continuousOn_primitive_Icc
    (show IntegrableOn (fun s => ∫ x, g (s,x) ∂μ) (Icc 0 T) volume from hg.integral_prod_left)).congr ?_
  intro t ht
  exact integral_prod g (hg.mono_measure (Measure.prod_mono
    (Measure.restrict_mono_set _ (Icc_subset_Icc le_rfl ht.2)) le_rfl))

theorem endpoint_le {T : ℝ} (hT : 0 < T) {g h : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T)) (hh : ContinuousOn h (Icc 0 T))
    (hae : ∀ᵐ t ∂volume.restrict (Icc 0 T), g t ≤ h t) :
    ∀ t ∈ Icc 0 T, g t ≤ h t := by
  have hm : (fun t => max (g t) (h t)) =ᵐ[volume.restrict (Icc 0 T)] h :=
    hae.mono (fun _ ht => max_eq_right ht)
  have he := Measure.eqOn_Icc_of_ae_eq volume hT.ne hm (hg.sup hh) hh
  exact fun t ht => max_eq_right_iff.mp (he ht)

namespace Flow
variable {f : Flow Ω} {wall t d : ℝ}

theorem Q_mono (W : Weak f wall) (ht : t ≤ f.T) (hd : d ≤ 1) :
    f.Q t d ≤ f.Q f.T 1 := by
  let _ := W.finite
  apply Measure.prod_mono (Measure.restrict_mono_set _ (Icc_subset_Icc le_rfl ht))
  exact Measure.restrict_mono_set _ fun _ hx => le_trans hx (mul_le_mul_of_nonneg_right hd f.p.H_pos.le)

theorem layer_le (W : Weak f wall) (t : ℝ) (hd : d ≤ 1) : f.Q t d ≤ f.Q t 1 := by
  let _ := W.finite
  apply Measure.prod_mono le_rfl
  exact Measure.restrict_mono_set _ fun _ hx => le_trans hx (mul_le_mul_of_nonneg_right hd f.p.H_pos.le)

theorem slab (W : Weak f wall) (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ x, g (f.z x) ∂f.vol) = f.p.A * ∫ z in (0 : ℝ)..f.p.H, g z := by
  rw [← integral_map W.z_meas.aemeasurable hg.aestronglyMeasurable, W.geometry,
    integral_smul_measure, ENNReal.toReal_ofReal f.p.A_pos.le, smul_eq_mul,
    intervalIntegral.integral_of_le f.p.H_pos.le, integral_Icc_eq_integral_Ioc]

theorem height_measure (W : Weak f wall) {S : Set ℝ} (hs : MeasurableSet S) :
    f.vol.real (f.z ⁻¹' S) = f.p.A * (volume.restrict (Icc 0 f.p.H)).real S := by
  unfold Measure.real
  rw [← Measure.map_apply W.z_meas hs, W.geometry, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal f.p.A_pos.le]

theorem clip_height (f : Flow Ω) (hd : d ≤ 1) :
    Iic (d * f.p.H) ∩ Icc 0 f.p.H = Icc 0 (d * f.p.H) := by
  have h := mul_le_of_le_one_left f.p.H_pos.le hd
  ext z
  exact ⟨fun hz => ⟨hz.2.1, hz.1⟩, fun hz => ⟨hz.2, hz.1, le_trans hz.2 h⟩⟩

theorem layer_volume (W : Weak f wall) (d : ℝ) (hd : d ∈ Ioc (0 : ℝ) 1) :
    f.vol.real (f.layer d) = f.p.A * (d * f.p.H) := by
  change f.vol.real (f.z ⁻¹' Iic (d * f.p.H)) = _
  rw [height_measure W measurableSet_Iic, Measure.real, Measure.restrict_apply measurableSet_Iic,
    f.clip_height hd.2, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal (mul_pos hd.1 f.p.H_pos).le]

theorem Q_mass (W : Weak f wall) (ht : 0 ≤ t) (hd : d ∈ Ioc (0 : ℝ) 1) :
    (f.Q t d).real univ = t * (f.p.A * (d * f.p.H)) := by
  let _ := W.finite
  unfold Q Measure.real
  rw [← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Measure.restrict_apply_univ,
    ENNReal.toReal_mul, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr ht), sub_zero]
  rw [← Measure.real, layer_volume W d hd]

theorem energy_nn (f : Flow Ω) (g : ℝ × Ω → ℝ) (t d : ℝ) : 0 ≤ f.energy g t d :=
  integral_nonneg fun _ => sq_nonneg _

theorem cubic_nn (f : Flow Ω) (t : ℝ) : 0 ≤ f.cubic t := by
  unfold cubic
  split
  · exact le_rfl
  · exact mul_nonneg (div_nonneg (mul_nonneg f.p.ρ_pos.le f.p.CF_nn) (Real.sqrt_nonneg _))
      (integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _)

theorem drag_endpoint (W : Weak f wall) (ht : t ∈ Icc 0 f.T) :
    f.drag t ≤ f.p.K₀ + f.p.ρ * f.p.gb * f.work t 1 := by
  let _ := W.finite
  have hc : ContinuousOn f.drag (Icc 0 f.T) := by
    exact (continuousOn_const.mul (continuous_accumulated W.vel_grad_L2.integrable_sq)).add
      (continuousOn_const.mul (continuous_accumulated W.speed_L2.integrable_sq))
  have hw : ContinuousOn (fun s => f.work s 1) (Icc 0 f.T) :=
    continuous_accumulated (show Integrable (fun x => f.w x * f.θ x) (f.Q f.T 1)
      from W.w_L2.integrable_mul W.temp_L2)
  refine endpoint_le W.T_pos hc (continuousOn_const.add (continuousOn_const.mul hw)) ?_ t ht
  filter_upwards [W.kinetic] with s hs
  exact le_trans (le_add_of_nonneg_right (f.cubic_nn s) |>.trans' (le_add_of_nonneg_left hs.1)) hs.2

theorem thermal_endpoint (W : Weak f wall) (ht : t ∈ Icc 0 f.T) :
    f.p.k * f.energy f.gradθ t 1 ≤ f.p.Δ * f.p.E * f.p.thermal := by
  let _ := W.finite
  exact endpoint_le W.T_pos (continuousOn_const.mul
    (continuous_accumulated W.temp_grad_L2.integrable_sq)) continuousOn_const W.dissipation t ht


/-! ## Spatial tests and the first complete melt -/

theorem profile_L2 (W : Weak f wall) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    MemLp (fun x => ψ (f.z x)) 2 f.vol := by
  let _ := W.finite
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := f.p.H)).exists_bound_of_continuousOn
    hψ.continuousOn
  exact MemLp.of_bound (hψ.measurable.comp W.z_meas).aestronglyMeasurable C
    (Filter.Eventually.of_forall (fun x => hC _ (W.height x)))

theorem full_layer (W : Weak f wall) : f.layer 1 = univ :=
  eq_univ_of_forall (fun x => by simpa [layer] using (W.height x).2)

theorem initial_nonneg (W : Weak f wall) : ∀ᵐ x ∂f.vol, 0 ≤ f.h 0 x := by
  filter_upwards [W.initial] with x hx
  obtain ⟨θ, χ, hθ, hχ, he⟩ := hx
  rw [he]
  exact add_nonneg (mul_nonneg f.p.C_pos.le hθ.1) (mul_nonneg f.p.latent_pos.le hχ.1)

/-- Transfer the space-time enthalpy bound to every canonical time section.
The only weak-continuity tests needed are indicators of measurable sets. -/
theorem trace_upper (W : Weak f wall) (I : AnalysisInputs f wall) (ht : t ∈ Icc 0 f.T) :
    ∀ᵐ x ∂f.vol, f.h t x ≤ f.p.C * f.p.Δ + f.p.latent := by
  let _ := W.finite
  have hu : ∀ᵐ u ∂f.Q f.T 1, f.h u.1 u.2 ≤ f.p.C * f.p.Δ + f.p.latent := by
    filter_upwards [W.enthalpy, W.temp] with u he hθ
    obtain ⟨χ, hχ, he⟩ := he
    rw [he]
    exact add_le_add (mul_le_mul_of_nonneg_left hθ.2 f.p.C_pos.le)
      (mul_le_of_le_one_right f.p.latent_pos.le hχ.2)
  unfold Q at hu
  rw [full_layer W, Measure.restrict_univ] at hu
  apply ae_le_of_forall_setIntegral_le ((I.section_L2 t ht).integrable (by norm_num))
    (integrable_const (f.p.C * f.p.Δ + f.p.latent))
  intro s hs _
  refine endpoint_le W.T_pos (I.weak_cont s hs) continuousOn_const ?_ t ht
  filter_upwards [Measure.ae_ae_of_ae_prod hu, ae_restrict_mem measurableSet_Icc] with r hr hT
  exact integral_mono_ae ((I.section_L2 r hT).integrable (by norm_num)).integrableOn
    (integrable_const _) (ae_restrict_of_ae hr)

/-- Closedness of the complete-melt set follows from the same weak tests. -/
theorem melted_closed (W : Weak f wall) (I : AnalysisInputs f wall) : IsClosed f.melted := by
  let _ := W.finite
  let J := Icc 0 f.T
  let F := fun s : Set Ω => fun t => ∫ x in s, f.h t x ∂f.vol
  let B := fun s : Set Ω => ∫ _x in s, f.p.latent ∂f.vol
  have he : f.melted = J ∩ ⋂ s : {s : Set Ω // MeasurableSet s}, J ∩ (F s) ⁻¹' Ici (B s) := by
    ext t
    constructor
    · intro ht
      refine ⟨ht.1, mem_iInter.mpr fun s => ⟨ht.1, ?_⟩⟩
      exact integral_mono_ae (integrable_const f.p.latent)
        ((I.section_L2 t ht.1).integrable (by norm_num)).integrableOn (ae_restrict_of_ae ht.2)
    · rintro ⟨ht, hc⟩
      refine ⟨ht, ae_le_of_forall_setIntegral_le (integrable_const f.p.latent)
        ((I.section_L2 t ht).integrable (by norm_num)) ?_⟩
      exact fun s hs _ => (mem_iInter.mp hc ⟨s, hs⟩).2
  rw [he]
  exact isClosed_Icc.inter (isClosed_iInter fun s =>
    (I.weak_cont s s.property).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)

theorem zero_time (W : Weak f wall) : (0 : ℝ) ∈ Icc 0 f.T := ⟨le_rfl, W.T_pos.le⟩

theorem initial_total (f : Flow Ω) : (∫ x, f.h 0 x ∂f.vol) = f.η * f.p.E :=
  (div_mul_cancel₀ _ f.p.E_pos.ne').symm

theorem η_mem (W : Weak f wall) : f.η ∈ Ico 0 1 :=
  ⟨div_nonneg (integral_nonneg_of_ae (initial_nonneg W)) f.p.E_pos.le, W.η_lt⟩

theorem moment_lower (W : Weak f wall) (I : AnalysisInputs f wall)
    (ht : t ∈ f.melted) {ψ : ℝ → ℝ} (hc : Continuous ψ)
    (hn : ∀ z ∈ Icc 0 f.p.H, 0 ≤ ψ z) :
    f.p.latent * (f.p.A * ∫ z in (0 : ℝ)..f.p.H, ψ z) ≤ f.moment t ψ := by
  let _ := W.finite
  have hψ := profile_L2 W hc
  rw [← slab W ψ hc, ← integral_const_mul]
  apply integral_mono_ae ((hψ.integrable (by norm_num)).const_mul _)
    ((I.section_L2 t ht.1).integrable_mul hψ)
  filter_upwards [ht.2] with x hx
  exact mul_le_mul_of_nonneg_right hx (hn (f.z x) (W.height x))

theorem first_melt (W : Weak f wall) (I : AnalysisInputs f wall) (hne : f.melted.Nonempty) :
    IsLeast f.melted (sInf f.melted) ∧ 0 < sInf f.melted := by
  have hb : BddBelow f.melted := ⟨0, fun _ ht => ht.1.1⟩
  have hm := (melted_closed W I).csInf_mem hne hb
  refine ⟨⟨hm, fun _ ht => csInf_le hb ht⟩, lt_of_le_of_ne hm.1.1 ?_⟩
  intro hz
  rw [← hz] at hm
  have hl := moment_lower W I hm (ψ := fun _ => 1) continuous_const (fun _ _ => zero_le_one)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
    moment, initial_total] at hl
  have he : f.p.latent * (f.p.A * f.p.H) = f.p.E := (mul_assoc _ _ _).symm
  rw [he] at hl
  exact (mul_lt_of_lt_one_left f.p.E_pos W.η_lt).not_ge hl

theorem Nu_cases (W : Weak f wall) (I : AnalysisInputs f wall) :
    f.Nu = 0 ∨ ∃ t ∈ f.melted, 0 < t ∧ f.Nu = f.p.rate t := by
  classical
  by_cases h : f.melted.Nonempty
  · have hm := first_melt W I h
    exact Or.inr ⟨_, hm.1.1, hm.2, by simp [Nu, h]⟩
  · exact Or.inl (by simp [Nu, h])

theorem integral_min {H r : ℝ} (hr : 0 ≤ r) (hrH : r ≤ H) :
    (∫ z in (0 : ℝ)..H, min z r) = H * r - r ^ 2 / 2 := by
  have hc : Continuous (fun z => min z r) := by fun_prop
  have h₁ : (∫ z in (0 : ℝ)..r, min z r) = ∫ z in (0 : ℝ)..r, z := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hr]
    exact fun z hz => min_eq_left hz.2
  have h₂ : (∫ z in r..H, min z r) = ∫ _z in r..H, r := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hrH]
    exact fun z hz => min_eq_right hz.1
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 r) (hc.intervalIntegrable r H), h₁, h₂,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem test_valid (f : Flow Ω) (d a b : ℝ) :
    VerticalTest (f.test d a b) (f.derivative d a) := by
  refine ⟨⟨Real.toNNReal |a|, LipschitzWith.of_dist_le' ?_⟩,
    measurable_const.indicator measurableSet_Iic, ?_⟩
  · intro x y
    have hm := (LipschitzWith.id.min_const (d * f.p.H)).dist_le_mul x y
    simp only [id_eq, NNReal.coe_one, one_mul, Real.dist_eq] at hm
    rw [Real.dist_eq, Real.dist_eq, test, test, add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)
  · filter_upwards [volume.ae_ne (d * f.p.H)] with z hz
    rcases lt_or_gt_of_ne hz with hl | hr
    · rw [derivative, indicator_of_mem (mem_Iic.mpr hl.le)]
      have hp : HasDerivAt (fun z : ℝ => b + a * z) a z :=
        (hasDerivAt_const_add_iff b).mpr (hasDerivAt_const_mul a)
      refine hp.congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds hl] with x hx
      exact congrArg (fun y => b + a * y) (min_eq_left (le_of_lt hx))
    · rw [derivative, indicator_of_notMem (notMem_Iic.mpr hr)]
      refine (hasDerivAt_const z (b + a * (d * f.p.H))).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hr] with x hx
      exact congrArg (fun y => b + a * y) (min_eq_right (le_of_lt hx))

theorem measurable_layer (W : Weak f wall) (d : ℝ) : MeasurableSet (f.layer d) :=
  measurableSet_le W.z_meas measurable_const

theorem restrict_Q (W : Weak f wall) (t d : ℝ) :
    (f.Q t 1).restrict (univ ×ˢ f.layer d) = f.Q t d := by
  let _ := W.finite
  unfold Q
  rw [full_layer W, Measure.restrict_univ, ← Measure.prod_restrict, Measure.restrict_univ]

theorem layer_integral (W : Weak f wall) (t d a : ℝ) (u : ℝ × Ω → ℝ) :
    (∫ x, u x * f.derivative d a (f.z x.2) ∂f.Q t 1) = a * ∫ x, u x ∂f.Q t d := by
  calc
    _ = ∫ x, (univ ×ˢ f.layer d).indicator (fun y => a * u y) x ∂f.Q t 1 := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : f.z x.2 ≤ d * f.p.H
      · simp [derivative, indicator, layer, hx, mul_comm]
      · simp [derivative, indicator, layer, hx]
    _ = _ := by
      rw [integral_indicator (MeasurableSet.univ.prod (measurable_layer W d)),
        restrict_Q W, integral_const_mul]

theorem layer_heat (W : Weak f wall) (I : AnalysisInputs f wall)
    (ht : t ∈ Icc 0 f.T) (d a b : ℝ) (hw : f.test d a b (wall * f.p.H) = 0) :
    f.moment t (f.test d a b) - f.moment 0 (f.test d a b) =
      a * (f.p.fluid * f.work t d - f.p.k * (∫ x, f.θz x ∂f.Q t d)) := by
  have he := W.heat t ht _ _ (f.test_valid d a b) hw
  have hψ := profile_L2 W (ψ := f.test d a b) (by unfold test; fun_prop)
  have hi : ∀ s ∈ Icc 0 f.T,
      Integrable (fun x => f.h s x * f.test d a b (f.z x)) f.vol :=
    fun s hs => (I.section_L2 s hs).integrable_mul hψ
  simp_rw [sub_mul] at he
  rw [integral_sub (hi t ht) (hi 0 (zero_time W)),
    layer_integral W t d a (fun x => f.p.fluid * (f.w x * f.θ x)),
    layer_integral W t d a (fun x => f.p.k * f.θz x),
    integral_const_mul, integral_const_mul] at he
  unfold moment work
  linarith only [he]

/-- The normal trace applied to min(z,dH) gives zero net vertical flow
on every layer, after integrating in time. -/
theorem layer_zero (W : Weak f wall) (I : AnalysisInputs f wall)
    (ht : t ∈ Icc 0 f.T) (d : ℝ) :
    (∫ x, f.w x ∂f.Q t d) = 0 := by
  let _ := W.finite
  have hμ : IsFiniteMeasure (f.Q f.T 1) := by unfold Q; infer_instance
  have hm : f.Q t d ≤ f.Q f.T 1 := by
    unfold Q
    rw [full_layer W, Measure.restrict_univ]
    exact Measure.prod_mono (Measure.restrict_mono_set _ (Icc_subset_Icc le_rfl ht.2))
      Measure.restrict_le_self
  unfold Q
  rw [integral_prod _ ((W.w_L2.integrable (by norm_num)).mono_measure hm)]
  apply integral_eq_zero_of_ae
  have hsub : volume.restrict (Icc (0 : ℝ) t) ≤ volume.restrict (Icc 0 f.T) :=
    Measure.restrict_mono_set _ (Icc_subset_Icc le_rfl ht.2)
  filter_upwards [ae_mono hsub (I.normal_trace _ _ (f.test_valid d 1 0))] with s hs
  rw [← integral_indicator (measurable_layer W d)]
  refine (integral_congr_ae ?_).trans hs
  filter_upwards with x
  by_cases hx : f.z x ≤ d * f.p.H <;> simp [derivative, indicator, layer, hx]

/-! ## From spatial trace and norm estimates to space-time estimates -/

theorem time_restrict (ht : t ∈ Icc 0 f.T) :
    volume.restrict (Icc (0 : ℝ) t) ≤ volume.restrict (Icc 0 f.T) :=
  Measure.restrict_mono_set _ (Icc_subset_Icc le_rfl ht.2)

theorem integrated_const (h : 0 ≤ t) (a : ℝ) :
    (∫ _s in Icc (0 : ℝ) t, a) = a * t := by
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr h), sub_zero, mul_comm]

theorem wall_value (W : Weak f wall) (ht : t ∈ Icc 0 f.T) :
    f.face t wall = f.p.A * f.p.Δ * t :=
  (integral_congr_ae (ae_mono (time_restrict ht) W.wall_trace)).trans (integrated_const ht.1 _)

theorem slice_range (W : Weak f wall) (I : AnalysisInputs f wall) :
    ∀ᵐ s ∂volume.restrict (Icc 0 f.T),
      ∀ z ∈ Icc 0 f.p.H, f.sliceθ s z ∈ Icc 0 (f.p.A * f.p.Δ) := by
  let _ := W.finite
  have hμ : IsFiniteMeasure (f.Q f.T 1) := by unfold Q; infer_instance
  have hθ := W.temp_L2.integrable (by norm_num)
  have ht := W.temp
  unfold Q at hθ ht
  rw [full_layer W, Measure.restrict_univ] at hθ ht
  filter_upwards [I.slice_ac, I.temperature_slices, hθ.prod_right_ae,
    Measure.ae_ae_of_ae_prod ht] with s hac hproj hi hb
  have hc := hac.uniformContinuousOn.continuousOn
  rw [uIcc_of_le f.p.H_pos.le] at hc
  have hint : IntegrableOn (f.sliceθ s) (Icc 0 f.p.H) volume := hc.integrableOn_Icc
  have hl : ∀ᵐ z ∂volume.restrict (Icc 0 f.p.H), 0 ≤ f.sliceθ s z := by
    apply ae_le_of_forall_setIntegral_le (integrable_const 0) hint
    intro S hS _
    rw [← hproj S hS, integral_zero]
    exact integral_nonneg_of_ae (ae_restrict_of_ae (hb.mono fun _ h => h.1))
  have hu : ∀ᵐ z ∂volume.restrict (Icc 0 f.p.H), f.sliceθ s z ≤ f.p.A * f.p.Δ := by
    apply ae_le_of_forall_setIntegral_le hint (integrable_const (f.p.A * f.p.Δ))
    intro S hS _
    rw [← hproj S hS]
    have hs : (∫ x in f.z ⁻¹' S, f.θ (s, x) ∂f.vol) ≤ ∫ _x in f.z ⁻¹' S, f.p.Δ ∂f.vol :=
      integral_mono_ae hi.integrableOn (integrable_const _) (ae_restrict_of_ae (hb.mono fun _ h => h.2))
    refine hs.trans_eq ?_
    rw [setIntegral_const, setIntegral_const, height_measure W hS, smul_eq_mul, smul_eq_mul]
    ring
  exact fun z hz => ⟨endpoint_le f.p.H_pos continuousOn_const hc hl z hz,
    endpoint_le f.p.H_pos hc continuousOn_const hu z hz⟩

theorem slice_int (W : Weak f wall) (I : AnalysisInputs f wall) (d : ℝ)
    (hd : d ∈ Icc (0 : ℝ) 1) :
    Integrable (fun s => f.sliceθ s (d * f.p.H)) (volume.restrict (Icc 0 f.T)) := by
  have hz : d * f.p.H ∈ Icc 0 f.p.H :=
    ⟨mul_nonneg hd.1 f.p.H_pos.le, mul_le_of_le_one_left f.p.H_pos.le hd.2⟩
  refine (integrable_const (f.p.A * f.p.Δ)).mono' (I.slice_meas _ hz) ?_
  filter_upwards [slice_range W I] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (hs _ hz).1]
  exact (hs _ hz).2

theorem face_range (W : Weak f wall) (I : AnalysisInputs f wall) (ht : t ∈ Icc 0 f.T)
    (d : ℝ) (hd : d ∈ Icc (0 : ℝ) 1) :
    f.face t d ∈ Icc 0 (f.p.A * f.p.Δ * t) := by
  have hr : ∀ᵐ s ∂volume.restrict (Icc 0 t), f.sliceθ s (d * f.p.H) ∈ Icc 0 (f.p.A * f.p.Δ) := by
    filter_upwards [ae_mono (time_restrict ht) (slice_range W I)] with s hs
    exact hs _ ⟨mul_nonneg hd.1 f.p.H_pos.le, mul_le_of_le_one_left f.p.H_pos.le hd.2⟩
  refine ⟨integral_nonneg_of_ae (hr.mono fun _ hx => hx.1), ?_⟩
  rw [← integrated_const ht.1]
  exact integral_mono_ae (Integrable.mono_measure (slice_int W I d hd) (time_restrict ht))
    (integrable_const _) (hr.mono fun _ hx => hx.2)

theorem vertical_ftc (W : Weak f wall) (I : AnalysisInputs f wall)
    (ht : t ∈ Icc 0 f.T) (d : ℝ) (hd : d ∈ Ioc (0 : ℝ) 1) :
    (∫ x, f.θz x ∂f.Q t d) = f.face t d - f.face t 0 := by
  let _ := W.finite
  have hm : IsFiniteMeasure (f.Q t d) := by unfold Q; infer_instance
  have hi := (W.θz_L2.mono_measure (Q_mono W ht.2 hd.2)).integrable (by norm_num)
  have hr := time_restrict ht
  unfold Q face
  rw [integral_prod f.θz hi,
    ← integral_sub ((slice_int W I d ⟨hd.1.le, hd.2⟩).mono_measure hr)
      ((slice_int W I 0 ⟨le_rfl, zero_le_one⟩).mono_measure hr)]
  apply integral_congr_ae
  filter_upwards [ae_mono hr I.slice_ac, ae_mono hr I.gradient_slices] with s hac hproj
  have hp := (mul_pos hd.1 f.p.H_pos).le
  have hsub : uIcc 0 (d * f.p.H) ⊆ uIcc 0 f.p.H := by
    rw [uIcc_of_le hp, uIcc_of_le f.p.H_pos.le]
    exact Icc_subset_Icc le_rfl (mul_le_of_le_one_left f.p.H_pos.le hd.2)
  change (∫ x in f.z ⁻¹' Iic (d * f.p.H), f.θz (s, x) ∂f.vol) =
    f.sliceθ s (d * f.p.H) - f.sliceθ s (0 * f.p.H)
  rw [hproj _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, f.clip_height hd.2,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hp,
    (hac.mono hsub).integral_deriv_eq_sub, zero_mul]

theorem norm_comparison (W : Weak f wall) (ht : t ∈ Icc 0 f.T)
    (hd : d ≤ 1) {u v : ℝ × Ω → ℝ} {a b : ℝ}
    (hu : MemLp u 2 (f.Q f.T 1)) (hv : MemLp v 2 (f.Q f.T 1)) (ha : 0 ≤ a)
    (h : ∀ᵐ s ∂volume.restrict (Icc 0 f.T),
      a * f.spatialNorm u s d ≤ b * f.spatialNorm v s d) :
    a ^ 2 * f.energy u t d ≤ b ^ 2 * f.energy v t d := by
  let _ := W.finite
  have hi := hu.integrable_sq.mono_measure (Q_mono W ht.2 hd)
  have hj := hv.integrable_sq.mono_measure (Q_mono W ht.2 hd)
  unfold energy Q
  rw [integral_prod _ hi, integral_prod _ hj, ← integral_const_mul, ← integral_const_mul]
  apply integral_mono_ae (hi.integral_prod_left.const_mul _) (hj.integral_prod_left.const_mul _)
  filter_upwards [ae_mono (time_restrict ht) h] with s hs
  have hs' := pow_le_pow_left₀ (mul_nonneg ha (Real.sqrt_nonneg _)) hs 2
  have hn (g : ℝ × Ω → ℝ) : 0 ≤ ∫ x in f.layer d, g (s, x) ^ 2 ∂f.vol :=
    integral_nonneg fun _ => sq_nonneg _
  unfold spatialNorm at hs'
  rw [mul_pow, mul_pow, Real.sq_sqrt (hn u), Real.sq_sqrt (hn v)] at hs'
  exact hs'

theorem incomp_integral (W : Weak f wall) (I : AnalysisInputs f wall)
    (ht : t ∈ Icc 0 f.T) (hΛ : 0 < f.p.Λ) :
    4 * f.energy f.wz t 1 ≤ f.energy f.gradU t 1 := by
  have h := norm_comparison W ht le_rfl W.wz_L2 W.vel_grad_L2 (a := 1) (b := 1 / 2)
    zero_le_one (by simpa only [one_mul] using I.incomp hΛ)
  linarith only [h]

theorem full_test (W : Weak f wall) (s a b : ℝ) :
    f.moment s (f.test 1 a b) = f.moment s (fun z => b + a * z) := by
  apply integral_congr_ae
  filter_upwards with x
  simp only [test, one_mul, min_eq_left (W.height x).2]

/-- The full-height weak identity, valid in either orientation. -/
theorem full_heat (W : Weak f wall) (I : AnalysisInputs f wall)
    (ht : t ∈ Icc 0 f.T) (a b : ℝ) (hw : wall ∈ Icc (0 : ℝ) 1)
    (hh : b + a * (wall * f.p.H) = 0) :
    f.moment t (fun z => b + a * z) - f.moment 0 (fun z => b + a * z) =
      a * (f.p.fluid * f.work t 1 - f.p.k * (f.face t 1 - f.face t 0)) := by
  have hd : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have he := layer_heat W I ht 1 a b (by
    unfold test
    rw [min_eq_left (mul_le_mul_of_nonneg_right hw.2 f.p.H_pos.le), hh])
  rw [full_test W, full_test W, vertical_ftc W I ht 1 hd] at he
  exact he

theorem height_moment_upper (W : Weak f wall) (I : AnalysisInputs f wall)
    (ht : t ∈ Icc 0 f.T) :
    f.moment t id ≤ f.p.H * f.p.E * (1 + f.p.Ste) / 2 := by
  let _ := W.finite
  have hz := profile_L2 W (ψ := id) continuous_id
  calc
    _ ≤ ∫ x, (f.p.C * f.p.Δ + f.p.latent) * id (f.z x) ∂f.vol := by
        apply integral_mono_ae ((I.section_L2 t ht).integrable_mul hz)
          ((hz.integrable (by norm_num)).const_mul _)
        filter_upwards [trace_upper W I ht] with x hx
        exact mul_le_mul_of_nonneg_right hx (W.height x).1
    _ = _ := by
        rw [integral_const_mul, slab W id continuous_id, ← f.p.capacity]
        simp only [id_eq, integral_id, Params.E]
        ring

/-- Testing with z controls the dimensional buoyancy work. -/
theorem work_upper (W : Weak f 0) (I : AnalysisInputs f 0) (ht : t ∈ Icc 0 f.T) :
    f.p.fluid * f.work t 1 ≤ f.p.H * f.p.E * (1 + f.p.Ste) / 2 := by
  have he := full_heat W I ht 1 0 ⟨le_rfl, zero_le_one⟩ (by ring)
  simp only [zero_add, one_mul, wall_value W ht] at he
  have hi : 0 ≤ f.moment 0 id := by
    apply integral_nonneg_of_ae
    filter_upwards [(initial_nonneg W)] with x hx
    exact mul_nonneg hx (W.height x).1
  have hf := (face_range W I ht 1 ⟨zero_le_one, le_rfl⟩).2
  have hdiff := mul_nonpos_of_nonneg_of_nonpos f.p.k_pos.le (sub_nonpos.mpr hf)
  change f.moment t id - f.moment 0 id = _ at he
  linarith only [he, hi, hdiff, height_moment_upper W I ht]

/-- Equation dbf_budget, even before the complete melt. -/
theorem dbf_budget (W : Weak f 0) (I : AnalysisInputs f 0) (ht : t ∈ Icc 0 f.T) :
    f.drag t ≤ f.p.budget := by
  refine (drag_endpoint W ht).trans ?_
  unfold Params.budget
  apply add_le_add_right
  have hb := mul_le_mul_of_nonneg_left (work_upper W I ht)
    (div_nonneg f.p.gb_nn f.p.cp_pos.le)
  have hc := f.p.cp_pos
  unfold Params.fluid at hb
  field_simp at hb ⊢
  linarith only [hb]


/-! ## Layer drag and thermal energy -/

theorem component_le (W : Weak f wall) (ht : t ∈ Icc 0 f.T) (hd : d ∈ Ioc (0 : ℝ) 1)
    {u v : ℝ × Ω → ℝ} (hv : MemLp v 2 (f.Q f.T 1))
    (h : ∀ᵐ x ∂f.Q f.T 1, u x ^ 2 ≤ v x ^ 2) :
    f.energy u t d ≤ f.energy v t 1 := by
  have hi := hv.integrable_sq.mono_measure (Q_mono W ht.2 le_rfl)
  refine le_trans ?_ (integral_mono_measure (layer_le W t hd.2)
    (Filter.Eventually.of_forall (fun x => sq_nonneg (v x))) hi)
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall (fun x => sq_nonneg (u x)))
    (hi.mono_measure (layer_le W t hd.2)) (ae_mono (Q_mono W ht.2 hd.2) h)

theorem brinkman_component (W : Weak f wall) (I : AnalysisInputs f wall)
    (ht : t ∈ Icc 0 f.T) (hd : d ∈ Ioc (0 : ℝ) 1) :
    π ^ 2 / (d * f.p.H) ^ 2 * f.p.μB * f.energy f.w t d ≤ f.p.μB * f.energy f.gradU t 1 := by
  rcases f.p.μB_nn.eq_or_lt with hz | hp
  · simp [← hz]
  have hΛ : 0 < f.p.Λ := div_pos hp f.p.μ_pos
  have hi := component_le W ht hd W.wz_L2 (Filter.Eventually.of_forall fun _ => le_rfl)
  have hv := norm_comparison W ht hd.2 W.w_L2 W.wz_L2 Real.pi_pos.le (I.wirtinger_vel hΛ d hd)
  have hg := incomp_integral W I ht hΛ
  have hs : π ^ 2 / (d * f.p.H) ^ 2 * f.energy f.w t d ≤ f.energy f.gradU t 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos (mul_pos hd.1 f.p.H_pos) 2)]
    have h₁ := mul_le_mul_of_nonneg_left hi (sq_nonneg (2 * (d * f.p.H)))
    have h₂ := mul_le_mul_of_nonneg_left hg (sq_nonneg (d * f.p.H))
    linarith only [hv, h₁, h₂]
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hs hp.le |>.trans_eq (mul_comm _ _)

/-- Equation dbf_uz. Both coercive terms control the same layer energy. -/
theorem dbf_uz (W : Weak f 0) (I : AnalysisInputs f 0)
    (ht : t ∈ Icc 0 f.T) (hd : d ∈ Ioc (0 : ℝ) 1) :
    f.p.resistance d * (f.p.μ / f.p.H ^ 2) * f.energy f.w t d ≤ f.p.budget := by
  rw [f.p.resistance_eq hd.1, add_mul]
  refine le_trans ?_ (dbf_budget W I ht)
  exact add_le_add (brinkman_component W I ht hd)
    (mul_le_mul_of_nonneg_left (component_le W ht hd W.speed_L2 W.velocity)
      (div_pos f.p.μ_pos f.p.perm_pos).le)

theorem vel_normalized (W : Weak f 0) (I : AnalysisInputs f 0)
    (ht : t ∈ Icc 0 f.T) (hd : d ∈ Ioc (0 : ℝ) 1) :
    f.p.fluid ^ 2 * f.p.Δ / (f.p.k * f.p.E) * f.energy f.w t d ≤ f.p.ADB d := by
  have h := dbf_uz W I ht hd
  have hp := f.p.H_pos
  have hμ := f.p.μ_pos
  have hr := f.p.resistance_pos d
  have hs := div_pos (mul_pos (pow_pos f.p.fluid_pos 2) f.p.Δ_pos) (mul_pos f.p.k_pos f.p.E_pos)
  rw [Params.ADB, f.p.driving_eq, le_div_iff₀ hr]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (mul_pos hs (div_pos (pow_pos hp 2) hμ)).le)
  exact le_of_eq (by field_simp)

theorem temp_Linf (W : Weak f wall) (ht : t ∈ Icc 0 f.T) (hd : d ∈ Ioc (0 : ℝ) 1) :
    f.energy (fun x => f.θ x - f.p.Δ) t d ≤ t * (f.p.A * (d * f.p.H)) * f.p.Δ ^ 2 := by
  let _ := W.finite
  have hi : IsFiniteMeasure (f.Q t d) := by unfold Q; infer_instance
  rw [← Q_mass W ht.1 hd, ← smul_eq_mul, ← integral_const]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    (integrable_const _) ?_
  filter_upwards [ae_mono (Q_mono W ht.2 hd.2) W.temp] with x hx
  nlinarith [hx.1, hx.2]

theorem temp_H1 (W : Weak f 0) (I : AnalysisInputs f 0)
    (ht : t ∈ Icc 0 f.T) (hd : d ∈ Ioc (0 : ℝ) 1) :
    f.energy (fun x => f.θ x - f.p.Δ) t d ≤
      (2 * (d * f.p.H)) ^ 2 / π ^ 2 * (f.p.Δ * f.p.E * f.p.thermal / f.p.k) := by
  have hg := (component_le W ht hd W.temp_grad_L2 W.vertical).trans
    ((le_div_iff₀' f.p.k_pos).mpr (thermal_endpoint W ht))
  rw [div_mul_eq_mul_div, le_div_iff₀' (pow_pos Real.pi_pos 2)]
  let _ := W.finite
  have hμ : IsFiniteMeasure (f.Q f.T 1) := by unfold Q; infer_instance
  have hθ : MemLp (fun x => f.θ x - f.p.Δ) 2 (f.Q f.T 1) := W.temp_L2.sub (memLp_const _)
  exact (norm_comparison W ht hd.2 hθ W.θz_L2 Real.pi_pos.le (I.wirtinger_temp rfl d hd)).trans
    (mul_le_mul_of_nonneg_left hg (sq_nonneg _))

/-- Subtracting a constant temperature uses the integrated normal trace. -/
theorem shifted_eq (W : Weak f wall) (I : AnalysisInputs f wall)
    (ht : t ∈ Icc 0 f.T) (hd : d ∈ Ioc (0 : ℝ) 1) : f.shifted t d = f.work t d := by
  let _ := W.finite
  have hμ : IsFiniteMeasure (f.Q t d) := by unfold Q; infer_instance
  have hu := W.w_L2.mono_measure (Q_mono W ht.2 hd.2)
  have hθ := W.temp_L2.mono_measure (Q_mono W ht.2 hd.2)
  have hw : Integrable (fun x => f.w x * f.θ x) (f.Q t d) := hu.integrable_mul hθ
  unfold shifted work
  simp_rw [mul_sub]
  rw [integral_sub hw ((hu.integrable (by norm_num)).mul_const _), integral_mul_const,
    layer_zero W I ht d, zero_mul, sub_zero]

theorem shifted_CS (W : Weak f wall) (ht : t ∈ Icc 0 f.T) (hd : d ∈ Ioc (0 : ℝ) 1) :
    f.shifted t d ^ 2 ≤ f.energy f.w t d * f.energy (fun x => f.θ x - f.p.Δ) t d := by
  let _ := W.finite
  have hμ : IsFiniteMeasure (f.Q t d) := by unfold Q; infer_instance
  have hu := W.w_L2.mono_measure (Q_mono W ht.2 hd.2)
  have hθ := W.temp_L2.mono_measure (Q_mono W ht.2 hd.2)
  exact integral_CS_sq hu (show MemLp (fun x => f.θ x - f.p.Δ) 2 (f.Q t d)
    from hθ.sub (memLp_const _))

theorem flux_B_sq (W : Weak f 0) (I : AnalysisInputs f 0)
    (ht : t ∈ Icc 0 f.T) (hp : 0 < t) (hd : d ∈ Ioc (0 : ℝ) 1) :
    f.flux t d ^ 2 ≤ f.p.ADB d * f.p.X t d := by
  have h₁ := (shifted_CS W ht hd).trans
    (mul_le_mul_of_nonneg_left (temp_Linf W ht hd) (f.energy_nn _ _ _))
  have h₂ := mul_le_mul_of_nonneg_right (vel_normalized W I ht hd)
    (show 0 ≤ f.p.X t d from (one_div_pos.mpr
      (mul_pos (mul_pos (by norm_num) hd.1) (f.p.rate_pos hp))).le)
  rw [flux, mul_pow]
  refine (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans (le_trans (le_of_eq ?_) h₂)
  rw [f.p.X_eq hp hd.1]
  have := hd.1
  have := f.p.H_pos
  have := f.p.E_pos
  have := f.p.k_pos
  field_simp

theorem flux_A_sq (W : Weak f 0) (I : AnalysisInputs f 0)
    (ht : t ∈ Icc 0 f.T) (hd : d ∈ Ioc (0 : ℝ) 1) :
    f.flux t d ^ 2 ≤ f.p.BDB d ^ 2 := by
  have h₁ := (shifted_CS W ht hd).trans
    (mul_le_mul_of_nonneg_left (temp_H1 W I ht hd) (f.energy_nn _ _ _))
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (vel_normalized W I ht hd) (sq_nonneg (2 / π))) f.p.thermal_pos.le
  rw [flux, mul_pow, f.p.BDB_sq]
  refine (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans (le_trans (le_of_eq ?_) h₂)
  have := hd.1
  have := f.p.H_pos
  have := f.p.E_pos
  have := f.p.k_pos
  field_simp


/-! ## The boundary-layer test -/

theorem ramp_range (f : Flow Ω) (hd : d ∈ Ioc (0 : ℝ) 1) {z : ℝ} (hz : 0 ≤ z) :
    f.test d (1 / (d * f.p.H)) 0 z ∈ Icc 0 1 := by
  have h := mul_pos hd.1 f.p.H_pos
  simp only [test, zero_add, one_div, inv_mul_eq_div]
  exact ⟨div_nonneg (le_min hz h.le) h.le, div_le_one_of_le₀ (min_le_right _ _) h.le⟩

theorem ramp_moment_initial (W : Weak f wall) (I : AnalysisInputs f wall)
    (hd : d ∈ Ioc (0 : ℝ) 1) :
    f.moment 0 (f.test d (1 / (d * f.p.H)) 0) ≤ f.η * f.p.E := by
  let _ := W.finite
  rw [← initial_total]
  have h₀ := I.section_L2 0 (zero_time W)
  have hc : Continuous (f.test d (1 / (d * f.p.H)) 0) := by unfold test; fun_prop
  apply integral_mono_ae (h₀.integrable_mul (profile_L2 W hc)) (h₀.integrable (by norm_num))
  filter_upwards [(initial_nonneg W)] with x hx
  exact mul_le_of_le_one_right hx (f.ramp_range hd (W.height x).1).2

theorem ramp_moment_final (W : Weak f wall) (I : AnalysisInputs f wall)
    (ht : t ∈ f.melted) (hd : d ∈ Ioc (0 : ℝ) 1) :
    f.p.E * (1 - d / 2) ≤ f.moment t (f.test d (1 / (d * f.p.H)) 0) := by
  have hc : Continuous (f.test d (1 / (d * f.p.H)) 0) := by unfold test; fun_prop
  refine le_trans (le_of_eq ?_) (moment_lower W I ht hc
    (fun _ hz => (f.ramp_range hd hz.1).1))
  have hp := mul_pos hd.1 f.p.H_pos
  have hle := mul_le_of_le_one_left f.p.H_pos.le hd.2
  simp only [test, zero_add, intervalIntegral.integral_const_mul, integral_min hp.le hle, Params.E]
  have := hd.1
  have := f.p.H_pos
  field_simp

/-- Equation dbf_bl, divided by E. -/
theorem dbf_bl (W : Weak f 0) (I : AnalysisInputs f 0)
    (ht : t ∈ f.melted) (hp : 0 < t) (hd : d ∈ Ioc (0 : ℝ) 1) :
    M f.η d ≤ f.p.X t d + f.flux t d := by
  have hr := mul_pos hd.1 f.p.H_pos
  have he := layer_heat W I ht.1 d (1 / (d * f.p.H)) 0 (by
    simp [test, min_eq_left hr.le])
  rw [vertical_ftc W I ht.1 d hd, wall_value W ht.1, ← shifted_eq W I ht.1 hd] at he
  have hdiff := mul_nonneg f.p.k_pos.le (face_range W I ht.1 d ⟨hd.1.le, hd.2⟩).1
  have hl : f.p.E * M f.η d ≤
      1 / (d * f.p.H) * (f.p.fluid * f.shifted t d + f.p.k * (f.p.A * f.p.Δ * t)) := by
    have hinter : f.p.E * M f.η d ≤ f.moment t (f.test d (1 / (d * f.p.H)) 0) -
        f.moment 0 (f.test d (1 / (d * f.p.H)) 0) := by
      unfold M
      linarith only [ramp_moment_initial W I hd, ramp_moment_final W I ht hd]
    rw [he] at hinter
    exact hinter.trans (mul_le_mul_of_nonneg_left (by linarith only [hdiff]) (one_div_pos.mpr hr).le)
  rw [f.p.X_eq hp hd.1, flux]
  apply le_trans ((le_div_iff₀' f.p.E_pos).mpr hl)
  exact le_of_eq (by ring)

theorem dbf_quadratic (W : Weak f 0) (I : AnalysisInputs f 0)
    (ht : t ∈ f.melted) (hp : 0 < t) (hd : d ∈ Ioc (0 : ℝ) 1) :
    M f.η d ≤ f.p.X t d + Real.sqrt (f.p.ADB d * f.p.X t d) :=
  (dbf_bl W I ht hp hd).trans (add_le_add le_rfl
    (Real.le_sqrt_of_sq_le (flux_B_sq W I ht.1 hp hd)))

theorem dbf_coupled (W : Weak f 0) (I : AnalysisInputs f 0)
    (ht : t ∈ f.melted) (hp : 0 < t) (hd : d ∈ Ioc (0 : ℝ) 1) :
    M f.η d - f.p.BDB d ≤ f.p.X t d := by
  have hf := Real.le_sqrt_of_sq_le (flux_A_sq W I ht.1 hd)
  rw [Real.sqrt_sq (f.p.BDB_nn d)] at hf
  linarith only [dbf_bl W I ht hp hd, hf]

end Flow


/-! ## Positive root and both infima -/

theorem M_pos {η d : ℝ} (hd : d ∈ widths η) : 0 < M η d := by
  unfold M
  linarith only [hd.2]

theorem conduction_width {η : ℝ} (hη : η ∈ Ico 0 1) : 1 - η ∈ widths η :=
  ⟨⟨sub_pos.mpr hη.2, sub_le_self _ hη.1⟩, by linarith only [hη.2]⟩

theorem darcy_width {η : ℝ} (hη : η ∈ Ico 0 1) : 2 / 3 * (1 - η) ∈ widths η := by
  constructor
  · constructor <;> linarith only [hη.1, hη.2]
  · linarith only [hη.2]

/-- Rationalize the positive root of the quadratic in √X. -/
theorem quadratic_root {a m x : ℝ} (ha : 0 ≤ a) (hm : 0 < m) (hx : 0 ≤ x)
    (h : m ≤ x + Real.sqrt (a * x)) :
    4 * m ^ 2 ≤ (Real.sqrt a + Real.sqrt (a + 4 * m)) ^ 2 * x := by
  rw [Real.sqrt_mul ha] at h
  have h₁ : Real.sqrt (a + 4 * m) ≤ Real.sqrt a + 2 * Real.sqrt x := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    linarith only [h, Real.sq_sqrt ha, Real.sq_sqrt hx]
  have h₂ : 2 * m ≤ (Real.sqrt a + Real.sqrt (a + 4 * m)) * Real.sqrt x := by
    have h₃ := mul_le_mul_of_nonneg_left h₁
      (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg (a + 4 * m)))
    linarith only [h₃, Real.sq_sqrt ha, Real.sq_sqrt (show 0 ≤ a + 4 * m by positivity)]
  have h₄ := pow_le_pow_left₀ (by positivity) h₂ 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hx] at h₄
  linarith only [h₄]

theorem solve_B {n d a m : ℝ} (hn : 0 < n) (hd : 0 < d) (ha : 0 ≤ a) (hm : 0 < m)
    (h : m ≤ 1 / (2 * d * n) + Real.sqrt (a * (1 / (2 * d * n)))) :
    n ≤ (Real.sqrt a + Real.sqrt (a + 4 * m)) ^ 2 / (8 * d * m ^ 2) := by
  have hq := quadratic_root ha hm (by positivity) h
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)] at hq
  rw [le_div_iff₀ (by positivity)]
  linarith only [hq]

theorem solve_A {n d m : ℝ} (hn : 0 < n) (hd : 0 < d) (hm : 0 < m)
    (h : m ≤ 1 / (2 * d * n)) : n ≤ 1 / (2 * d * m) := by
  rw [le_div_iff₀ (by positivity)] at h ⊢
  linarith only [h]

namespace Params
variable (p : Params) {η d : ℝ}

theorem boundB_pos (hd : d ∈ widths η) : 0 < p.boundB η d := by
  have := hd.1.1
  have := M_pos hd
  have := p.ADB_nn d
  unfold boundB
  positivity

theorem boundA_pos (hd : d ∈ p.admissible η) : 0 < p.boundA η d :=
  one_div_pos.mpr (mul_pos (mul_pos (by norm_num) hd.1.1.1) (sub_pos.mpr hd.2))

theorem ceilingB_le (hd : d ∈ widths η) : p.ceilingB η ≤ (p.boundB η d : EReal) :=
  iInf_le (fun x : widths η => (p.boundB η x : EReal)) ⟨d, hd⟩

theorem ceilingA_le (hd : d ∈ p.admissible η) : p.ceilingA η ≤ (p.boundA η d : EReal) :=
  iInf_le (fun x : p.admissible η => (p.boundA η x : EReal)) ⟨d, hd⟩

theorem ceilingB_lt_top (hη : η ∈ Ico 0 1) : p.ceilingB η < ⊤ :=
  (p.ceilingB_le (conduction_width hη)).trans_lt (EReal.coe_lt_top _)

theorem ceilingA_empty (h : p.admissible η = ∅) : p.ceilingA η = ⊤ := by
  apply top_unique
  apply le_iInf
  rintro ⟨d, hd⟩
  rw [h] at hd
  exact False.elim hd

end Params

variable {f : Flow Ω} {d : ℝ}

theorem dbf_boundB_at (W : Weak f 0) (I : AnalysisInputs f 0)
    (hd : d ∈ widths f.η) : f.Nu ≤ f.p.boundB f.η d := by
  rcases Flow.Nu_cases W I with hz | ⟨t, ht, hp, he⟩
  · rw [hz]
    exact (f.p.boundB_pos hd).le
  rw [he]
  exact solve_B (f.p.rate_pos hp) hd.1.1 (f.p.ADB_nn d) (M_pos hd)
    (Flow.dbf_quadratic W I ht hp hd.1)

theorem dbf_boundA_at (W : Weak f 0) (I : AnalysisInputs f 0)
    (hd : d ∈ f.p.admissible f.η) : f.Nu ≤ f.p.boundA f.η d := by
  rcases Flow.Nu_cases W I with hz | ⟨t, ht, hp, he⟩
  · rw [hz]
    exact (f.p.boundA_pos hd).le
  rw [he]
  exact solve_A (f.p.rate_pos hp) hd.1.1.1 (sub_pos.mpr hd.2)
    (Flow.dbf_coupled W I ht hp hd.1.1)

/-- Part 1, equation dbf_boundB, including non-vacuity. -/
theorem dbf_boundB (W : Weak f 0) (I : AnalysisInputs f 0) :
    (f.Nu : EReal) ≤ f.p.ceilingB f.η ∧ f.p.ceilingB f.η < ⊤ :=
  ⟨le_iInf fun d => EReal.coe_le_coe_iff.mpr (dbf_boundB_at W I d.property),
    f.p.ceilingB_lt_top (Flow.η_mem W)⟩

/-- Part 2, equation dbf_boundA. The empty infimum is top. -/
theorem dbf_boundA (W : Weak f 0) (I : AnalysisInputs f 0) :
    (f.Nu : EReal) ≤ f.p.ceilingA f.η :=
  le_iInf fun d => EReal.coe_le_coe_iff.mpr (dbf_boundA_at W I d.property)

theorem dbf_min (W : Weak f 0) (I : AnalysisInputs f 0) :
    (f.Nu : EReal) ≤ min (f.p.ceilingA f.η) (f.p.ceilingB f.η) :=
  le_min (dbf_boundA W I) (dbf_boundB W I).1


/-! ## Conduction and pure Darcy specializations -/

namespace Params
variable (p : Params) {η d : ℝ}

theorem baseline_le (hd : d ∈ widths η) : 1 / (1 - η) ^ 2 ≤ p.boundB η d := by
  have hm := M_pos hd
  have hdp := hd.1.1
  have ha := p.ADB_nn d
  have hsq : 4 * M η d ≤ (Real.sqrt (p.ADB d) + Real.sqrt (p.ADB d + 4 * M η d)) ^ 2 := by
    have hs := Real.sq_sqrt (show 0 ≤ p.ADB d + 4 * M η d by positivity)
    nlinarith only [hs, ha, sq_nonneg (Real.sqrt (p.ADB d)),
      mul_nonneg (Real.sqrt_nonneg (p.ADB d)) (Real.sqrt_nonneg (p.ADB d + 4 * M η d))]
  calc
    _ ≤ 1 / (2 * d * M η d) := by
        apply one_div_le_one_div_of_le (by positivity)
        unfold M
        nlinarith only [sq_nonneg (1 - η - d)]
    _ = (4 * M η d) / (8 * d * M η d ^ 2) := by field_simp; norm_num
    _ ≤ _ := div_le_div_of_nonneg_right hsq (by positivity)

theorem baseline_le_ceilingB (η : ℝ) : ((1 / (1 - η) ^ 2 : ℝ) : EReal) ≤ p.ceilingB η :=
  le_iInf fun d => EReal.coe_le_coe_iff.mpr (p.baseline_le d.property)

theorem conduction_value (hη : η ∈ Ico 0 1) (hr : p.Ra = 0) (hk : p.kinetic = 0) :
    p.boundB η (1 - η) = 1 / (1 - η) ^ 2 := by
  have ha : p.ADB (1 - η) = 0 := by simp [ADB, driving, hr, hk]
  have hm := M_pos (conduction_width hη)
  have hh := sub_pos.mpr hη.2
  rw [boundB, ha, Real.sqrt_zero, zero_add, zero_add, Real.sq_sqrt (by positivity)]
  have hme : M η (1 - η) = (1 - η) / 2 := by unfold M; ring
  rw [hme]
  field_simp
  norm_num

theorem ceilingB_conduction (hη : η ∈ Ico 0 1) (hr : p.Ra = 0) (hk : p.kinetic = 0) :
    p.ceilingB η = ((1 / (1 - η) ^ 2 : ℝ) : EReal) := by
  refine le_antisymm ?_ (p.baseline_le_ceilingB η)
  exact (p.ceilingB_le (conduction_width hη)).trans_eq (congrArg _ (p.conduction_value hη hr hk))

theorem ADB_darcy (hΛ : p.Λ = 0) (d : ℝ) : p.ADB d = p.AD := by
  simp only [ADB, resistance, hΛ, mul_zero, zero_div, zero_add, one_div, div_inv_eq_mul, AD, driving, RaD]
  ring

theorem AD_nn : 0 ≤ p.AD := by
  have he : p.AD = p.Da * p.driving / 2 := by unfold AD driving RaD; ring
  rw [he]
  exact div_nonneg (mul_nonneg p.Da_pos.le p.driving_nn) (by norm_num)

theorem darcy_value (hη : η ∈ Ico 0 1) (hΛ : p.Λ = 0) :
    p.boundB η (2 / 3 * (1 - η)) = p.darcyRoot η := by
  have hm : M η (2 / 3 * (1 - η)) = 2 / 3 * (1 - η) := by unfold M; ring
  have hη' := sub_pos.mpr hη.2
  rw [boundB, p.ADB_darcy hΛ, hm, show 4 * (2 / 3 * (1 - η)) = 8 / 3 * (1 - η) by ring,
    darcyRoot]
  field_simp
  ring

theorem darcy_linearization (hη : η ∈ Ico 0 1) : p.darcyRoot η ≤ p.darcyAffine η := by
  have hp := sub_pos.mpr hη.2
  have ha := p.AD_nn
  have hsq : (Real.sqrt p.AD + Real.sqrt (p.AD + 8 / 3 * (1 - η))) ^ 2 ≤
      4 * p.AD + 16 / 3 * (1 - η) := by
    have hs := Real.sq_sqrt (show 0 ≤ p.AD + 8 / 3 * (1 - η) by positivity)
    linarith only [hs, Real.sq_sqrt ha,
      sq_nonneg (Real.sqrt p.AD - Real.sqrt (p.AD + 8 / 3 * (1 - η)))]
  unfold darcyRoot
  refine (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 27 / (64 * (1 - η) ^ 3))).trans_eq ?_
  unfold darcyAffine AD
  field_simp
  ring

end Params

theorem dbf_conduction (W : Weak f 0) (I : AnalysisInputs f 0)
    (hr : f.p.Ra = 0) (hk : f.p.kinetic = 0) : f.Nu ≤ 1 / (1 - f.η) ^ 2 :=
  (dbf_boundB_at W I (conduction_width (Flow.η_mem W))).trans_eq
    (f.p.conduction_value (Flow.η_mem W) hr hk)

/-- Equation dbf_darcy_lin, retaining the positive conduction intercept. -/
theorem dbf_darcy_lin (W : Weak f 0) (I : AnalysisInputs f 0) (hΛ : f.p.Λ = 0) :
    f.Nu ≤ f.p.darcyRoot f.η ∧ f.p.darcyRoot f.η ≤ f.p.darcyAffine f.η :=
  ⟨(dbf_boundB_at W I (darcy_width (Flow.η_mem W))).trans_eq
      (f.p.darcy_value (Flow.η_mem W) hΛ), f.p.darcy_linearization (Flow.η_mem W)⟩


/-! ## Brinkman specialization -/

namespace Params
variable (p : Params) {η d : ℝ}

/-- Discarding the strictly positive Darcy contribution to the resistance. -/
theorem BDB_le_slope (hΛ : 0 < p.Λ) (hd : 0 < d) : p.BDB d ≤ p.slope * d := by
  have hπ := Real.pi_pos
  have hh := p.thermal_pos
  have hr : π ^ 2 * p.Λ / d ^ 2 ≤ p.resistance d :=
    le_add_of_nonneg_right (one_div_pos.mpr p.Da_pos).le
  have hv : p.ADB d ≤ (p.driving / 2) / (π ^ 2 * p.Λ / d ^ 2) :=
    div_le_div_of_nonneg_left (div_nonneg p.driving_nn (by norm_num)) (by positivity) hr
  have hs := mul_nonneg p.slope_nn hd.le
  apply le_of_sq_le_sq _ hs
  rw [p.BDB_sq]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv
    (sq_nonneg (2 / π))) hh.le).trans_eq ?_
  simp only [slope, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sq_sqrt hΛ.le, Real.sq_sqrt (mul_nonneg p.driving_nn hh.le)]
  field_simp

theorem brinkman_width (hη : η ∈ Ico 0 1) (hΛ : 0 < p.Λ) :
    let d := (1 - η) / (1 + 2 * p.slope)
    d ∈ p.admissible η ∧ p.boundA η d ≤ p.brinkman η := by
  intro d
  have hs := p.slope_nn
  have hh := sub_pos.mpr hη.2
  have hg : 0 < 1 + 2 * p.slope := by positivity
  have hd : 0 < d := div_pos hh hg
  have he : d * (1 + 2 * p.slope) = 1 - η := div_mul_cancel₀ _ hg.ne'
  have hle : d ≤ 1 - η := by nlinarith only [he, mul_nonneg hd.le hs]
  have hw : d ∈ widths η :=
    ⟨⟨hd, hle.trans (sub_le_self _ hη.1)⟩, by linarith only [hle, hh]⟩
  have hgap : (1 - η) / 2 ≤ M η d - p.BDB d := by
    unfold M
    linarith only [he, p.BDB_le_slope hΛ hd]
  refine ⟨⟨hw, by linarith only [hgap, hh]⟩, ?_⟩
  calc
    _ ≤ 1 / (2 * d * ((1 - η) / 2)) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hgap (by positivity))
    _ = 1 / (1 - η) ^ 2 * (1 + 2 * p.slope) := by
      unfold d
      field_simp
    _ = _ := by unfold slope brinkman; ring

theorem ceilingA_brinkman (hη : η ∈ Ico 0 1) (hΛ : 0 < p.Λ) :
    p.ceilingA η ≤ (p.brinkman η : EReal) := by
  obtain ⟨hw, hb⟩ := p.brinkman_width hη hΛ
  exact (p.ceilingA_le hw).trans (EReal.coe_le_coe_iff.mpr hb)

end Params

/-- Equation dbf_brink_closed. -/
theorem dbf_brink_closed (W : Weak f 0) (I : AnalysisInputs f 0) (hΛ : 0 < f.p.Λ) :
    f.Nu ≤ f.p.brinkman f.η :=
  EReal.coe_le_coe_iff.mp ((dbf_boundA W I).trans (f.p.ceilingA_brinkman (Flow.η_mem W) hΛ))


/-! ## Top heating -/

namespace Flow

variable {wall t : ℝ}

/-- A quiescent initial state makes the work nonnegative. If gb vanishes,
Darcy coercivity forces zero velocity energy, hence zero work by CS. -/
theorem work_nonneg (W : Weak f wall) (ht : t ∈ Icc 0 f.T) (rest : f.p.K₀ = 0) :
    0 ≤ f.work t 1 := by
  have h := drag_endpoint W ht
  rw [rest, zero_add] at h
  have hD : f.p.μ / f.p.perm * f.energy f.speed t 1 ≤ f.p.ρ * f.p.gb * f.work t 1 :=
    (le_add_of_nonneg_left (mul_nonneg f.p.μB_nn (f.energy_nn f.gradU t 1))).trans h
  have hd := div_pos f.p.μ_pos f.p.perm_pos
  rcases f.p.gb_nn.eq_or_lt with he | hp
  · rw [← he, mul_zero, zero_mul] at hD
    have hv := nonpos_of_mul_nonpos_right hD hd
    have hw := (component_le W ht ⟨zero_lt_one, le_rfl⟩ W.speed_L2 W.velocity).trans hv
    have hμ := Q_mono W ht.2 (le_refl (1 : ℝ))
    have hcs : f.work t 1 ^ 2 ≤ f.energy f.w t 1 * f.energy f.θ t 1 :=
      integral_CS_sq (W.w_L2.mono_measure hμ) (W.temp_L2.mono_measure hμ)
    have hn := hcs.trans (mul_nonpos_of_nonpos_of_nonneg hw (f.energy_nn _ _ _))
    exact (sq_eq_zero_iff.mp (le_antisymm hn (sq_nonneg _))).ge
  exact nonneg_of_mul_nonneg_right
    ((mul_nonneg hd.le (f.energy_nn _ _ _)).trans hD) (mul_pos f.p.ρ_pos hp)

theorem top_moment_lower (W : Weak f 1) (I : AnalysisInputs f 1)
    (ht : t ∈ f.melted) :
    f.p.H * f.p.E / 2 ≤ f.moment t (fun z => f.p.H - z) := by
  refine le_trans (le_of_eq ?_) (moment_lower W I ht
    (continuous_const.sub continuous_id) (fun _ hz => sub_nonneg.mpr hz.2))
  rw [intervalIntegral.integral_sub (intervalIntegrable_const)
    ((show Continuous (fun z : ℝ => z) from continuous_id).intervalIntegrable _ _),
    intervalIntegral.integral_const]
  simp only [integral_id, smul_eq_mul, Params.E]
  ring

/-- The weak test H-z, without multiplying or dividing by gb. -/
theorem top_balance (W : Weak f 1) (I : AnalysisInputs f 1)
    (ht : t ∈ f.melted) (rest : f.p.K₀ = 0) :
    f.p.H * f.p.E / 2 * (1 - f.topMoment) ≤ f.p.k * f.p.A * f.p.Δ * t := by
  have he := full_heat W I ht.1 (-1) f.p.H ⟨zero_le_one, le_rfl⟩ (by ring)
  simp only [wall_value W ht.1, neg_one_mul, ← sub_eq_add_neg] at he
  have hwork := mul_nonneg f.p.fluid_pos.le (work_nonneg W ht.1 rest)
  have hface := mul_nonneg f.p.k_pos.le (face_range W I ht.1 0 ⟨le_rfl, zero_le_one⟩).1
  have hi : f.p.H * f.p.E / 2 * (1 - f.topMoment) =
      f.p.H * f.p.E / 2 - f.moment 0 (fun z => f.p.H - z) := by
    unfold topMoment
    have := f.p.H_pos
    have := f.p.E_pos
    field_simp
  rw [hi]
  linarith only [he, hface, hwork, top_moment_lower W I ht]

end Flow

/-- Part 3, valid for any horizontal section including the periodic slab.
K₀ = 0 expresses rest or the inertialess convention. -/
theorem dbf_top (W : Weak f 1) (I : AnalysisInputs f 1)
    (rest : f.p.K₀ = 0) (hm : f.topMoment < 1) :
    f.Nu ≤ 1 / (1 - f.topMoment) := by
  have hμ := sub_pos.mpr hm
  rcases Flow.Nu_cases W I with hz | ⟨t, ht, hp, he⟩
  · rw [hz]
    exact (one_div_pos.mpr hμ).le
  have hb := Flow.top_balance W I ht rest
  have := f.p.k_pos
  have := f.p.A_pos
  have := f.p.Δ_pos
  rw [he, Params.rate, div_le_div_iff₀ (by positivity) hμ]
  linarith only [hb]

/-- thm:darcy, Parts 1–2, for one bottom-heated solution. -/
theorem darcy_bottom (W : Weak f 0) (I : AnalysisInputs f 0) :
    ((f.Nu : EReal) ≤ f.p.ceilingB f.η ∧ f.p.ceilingB f.η < ⊤) ∧
    (f.p.Ra = 0 → f.p.kinetic = 0 → f.Nu ≤ 1 / (1 - f.η) ^ 2) ∧
    (f.p.Λ = 0 → f.Nu ≤ f.p.darcyRoot f.η ∧ f.p.darcyRoot f.η ≤ f.p.darcyAffine f.η) ∧
    (f.Nu : EReal) ≤ f.p.ceilingA f.η ∧
    (f.Nu : EReal) ≤ min (f.p.ceilingA f.η) (f.p.ceilingB f.η) ∧
    (0 < f.p.Λ → f.Nu ≤ f.p.brinkman f.η) :=
  ⟨dbf_boundB W I, dbf_conduction W I, dbf_darcy_lin W I, dbf_boundA W I,
    dbf_min W I, dbf_brink_closed W I⟩

/-- Rest stated directly for the initial speed field and the dimensional
kinetic energy of H3.0. -/
theorem dbf_top_rest (W : Weak f 1) (I : AnalysisInputs f 1) (u₀ : Ω → ℝ)
    (hK : f.p.K₀ = f.p.ρ / (2 * f.p.ε) * (∫ x, u₀ x ^ 2 ∂f.vol))
    (rest : ∀ᵐ x ∂f.vol, u₀ x = 0) (hm : f.topMoment < 1) :
    f.Nu ≤ 1 / (1 - f.topMoment) := by
  apply dbf_top W I _ hm
  have hu : (∫ x, u₀ x ^ 2 ∂f.vol) = 0 := integral_eq_zero_of_ae (by
    filter_upwards [rest] with x hx
    simp [hx])
  rw [hK, hu, mul_zero]

/-- Theorem thm:darcy. The two implications use the solution with its
respective driven wall. No horizontal boundary is needed in the argument. -/
theorem thm_darcy (f : Flow Ω) :
    (Weak f 0 → AnalysisInputs f 0 →
      ((f.Nu : EReal) ≤ f.p.ceilingB f.η ∧ f.p.ceilingB f.η < ⊤) ∧
      (f.p.Ra = 0 → f.p.kinetic = 0 → f.Nu ≤ 1 / (1 - f.η) ^ 2) ∧
      (f.p.Λ = 0 → f.Nu ≤ f.p.darcyRoot f.η ∧ f.p.darcyRoot f.η ≤ f.p.darcyAffine f.η) ∧
      (f.Nu : EReal) ≤ f.p.ceilingA f.η ∧
      (f.Nu : EReal) ≤ min (f.p.ceilingA f.η) (f.p.ceilingB f.η) ∧
      (0 < f.p.Λ → f.Nu ≤ f.p.brinkman f.η)) ∧
    (Weak f 1 → AnalysisInputs f 1 → f.p.K₀ = 0 → f.topMoment < 1 →
      f.Nu ≤ 1 / (1 - f.topMoment)) :=
  ⟨darcy_bottom, dbf_top⟩

/-! ## Non-vacuity example -/

/-- At RaD = 4 the H¹-coupled infimum here is empty, whereas
the universal infimum is between 1 and 9. This is an example of the
bounds as functions of their data, without a solution existence claim. -/
theorem example_darcy_ceilings :
    exampleDarcy.RaD = 4 ∧ exampleDarcy.ceilingA 0 = ⊤ ∧
    (1 : EReal) ≤ exampleDarcy.ceilingB 0 ∧ exampleDarcy.ceilingB 0 ≤ (9 : EReal) := by
  have hη : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have hΛ : exampleDarcy.Λ = 0 := by norm_num [Params.Λ, exampleDarcy]
  have hRa : exampleDarcy.RaD = 4 := by
    norm_num [Params.RaD, Params.Da, Params.Ra, Params.α, Params.fluid, exampleDarcy]
  have hSte : exampleDarcy.Ste = 1 := by norm_num [Params.Ste, Params.latent, exampleDarcy]
  have hK : exampleDarcy.kinetic = 0 := by norm_num [Params.kinetic, exampleDarcy]
  have hb (d : ℝ) : 1 < exampleDarcy.BDB d := by
    have he : exampleDarcy.BDB d = 2 / π * Real.sqrt 6 := by
      rw [Params.BDB, Params.driving, Params.thermal, Params.resistance, hΛ, hK, hSte]
      norm_num [Params.Ra, Params.Da, Params.α, Params.fluid, exampleDarcy]
    rw [he, div_mul_eq_mul_div, lt_div_iff₀ Real.pi_pos]
    have hs : 2 ≤ Real.sqrt 6 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith only [hs, Real.pi_lt_four]
  refine ⟨hRa, exampleDarcy.ceilingA_empty ?_, ?_, ?_⟩
  · apply eq_empty_of_forall_notMem
    intro d hd
    have h := hd.2
    unfold M at h
    linarith only [h, hd.1.1.1, hb d]
  · simpa using exampleDarcy.baseline_le_ceilingB 0
  · have h := exampleDarcy.ceilingB_le (darcy_width hη)
    rw [exampleDarcy.darcy_value hη hΛ] at h
    refine h.trans (EReal.coe_le_coe_iff.mpr ((exampleDarcy.darcy_linearization hη).trans ?_))
    rw [Params.darcyAffine, hRa, hSte, hK]
    norm_num

end Melting.Foam
