-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal

namespace Melting.Composite

/-!
Theorem 2, Part 1. The finite measure space is the body, with the PCM specified by
a measurable subset. A spatial section records a representative and its gradient.
V is the predicate of being a valid pair for a Sobolev test with zero driven trace.
Time integrals use closed intervals, equivalent for Lebesgue measure to open ones.
-/

variable {X : Type*}

variable [MeasurableSpace X] (μ : Measure X) (M : Model X)

def thermal (t : ℝ) := ∫ x in M.pcm, latent M * (M.θ t).val x ∂μ

def moment (t : ℝ) := ∫ x, M.u.val x * M.h t x ∂μ

def capacityMoment := ∫ x, M.C x * M.u.val x ∂μ

def upper (x : X) := source M x + M.C x * M.wall

/-! Definitions for the planar example at the end of this file. -/
namespace Planar

abbrev segment : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

def axis : Vec := EuclideanSpace.single 0 1

/-- In one space dimension, use the absolutely continuous representative of H¹. -/
structure Test (v : Field ℝ) : Prop where
  zero : v.val 0 = 0
  ac : AbsolutelyContinuousOnInterval v.val 0 1
  grad_eq : ∀ᵐ x ∂segment, v.grad x = deriv v.val x • axis
  square : MemLp v.grad 2 segment

def potential : Field ℝ where
  val x := 2 * x - x ^ 2
  grad x := (2 - 2 * x) • axis

def temperature (t : ℝ) : Field ℝ where
  val x := 1 - min (x / Real.sqrt t) 1
  grad x := -((Iio (Real.sqrt t)).indicator (fun _ => (Real.sqrt t)⁻¹ • axis) x)

def liquid (t : ℝ) (x : ℝ) := if x ≤ Real.sqrt t then (1 : ℝ) else 0

/-- Unit interval, latent heat 2, unit wall temperature and conductivity,
zero heat capacity. The front reaches x at time x². -/
def body : Model ℝ where
  pcm := univ
  ρ := 1
  L := 2
  wall := 1
  T := 1
  C := 0
  K _ := ContinuousLinearMap.id ℝ Vec
  V := Test
  u := potential
  θ := temperature
  χ := liquid
  h t x := 2 * liquid t x

end Planar

variable {μ M}

/-- On an open three-dimensional body, smooth compactly supported tests already
give the separation input in Spatial. This uses the fundamental lemma for locally
integrable functions and avoids any boundary regularity beyond openness here. -/
theorem separates_on_open {Ω : Set Vec} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {V : Field Vec → Prop}
    (smooth : ∀ g : Vec → ℝ, ContDiff ℝ (↑(⊤ : ENat)) g → HasCompactSupport g → tsupport g ⊆ Ω →
      V ⟨g, gradient g⟩)
    (f : Vec → ℝ) (hf : MemLp f 2 (volume.restrict Ω))
    (hz : ∀ v, V v → (∫ x in Ω, f x * v.val x) = 0) :
    f =ᵐ[volume.restrict Ω] 0 := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hi : IntegrableOn f Ω := hf.integrable (by norm_num)
  apply (ae_restrict_iff' hΩ.measurableSet).mpr
  refine hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrableOn ?_
  intro g hg hc hs
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) ?_, ← hz _ (smooth _ hg hc hs)]
  · exact integral_congr_ae (Eventually.of_forall fun x => mul_comm (g x) (f x))
  · intro x hx
    have hzero : g x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
    rw [hzero, zero_smul]

namespace Spatial

variable (S : Spatial μ M)
include S

theorem flux_L2 (v : Field X) (hv : M.V v) :
    MemLp (fun x => M.K x (v.grad x)) 2 μ := by
  refine MemLp.of_bilin (fun A : Vec →L[ℝ] Vec => fun z => A z) 1 S.K_bdd (S.grad_L2 _ hv)
    (continuous_fst.clm_apply continuous_snd) ?_
  filter_upwards with x
  rw [one_mul]
  exact (M.K x).le_opNNNorm _

theorem source_nonneg (x : X) : 0 ≤ source M x := by
  by_cases h : x ∈ M.pcm
  · simpa [source, h] using S.latent_pos.le
  · simp [source, h]

theorem source_test (f : X → ℝ) :
    (∫ x, source M x * f x ∂μ) = ∫ x in M.pcm, latent M * f x ∂μ := by
  rw [← integral_indicator S.pcm_meas]
  simp only [source, indicator_mul_left]

theorem resistance_eq : resistance μ M = ∫ x in M.pcm, latent M * M.u.val x ∂μ :=
  S.elliptic_weak _ S.solution

theorem density_integrable {v w : Field X} (hv : M.V v) (hw : M.V w) :
    Integrable (density M v w) μ := by
  have h₁ := S.grad_L2 _ hv
  have h₂ := S.flux_L2 _ hw
  refine (h₁.norm.integrable_mul h₂.norm).mono
    (h₁.aestronglyMeasurable.inner h₂.aestronglyMeasurable) ?_
  filter_upwards with x
  exact (norm_inner_le_norm _ _).trans (Real.le_norm_self _)

theorem density_nonneg : ∀ᵐ x ∂μ, ∀ ξ : Vec, 0 ≤ ⟪ξ, M.K x ξ⟫ := by
  obtain ⟨k, hk, h⟩ := S.elliptic
  filter_upwards [h] with x hx ξ
  exact (mul_nonneg hk.le (sq_nonneg _)).trans (hx ξ)

theorem energy_nonneg (v : Field X) : 0 ≤ energy μ M v v := by
  apply integral_nonneg_of_ae
  filter_upwards [S.density_nonneg] with x hx
  exact hx _

theorem gradient_zero {v : Field X} (hv : M.V v) (he : energy μ M v v = 0) :
    v.grad =ᵐ[μ] 0 := by
  have hn : 0 ≤ᵐ[μ] density M v v := by
    filter_upwards [S.density_nonneg] with x hx
    exact hx _
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn (S.density_integrable hv hv)).mp he
  obtain ⟨k, hk, h⟩ := S.elliptic
  filter_upwards [hz, h] with x hx hel
  have hle : k * ‖v.grad x‖ ^ 2 ≤ 0 := (hel _).trans_eq hx
  by_contra hne
  exact (mul_pos hk (sq_pos_of_pos (norm_pos_iff.mpr hne))).not_ge hle

/-- Test with the negative part and use ellipticity and mixed Friedrichs. -/
theorem potential_nonneg : ∀ᵐ x ∂μ, 0 ≤ M.u.val x := by
  have hv := S.truncation _ S.solution
  have htest := S.elliptic_weak _ hv
  have hsign : energy μ M M.u M.u.negative = -energy μ M M.u.negative M.u.negative := by
    unfold energy
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : M.u.val x < 0 <;> simp [density, Field.negative, h]
  have hpos : 0 ≤ energy μ M M.u M.u.negative := by
    rw [htest]
    exact integral_nonneg fun x => mul_nonneg S.latent_pos.le (le_max_right _ _)
  have he : energy μ M M.u.negative M.u.negative = 0 := by
    rw [hsign] at hpos
    exact le_antisymm (neg_nonneg.mp hpos) (S.energy_nonneg _)
  filter_upwards [S.friedrichs _ hv (S.gradient_zero hv he)] with x hx
  change max (-M.u.val x) 0 = 0 at hx
  exact neg_nonpos.mp ((le_max_left _ _).trans_eq hx)

/-- Cauchy–Schwarz for the spatial form, by positivity for every linear combination. -/
theorem energy_sq_le {v w : Field X} (hv : M.V v) (hw : M.V w) :
    energy μ M v w ^ 2 ≤ energy μ M v v * energy μ M w w := by
  have hq : ∀ a : ℝ, 0 ≤ energy μ M v v * (a * a) +
      (2 * energy μ M v w) * a + energy μ M w w := by
    intro a
    have h₁ := (S.density_integrable hv hv).mul_const (a * a)
    have h₂ := ((S.density_integrable hv hw).const_mul 2).mul_const a
    have h₃ := S.density_integrable hw hw
    unfold energy
    rw [← integral_mul_const, ← integral_const_mul, ← integral_mul_const,
      ← integral_add' h₁ h₂, ← integral_add (h₁.add h₂) h₃]
    simp only [Pi.add_apply]
    apply integral_nonneg_of_ae
    filter_upwards [S.density_nonneg, S.symmetric] with x hx hsym
    have h := hx (a • v.grad x + w.grad x)
    simp only [map_add, map_smul, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hsym (w.grad x) (v.grad x)] at h
    simp only [Pi.zero_apply]
    unfold density
    linarith only [h]
  have hd := discrim_le_zero hq
  unfold discrim at hd
  linarith only [hd]

variable [IsFiniteMeasure μ]

theorem C_L2 : MemLp M.C 2 μ := S.C_bdd.mono_exponent le_top

theorem total_pos : 0 < total μ M :=
  mul_pos S.latent_pos (ENNReal.toReal_pos S.pcm_pos.ne' (measure_ne_top _ _))

theorem source_L2 : MemLp (source M) 2 μ :=
  (memLp_const _).indicator S.pcm_meas.nullMeasurableSet

omit [IsFiniteMeasure μ] in
theorem source_integral : (∫ x, source M x ∂μ) = total μ M := by
  rw [source, integral_indicator S.pcm_meas, setIntegral_const, smul_eq_mul,
    mul_comm, total]

theorem resistance_pos : 0 < resistance μ M := by
  refine (S.energy_nonneg M.u).lt_of_ne ?_
  intro he
  have hz := S.gradient_zero S.solution he.symm
  have hs : source M =ᵐ[μ] 0 := by
    apply S.separates _ S.source_L2
    intro v hv
    rw [S.source_test, ← S.elliptic_weak _ hv]
    have : density M M.u v =ᵐ[μ] 0 := by
      filter_upwards [hz] with x hx
      simp [density, hx]
    rw [energy, integral_congr_ae this, Pi.zero_def, integral_zero]
  exact S.total_pos.ne' (by rw [← S.source_integral, integral_congr_ae hs, Pi.zero_def, integral_zero])

theorem dualNorm_eq : dualNorm μ M = Real.sqrt (resistance μ M) := by
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨M.u, S.solution, Real.sqrt_pos.mpr S.resistance_pos, ?_⟩
    rw [S.source_test, ← S.resistance_eq]
    exact Real.div_sqrt.symm
  · rintro q ⟨v, hv, hp, rfl⟩
    rw [S.source_test, ← S.elliptic_weak _ hv, div_le_iff₀ hp,
      ← Real.sqrt_mul S.resistance_pos.le]
    exact Real.le_sqrt_of_sq_le (S.energy_sq_le S.solution hv)

theorem resistance_dual : resistance μ M = dualNorm μ M ^ 2 := by
  rw [S.dualNorm_eq, Real.sq_sqrt S.resistance_pos.le]

end Spatial

theorem phase_bounds {θ χ d : ℝ} (ht : θ ∈ Icc 0 d) (hg : Heaviside θ χ) :
    χ ∈ Icc (0 : ℝ) 1 ∧ θ ≤ d * χ := by
  rcases hg with ⟨h, _⟩ | ⟨rfl, h⟩ | ⟨_, rfl⟩
  · exact (h.not_ge ht.1).elim
  · exact ⟨h, mul_nonneg ht.2 h.1⟩
  · exact ⟨⟨zero_le_one, le_rfl⟩, by simpa using ht.2⟩

namespace Evolution

variable (E : Evolution μ M)
include E
variable [IsFiniteMeasure μ]

theorem phase_ae : ∀ᵐ t ∂volume.restrict (Icc 0 M.T), ∀ᵐ x ∂μ,
    (M.θ t).val x ∈ Icc 0 M.wall ∧ M.χ t x ∈ Icc (0 : ℝ) 1 ∧
    (M.θ t).val x ≤ M.wall * M.χ t x ∧ M.h t x ≤ upper M x := by
  filter_upwards [Measure.ae_ae_of_ae_prod E.phase] with t ht
  filter_upwards [ht, E.C_nonneg] with x hx hc
  obtain ⟨hθ, hg, hh⟩ := hx
  obtain ⟨hχ, hle⟩ := phase_bounds hθ hg
  refine ⟨hθ, hχ, hle, ?_⟩
  rw [hh, upper, add_comm]
  exact add_le_add (mul_le_of_le_one_right (E.toSpatial.source_nonneg _) hχ.2)
    (mul_le_mul_of_nonneg_left hθ.2 hc)

/-- The weak time trace tested with indicators. -/
theorem set_continuous (s : Set X) (hs : MeasurableSet s) :
    ContinuousOn (fun t => ∫ x in s, M.h t x ∂μ) (Icc 0 M.T) := by
  have hc := E.weak_cont _ ((memLp_const (1 : ℝ)).indicator hs.nullMeasurableSet)
  simp only [← indicator_mul_right, mul_one, integral_indicator hs] at hc
  exact hc

theorem upper_integrable : Integrable (upper M) μ :=
  (E.toSpatial.source_L2.integrable (by norm_num)).add
    ((E.toSpatial.C_L2.integrable (by norm_num)).mul_const M.wall)

/-- Pass an a.e. in time bound to every section, using continuity for each set integral. -/
theorem enthalpy_upper {t : ℝ} (ht : t ∈ Icc 0 M.T) :
    M.h t ≤ᵐ[μ] upper M := by
  apply ae_le_of_forall_setIntegral_le ((E.h_L2 _ ht).integrable (by norm_num))
    E.upper_integrable
  intro s hs _
  let F := fun τ => ∫ x in s, M.h τ x ∂μ
  let b := ∫ x in s, upper M x ∂μ
  have hmin : (fun τ => min (F τ) b) =ᵐ[volume.restrict (Icc 0 M.T)] F := by
    filter_upwards [E.phase_ae, ae_restrict_mem measurableSet_Icc] with τ hτ hT
    apply min_eq_left
    apply integral_mono_ae ((E.h_L2 _ hT).integrable (by norm_num)).integrableOn
      E.upper_integrable.integrableOn
    exact ae_restrict_of_ae (hτ.mono fun _ hx => hx.2.2.2)
  have hc := E.set_continuous s hs
  exact min_eq_left_iff.mp (Measure.eqOn_Icc_of_ae_eq volume E.T_pos.ne
    hmin (hc.inf continuousOn_const) hc ht)

theorem fullMelt_closed : IsClosed (fullMelt μ M) := by
  let A := fun s : {s : Set X // MeasurableSet s} =>
    Icc 0 M.T ∩ (fun t => ∫ x in s.val, M.h t x ∂μ) ⁻¹'
      Ici (∫ x in s.val, source M x ∂μ)
  have ha : fullMelt μ M = ⋂ s, A s := by
    ext t
    rw [mem_iInter]
    constructor
    · rintro ⟨ht, he⟩ s
      refine ⟨ht, ?_⟩
      exact integral_mono_ae (E.toSpatial.source_L2.integrable (by norm_num)).integrableOn
        ((E.h_L2 _ ht).integrable (by norm_num)).integrableOn (ae_restrict_of_ae he)
    · intro h
      have ht := (h ⟨∅, MeasurableSet.empty⟩).1
      refine ⟨ht, ae_le_of_forall_setIntegral_le
        (E.toSpatial.source_L2.integrable (by norm_num)) ((E.h_L2 _ ht).integrable (by norm_num)) ?_⟩
      exact fun s hs _ => (h ⟨s, hs⟩).2
  rw [ha]
  exact isClosed_iInter fun s =>
    (E.set_continuous _ s.property).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici

theorem first_hit (h : (fullMelt μ M).Nonempty) :
    IsLeast (fullMelt μ M) (sInf (fullMelt μ M)) :=
  E.fullMelt_closed.isLeast_csInf h ⟨0, fun _ ht => ht.1.1⟩

/-- Fubini is used on the bounded measurable fields, with the PCM measure restricted. -/
theorem temperature_integrable :
    Integrable (fun z : ℝ × X => (M.θ z.1).val z.2)
      ((volume.restrict (Icc 0 M.T)).prod (μ.restrict M.pcm)) := by
  refine Integrable.mono_measure (ν := (volume.restrict (Icc 0 M.T)).prod μ)
    (Integrable.of_bound E.theta_meas M.wall ?_)
    (Measure.prod_mono le_rfl Measure.restrict_le_self)
  filter_upwards [E.phase] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg hz.1.1]
  exact hz.1.2

theorem sensible_integrable :
    Integrable (fun z : ℝ × X => M.C z.2 * (M.θ z.1).val z.2)
      ((volume.restrict (Icc 0 M.T)).prod (μ.restrict M.pcm)) :=
  E.temperature_integrable.mul_of_top_right ((E.C_bdd.restrict M.pcm).comp_snd _)

/-- Recover the integrated liquid fraction on the PCM from the constitutive law.
This does not require a measurability hypothesis on the extension of χ to the fins. -/
theorem latent_balance_ae :
    ∀ᵐ τ ∂volume.restrict (Icc 0 M.T),
      IntegrableOn (fun x => latent M * M.χ τ x) M.pcm μ ∧
      melted μ M τ = (∫ x in M.pcm, M.h τ x ∂μ) -
        ∫ x in M.pcm, M.C x * (M.θ τ).val x ∂μ := by
  filter_upwards [Measure.ae_ae_of_ae_prod E.phase, E.sensible_integrable.prod_right_ae,
    ae_restrict_mem measurableSet_Icc] with τ hτ hc ht
  have hh : IntegrableOn (M.h τ) M.pcm μ :=
    ((E.h_L2 _ ht).integrable (by norm_num)).integrableOn
  have he : (fun x => M.h τ x - M.C x * (M.θ τ).val x) =ᵐ[μ.restrict M.pcm]
      (fun x => latent M * M.χ τ x) := by
    filter_upwards [ae_restrict_of_ae hτ, ae_restrict_mem E.pcm_meas] with x hx hp
    rw [hx.2.2, source, indicator_of_mem hp, add_sub_cancel_left]
  refine ⟨(hh.sub hc).congr he, ?_⟩
  rw [melted, ← integral_const_mul, ← integral_congr_ae he, integral_sub hh hc]

theorem thermal_integrable {t : ℝ} (ht : t ≤ M.T) :
    IntegrableOn (thermal μ M) (Icc 0 t) :=
  IntegrableOn.mono_set (t := Icc 0 M.T)
    (E.temperature_integrable.const_mul (latent M)).integral_prod_left
    (Icc_subset_Icc_right ht)

theorem melted_integrable {t : ℝ} (ht : t ≤ M.T) :
    IntegrableOn (melted μ M) (Icc 0 t) := by
  have hh := (E.set_continuous _ E.pcm_meas).integrableOn_compact (μ := volume) isCompact_Icc
  refine IntegrableOn.mono_set ?_ (Icc_subset_Icc_right ht)
  refine Integrable.congr (Integrable.sub hh E.sensible_integrable.integral_prod_left) ?_
  exact E.latent_balance_ae.mono fun _ h => h.2.symm

/-- The Heaviside condition gives the comparison used in the mean-time bound. -/
theorem thermal_bounds {t : ℝ} (ht : t ≤ M.T) :
    ∀ᵐ τ ∂volume.restrict (Icc 0 t),
      0 ≤ thermal μ M τ ∧ thermal μ M τ ≤ M.wall * melted μ M τ := by
  apply ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht)
  filter_upwards [E.phase_ae, E.temperature_integrable.prod_right_ae,
    E.latent_balance_ae] with τ hτ hθ hχ
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_of_ae hτ] with x hx
    exact mul_nonneg E.toSpatial.latent_pos.le hx.1.1
  · unfold thermal melted
    rw [← integral_const_mul, ← integral_const_mul]
    apply integral_mono_ae (hθ.const_mul _) (hχ.1.const_mul _)
    filter_upwards [ae_restrict_of_ae hτ] with x hx
    rw [mul_left_comm M.wall]
    exact mul_le_mul_of_nonneg_left hx.2.2.1 E.toSpatial.latent_pos.le

/-- Test the elliptic weak form with the wall value minus the temperature. -/
theorem elliptic_drop {t : ℝ} (ht : t ≤ M.T) :
    ∀ᵐ τ ∂volume.restrict (Icc 0 t),
      -energy μ M M.u (M.θ τ) = M.wall * total μ M - thermal μ M τ := by
  apply ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht)
  filter_upwards [E.wall_trace, E.temperature_integrable.prod_right_ae] with τ hv hθ
  calc
    -energy μ M M.u (M.θ τ) = energy μ M M.u ((M.θ τ).drop M.wall) := by
      unfold energy
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards with x
      simp [density, Field.drop]
    _ = ∫ x in M.pcm, latent M * (M.wall - (M.θ τ).val x) ∂μ := E.elliptic_weak _ hv
    _ = M.wall * total μ M - thermal μ M τ := by
      simp_rw [mul_sub]
      rw [integral_sub (integrable_const _) (hθ.const_mul _), setIntegral_const, smul_eq_mul]
      unfold total thermal
      ring

/-- The master identity at every canonical time, including both endpoints. -/
theorem master {t : ℝ} (ht : t ∈ Icc 0 M.T) :
    moment μ M t + (∫ τ in Icc (0 : ℝ) t, thermal μ M τ) = M.wall * total μ M * t := by
  have hw : moment μ M t = -(∫ τ in Icc (0 : ℝ) t, energy μ M M.u (M.θ τ)) := by
    rw [← E.weak t ht M.u E.solution]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  rw [hw, ← integral_neg, integral_congr_ae (E.elliptic_drop ht.2),
    integral_sub (integrable_const _) (E.thermal_integrable ht.2),
    setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le ht.1, sub_zero]
  ring

omit [IsFiniteMeasure μ] in
/-- The initial enthalpy is already fixed by the weak identity at time zero. -/
theorem initial_zero : M.h 0 =ᵐ[μ] 0 := by
  have ht : (0 : ℝ) ∈ Icc 0 M.T := ⟨le_rfl, E.T_pos.le⟩
  apply E.separates _ (E.h_L2 _ ht)
  intro v hv
  rw [E.weak 0 ht v hv]
  simp

/-- Lower control of the moment when the latent threshold is reached. -/
theorem moment_at_hit {t : ℝ} (ht : t ∈ fullMelt μ M) :
    resistance μ M ≤ moment μ M t := by
  have hu := E.test_L2 _ E.solution
  rw [E.toSpatial.resistance_eq, ← E.toSpatial.source_test]
  apply integral_mono_ae (E.toSpatial.source_L2.integrable_mul hu)
    (hu.integrable_mul (E.h_L2 _ ht.1))
  filter_upwards [ht.2, E.toSpatial.potential_nonneg] with x hx hx'
  simp only [Pi.mul_apply]
  rw [mul_comm (M.u.val x)]
  exact mul_le_mul_of_nonneg_right hx hx'

theorem moment_upper {t : ℝ} (ht : t ∈ Icc 0 M.T) :
    moment μ M t ≤ resistance μ M + M.wall * capacityMoment μ M := by
  have hu := E.test_L2 _ E.solution
  have hs : Integrable (fun x => source M x * M.u.val x) μ :=
    E.toSpatial.source_L2.integrable_mul hu
  have hc : Integrable (fun x => M.C x * M.u.val x) μ := E.toSpatial.C_L2.integrable_mul hu
  rw [E.toSpatial.resistance_eq, ← E.toSpatial.source_test, capacityMoment,
    ← integral_const_mul, ← integral_add hs (hc.const_mul _)]
  apply integral_mono_ae (hu.integrable_mul (E.h_L2 _ ht)) (hs.add (hc.const_mul _))
  filter_upwards [E.enthalpy_upper ht, E.toSpatial.potential_nonneg] with x hx hx'
  refine (mul_le_mul_of_nonneg_left hx hx').trans_eq ?_
  unfold upper
  simp only [Pi.add_apply]
  ring

/-- The complete-time estimate holds at every full-melt time. -/
theorem complete_lower {t : ℝ} (ht : t ∈ fullMelt μ M) :
    resistance μ M / (M.wall * total μ M) ≤ t := by
  have hn : 0 ≤ ∫ τ in Icc (0 : ℝ) t, thermal μ M τ :=
    integral_nonneg_of_ae ((E.thermal_bounds ht.1.2).mono fun _ h => h.1)
  rw [div_le_iff₀ (mul_pos E.wall_pos E.toSpatial.total_pos), mul_comm t, ← E.master ht.1]
  exact (E.moment_at_hit ht).trans (le_add_of_nonneg_right hn)

/-- The integrated latent deficit is controlled before any choice of endpoint. -/
theorem deficit_le_moment {t : ℝ} (ht : t ∈ Icc 0 M.T) :
    M.wall * total μ M * meanTime μ M t ≤ moment μ M t := by
  have hi : (∫ τ in Icc (0 : ℝ) t, thermal μ M τ) ≤
      M.wall * ∫ τ in Icc (0 : ℝ) t, melted μ M τ := by
    rw [← integral_const_mul]
    exact integral_mono_ae (E.thermal_integrable ht.2) ((E.melted_integrable ht.2).const_mul _)
      ((E.thermal_bounds ht.2).mono fun _ h => h.2)
  have he : M.wall * total μ M * (1 / total μ M) = M.wall := by
    rw [mul_assoc, one_div, mul_inv_cancel₀ E.toSpatial.total_pos.ne', mul_one]
  rw [meanTime, ← mul_assoc, he, integral_sub (integrable_const _) (E.melted_integrable ht.2),
    setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le ht.1, sub_zero]
  linarith only [hi, E.master ht]

theorem mean_upper {t : ℝ} (ht : t ∈ Icc 0 M.T) :
    meanTime μ M t ≤
      (resistance μ M + M.wall * capacityMoment μ M) / (M.wall * total μ M) := by
  rw [le_div_iff₀ (mul_pos E.wall_pos E.toSpatial.total_pos), mul_comm]
  exact (E.deficit_le_moment ht).trans (E.moment_upper ht)

/-- A finite value of the extended hitting time is attained and strictly positive. -/
theorem meltTime_spec {t : ℝ} (ht : meltTime μ M = ↑t) :
    IsLeast (fullMelt μ M) t ∧ t ∈ Ioc 0 M.T := by
  unfold meltTime at ht
  split at ht
  next h =>
    have he := EReal.coe_injective ht
    subst t
    have hh := E.first_hit h
    exact ⟨hh, (div_pos E.toSpatial.resistance_pos
      (mul_pos E.wall_pos E.toSpatial.total_pos)).trans_le (E.complete_lower hh.1), hh.1.1.2⟩
  next => exact (EReal.top_ne_coe t ht).elim

omit E [IsFiniteMeasure μ] in
theorem meltTime_eq_top_iff : meltTime μ M = ⊤ ↔ fullMelt μ M = ∅ := by
  unfold meltTime
  split
  next h => exact iff_of_false (EReal.coe_ne_top _) h.ne_empty
  next h => exact iff_of_true rfl (not_nonempty_iff_eq_empty.mp h)

theorem meltTime_cases :
    (fullMelt μ M = ∅ ∧ meltTime μ M = ⊤) ∨
      ∃ t ∈ Ioc 0 M.T, meltTime μ M = ↑t ∧ IsLeast (fullMelt μ M) t := by
  by_cases h : (fullMelt μ M).Nonempty
  · have he : meltTime μ M = ↑(sInf (fullMelt μ M)) := by simp [meltTime, h]
    exact Or.inr ⟨_, (E.meltTime_spec he).2, he, E.first_hit h⟩
  · exact Or.inl ⟨not_nonempty_iff_eq_empty.mp h, by simp [meltTime, h]⟩

/-- Equation (comp_enclosure) at the first hitting time. -/
theorem enclosure {t : ℝ} (ht : meltTime μ M = ↑t) :
    resistance μ M / (M.wall * total μ M) ≤ t ∧
    meanTime μ M t ≤
      (resistance μ M + M.wall * capacityMoment μ M) / (M.wall * total μ M) := by
  have hit := (E.meltTime_spec ht).1.1
  exact ⟨E.complete_lower hit, E.mean_upper hit.1⟩

/-- Heat capacity confined to the PCM. The formula holds even for cp = 0. -/
theorem pcm_capacity {t cp : ℝ} (ht : meltTime μ M = ↑t)
    (hc : M.C =ᵐ[μ] M.pcm.indicator (fun _ => M.ρ * cp)) :
    meanTime μ M t ≤ (1 + stefan M cp) * (resistance μ M / (M.wall * total μ M)) := by
  have hcap : capacityMoment μ M = (M.ρ * cp) * ∫ x in M.pcm, M.u.val x ∂μ := by
    rw [capacityMoment, ← integral_const_mul, ← integral_indicator E.pcm_meas]
    apply integral_congr_ae
    filter_upwards [hc] with x hx
    rw [hx, indicator_mul_left _ (fun _ => M.ρ * cp) M.u.val]
  have hD := E.toSpatial.resistance_eq
  rw [integral_const_mul] at hD
  have hs : M.wall * capacityMoment μ M = stefan M cp * resistance μ M := by
    rw [hcap, hD, stefan, latent]
    have hL : M.L ≠ 0 := right_ne_zero_of_mul (show M.ρ * M.L ≠ 0 from E.latent_pos.ne')
    field_simp
  refine (E.enclosure ht).2.trans_eq ?_
  rw [hs]
  ring

/-- Vanishing sensible heat gives the two-sided chain for distinct time functionals. -/
theorem zero_capacity {t : ℝ} (ht : meltTime μ M = ↑t) (hc : M.C =ᵐ[μ] 0) :
    meanTime μ M t ≤ resistance μ M / (M.wall * total μ M) ∧
    resistance μ M / (M.wall * total μ M) ≤ t := by
  have hcap : capacityMoment μ M = 0 := by
    have hz : (fun x => M.C x * M.u.val x) =ᵐ[μ] (fun _ => (0 : ℝ)) := by
      filter_upwards [hc] with x hx
      simp [hx]
    rw [capacityMoment, integral_congr_ae hz, integral_zero]
  exact ⟨by simpa [hcap] using (E.enclosure ht).2, (E.enclosure ht).1⟩

end Evolution

/-- Theorem (composite), Part 1, with the finite-time conclusions parameterized
by the real value of the first hit. No assumption of a hit is needed for the
master identity, positivity, or the resistance identities. -/
theorem composite_part_one [IsFiniteMeasure μ] (E : Evolution μ M)
    (_integrable : ∀ v, M.V v → IntegrableOn (fun t => energy μ M v (M.θ t)) (Icc 0 M.T)) :
    (∀ t ∈ Icc 0 M.T,
      (∫ x, M.u.val x * M.h t x ∂μ) +
        (∫ τ in Icc (0 : ℝ) t, ∫ x in M.pcm, latent M * (M.θ τ).val x ∂μ) =
          M.wall * total μ M * t) ∧
    (∀ᵐ x ∂μ, 0 ≤ M.u.val x) ∧
    (resistance μ M = ∫ x in M.pcm, latent M * M.u.val x ∂μ) ∧
    resistance μ M = dualNorm μ M ^ 2 ∧
    0 < resistance μ M ∧
    (∀ t : ℝ, meltTime μ M = ↑t →
      t ∈ Ioc 0 M.T ∧
      resistance μ M / (M.wall * total μ M) ≤ t ∧
      meanTime μ M t ≤ (resistance μ M + M.wall * (∫ x, M.C x * M.u.val x ∂μ)) /
        (M.wall * total μ M) ∧
      (∀ cp : ℝ, M.C =ᵐ[μ] M.pcm.indicator (fun _ => M.ρ * cp) →
        meanTime μ M t ≤ (1 + stefan M cp) * (resistance μ M / (M.wall * total μ M))) ∧
      (M.C =ᵐ[μ] 0 →
        meanTime μ M t ≤ resistance μ M / (M.wall * total μ M) ∧
        resistance μ M / (M.wall * total μ M) ≤ t)) := by
  refine ⟨fun _ ht => E.master ht, E.toSpatial.potential_nonneg, E.toSpatial.resistance_eq,
    E.toSpatial.resistance_dual, E.toSpatial.resistance_pos, ?_⟩
  intro t ht
  exact ⟨(E.meltTime_spec ht).2, (E.enclosure ht).1, (E.enclosure ht).2,
    fun _ => E.pcm_capacity ht, E.zero_capacity ht⟩

/-! ### A continuum example with a moving interface -/
namespace Planar

open scoped Topology

theorem axis_inner : ⟪axis, axis⟫ = 1 := by
  simp [axis]

theorem axis_ne : axis ≠ 0 := by
  intro he
  simpa [he] using axis_inner

theorem continuous_L2 {Y : Type*} [NormedAddCommGroup Y] [SecondCountableTopology Y] {f : ℝ → Y}
    (hf : ContinuousOn f (Icc 0 1)) : MemLp f 2 segment := by
  apply (memLp_two_iff_integrable_sq_norm (hf.aestronglyMeasurable measurableSet_Icc)).2
  exact (hf.norm.pow 2).integrableOn_compact isCompact_Icc

theorem Test.val_L2 {v : Field ℝ} (hv : Test v) : MemLp v.val 2 segment :=
  continuous_L2 (by simpa [uIcc_of_le zero_le_one] using hv.ac.continuousOn)

theorem Test.friedrichs {v : Field ℝ} (hv : Test v) (hz : v.grad =ᵐ[segment] 0) :
    v.val =ᵐ[segment] 0 := by
  have hd : deriv v.val =ᵐ[segment] 0 := by
    filter_upwards [hv.grad_eq, hz] with x hx hx'
    exact (smul_eq_zero.mp (hx.symm.trans hx')).resolve_right axis_ne
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have hac := hv.ac.mono (c := 0) (d := x) (by
    rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right hx.2)
  have h := hac.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hx.1, ← integral_Icc_eq_integral_Ioc,
    integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hx.2) hd),
    Pi.zero_def, integral_zero, hv.zero, sub_zero] at h
  exact h.symm

theorem Test.truncate {v : Field ℝ} (hv : Test v) : Test v.negative := by
  refine ⟨by simp [Field.negative, hv.zero], ?_, ?_, ?_⟩
  · exact (LipschitzWith.id.max_const (0 : ℝ)).comp_absolutelyContinuousOnInterval hv.ac.neg
  · filter_upwards [hv.grad_eq, ae_restrict_mem measurableSet_Icc, segment.ae_ne 1] with x hx hx' hx1
    by_cases h : v.val x < 0
    · have hcont := hv.ac.continuousOn
      rw [uIcc_of_le zero_le_one] at hcont
      have hneg : ∀ᶠ y in 𝓝 x, v.val y < 0 := by
        have hne : x ≠ 0 := fun he => by simp [he, hv.zero] at h
        have hlt : x < 1 := by
          exact lt_of_le_of_ne hx'.2 hx1
        exact (hcont.continuousAt (Icc_mem_nhds (lt_of_le_of_ne hx'.1 hne.symm) hlt)).eventually
          (gt_mem_nhds h)
      have he : v.negative.val =ᶠ[𝓝 x] -v.val := by
        filter_upwards [hneg] with y hy
        exact max_eq_left (neg_nonneg.mpr hy.le)
      rw [he.deriv_eq, deriv.neg]
      simp [Field.negative, h, hx]
    · have hl : IsLocalMin v.negative.val x := by
        apply Eventually.of_forall
        intro y
        change max (-v.val x) 0 ≤ max (-v.val y) 0
        rw [max_eq_right (neg_nonpos.mpr (not_lt.mp h))]
        exact le_max_right _ _
      rw [hl.deriv_eq_zero]
      simp [Field.negative, h]
  · have hmeas : NullMeasurableSet {x | v.val x < 0} segment :=
      nullMeasurableSet_lt hv.val_L2.aestronglyMeasurable.aemeasurable aemeasurable_const
    exact hv.square.neg.indicator hmeas

theorem separates {f : ℝ → ℝ} (hf : MemLp f 2 segment)
    (h : ∀ v, Test v → (∫ x, f x * v.val x ∂segment) = 0) :
    f =ᵐ[segment] 0 := by
  have hi : Integrable (fun x => x * f x) segment :=
    (continuous_L2 continuousOn_id).integrable_mul hf
  have hz : ∀ᵐ x ∂segment, x * f x = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrable
    intro g hg _
    let w := fun x => x * g x
    let v : Field ℝ := ⟨w, fun x => deriv w x • axis⟩
    have hw : ContDiff ℝ 1 w := contDiff_id.mul (hg.of_le (by simp))
    have hv : Test v := by
      refine ⟨by simp [v, w], hw.contDiffOn.absolutelyContinuousOnInterval,
        Eventually.of_forall fun _ => rfl, continuous_L2 ?_⟩
      exact (hw.continuous_deriv_one.smul continuous_const).continuousOn
    rw [← h _ hv]
    apply integral_congr_ae
    filter_upwards with x
    change g x * (x * f x) = f x * (x * g x)
    ring
  filter_upwards [hz, segment.ae_ne 0] with x hx hx'
  exact (mul_eq_zero.mp hx).resolve_left hx'

theorem potential_test : Test potential := by
  refine ⟨by simp [potential], ?_, ?_, ?_⟩
  · apply ContDiffOn.absolutelyContinuousOnInterval
    unfold potential
    fun_prop
  · filter_upwards with x
    have hd : HasDerivAt potential.val (2 - 2 * x) x := by
      unfold potential
      simpa [Pi.sub_def, Pi.pow_def] using (((hasDerivAt_id' x).const_mul 2).sub ((hasDerivAt_id' x).pow 2))
    rw [hd.deriv]
    rfl
  · apply continuous_L2
    unfold potential
    fun_prop

theorem elliptic {v : Field ℝ} (hv : Test v) :
    energy segment body potential v = ∫ x, 2 * v.val x ∂segment := by
  let p := fun x : ℝ => 2 - 2 * x
  have hp : AbsolutelyContinuousOnInterval p 0 1 := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    unfold p
    fun_prop
  have hd : ∀ x, deriv p x = -2 := by
    intro x
    exact (show HasDerivAt p (-2) x by
      simpa using (((hasDerivAt_id' x).const_mul 2).const_sub 2)).deriv
  calc
    _ = ∫ x, p x * deriv v.val x ∂segment := by
      apply integral_congr_ae
      filter_upwards [hv.grad_eq] with x hx
      simp only [density, body, potential, p, hx, real_inner_smul_left,
        real_inner_smul_right, axis_inner, ContinuousLinearMap.id_apply]
      ring
    _ = ∫ x, 2 * v.val x ∂segment := by
      unfold segment
      rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one,
        hp.integral_mul_deriv_eq_deriv_mul hv.ac]
      simp_rw [hd, neg_mul, intervalIntegral.integral_neg]
      simp [p, hv.zero]

theorem spatial : Spatial segment body where
  pcm_meas := MeasurableSet.univ
  pcm_pos := by simp [body, segment]
  latent_pos := by norm_num [latent, body]
  wall_pos := zero_lt_one
  C_nonneg := Eventually.of_forall fun _ => le_rfl
  C_bdd := MemLp.zero
  K_bdd := memLp_const _
  elliptic := by
    refine ⟨1, zero_lt_one, Eventually.of_forall fun x ξ => ?_⟩
    simp [body]
  symmetric := Eventually.of_forall fun _ ξ η => real_inner_comm _ _
  test_L2 := fun _ hv => Test.val_L2 hv
  grad_L2 := fun _ hv => Test.square hv
  friedrichs := fun _ hv => Test.friedrichs hv
  separates := fun _ hf => separates hf
  truncation := fun _ hv => Test.truncate hv
  solution := potential_test
  elliptic_weak := by
    intro v hv
    simpa [body, latent] using elliptic (v := v) hv

theorem drop_test {t : ℝ} (ht : 0 < t) : Test ((temperature t).drop 1) := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have he : ((temperature t).drop 1).val = fun x => min (x / Real.sqrt t) 1 := by
    ext x
    simp [Field.drop, temperature]
  have hg : ((temperature t).drop 1).grad =
      (Iio (Real.sqrt t)).indicator (fun _ => (Real.sqrt t)⁻¹ • axis) := by
    ext x : 1
    simp [Field.drop, temperature]
  constructor
  · rw [he]
    simp
  · rw [he]
    apply (LipschitzWith.id.min_const (1 : ℝ)).comp_absolutelyContinuousOnInterval
      (g := fun x => x / Real.sqrt t)
    apply ContDiffOn.absolutelyContinuousOnInterval
    fun_prop
  · rw [he, hg]
    filter_upwards [segment.ae_ne (Real.sqrt t)] with x hx
    rcases hx.lt_or_gt with h | h
    · have heq : (fun y => min (y / Real.sqrt t) 1) =ᶠ[𝓝 x] fun y => y / Real.sqrt t := by
        filter_upwards [gt_mem_nhds h] with y hy
        exact min_eq_left ((div_le_one hs).2 hy.le)
      rw [heq.deriv_eq, ((hasDerivAt_id' x).div_const _).deriv,
        indicator_of_mem (mem_Iio.mpr h), one_div]
    · have heq : (fun y => min (y / Real.sqrt t) 1) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [lt_mem_nhds h] with y hy
        exact min_eq_right ((one_le_div hs).2 hy.le)
      rw [heq.deriv_eq, indicator_of_notMem (notMem_Iio.mpr h.le)]
      simp
  · rw [hg]
    exact (memLp_const _).indicator measurableSet_Iio.nullMeasurableSet

theorem front_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Real.sqrt t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.sqrt_nonneg t, by simpa using Real.sqrt_le_sqrt ht.2⟩

theorem integral_front (f : ℝ → ℝ) {s : ℝ} (hs : s ≤ 1) :
    (∫ x, (Iic s).indicator f x ∂segment) = ∫ x in Icc 0 s, f x := by
  have he : Iic s ∩ Icc 0 1 = Icc 0 s := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hs⟩⟩
  rw [integral_indicator measurableSet_Iic, segment, Measure.restrict_restrict
    measurableSet_Iic, he]

theorem enthalpy_integral (f : ℝ → ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫ x, body.h t x * f x ∂segment) = ∫ x in Icc 0 (Real.sqrt t), 2 * f x := by
  rw [← integral_front _ (front_mem ht).2]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ≤ Real.sqrt t <;> simp [body, liquid, indicator, h]

theorem trace_continuous (f : ℝ → ℝ) (hf : MemLp f 2 segment) :
    ContinuousOn (fun t => ∫ x, body.h t x * f x ∂segment) (Icc 0 1) := by
  have hi : IntegrableOn (fun x => 2 * f x) (Icc 0 1) :=
    (hf.integrable (by norm_num)).const_mul _
  have hc := intervalIntegral.continuousOn_primitive_Icc hi
  refine (hc.comp Real.continuous_sqrt.continuousOn (fun _ ht => front_mem ht)).congr ?_
  exact fun _ ht => enthalpy_integral f ht

theorem flux {v : Field ℝ} (hv : Test v) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    -energy segment body v (temperature t) =
      (2 * v.val (Real.sqrt t)) * (1 / (2 * Real.sqrt t)) := by
  have hs := front_mem ht
  have hac := hv.ac.mono (c := 0) (d := Real.sqrt t) (by
    rw [uIcc_of_le hs.1, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right hs.2)
  calc
    _ = ∫ x, (Iic (Real.sqrt t)).indicator
        (fun y => (Real.sqrt t)⁻¹ * deriv v.val y) x ∂segment := by
      rw [energy, ← integral_neg]
      apply integral_congr_ae
      filter_upwards [hv.grad_eq, segment.ae_ne (Real.sqrt t)] with x hx hx'
      rcases hx'.lt_or_gt with h | h
      · simp only [density, body, temperature, hx, ContinuousLinearMap.id_apply,
          indicator_of_mem (mem_Iic.mpr h.le), indicator_of_mem (mem_Iio.mpr h),
          inner_neg_right, real_inner_smul_left, real_inner_smul_right, axis_inner]
        ring
      · simp [density, body, temperature, h.not_ge, h.not_gt]
    _ = _ := by
      rw [integral_front _ hs.2, integral_const_mul, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hs.1, hac.integral_deriv_eq_sub, hv.zero]
      ring

/-- Substituting s = √τ evaluates the heat balance even at the initial singularity. -/
theorem weak {v : Field ℝ} (hv : Test v) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫ x, body.h t x * v.val x ∂segment) =
      -(∫ τ in Icc (0 : ℝ) t, energy segment body v (temperature τ)) := by
  have hd : ∀ x ∈ Ioo (min 0 t) (max 0 t),
      HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := by
    rw [min_eq_left ht.1]
    exact fun x hx => Real.hasDerivAt_sqrt hx.1.ne'
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := fun x => 2 * v.val x) (f' := fun x => 1 / (2 * Real.sqrt x))
    Real.continuous_sqrt.continuousOn hd (fun _ _ => by positivity)
  rw [Real.sqrt_zero, intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (Real.sqrt_nonneg _), ← integral_Icc_eq_integral_Ioc] at h
  rw [enthalpy_integral _ ht, ← h, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  exact (flux hv ⟨hτ.1, hτ.2.trans ht.2⟩).symm

theorem phase_law {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    (temperature t).val x ∈ Icc (0 : ℝ) 1 ∧
    Heaviside ((temperature t).val x) (liquid t x) := by
  have hs := Real.sqrt_pos.mpr ht
  constructor
  · have hmin : 0 ≤ min (x / Real.sqrt t) 1 :=
      le_min (div_nonneg hx hs.le) zero_le_one
    exact ⟨sub_nonneg.mpr (min_le_right _ _), sub_le_self _ hmin⟩
  · rcases lt_or_ge x (Real.sqrt t) with h | h
    · refine Or.inr (Or.inr ⟨?_, ite_eq_left h.le⟩)
      exact sub_pos.mpr ((min_le_left _ _).trans_lt ((div_lt_one hs).2 h))
    · refine Or.inr (Or.inl ⟨?_, ?_⟩)
      · simp [temperature, min_eq_right ((one_le_div hs).2 h)]
      · unfold liquid
        split <;> simp

theorem evolution : Evolution segment body where
  toSpatial := spatial
  T_pos := zero_lt_one
  theta_meas := by
    simp only [body, temperature]
    apply Measurable.aestronglyMeasurable
    fun_prop
  phase := by
    have ht : ∀ᵐ t ∂segment, 0 < t := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, segment.ae_ne 0] with t ht ht'
      exact lt_of_le_of_ne ht.1 ht'.symm
    have hx : ∀ᵐ x ∂segment, 0 ≤ x :=
      (ae_restrict_mem measurableSet_Icc).mono fun _ hx => hx.1
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht,
      Measure.quasiMeasurePreserving_snd.ae hx] with z h₁ h₂
    have h := phase_law h₁ h₂
    exact ⟨h.1, h.2, by simp [body, source, latent]⟩
  wall_trace := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, segment.ae_ne 0] with t ht ht'
    exact drop_test (lt_of_le_of_ne ht.1 ht'.symm)
  h_L2 := by
    intro t _
    have he : body.h t = (Iic (Real.sqrt t)).indicator (fun _ => (2 : ℝ)) := by
      ext x
      by_cases hx : x ≤ Real.sqrt t <;> simp [body, liquid, indicator, hx]
    rw [he]
    exact (memLp_const _).indicator measurableSet_Iic.nullMeasurableSet
  weak_cont := trace_continuous
  weak := fun _ ht _ hv => weak hv ht

theorem total_eq : total segment body = 2 := by
  simp [total, body, latent, segment, Measure.real]

theorem melted_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    melted segment body t = 2 * Real.sqrt t := by
  have he : body.χ t = (Iic (Real.sqrt t)).indicator (fun _ => (1 : ℝ)) := by
    ext x
    by_cases hx : x ≤ Real.sqrt t <;> simp [body, liquid, indicator, hx]
  rw [melted, he]
  change latent body * (∫ x in univ,
      (Iic (Real.sqrt t)).indicator (fun _ => (1 : ℝ)) x ∂segment) = _
  rw [setIntegral_univ, integral_front _ (front_mem ht).2, setIntegral_const,
    smul_eq_mul, Real.volume_real_Icc_of_le (Real.sqrt_nonneg t)]
  simp [latent, body]

theorem fullMelt_eq : fullMelt segment body = {1} := by
  ext t
  constructor
  · intro ht
    have h := integral_mono_ae (spatial.source_L2.integrable (by norm_num))
      ((evolution.h_L2 _ ht.1).integrable (by norm_num)) ht.2
    rw [spatial.source_integral, total_eq] at h
    have he : (∫ x, body.h t x ∂segment) = 2 * Real.sqrt t := by
      have he' := enthalpy_integral (fun _ => 1) ht.1
      simp only [mul_one, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (Real.sqrt_nonneg t), sub_zero] at he'
      exact he'.trans (mul_comm _ _)
    rw [he] at h
    have hs := front_mem ht.1
    have heq : Real.sqrt t = 1 := by linarith [hs.2]
    exact mem_singleton_iff.mpr (by rw [← Real.sq_sqrt ht.1.1, heq, one_pow])
  · rintro (rfl : t = 1)
    refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    simp [source, body, latent, liquid, hx.2]

theorem meltTime_eq : meltTime segment body = ↑(1 : ℝ) := by
  simp [meltTime, fullMelt_eq]

theorem resistance_eq : resistance segment body = 4 / 3 := by
  rw [spatial.resistance_eq]
  simp only [body, latent, potential, one_mul, setIntegral_univ]
  rw [segment, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  norm_num

theorem meanTime_eq : meanTime segment body 1 = 1 / 3 := by
  have hs : (∫ t in Icc (0 : ℝ) 1, Real.sqrt t) = 2 / 3 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    simp_rw [Real.sqrt_eq_rpow]
    rw [integral_rpow (Or.inl (by norm_num))]
    norm_num [Real.zero_rpow]
  have he : (∫ t in Icc (0 : ℝ) 1, melted segment body t) = 2 * (2 / 3) := by
    rw [← hs, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact melted_eq ht
  rw [meanTime, integral_sub (integrable_const _) (evolution.melted_integrable (t := 1) le_rfl),
    total_eq, he, setIntegral_const, Real.volume_real_Icc_of_le zero_le_one, smul_eq_mul]
  norm_num

/-- The exact times straddle the zero-capacity bound strictly. -/
theorem moving_front :
    Evolution segment body ∧ meltTime segment body = ↑(1 : ℝ) ∧
    meanTime segment body 1 = 1 / 3 ∧
    resistance segment body / (body.wall * total segment body) = 2 / 3 ∧
    meanTime segment body 1 < resistance segment body / (body.wall * total segment body) ∧
    resistance segment body / (body.wall * total segment body) < 1 := by
  refine ⟨evolution, meltTime_eq, meanTime_eq, ?_⟩
  rw [meanTime_eq, resistance_eq, total_eq]
  norm_num [body]

end Planar

end Melting.Composite

end
