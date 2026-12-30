-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions
public import Melting.Panel

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Box
open Trial

/-- Area of the open base of one cell. -/
private theorem rect_area {p q : Base} (hx : p.1 < q.1) (hy : p.2 < q.2) :
    volume.real (rect p q) = (q.1 - p.1) * (q.2 - p.2) := by
  unfold rect Measure.real
  rw [Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul]
  exact congrArg₂ (· * ·) (Real.volume_real_Ioo_of_le hx.le) (Real.volume_real_Ioo_of_le hy.le)

/-- The affine change of horizontal coordinate, including its Jacobian.
The endpoint convention of the reference axis does not affect the integral. -/
private theorem rescale {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    (∫ x in Ioo a b, f x) = (b - a) * ∫ x, f (a + (b - a) * x) ∂axis := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  unfold axis
  rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1), ← smul_eq_mul,
    intervalIntegral.smul_integral_comp_add_mul]
  simp only [mul_zero, mul_one, add_zero, add_sub_cancel]

/-- A binary coefficient takes only two finite weights, and a continuous factor
is integrable on the compact square containing the support of the measure. -/
private theorem integrable_weight {u : Trial.Field} (hu : Trial.Binary u)
    {w : ℝ → ℝ} (hw : Continuous w) {f : Trial.Field} (hf : Continuous f) :
    Integrable (fun t => w (u t) * f t) Trial.square := by
  have hfi : Integrable f Trial.square := by
    rw [Trial.square, axis, Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  refine hfi.bdd_mul (c := max ‖w 0‖ ‖w 1‖)
    (hw.measurable.comp hu.1).aestronglyMeasurable ?_
  filter_upwards with t
  rcases hu.2 t with ht | ht
  · rw [ht]
    exact le_max_left _ _
  · rw [ht]
    exact le_max_right _ _

/-- Theorem 2, Step 4. Copying a binary half-cell across a rectangle multiplies
its reference metal fraction by the area of the base. -/
theorem rectangle_mass {p q : Base} (hx : p.1 < q.1) (hy : p.2 < q.2)
    {u : Trial.Field} (hu : Trial.Binary u) :
    (∫ s in rect p q, mass (copyCell p q u) s) =
      volume.real (rect p q) * ∫ t, u t ∂Trial.square := by
  have hui : Integrable u Trial.square := by
    simpa only [id_eq, mul_one] using
      integrable_weight hu continuous_id (f := fun _ => 1) continuous_const
  let m := fun x : ℝ => ∫ z, u ((x - p.1) / (q.1 - p.1), z) ∂axis
  change (∫ s in rect p q, m s.1) = _
  rw [rect_area hx hy, rect, Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_fun_fst m, measureReal_restrict_apply_univ, Real.volume_real_Ioo_of_le hy.le,
    smul_eq_mul, rescale hx m, integral_prod u hui]
  have hne := (sub_pos.mpr hx).ne'
  simp only [m, add_sub_cancel_left, mul_div_cancel_left₀ _ hne]
  ring

private theorem rescale_smooth {a ℓ : ℝ} {ψ : Trial.Field} (hc : ContDiff ℝ 2 ψ) :
    ContDiff ℝ 2 (fun t : Base => ψ (a + ℓ * t.1, t.2)) :=
  hc.comp (f := fun t : Base => (a + ℓ * t.1, t.2)) (by fun_prop)

/-- The chain rule cancels the horizontal scale in the local energy.
The vertical coordinate is unchanged. -/
private theorem rescale_partials {a ℓ : ℝ} (hℓ : ℓ ≠ 0) {ψ : Trial.Field}
    (hc : ContDiff ℝ 2 ψ) (t : Base) :
    let v : Trial.Field := fun w => ψ (a + ℓ * w.1, w.2)
    X v t / ℓ = X ψ (a + ℓ * t.1, t.2) ∧ Z v t = Z ψ (a + ℓ * t.1, t.2) := by
  let T : Base → Base := fun w => (a + ℓ * w.1, w.2)
  have hT : HasFDerivAt T ((ℓ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)) t :=
    ((hasFDerivAt_fst.const_mul ℓ).const_add a).prodMk hasFDerivAt_snd
  have hd := ((hc.differentiable (by norm_num)) (T t)).hasFDerivAt.comp t hT
  change X (ψ ∘ T) t / ℓ = X ψ (T t) ∧ Z (ψ ∘ T) t = Z ψ (T t)
  unfold X Z
  rw [hd.fderiv]
  change fderiv ℝ ψ (T t) (ℓ * 1, 0) / ℓ = _ ∧ fderiv ℝ ψ (T t) (ℓ * 0, 1) = _
  simp only [mul_one, mul_zero, and_true]
  have hpair : (ℓ, (0 : ℝ)) = ℓ • ((1 : ℝ), (0 : ℝ)) := by simp
  rw [hpair, map_smul, smul_eq_mul, mul_div_cancel_left₀ _ hℓ]

/-- Fubini on the reference square, with integrability of both terms
obtained from binarity and the smoothness of the test. -/
private theorem localGain_slices {d ℓ : ℝ} {u v : Trial.Field}
    (hu : Trial.Binary u) (hv : ContDiff ℝ 2 v) :
    localGain d ℓ u v = ∫ x, (2 * (∫ z, (1 - u (x,z)) * v (x,z) ∂axis) -
      ∫ z, conductivity d u (x,z) * ((X v (x,z) / ℓ)^2 + (Z v (x,z))^2) ∂axis) ∂axis := by
  have hX : Continuous (X v) := (hv.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hZ : Continuous (Z v) := (hv.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hf : Integrable (fun t => (1 - u t) * v t) Trial.square :=
    integrable_weight hu (w := fun r => 1 - r) (by fun_prop) hv.continuous
  have hg : Integrable (fun t => conductivity d u t * ((X v t / ℓ)^2 + (Z v t)^2))
      Trial.square :=
    integrable_weight hu (w := fun r => 1 + d * r) (by fun_prop)
      (((hX.div_const ℓ).pow 2).add (hZ.pow 2))
  rw [localGain, integral_prod _ hf, integral_prod _ hg, ← integral_const_mul,
    ← integral_sub (hf.integral_prod_left.const_mul 2) hg.integral_prod_left]

/-- A physical horizontal slice has exactly the gain of its pulled-back test,
multiplied by the cell width. -/
private theorem gain_slice {p q : Base} (hx : p.1 < q.1) {d : ℝ}
    {u : Trial.Field} (hu : Trial.Binary u) {ψ : ℝ → Trial.Field} {y : ℝ}
    (hc : ContDiff ℝ 2 (ψ y)) :
    (∫ x in Ioo p.1 q.1, gain d (copyCell p q u) ψ (x,y)) =
      (q.1 - p.1) * localGain d (q.1 - p.1) u
        (fun t => ψ y (p.1 + (q.1 - p.1) * t.1, t.2)) := by
  let v : Trial.Field := fun t => ψ y (p.1 + (q.1 - p.1) * t.1, t.2)
  have hv : ContDiff ℝ 2 v := rescale_smooth hc
  have hne := (sub_pos.mpr hx).ne'
  rw [rescale hx, localGain_slices hu hv]
  apply congrArg ((q.1 - p.1) * ·)
  apply integral_congr_ae
  filter_upwards with x
  have hxv (z : ℝ) : X v (x,z) / (q.1 - p.1) =
      X (ψ y) (p.1 + (q.1 - p.1) * x, z) :=
    (rescale_partials (a := p.1) hne hc (x,z)).1
  have hzv (z : ℝ) : Z v (x,z) = Z (ψ y) (p.1 + (q.1 - p.1) * x, z) :=
    (rescale_partials (a := p.1) hne hc (x,z)).2
  simp only [gain, copyCell, add_sub_cancel_left, mul_div_cancel_left₀ _ hne,
    conductivity, hxv, hzv]
  rfl

/-- Continuity in the horizontal variable suffices for the endpoints of
the test on the bottom edge. No extension in the slice parameter is needed. -/
private theorem rescale_bottom {a b : ℝ} (hab : a < b) {ψ : Trial.Field}
    (hc : Continuous ψ) (h0 : ∀ x ∈ Ioo a b, ψ (x,0) = 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, ψ (a + (b - a) * x, 0) = 0 := by
  have h : EqOn (fun x => ψ (x,0)) (fun _ => 0) (Ioo a b) := fun _ hx => h0 _ hx
  have h' := h.closure (hc.comp (continuous_id.prodMk continuous_const)) continuous_const
  rw [closure_Ioo hab.ne] at h'
  intro x hx
  apply h'
  have hba := sub_nonneg.mpr hab.le
  exact ⟨le_add_of_nonneg_right (mul_nonneg hba hx.1),
    by simpa only [mul_one, add_sub_cancel] using
      add_le_add_right (mul_le_mul_of_nonneg_left hx.2 hba) a⟩

/-- Theorem 2, Step 4. Integrate a uniform bound for the normalized half-cell
over the transverse coordinate. The bottom trace is only required in the
interior of the base. -/
theorem rectangle_gain {d B : ℝ} {p q : Base} (hx : p.1 < q.1) (hy : p.2 < q.2)
    {u : Trial.Field} (hu : Trial.Binary u) {ψ : ℝ → Trial.Field}
    (hc : ∀ y, ContDiff ℝ 2 (ψ y))
    (h0 : ∀ s ∈ rect p q, ψ s.2 (s.1,0) = 0)
    (hi : IntegrableOn (gain d (copyCell p q u) ψ) (rect p q))
    (hb : ∀ v : Trial.Field, ContDiff ℝ 2 v → (∀ x ∈ Icc (0:ℝ) 1, v (x,0) = 0) →
      localGain d (q.1-p.1) u v ≤ B) :
    (∫ s in rect p q, gain d (copyCell p q u) ψ s) ≤ volume.real (rect p q) * B := by
  rw [rect_area hx hy]
  rw [IntegrableOn, rect, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  rw [rect, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hi]
  calc
    _ ≤ ∫ _y in Ioo p.2 q.2, (q.1 - p.1) * B := by
      apply setIntegral_mono_on hi.integral_prod_right (integrableOn_const (by finiteness))
        measurableSet_Ioo
      intro y hy'
      rw [gain_slice hx hu (hc y)]
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hx.le)
      apply hb
      · exact rescale_smooth (hc y)
      · exact rescale_bottom hx (hc y).continuous (fun x hx' => h0 (x,y) ⟨hx',hy'⟩)
    _ = _ := by
      rw [setIntegral_const, Real.volume_real_Ioo_of_le hy.le, smul_eq_mul]
      ring

-- A quarter-width metal strip on a translated 4 by 3 base has mass 3.
example :
    (∫ s in rect (2,-1) (6,2),
      mass (copyCell (2,-1) (6,2) (metal (fun _ => 1/4))) s) = 3 := by
  have hu : Trial.Binary (metal (fun _ => 1/4)) := by
    constructor
    · exact Measurable.ite (measurableSet_lt measurable_fst measurable_const)
        measurable_const measurable_const
    · intro t
      unfold metal
      split <;> simp
  have hstrip : metal (fun _ => 1/4) =
      fun t => (Iio (1/4 : ℝ)).indicator (1 : ℝ → ℝ) t.1 := by
    funext t
    simp [metal, Set.indicator]
  have hcut : Iio (1/4 : ℝ) ∩ Ioc 0 1 = Ioo 0 (1/4) := by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans (by norm_num)⟩⟩
  rw [rectangle_mass (by norm_num) (by norm_num) hu, rect_area (by norm_num) (by norm_num),
    hstrip, Trial.square, integral_fun_fst, integral_indicator_one measurableSet_Iio, axis,
    measureReal_restrict_apply_univ, measureReal_restrict_apply measurableSet_Iio, hcut,
    Real.volume_real_Ioc, Real.volume_real_Ioo, smul_eq_mul]
  norm_num

end Melting.Box
