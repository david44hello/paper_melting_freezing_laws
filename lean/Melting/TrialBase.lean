-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions
public import Melting.TrialDefs

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Trial

variable {d V ℓ : ℝ} {a : ℝ → ℝ}

theorem axis_interior : ∀ᵐ z ∂axis, z ∈ Ioo (0:ℝ) 1 := by
  rw [axis, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact ae_restrict_mem measurableSet_Ioo

theorem axis_mem : ∀ᵐ z ∂axis, z ∈ Icc (0:ℝ) 1 :=
  axis_interior.mono fun _ h ↦ Ioo_subset_Icc_self h

theorem square_fst {P : ℝ → Prop} (h : ∀ᵐ x ∂axis, P x) :
    ∀ᵐ p ∂square, P p.1 := Measure.quasiMeasurePreserving_fst.ae h

theorem square_snd {P : ℝ → Prop} (h : ∀ᵐ z ∂axis, P z) :
    ∀ᵐ p ∂square, P p.2 := Measure.quasiMeasurePreserving_snd.ae h

theorem axis_integral (f : ℝ → ℝ) :
    (∫ x, f x ∂axis) = ∫ x in (0:ℝ)..1, f x :=
  (intervalIntegral.integral_of_le zero_le_one).symm

theorem axis_point (b : ℝ) : ∀ᵐ x ∂axis, x ≠ b := by
  apply ae_restrict_of_ae
  simp [ae_iff]

theorem Profile.off_graph (h : Profile d a V) :
    ∀ᵐ x ∂axis, ∀ᵐ z ∂axis, x ≠ a z := by
  apply (Measure.ae_ae_comm ?_).mpr
  · exact .of_forall fun z ↦ axis_point (a z)
  · exact (measurableSet_eq_fun measurable_fst (h.meas.comp measurable_snd)).compl

theorem Profile.tail_meas (h : Profile d a V) : Measurable (tail a) := by
  have hf := (measurable_const (a := (1:ℝ))).sub (h.meas.comp
    (measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ)))
  have h₁ : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioc p.1 1} :=
    (measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have h₂ : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioc 1 p.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  have he : tail a = fun z ↦
      (∫ t, (Ioc z 1).indicator (fun t ↦ 1 - a t) t) -
      (∫ t, (Ioc 1 z).indicator (fun t ↦ 1 - a t) t) := by
    ext z
    simp only [tail, intervalIntegral, integral_indicator measurableSet_Ioc]
  rw [he]
  exact ((hf.indicator h₁).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.sub
    ((hf.indicator h₂).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem Profile.q_meas (h : Profile d a V) : Measurable (q d a) :=
  h.tail_meas.div (measurable_const.add (measurable_const.mul h.meas))

theorem source_interval_integrable (ha : Measurable a)
    (hr : ∀ z ∈ Icc (0:ℝ) 1, a z ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (fun z ↦ 1 - a z) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine Integrable.of_bound (measurable_const.sub ha).aestronglyMeasurable 1 ?_
  filter_upwards [axis_mem] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hr z hz).2)]
  exact sub_le_self _ (hr z hz).1

theorem tail_ac_of_range (ha : Measurable a)
    (hr : ∀ z ∈ Icc (0:ℝ) 1, a z ∈ Icc (0:ℝ) 1) :
    AbsolutelyContinuousOnInterval (tail a) 0 1 := by
  have ht := (source_interval_integrable ha hr).absolutelyContinuousOnInterval_intervalIntegral (c := 1) (by simp)
  exact ht.neg.congr fun z _ ↦ (intervalIntegral.integral_symm 1 z).symm


theorem Profile.source_int (h : Profile d a V) :
    IntervalIntegrable (fun z ↦ 1 - a z) volume 0 1 :=
  source_interval_integrable h.meas h.range

theorem Profile.tail_ac (h : Profile d a V) :
    AbsolutelyContinuousOnInterval (tail a) 0 1 :=
  tail_ac_of_range h.meas h.range

theorem Profile.tail_deriv (h : Profile d a V) :
    ∀ᵐ z ∂axis, HasDerivAt (tail a) (a z - 1) z := by
  filter_upwards [axis_mem, ae_restrict_of_ae h.source_int.ae_hasDerivAt_integral] with z hz ht
  have hm : z ∈ uIcc (0:ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using hz
  have hd := (ht hm 1 (by simp)).neg
  rw [neg_sub] at hd
  exact hd.congr_of_eventuallyEq (.of_forall fun _ ↦ intervalIntegral.integral_symm 1 _)

theorem Profile.denom (h : Profile d a V) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    1 ≤ 1 + d * a z := le_add_of_nonneg_right (mul_nonneg h.pos.le (h.range z hz).1)

theorem Profile.balance (h : Profile d a V) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    (1 + d * a z) * q d a z = tail a z :=
  mul_div_cancel₀ _ (zero_lt_one.trans_le (h.denom hz)).ne'

theorem Profile.q_range (h : Profile d a V) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    q d a z ∈ Icc (0:ℝ) 1 := by
  have hsub : Icc z 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hz.1 le_rfl
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h.source_int
  have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hz.2).mpr
    (hi.mono_set (Ioc_subset_Ioc hz.1 le_rfl))
  have h0 : 0 ≤ tail a z := intervalIntegral.integral_nonneg hz.2
    fun y hy ↦ sub_nonneg.mpr (h.range y (hsub hy)).2
  have h1 : tail a z ≤ ∫ _ in z..1, (1:ℝ) :=
    intervalIntegral.integral_mono_on hz.2 hi' intervalIntegrable_const
      fun y hy ↦ sub_le_self _ (h.range y (hsub hy)).1
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1
  exact ⟨div_nonneg h0 (zero_le_one.trans (h.denom hz)),
    (div_le_one (zero_lt_one.trans_le (h.denom hz))).mpr
      (h1.trans ((sub_le_self _ hz.1).trans (h.denom hz)))⟩

theorem Profile.q_diff (h : Profile d a V) : ∀ᵐ z ∂axis, DifferentiableAt ℝ (q d a) z := by
  filter_upwards [axis_mem, ae_restrict_of_ae h.ac.ae_differentiableAt] with z hz hq
  exact hq (by simpa [uIcc_of_le zero_le_one] using hz)

theorem Profile.balance_deriv (h : Profile d a V) :
    ∀ᵐ z ∂axis, (1 + d * a z) * deriv (q d a) z +
      d * deriv a z * q d a z = a z - 1 := by
  filter_upwards [axis_interior, h.regular, h.q_diff, h.tail_deriv] with z hz ha hq ht
  have hmul := ((ha.1.hasDerivAt.const_mul d).const_add 1).mul hq.hasDerivAt
  have he : tail a =ᶠ[𝓝 z] fun y ↦ (1 + d * a y) * q d a y := by
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with y hy
    exact (h.balance (Ioo_subset_Icc_self hy)).symm
  rw [add_comm]
  exact (hmul.congr_of_eventuallyEq he).unique ht

theorem Profile.q_bound (h : Profile d a V) :
    ∀ᵐ z ∂axis, |deriv (q d a) z| ≤ 1 + d * V := by
  filter_upwards [axis_mem, h.balance_deriv, h.regular] with z hz he ha
  have hg : |q d a z| ≤ 1 := by
    rw [abs_of_nonneg (h.q_range hz).1]
    exact (h.q_range hz).2
  calc
    _ ≤ |(1 + d * a z) * deriv (q d a) z| := by
      rw [abs_mul, abs_of_nonneg (zero_le_one.trans (h.denom hz))]
      exact le_mul_of_one_le_left (abs_nonneg _) (h.denom hz)
    _ = |a z - 1 + -(d * deriv a z * q d a z)| := by rw [← he, add_neg_cancel_right]
    _ ≤ |a z - 1| + |-(d * deriv a z * q d a z)| := abs_add_le _ _
    _ ≤ 1 + d * V := by
      apply add_le_add
      · rw [abs_of_nonpos (sub_nonpos.mpr (h.range z hz).2), neg_sub]
        exact sub_le_self _ (h.range z hz).1
      · rw [abs_neg, abs_mul, abs_mul, abs_of_pos h.pos]
        exact (mul_le_of_le_one_right (mul_nonneg h.pos.le (abs_nonneg _)) hg).trans
          (mul_le_mul_of_nonneg_left ha.2 h.pos.le)

theorem conductivity_eq (d : ℝ) (a : ℝ → ℝ) (p : ℝ × ℝ) :
    conductivity d (metal a) p = Flux.cond d (a p.2) p.1 := by
  unfold conductivity metal Flux.cond
  split <;> simp

theorem Profile.binary (h : Profile d a V) : Binary (metal a) := by
  refine ⟨Measurable.ite (measurableSet_lt measurable_fst (h.meas.comp measurable_snd))
    measurable_const measurable_const, fun p ↦ ?_⟩
  unfold metal
  split <;> simp

theorem Profile.elliptic (h : Profile d a V) (p : ℝ × ℝ) :
    conductivity d (metal a) p ∈ Icc 1 (1 + d) := by
  rw [conductivity_eq, Flux.cond]
  split <;> simp [h.pos.le]

/-- Instantiation of the scalar estimate, with all bounds independent of width. -/
theorem Profile.slices (h : Profile d a V) : ∀ᵐ z ∂axis,
    transverse d a (1,z) = 0 ∧
    (∫ x in (0:ℝ)..1, conductivity d (metal a) (x,z) * q d a z ^ 2) =
      (1 + d * a z) * q d a z ^ 2 ∧
    ∀ x ∈ Icc (0:ℝ) 1, transverse d a (x,z) ^ 2 / conductivity d (metal a) (x,z)
      ≤ errorBound d V := by
  filter_upwards [axis_mem, h.balance_deriv, h.regular, h.q_bound] with z hz he ha hs
  have hg : |q d a z| ≤ 1 := by
    rw [abs_of_nonneg (h.q_range hz).1]
    exact (h.q_range hz).2
  simp only [conductivity_eq]
  exact Flux.plate h.pos (h.range z hz) hs ha.2 hg he

theorem Profile.side_flux (h : Profile d a V) (ℓ : ℝ) :
    ∀ᵐ z ∂axis, horizontal ℓ d a (0,z) = 0 ∧ horizontal ℓ d a (1,z) = 0 := by
  filter_upwards [axis_interior, h.slices] with z hz hs
  refine ⟨?_, by simp [horizontal, hs.1]⟩
  by_cases h0 : 0 < a z
  · simp [horizontal, transverse, Flux.lateral, h0]
  · have he : a z = 0 := le_antisymm (le_of_not_gt h0) (h.range z (Ioo_subset_Icc_self hz)).1
    have hm : IsLocalMin a z := by
      filter_upwards [Ioo_mem_nhds hz.1 hz.2] with y hy
      exact he ▸ (h.range y (Ioo_subset_Icc_self hy)).1
    simp [horizontal, transverse, Flux.lateral, he, hm.deriv_eq_zero]

theorem top_flux (d : ℝ) (a : ℝ → ℝ) (x : ℝ) :
    stream d a (x,1) = 0 ∧ vertical d a (x,1) = 0 := by
  simp [stream, vertical, q, tail]

theorem Profile.stream_ends (h : Profile d a V) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    stream d a (0,z) = 0 ∧ stream d a (1,z) = tail a z ∧
    pcm a (0,z) = 0 ∧ pcm a (1,z) = 1 - a z := by
  simp [stream, pcm, min_eq_left (h.range z hz).1, min_eq_right (h.range z hz).2,
    mul_comm (q d a z), h.balance hz]

private theorem ac_min {f g : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 1)
    (hg : AbsolutelyContinuousOnInterval g 0 1) :
    AbsolutelyContinuousOnInterval (fun t ↦ min (f t) (g t)) 0 1 := by
  have hi := (LipschitzWith.id.min_const 0).comp_absolutelyContinuousOnInterval (hf.sub hg)
  apply (hi.add hg).congr
  intro t _
  change min (f t - g t) 0 + g t = min (f t) (g t)
  rcases le_total (f t) (g t) with he | he
  · rw [min_eq_left (sub_nonpos.mpr he), min_eq_left he, sub_add_cancel]
  · rw [min_eq_right (sub_nonneg.mpr he), min_eq_right he, zero_add]

/-- The identity d*q*a = tail - q absorbs jumps in the cap. -/
theorem Profile.stream_ac_z (h : Profile d a V) (x : ℝ) :
    AbsolutelyContinuousOnInterval (fun z ↦ stream d a (x,z)) 0 1 := by
  have hm := ac_min (h.ac.const_mul (x*d)) (h.tail_ac.sub h.ac)
  apply ((h.ac.const_mul x).add hm).congr
  intro z hz
  rw [uIcc_of_le zero_le_one] at hz
  change x * q d a z + min (x*d*q d a z) (tail a z - q d a z) =
    q d a z * (x + d * min x (a z))
  have he : tail a z - q d a z = q d a z * d * a z := by
    rw [← h.balance hz]
    ring
  rw [he, mul_add, ← mul_assoc, mul_min_of_nonneg _ _ (mul_nonneg (h.q_range hz).1 h.pos.le),
    mul_comm x (q d a z), show x*d*q d a z = q d a z*d*x by ring]

theorem stream_ac_x (d : ℝ) (a : ℝ → ℝ) (z : ℝ) :
    AbsolutelyContinuousOnInterval (fun x ↦ stream d a (x,z)) 0 1 := by
  have hi : AbsolutelyContinuousOnInterval (fun x : ℝ ↦ x) 0 1 :=
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
  have hm : AbsolutelyContinuousOnInterval (fun x : ℝ ↦ min x (a z)) 0 1 :=
    (LipschitzWith.id.min_const _).lipschitzOnWith.absolutelyContinuousOnInterval
  exact (hi.add (hm.const_mul d)).const_mul (q d a z)

theorem pcm_ac_x (a : ℝ → ℝ) (z : ℝ) :
    AbsolutelyContinuousOnInterval (fun x ↦ pcm a (x,z)) 0 1 := by
  have hi : AbsolutelyContinuousOnInterval (fun x : ℝ ↦ x) 0 1 :=
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
  exact hi.sub ((LipschitzWith.id.min_const (a z)).lipschitzOnWith.absolutelyContinuousOnInterval)

theorem stream_deriv_x (d : ℝ) (a : ℝ → ℝ) (z : ℝ) :
    ∀ᵐ x ∂axis, HasDerivAt (fun t ↦ stream d a (t,z)) (vertical d a (x,z)) x ∧
      HasDerivAt (fun t ↦ pcm a (t,z)) (1 - metal a (x,z)) x := by
  filter_upwards [axis_point (a z)] with x hx
  have hm : HasDerivAt (fun t ↦ min t (a z)) (metal a (x,z)) x := by
    rcases hx.lt_or_gt with hl | hr
    · simp only [metal, ite_eq_left hl]
      apply (hasDerivAt_id' x).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds hl] with t ht
      exact min_eq_left (le_of_lt ht)
    · simp only [metal, ite_eq_right hr.not_gt]
      apply (hasDerivAt_const x (a z)).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds hr] with t ht
      exact min_eq_right (le_of_lt ht)
  refine ⟨?_, (hasDerivAt_id' x).sub hm⟩
  rw [vertical, conductivity, mul_comm]
  exact ((hasDerivAt_id' x).add (hm.const_mul d)).const_mul (q d a z)

theorem Profile.stream_deriv_z_square (h : Profile d a V) :
    ∀ᵐ p ∂square,
    HasDerivAt (fun t ↦ stream d a (p.1,t)) (-(transverse d a p + pcm a p)) p.2 := by
  have hg : ∀ᵐ p ∂square, p.1 ≠ a p.2 :=
    (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun measurable_fst (h.meas.comp measurable_snd)).compl).mpr h.off_graph
  filter_upwards [hg, square_snd h.regular, square_snd h.q_diff] with p hne ha hq
  rcases p with ⟨x,z⟩
  dsimp only at hne ha hq ⊢
  rcases hne.lt_or_gt with hl | hr
  · have hm : HasDerivAt (fun t ↦ min x (a t)) 0 z := by
      apply (hasDerivAt_const z x).congr_of_eventuallyEq
      filter_upwards [ha.1.continuousAt (lt_mem_nhds hl)] with t ht
      exact min_eq_left (le_of_lt ht)
    have hd := hq.hasDerivAt.mul ((hm.const_mul d).const_add x)
    convert hd using 1 <;> try rfl
    simp only [transverse, Flux.lateral, ite_eq_left hl, pcm, min_eq_left hl.le]
    ring
  · have hm : HasDerivAt (fun t ↦ min x (a t)) (deriv a z) z := by
      apply ha.1.hasDerivAt.congr_of_eventuallyEq
      filter_upwards [ha.1.continuousAt (gt_mem_nhds hr)] with t ht
      exact min_eq_right (le_of_lt ht)
    have hd := hq.hasDerivAt.mul ((hm.const_mul d).const_add x)
    convert hd using 1 <;> try rfl
    simp only [transverse, Flux.lateral, ite_eq_right hr.not_gt, pcm, min_eq_right hr.le]
    ring

theorem Profile.stream_deriv_z (h : Profile d a V) :
    ∀ᵐ x ∂axis, ∀ᵐ z ∂axis,
    HasDerivAt (fun t ↦ stream d a (x,t)) (-(transverse d a (x,z) + pcm a (x,z))) z :=
  Measure.ae_ae_of_ae_prod h.stream_deriv_z_square

private theorem primitive {f g : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hf : AbsolutelyContinuousOnInterval f 0 1)
    (hg : ∀ᵐ t ∂axis, HasDerivAt f (g t) t) (h0 : f 0 = 0) :
    f x = ∫ t in (0:ℝ)..x, g t := by
  have hu : uIcc 0 x ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl hx.2
  have he := (hf.mono hu).integral_deriv_eq_sub
  rw [h0, sub_zero] at he
  rw [← he]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hg] with t ht hmem
  rw [uIoc_of_le hx.1] at hmem
  exact (ht ⟨hmem.1, hmem.2.trans hx.2⟩).deriv

theorem Profile.primitives (h : Profile d a V) {x z : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) :
    stream d a (x,z) = (∫ t in (0:ℝ)..x, vertical d a (t,z)) ∧
    pcm a (x,z) = ∫ t in (0:ℝ)..x, 1 - metal a (t,z) := by
  have he := h.stream_ends hz
  exact ⟨primitive hx (stream_ac_x d a z) ((stream_deriv_x d a z).mono fun _ ht ↦ ht.1) he.1,
    primitive hx (pcm_ac_x a z) ((stream_deriv_x d a z).mono fun _ ht ↦ ht.2) he.2.2.1⟩

/-- Identification of the explicit representative with the curl-minus-source
formula, for area-almost every point of the cell. -/
theorem Profile.horizontal_formula (h : Profile d a V) (hw : 0 < ℓ) :
    ∀ᵐ p ∂square, horizontal ℓ d a p / ℓ =
      -deriv (fun t ↦ stream d a (p.1,t)) p.2 -
        ∫ x in (0:ℝ)..p.1, 1 - metal a (x,p.2) := by
  filter_upwards [h.stream_deriv_z_square, square_fst axis_mem, square_snd axis_mem]
    with p hp hx hz
  rw [horizontal, mul_div_cancel_left₀ _ hw.ne', hp.deriv, ← (h.primitives hx hz).2]
  simp

end Melting.Trial
