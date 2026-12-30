-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions
public import Melting.EllipticBridge

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Melting.Elliptic
open Slice VolumeCost

open scoped ENNReal

namespace Energy

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {μ : Measure X} {d : ℝ} {u : Design X}

/-- A pointwise one-dimensional Poincaré estimate from Jensen's inequality. -/
theorem primitive_bound {g : ℝ → ℝ} (hg : MemLp g 2 height) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) :
    Slab.primitive g t ^ 2 ≤ ∫ s, g s ^ 2 ∂height := by
  let : IsProbabilityMeasure height := ⟨by simp [height,Real.volume_Ioc]⟩
  have hi := (hg.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).norm
  have hn : ‖Slab.primitive g t‖ ≤ ∫ s, ‖g s‖ ∂height := by
    rw [Slab.primitive, intervalIntegral.integral_of_le ht.1.le]
    refine (norm_integral_le_integral_norm _).trans ?_
    exact setIntegral_mono_set hi (.of_forall fun s => norm_nonneg _)
      (Eventually.of_forall (fun s hs => Ioc_subset_Ioc le_rfl ht.2 hs))
  have hs : Integrable (fun s => ‖g s‖^2) height := by
    simpa only [Real.norm_eq_abs,sq_abs] using hg.integrable_sq
  have hj := (even_two.convexOn_pow (𝕜 := ℝ)).map_integral_le
    ((continuous_id.pow 2).continuousOn) isClosed_univ
    (.of_forall fun _ => Set.mem_univ _) hi hs
  have h := (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hj
  simpa only [Real.norm_eq_abs,sq_abs] using h

omit [InnerProductSpace ℝ H] in
theorem measurable_Z (d : ℝ) (u : Design X) (P : GradientSpace μ H) :
    Measurable (Function.uncurry (Z d u P)) := by
  have hm : Measurable (rootK d u) :=
    (measurable_const.add (measurable_const.mul u.measurable)).sqrt
  exact hm.inv.mul (Lp.stronglyMeasurable P.snd).measurable

omit [InnerProductSpace ℝ H] in
theorem measurable_val (d : ℝ) (u : Design X) (P : GradientSpace μ H) :
    Measurable (Function.uncurry (val d u P)) := by
  have h : Measurable (fun q : (X × ℝ) × ℝ => Z d u P q.1.1 q.2) :=
    (measurable_Z d u P).comp (measurable_fst.fst.prodMk measurable_snd)
  have hl : MeasurableSet {q : (X × ℝ) × ℝ | q.2 ∈ Ioc 0 q.1.2} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.snd)
  have hr : MeasurableSet {q : (X × ℝ) × ℝ | q.2 ∈ Ioc q.1.2 0} :=
    (measurableSet_lt measurable_fst.snd measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  change Measurable (fun p : X × ℝ => (∫ s in Ioc 0 p.2, Z d u P p.1 s) -
    ∫ s in Ioc p.2 0, Z d u P p.1 s)
  simp_rw [← integral_indicator measurableSet_Ioc]
  exact ((h.indicator hl).stronglyMeasurable.integral_prod_right').measurable.sub
    ((h.indicator hr).stronglyMeasurable.integral_prod_right').measurable

omit [InnerProductSpace ℝ H] in
theorem square_Z (d : ℝ) (u : Design X) (P : GradientSpace μ H) :
    MemLp (Function.uncurry (Z d u P)) 2 (μ.prod height) :=
  (inv_root_top μ d u).mul (Lp.memLp P.snd)

section General

variable [SFinite μ]

omit [InnerProductSpace ℝ H] in
theorem square_fibre (d : ℝ) (u : Design X) (P : GradientSpace μ H) :
    ∀ᵐ x ∂μ, MemLp (Z d u P x) 2 height := by
  filter_upwards [(square_Z d u P).integrable_sq.prod_right_ae] with x hx
  have hm : Measurable (Z d u P x) :=
    (measurable_Z d u P).comp (measurable_const.prodMk measurable_id)
  exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hx

omit [InnerProductSpace ℝ H] in
theorem square_val (d : ℝ) (u : Design X) (P : GradientSpace μ H) :
    MemLp (Function.uncurry (val d u P)) 2 (μ.prod height) := by
  apply (memLp_two_iff_integrable_sq (measurable_val d u P).aestronglyMeasurable).mpr
  have hi := (square_Z d u P).integrable_sq.integral_prod_left.comp_fst height
  refine hi.mono' ((measurable_val d u P).pow_const 2).aestronglyMeasurable ?_
  have hx : ∀ᵐ p ∂μ.prod height, MemLp (Z d u P p.1) 2 height :=
    Measure.quasiMeasurePreserving_fst.ae (square_fibre d u P)
  have ht : ∀ᵐ p ∂μ.prod height, p.2 ∈ Ioc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hx,ht] with p hp hp'
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact primitive_bound hp hp'

/-- Field realization on any subspace of the space of weighted gradient pairs.
The lower trace is fixed by the lower limit of integration. -/
def fields (d : ℝ) (u : Design X) (W : Submodule ℝ (GradientSpace μ H)) :
    Sobolev μ W H where
  val ψ := val d u ψ.val
  Z ψ := Z d u ψ.val
  D ψ := D d u ψ.val
  square_val ψ := square_val d u ψ.val
  square_Z ψ := square_Z d u ψ.val
  square_D ψ := (inv_root_top μ d u).smul (Lp.memLp ψ.val.fst)
  trace ψ := by
    filter_upwards [square_fibre d u ψ.val] with x hx
    obtain ⟨hac,hz⟩ := ac_primitive hx
    exact ⟨hac,by simp [val,Slab.primitive],hz⟩

theorem gradient_fields (hd : 0 ≤ d) (u : Design X)
    (W : Submodule ℝ (GradientSpace μ H)) (ψ : W) :
    gradient (fields d u W) d u ψ = ψ.val := by
  have h := gradient_spec (fields d u W) d u ψ
  have hf : (gradient (fields d u W) d u ψ).fst = ψ.val.fst := by
    apply Lp.ext
    filter_upwards [h] with p hp
    rw [hp.1]
    exact smul_inv_smul₀ (root_pos hd u p).ne' _
  have hz : (gradient (fields d u W) d u ψ).snd = ψ.val.snd := by
    apply Lp.ext
    filter_upwards [h] with p hp
    rw [hp.2]
    exact mul_inv_cancel_left₀ (root_pos hd u p).ne' _
  exact congrArg (WithLp.toLp 2) (Prod.ext hf hz)

theorem weighted (hd : 0 ≤ d) (u : Design X) (W : Submodule ℝ (GradientSpace μ H)) :
    Weighted (fields d u W) d u := by
  intro v ψ
  rw [← gradient_integral hd (fields d u W) u,gradient_fields hd,gradient_fields hd]
  rfl

end General

variable [IsProbabilityMeasure μ]
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [BorelSpace X]

omit [InnerProductSpace ℝ H] in
theorem square_continuous (hb : BoundedBase μ) {f : X × ℝ → H} (hf : Continuous f) :
    MemLp f 2 (μ.prod height) := by
  obtain ⟨K,hK,hfull⟩ := hb
  obtain ⟨C,hC⟩ := (hK.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    hf.continuousOn
  have hx : ∀ᵐ p ∂μ.prod height, p.1 ∈ K := Measure.quasiMeasurePreserving_fst.ae hfull
  have ht : ∀ᵐ p ∂μ.prod height, p.2 ∈ Ioc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [hx,ht] with p hp hp' using hC p ⟨hp,Ioc_subset_Icc_self hp'⟩

omit [MeasurableSpace X] [BorelSpace X] in
theorem horizontal_continuous {w : X × ℝ → ℝ} (hw : ContDiff ℝ 1 w) :
    Continuous (horizontal w) := by
  exact (InnerProductSpace.toDual ℝ X).symm.continuous.comp
    ((hw.continuous_fderiv one_ne_zero).clm_comp continuous_const)

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem vertical_continuous {w : X × ℝ → ℝ} (hw : ContDiff ℝ 1 w) :
    Continuous (vertical w) :=
  (hw.continuous_fderiv one_ne_zero).clm_apply continuous_const

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem has_vertical {w : X × ℝ → ℝ} (hw : ContDiff ℝ 1 w) (x : X) (t : ℝ) :
    HasDerivAt (fun s => w (x,s)) (vertical w (x,t)) t := by
  have hp : HasDerivAt (fun s => (x,s)) ((0,1) : X × ℝ) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
  exact ((hw.differentiable one_ne_zero) (x,t)).hasFDerivAt.comp_hasDerivAt t hp

omit [MeasurableSpace X] [BorelSpace X] in
theorem horizontal_height {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) (p : X × ℝ) :
    horizontal (fun q : X × ℝ => w q.2) p = 0 := by
  have he : fderiv ℝ (w ∘ Prod.snd) p =
      (fderiv ℝ w p.2).comp (ContinuousLinearMap.snd ℝ X ℝ) := by
    rw [fderiv_comp p (hw.differentiable one_ne_zero p.2) differentiableAt_snd, fderiv_snd]
  have hz : (fderiv ℝ (w ∘ Prod.snd) p).comp (ContinuousLinearMap.inl ℝ X ℝ) = 0 := by
    rw [he]
    ext x
    simp
  change (InnerProductSpace.toDual ℝ X).symm
    ((fderiv ℝ (w ∘ Prod.snd) p).comp (ContinuousLinearMap.inl ℝ X ℝ)) = 0
  rw [hz,map_zero]

/-- Every C¹ test belongs via its actual gradient. Its primitive
representative agrees with the original function on the slab. -/
theorem include_test (hd : 0 ≤ d) (hb : BoundedBase μ) (u : Design X)
    {w : X × ℝ → ℝ} (hw : ContDiff ℝ 1 w) (h0 : ∀ x, w (x,0) = 0) :
    ∃ ψ : domain μ d u,
      (Function.uncurry (val d u ψ.val) =ᵐ[μ.prod height] w) ∧
      (Function.uncurry (D d u ψ.val) =ᵐ[μ.prod height] horizontal w) ∧
      (Function.uncurry (Z d u ψ.val) =ᵐ[μ.prod height] vertical w) := by
  have hh := (root_top μ d u).smul (square_continuous hb (horizontal_continuous hw)) (r := 2)
  have hv := (root_top μ d u).mul (square_continuous hb (vertical_continuous hw)) (r := 2)
  let P : GradientSpace μ X := WithLp.toLp 2 (hh.toLp,hv.toLp)
  have hP : P ∈ tests μ d u := ⟨w,hw,h0,hh.coeFn_toLp.and hv.coeFn_toLp⟩
  have hW : P ∈ domain μ d u := Submodule.le_topologicalClosure _ (Submodule.subset_span hP)
  have hZ : Function.uncurry (Z d u P) =ᵐ[μ.prod height] vertical w := by
    filter_upwards [hv.coeFn_toLp] with p hp
    change (rootK d u p)⁻¹ * P.snd p = _
    change P.snd p = rootK d u p * vertical w p at hp
    rw [hp,inv_mul_cancel_left₀ (root_pos hd u p).ne']
  have hD : Function.uncurry (D d u P) =ᵐ[μ.prod height] horizontal w := by
    filter_upwards [hh.coeFn_toLp] with p hp
    change (rootK d u p)⁻¹ • P.fst p = _
    change P.fst p = rootK d u p • horizontal w p at hp
    rw [hp,inv_smul_smul₀ (root_pos hd u p).ne']
  refine ⟨⟨P,hW⟩,?_,hD,hZ⟩
  apply ae_prod_eq (measurable_val d u P).aemeasurable hw.continuous.aemeasurable
  filter_upwards [Measure.ae_ae_of_ae_prod hZ] with x hx
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  change Slab.primitive (Z d u P x) t = w (x,t)
  have hi : Continuous (fun s => vertical w (x,s)) :=
    (vertical_continuous hw).comp (continuous_const.prodMk continuous_id)
  calc
    _ = ∫ s in (0 : ℝ)..t, vertical w (x,s) := by
      apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le ht.1.le]
      exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl ht.2) hx
    _ = w (x,t) - w (x,0) := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => w (x,s)) (fun s _ => has_vertical hw x s) (hi.intervalIntegrable _ _)
    _ = w (x,t) := by rw [h0,sub_zero]

theorem smooth_tests (hd : 0 ≤ d) (hb : BoundedBase μ) (u : Design X) :
    SmoothTests (fields d u (domain μ d u)) := by
  intro w hw h0
  obtain ⟨ψ,hψ,_⟩ := include_test hd hb u hw h0
  exact ⟨ψ,hψ⟩

theorem vertical_tests (hd : 0 ≤ d) (hb : BoundedBase μ) (u : Design X) :
    VerticalTests (fields d u (domain μ d u)) := by
  intro w hw h0
  have hc : ContDiff ℝ 1 (fun p : X × ℝ => w p.2) := hw.comp contDiff_snd
  obtain ⟨ψ,hψ,hD,_⟩ := include_test hd hb u hc (fun _ => h0)
  refine ⟨ψ,hψ,?_⟩
  filter_upwards [hD] with p hp using hp.trans (horizontal_height hw p)

omit [BorelSpace X] [IsProbabilityMeasure μ] in
theorem domain_complete (μ : Measure X) (d : ℝ) (u : Design X) :
    CompleteSpace (domain μ d u) := by
  unfold domain
  infer_instance

/-- Given a bounded base with probability area and a binary design, the
energy completion has a unique weak solution. Its realization uses precisely
the reconstructed vertical derivative and genuine primitive lifts. -/
theorem full_realization (hd : 0 ≤ d) (hb : BoundedBase μ) (u : Design X) :
    ∃! U : domain μ d u, Weak (fields d u (domain μ d u)) u U ∧
      ∃ A : Realization μ d u U, A.Z = (fun ψ => Z d u ψ.val) ∧
        Lifts (fields d u (domain μ d u)) A.lift := by
  let : CompleteSpace (domain μ d u) := domain_complete μ d u
  have hK := weighted hd u (domain μ d u)
  obtain ⟨U,hU,hu⟩ := exists_unique_weak hd hK
  obtain ⟨lift,hL⟩ := exists_lifts hd hK (vertical_tests hd hb u)
  have hden := dense_of_smooth (smooth_tests hd hb u)
  exact ⟨U,⟨hU,realization hd hK hU hL hden,rfl,hL⟩,fun v hv => hu v hv.1⟩

/-- Slice floor with the exact energy deficit, on the completed space. -/
theorem slice_formula (hd : 0 < d) (hb : BoundedBase μ) (u : Design X) :
    ∃ U ψ : domain μ d u, Weak (fields d u (domain μ d u)) u U ∧
      (Function.uncurry (val d u ψ.val) =ᵐ[μ.prod height]
        fun p => Slab.primitive (slopeOf μ d u) p.2) ∧
      ‖U‖^2 = Slice.J d (slices μ u) + ‖U-ψ‖^2 := by
  obtain ⟨U,⟨hU,A,_,hL⟩,_⟩ := full_realization hd.le hb u
  obtain ⟨hg,hid⟩ := Slice.floor_identity hd A
  exact ⟨U,A.lift (slopeOf μ d u),hU,lift_value hL (square_of_good hd.le hg),hid⟩

theorem slice_bound (hd : 0 < d) (hb : BoundedBase μ) (u : Design X) :
    ∃! U : domain μ d u, Weak (fields d u (domain μ d u)) u U ∧
      Slice.J d (slices μ u) ≤ ‖U‖^2 := by
  let : CompleteSpace (domain μ d u) := domain_complete μ d u
  exact floor_of_vertical_tests hd (weighted hd.le u _) (vertical_tests hd.le hb u)

theorem strict_binary {r f : ℝ} (hr : 2 < r) (hf : 0 < f) (hf' : f < 1)
    (hb : BoundedBase μ) (hvol : fractionOf μ u = f) :
    ∃! U : domain μ (r-1) u, Weak (fields (r-1) u (domain μ (r-1) u)) u U ∧
      Slice.value r f < ‖U‖^2 := by
  let : CompleteSpace (domain μ (r-1) u) := domain_complete μ (r-1) u
  have hd : 0 ≤ r-1 := by linarith
  exact strict_of_smooth hr hf hf' hvol (weighted hd u _)
    (vertical_tests hd hb u) (smooth_tests hd hb u)

/-- A layered slab in any dimension, with arbitrary bounded probability base. -/
theorem half_slab (hd : 0 < d) (hb : BoundedBase μ) :
    ∃! U : domain μ d (halfSlab X),
      Weak (fields d (halfSlab X) (domain μ d (halfSlab X))) (halfSlab X) U ∧
      ‖U‖^2 = 1/(8*(1+d)) + 1/24 := by
  let : CompleteSpace (domain μ d (halfSlab X)) := domain_complete μ d _
  exact half_energy hd (weighted hd.le _ _) (vertical_tests hd.le hb _)

/-- In particular the representative solves the original volume equation on
all ambient C¹ tests, using their classical derivatives. -/
theorem weak_test (hd : 0 ≤ d) (hb : BoundedBase μ)
    {U : domain μ d u} (hU : Weak (fields d u (domain μ d u)) u U)
    {w : X × ℝ → ℝ} (hw : ContDiff ℝ 1 w) (h0 : ∀ x, w (x,0) = 0) :
    (∫ p, (1+d*u.metal p.1 p.2) *
      (⟪D d u U.val p.1 p.2, horizontal w p⟫ +
        Z d u U.val p.1 p.2 * vertical w p) ∂μ.prod height) =
      ∫ p, (1-u.metal p.1 p.2)*w p ∂μ.prod height := by
  obtain ⟨ψ,hψ,hD,hZ⟩ := include_test hd hb u hw h0
  have he := (weighted hd u (domain μ d u) U ψ).symm.trans (hU ψ)
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    filter_upwards [hD,hZ] with p hp hp'
    rw [← hp,← hp']
    rfl
  · apply integral_congr_ae
    filter_upwards [hψ] with p hp
    rw [← hp]
    rfl

omit [BorelSpace X] in
theorem dissipation (hd : 0 ≤ d) {U : domain μ d u}
    (hU : Weak (fields d u (domain μ d u)) u U) :
    ‖U‖^2 = (∫ p, (1+d*u.metal p.1 p.2) *
      (‖D d u U.val p.1 p.2‖^2 + Z d u U.val p.1 p.2 ^ 2) ∂μ.prod height) ∧
    ‖U‖^2 = ∫ p, (1-u.metal p.1 p.2)*val d u U.val p.1 p.2 ∂μ.prod height := by
  rw [← real_inner_self_eq_norm_sq]
  refine ⟨?_,hU U⟩
  rw [weighted hd u (domain μ d u) U U]
  apply integral_congr_ae
  filter_upwards with p
  simp only [fields,real_inner_self_eq_norm_sq,sq]

instance area_sfinite (Ω : Set Plane) : SFinite (area Ω) := by
  unfold area
  infer_instance

theorem area_probability {Ω : Set Plane} (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (hbd : Bornology.IsBounded Ω) : IsProbabilityMeasure (area Ω) :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (ho.measure_pos volume hne).ne' hbd.measure_lt_top.ne

theorem area_bounded {Ω : Set Plane} (ho : IsOpen Ω) (hbd : Bornology.IsBounded Ω) :
    BoundedBase (area Ω) := by
  refine ⟨closure Ω,hbd.isCompact_closure,?_⟩
  exact ProbabilityTheory.ae_cond_of_forall_mem ho.measurableSet
    (fun _ hx => subset_closure hx)

/-- The normalized planar slab. The only geometric inputs are openness,
boundedness and nonemptiness of the cross-section. -/
theorem planar_realization {Ω : Set Plane} (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (hbd : Bornology.IsBounded Ω) (hd : 0 ≤ d) (u : Design Plane) :
    ∃! U : domain (area Ω) d u,
      Weak (fields d u (domain (area Ω) d u)) u U ∧
      ∃ A : Realization (area Ω) d u U, A.Z = (fun ψ => Z d u ψ.val) ∧
        Lifts (fields d u (domain (area Ω) d u)) A.lift := by
  let : IsProbabilityMeasure (area Ω) := area_probability ho hne hbd
  exact full_realization hd (area_bounded ho hbd) u

/-- Normalized Theorem 2 for the energy completion. This statement uses
only the raw definitions, including the actual test gradients and the
area measure. The resistance is the energy of the unique weak solution. -/
theorem planar_slice {Ω : Set Plane} (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (hbd : Bornology.IsBounded Ω) {r : ℝ} (hr : 1 < r) (u : Design Plane) :
    let μ := area Ω
    let d := r-1
    ∃! U : domain μ d u,
      (∀ ψ : domain μ d u,
        (∫ p, (1+d*u.metal p.1 p.2) *
          (⟪D d u U.val p.1 p.2, D d u ψ.val p.1 p.2⟫ +
            Z d u U.val p.1 p.2 * Z d u ψ.val p.1 p.2) ∂μ.prod height) =
          ∫ p, (1-u.metal p.1 p.2)*val d u ψ.val p.1 p.2 ∂μ.prod height) ∧
      (∃ A : Realization μ d u U, A.Z = (fun ψ => Z d u ψ.val) ∧
        ∀ g, MemLp g 2 height → ∀ᵐ p ∂μ.prod height,
          val d u (A.lift g).val p.1 p.2 = Slab.primitive g p.2 ∧
          Z d u (A.lift g).val p.1 p.2 = g p.2 ∧ D d u (A.lift g).val p.1 p.2 = 0) ∧
      ‖U‖^2 = (∫ p, (1+d*u.metal p.1 p.2) *
        (‖D d u U.val p.1 p.2‖^2 + Z d u U.val p.1 p.2 ^ 2) ∂μ.prod height) ∧
      Slice.J d (slices μ u) ≤ ‖U‖^2 ∧
      (∀ f, 2 < r → 0 < f → f < 1 → fractionOf μ u = f → Slice.value r f < ‖U‖^2) := by
  let : IsProbabilityMeasure (area Ω) := area_probability ho hne hbd
  have hd : 0 < r-1 := sub_pos.mpr hr
  have hK := weighted hd.le u (domain (area Ω) (r-1) u)
  obtain ⟨U,⟨hU,A,hZ,hL⟩,_⟩ := planar_realization ho hne hbd hd.le u
  refine ⟨U,⟨fun ψ => (hK U ψ).symm.trans (hU ψ),⟨A,hZ,?_⟩,
    (dissipation hd.le hU).1, Slice.slice_bound hd A,
    fun _ hr' hf hf' hvol => Slice.strict_binary hr' hf hf' hvol A⟩,?_⟩
  · intro g hg
    exact (lift_value hL hg).and (hL g hg)
  · intro v hv
    exact ext_inner_right ℝ (fun ψ => (hK v ψ).trans ((hv.1 ψ).trans (hU ψ).symm))

/-- On the unit cylinder, a bottom half-layer of conductivity three gives
normalized resistance 1/12. This example has no external hypotheses. -/
theorem cylinder_example :
    ∃ U : domain (area disk) 2 (halfSlab Plane),
      Weak (fields 2 (halfSlab Plane) (domain (area disk) 2 (halfSlab Plane))) (halfSlab Plane) U ∧
      Nonempty (Realization (area disk) 2 (halfSlab Plane) U) ∧ ‖U‖^2 = 1/12 := by
  have ho : IsOpen disk := Metric.isOpen_ball
  have hne : disk.Nonempty := Metric.nonempty_ball.mpr zero_lt_one
  have hbd : Bornology.IsBounded disk := Metric.isBounded_ball
  have hd : (0 : ℝ) < 2 := by norm_num
  let : IsProbabilityMeasure (area disk) := area_probability ho hne hbd
  obtain ⟨U,⟨hU,A,_⟩,_⟩ := planar_realization ho hne hbd hd.le (halfSlab Plane)
  obtain ⟨v,⟨hv,he⟩,_⟩ := half_slab hd (area_bounded ho hbd)
  have heq : U = v := ext_inner_right ℝ (fun ψ => (hU ψ).trans (hv ψ).symm)
  refine ⟨U,hU,⟨A⟩,?_⟩
  rw [heq,he]
  norm_num

end Energy
end Melting.Elliptic
