-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions
public import Melting.EllipticDefs

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Melting.Elliptic
open Slice VolumeCost

open scoped ENNReal

variable {X V H : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {μ : Measure X} {d : ℝ} {u : Design X} {U : V}

section Integrability

theorem metal_top (μ : Measure X) (u : Design X) :
    MemLp (Function.uncurry u.metal) ∞ (μ.prod height) := by
  refine memLp_top_of_bound u.measurable.aestronglyMeasurable 1 ?_
  filter_upwards with p
  rcases u.binary p.1 p.2 with h|h <;> simp [Function.uncurry, h]

theorem coefficient_top (μ : Measure X) [IsFiniteMeasure μ] (d : ℝ) (u : Design X) :
    MemLp (fun p => 1+d*u.metal p.1 p.2) ∞ (μ.prod height) :=
  (memLp_const (1 : ℝ)).add ((metal_top μ u).const_mul d)

theorem column_measurable (u : Design X) :
    Measurable (Function.uncurry (column u)) := by
  have h : Measurable (fun q : (X × ℝ) × ℝ => 1-u.metal q.1.1 q.2) :=
    measurable_const.sub (u.measurable.comp (measurable_fst.fst.prodMk measurable_snd))
  have hl : MeasurableSet {q : (X × ℝ) × ℝ | q.2 ∈ Ioc q.1.2 1} :=
    (measurableSet_lt measurable_fst.snd measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have hr : MeasurableSet {q : (X × ℝ) × ℝ | q.2 ∈ Ioc 1 q.1.2} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.snd)
  change Measurable (fun p : X × ℝ => (∫ s in Ioc p.2 1, 1-u.metal p.1 s) -
    ∫ s in Ioc 1 p.2, 1-u.metal p.1 s)
  simp_rw [← integral_indicator measurableSet_Ioc]
  exact ((h.indicator hl).stronglyMeasurable.integral_prod_right').measurable.sub
    ((h.indicator hr).stronglyMeasurable.integral_prod_right').measurable

theorem norm_column_le (u : Design X) (x : X) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    ‖column u x t‖ ≤ 1 := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) ?_).trans ?_
  · intro s _
    rcases u.binary x s with h|h <;> simp [h]
  · rw [one_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact sub_le_self _ ht.1.le

variable [IsProbabilityMeasure μ]

theorem square_column (μ : Measure X) [IsProbabilityMeasure μ] (u : Design X) :
    MemLp (Function.uncurry (column u)) 2 (μ.prod height) := by
  refine MemLp.of_bound (column_measurable u).aestronglyMeasurable 1 ?_
  have ht : ∀ᵐ p ∂μ.prod height, p.2 ∈ Ioc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ht] with p hp using norm_column_le u p.1 hp

theorem square_of_good (hd : 0 ≤ d) {g : ℝ → ℝ} (hg : Good d (slices μ u) g) :
    MemLp g 2 height := by
  have hi : Integrable g height := hg.1.1
  apply (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr
  have hw : Integrable (fun t => (1+d*slices μ u t)*g t^2) height := hg.2.1
  refine hw.mono' (hi.aemeasurable.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with t
  have ha : 0 ≤ slices μ u t :=
    ((FlowMean.slice_admissible μ u.metal u.measurable u.binary).2.1 t).1
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (mul_nonneg hd ha))

theorem square_flux (hd : 0 ≤ d) {g : ℝ → ℝ} (hg : Good d (slices μ u) g) :
    MemLp (Function.uncurry (verticalFlux d u g)) 2 (μ.prod height) :=
  (coefficient_top μ d u).mul ((square_of_good hd hg).comp_snd μ)

end Integrability

section Fibres

theorem ac_primitive {g : ℝ → ℝ} (hg : MemLp g 2 height) :
    AbsolutelyContinuousOnInterval (Slab.primitive g) 0 1 ∧
    ∀ᵐ t ∂height, HasDerivAt (Slab.primitive g) (g t) t := by
  have hi : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hg.integrable (by norm_num))
  constructor
  · apply hi.absolutelyContinuousOnInterval_intervalIntegral
    simp
  · have he := hi.ae_hasDerivAt_integral
    rw [uIcc_of_le zero_le_one] at he
    filter_upwards [ae_restrict_of_ae he,ae_restrict_mem measurableSet_Ioc] with t ht ht'
    exact ht (Ioc_subset_Icc_self ht') 0 ⟨le_rfl,zero_le_one⟩


/-- Upgrade agreement on almost all fibres to agreement on the product.
The measurability hypotheses matter for this direction of Fubini. -/
theorem ae_prod_eq {f g : X × ℝ → ℝ} (hf : AEMeasurable f (μ.prod height))
    (hg : AEMeasurable g (μ.prod height))
    (he : ∀ᵐ x ∂μ, ∀ᵐ t ∂height, f (x,t) = g (x,t)) : f =ᵐ[μ.prod height] g := by
  refine hf.ae_eq_mk.trans (EventuallyEq.trans ?_ hg.ae_eq_mk.symm)
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hf.measurable_mk hg.measurable_mk)).mpr
  filter_upwards [Measure.ae_ae_of_ae_prod hf.ae_eq_mk, he,
    Measure.ae_ae_of_ae_prod hg.ae_eq_mk] with x hx h hy
  filter_upwards [hx,h,hy] with t ht h' ht' using ht.symm.trans (h'.trans ht')

/-- A zero-trace fibre is determined by its a.e. derivative. -/
theorem fibre_value {v g : ℝ → ℝ} (hv : AbsolutelyContinuousOnInterval v 0 1)
    (h0 : v 0 = 0) (hZ : ∀ᵐ t ∂height, HasDerivAt v (g t) t)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : v s = Slab.primitive g s := by
  have hv' : AbsolutelyContinuousOnInterval v 0 s := by
    apply hv.mono
    rw [uIcc_of_le hs.1, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl hs.2
  have he : v s = ∫ t in (0 : ℝ)..s, deriv v t := by
    rw [hv'.integral_deriv_eq_sub, h0, sub_zero]
  rw [he, Slab.primitive, intervalIntegral.integral_of_le hs.1,
    intervalIntegral.integral_of_le hs.1]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl hs.2) hZ]
    with t ht using ht.deriv

theorem metal_integrable (u : Design X) (x : X) :
    IntervalIntegrable (u.metal x) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hm : Measurable (u.metal x) :=
    u.measurable.comp (measurable_const.prodMk measurable_id)
  refine (integrable_const (μ := height) (1 : ℝ)).mono hm.aestronglyMeasurable ?_
  filter_upwards with t
  rcases u.binary x t with h|h <;> simp [h]

/-- Integration by parts on one column. The two boundary terms vanish at
opposite ends, using the driven trace and the upper limit in the column load. -/
theorem column_ibp (u : Design X) (x : X) {v z : ℝ → ℝ}
    (hv : AbsolutelyContinuousOnInterval v 0 1) (h0 : v 0 = 0)
    (hz : ∀ᵐ t ∂height, HasDerivAt v (z t) t) :
    (∫ t, (1-u.metal x t)*v t ∂height) =
      ∫ t in (0 : ℝ)..1, column u x t * z t := by
  have hi := metal_integrable u x
  have hb : ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) 1 → u.metal x t ∈ Icc (0 : ℝ) 1 := by
    filter_upwards with t _
    rcases u.binary x t with h|h <;> simp [h]
  obtain ⟨hac, _, h1, hd, _⟩ := flow_facts zero_lt_one hi hb rfl
  have he := hac.integral_mul_deriv_eq_deriv_mul hv
  rw [h1,h0,zero_mul,mul_zero,sub_zero,zero_sub,← intervalIntegral.integral_neg,
    intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one] at he
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine Eq.trans ?_ (he.symm.trans ?_)
  · apply integral_congr_ae
    have hn : ∀ᵐ t : ℝ, t ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_of_ae hd, ae_restrict_of_ae hn,
      ae_restrict_mem measurableSet_Ioc] with t ht ht' hm
    rw [(ht ⟨hm.1,lt_of_le_of_ne hm.2 ht'⟩).deriv]
    ring
  · apply integral_congr_ae
    filter_upwards [hz] with t ht
    rw [ht.deriv]
    rfl

end Fibres

variable [IsProbabilityMeasure μ] {S : Sobolev μ V H} {lift : (ℝ → ℝ) → V}

/-- Reduction of a vertical factor times the local coefficient by Fubini.
The choice d = -1 gives the phase source. -/
theorem slice_fubini (μ : Measure X) [IsProbabilityMeasure μ] (d : ℝ) (u : Design X)
    {f : ℝ → ℝ} (hf : Integrable f height) :
    (∫ p, (1+d*u.metal p.1 p.2) * f p.2 ∂μ.prod height) =
      ∫ t in (0 : ℝ)..1, (1+d*slices μ u t)*f t := by
  have hi : Integrable (fun p => (1+d*u.metal p.1 p.2) * f p.2) (μ.prod height) :=
    (hf.comp_snd μ).mul_of_top_right (coefficient_top μ d u)
  rw [integral_prod_symm _ hi, intervalIntegral.integral_of_le zero_le_one]
  apply integral_congr_ae
  filter_upwards with t
  have hm : Measurable (fun x => u.metal x t) :=
    u.measurable.comp (measurable_id.prodMk measurable_const)
  have hu : Integrable (fun x => u.metal x t) μ := by
    refine (integrable_const (μ := μ) (1 : ℝ)).mono hm.aestronglyMeasurable ?_
    filter_upwards with x
    rcases u.binary x t with h|h <;> simp [h]
  rw [integral_mul_const, integral_add (integrable_const _) (hu.const_mul d), integral_const_mul]
  simp [slices, FlowMean.slice]

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [InnerProductSpace ℝ H] in
theorem volume_eq_column (S : Sobolev μ V H) (u : Design X) (ψ : V) :
    (∫ p, (1-u.metal p.1 p.2)*S.val ψ p.1 p.2 ∂μ.prod height) =
      colLoad μ S.Z (column u) ψ := by
  have hc : MemLp (fun p => 1-u.metal p.1 p.2) ∞ (μ.prod height) :=
    (memLp_const (1 : ℝ)).sub (metal_top μ u)
  have hi : Integrable (fun p => (1-u.metal p.1 p.2)*S.val ψ p.1 p.2) (μ.prod height) :=
    ((S.square_val ψ).integrable (by norm_num)).mul_of_top_right hc
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [S.trace ψ] with x hx using column_ibp u x hx.1 hx.2.1 hx.2.2


omit [InnerProductSpace ℝ H] in
theorem weak_column (hU : Weak S u U) (ψ : V) :
    ⟪U, ψ⟫ = colLoad μ S.Z (column u) ψ :=
  (hU ψ).trans (volume_eq_column S u ψ)

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [InnerProductSpace ℝ H] in
theorem load_product (S : Sobolev μ V H) {F : X → ℝ → ℝ}
    (hF : MemLp (Function.uncurry F) 2 (μ.prod height)) (ψ : V) :
    colLoad μ S.Z F ψ = ∫ p, F p.1 p.2 * S.Z ψ p.1 p.2 ∂μ.prod height := by
  have hi : Integrable (fun p => F p.1 p.2 * S.Z ψ p.1 p.2) (μ.prod height) :=
    hF.integrable_mul (S.square_Z ψ)
  rw [integral_prod _ hi]
  simp only [colLoad, intervalIntegral.integral_of_le zero_le_one, height]

theorem vertical (hd : 0 ≤ d) (hK : Weighted S d u) (hL : Lifts S lift)
    {g : ℝ → ℝ} (hg : Good d (slices μ u) g) (ψ : V) :
    ⟪lift g, ψ⟫ = colLoad μ S.Z (verticalFlux d u g) ψ := by
  rw [hK, load_product S (square_flux hd hg)]
  apply integral_congr_ae
  filter_upwards [hL g (square_of_good hd hg)] with p hp
  simp only [hp.1, hp.2, inner_zero_left, zero_add, verticalFlux, mul_assoc]

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [InnerProductSpace ℝ H] in
theorem lift_value (hL : Lifts S lift) {g : ℝ → ℝ} (hg : MemLp g 2 height) :
    Function.uncurry (S.val (lift g)) =ᵐ[μ.prod height] fun p => Slab.primitive g p.2 := by
  have hgi : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hg.integrable (by norm_num))
  have hac : AbsolutelyContinuousOnInterval (Slab.primitive g) 0 1 := by
    apply hgi.absolutelyContinuousOnInterval_intervalIntegral
    simp
  have hi : Integrable (Slab.primitive g) height := hac.continuousOn.intervalIntegrable.1
  apply ae_prod_eq (S.square_val _).aemeasurable (hi.comp_snd μ).aemeasurable
  filter_upwards [S.trace (lift g), Measure.ae_ae_of_ae_prod (hL g hg)] with x hx hx'
  have hZ : ∀ᵐ t ∂height, HasDerivAt (S.val (lift g) x) (g t) t := by
    filter_upwards [hx.2.2,hx'] with t ht ht'
    exact ht'.1 ▸ ht
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact fibre_value hx.1 hx.2.1 hZ (Ioc_subset_Icc_self ht)

omit [InnerProductSpace ℝ H] in
theorem source (hd : 0 ≤ d) (hU : Weak S u U) (hL : Lifts S lift)
    {g : ℝ → ℝ} (hg : Good d (slices μ u) g) :
    2*⟪U, lift g⟫ = ∫ t in (0 : ℝ)..1, 2*(1-slices μ u t)*Slab.primitive g t := by
  have hac : AbsolutelyContinuousOnInterval (Slab.primitive g) 0 1 := by
    apply hg.1.absolutelyContinuousOnInterval_intervalIntegral
    simp
  have hi : Integrable (Slab.primitive g) height := hac.continuousOn.intervalIntegrable.1
  have hf := slice_fubini μ (-1) u hi
  simp only [neg_one_mul, ← sub_eq_add_neg] at hf
  simp_rw [mul_assoc (2 : ℝ)]
  rw [intervalIntegral.integral_const_mul, hU, ← hf]
  congr 1
  apply integral_congr_ae
  filter_upwards [lift_value hL (square_of_good hd hg)] with p hp
  exact congrArg ((1-u.metal p.1 p.2) * ·) hp

theorem energy (hd : 0 ≤ d) (hK : Weighted S d u) (hL : Lifts S lift)
    {g : ℝ → ℝ} (hg : Good d (slices μ u) g) :
    ‖lift g‖^2 = ∫ t in (0 : ℝ)..1, (1+d*slices μ u t)*g t^2 := by
  have hi := square_of_good hd hg
  rw [← real_inner_self_eq_norm_sq, hK, ← slice_fubini μ d u hi.integrable_sq]
  apply integral_congr_ae
  filter_upwards [hL g hi] with p hp
  simp only [hp.1, hp.2, inner_zero_left, zero_add, sq]


section Separation

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [InnerProductSpace ℝ H]

theorem load_inner (S : Sobolev μ V H) {F : X → ℝ → ℝ}
    (hF : MemLp (Function.uncurry F) 2 (μ.prod height)) (ψ : V) :
    colLoad μ S.Z F ψ = ⟪hF.toLp, projection S ψ⟫ := by
  rw [load_product S hF, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hF.coeFn_toLp, (S.square_Z ψ).coeFn_toLp] with p hp hz
  rw [Real.inner_apply, hp, projection, hz]
  rfl

/-- It suffices that the vertical derivatives are dense. The test functions
themselves need not be dense in the energy norm. -/
theorem separates (hden : DenseRange (projection S)) (F G : X → ℝ → ℝ)
    (hF : MemLp (Function.uncurry F) 2 (μ.prod height))
    (hG : MemLp (Function.uncurry G) 2 (μ.prod height))
    (he : ∀ ψ, colLoad μ S.Z F ψ = colLoad μ S.Z G ψ) :
    ∀ᵐ x ∂μ, ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) 1 → F x t = G x t := by
  have hp : (fun z => ⟪hF.toLp, z⟫) = (fun z => ⟪hG.toLp, z⟫) := by
    apply hden.equalizer (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
    funext ψ
    exact (load_inner S hF ψ).symm.trans ((he ψ).trans (load_inner S hG ψ))
  have hfg : hF.toLp = hG.toLp := ext_inner_right ℝ (congrFun hp)
  have heq := (MemLp.toLp_eq_toLp_iff hF hG).mp hfg
  filter_upwards [Measure.ae_ae_eq_of_ae_eq_uncurry heq] with x hx
  have hx' := (ae_restrict_iff' measurableSet_Ioc).mp hx
  filter_upwards [hx'] with t ht ht' using ht (Ioo_subset_Ioc_self ht')

end Separation

/-- Assemble all seven identities and analytic conditions from the normalized
weak equation, the full gradient form, Sobolev lifts and derivative density. -/
def realization (hd : 0 ≤ d) (hK : Weighted S d u) (hU : Weak S u U)
    (hL : Lifts S lift) (hden : DenseRange (projection S)) : Realization μ d u U where
  Z := S.Z
  lift := lift
  weak := weak_column hU
  vertical := fun _ hg => vertical hd hK hL hg
  source := fun _ hg => source hd hU hL hg
  energy := fun _ hg => energy hd hK hL hg
  square_Z := S.square_Z
  square_column := square_column μ u
  square_flux := fun _ hg => square_flux hd hg
  separates := separates hden

omit [InnerProductSpace ℝ H] [IsProbabilityMeasure μ] in
theorem dirichlet_gap (hU : Weak S u U) (ψ : V) :
    ‖U‖^2 = dirichlet S u ψ + ‖U - ψ‖^2 := by
  rw [dirichlet, ← hU ψ, norm_sub_sq_real]
  ring

omit [InnerProductSpace ℝ H] [IsProbabilityMeasure μ] in
theorem dirichlet_max (hU : Weak S u U) :
    IsGreatest (Set.range (dirichlet S u)) (‖U‖^2) ∧
      ∀ ψ, dirichlet S u ψ = ‖U‖^2 ↔ ψ = U := by
  have he (ψ : V) : dirichlet S u ψ = ‖U‖^2 ↔ ψ = U := by
    have h := dirichlet_gap hU ψ
    constructor
    · intro h'
      have hz : ‖U - ψ‖^2 = 0 := by linarith only [h,h']
      exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))).symm
    · rintro rfl
      simpa using h.symm
  refine ⟨⟨⟨U,(he U).mpr rfl⟩,?_⟩,he⟩
  rintro _ ⟨ψ,rfl⟩
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (dirichlet_gap hU ψ).symm

theorem trial_gap (hd : 0 ≤ d) (hK : Weighted S d u) (hU : Weak S u U)
    (hL : Lifts S lift) {g : ℝ → ℝ} (hg : Good d (slices μ u) g) :
    ‖U‖^2 = Slab.trial d (slices μ u) g + ‖U - lift g‖^2 := by
  have h := dirichlet_gap hU (lift g)
  rw [dirichlet, ← hU, source hd hU hL hg, energy hd hK hL hg] at h
  exact h

/-- The floor only needs the one-dimensional inclusion. Separation is used
later, for strict non-attainment. -/
theorem floor_identity (hd : 0 < d) (hK : Weighted S d u) (hU : Weak S u U)
    (hL : Lifts S lift) :
    Good d (slices μ u) (slopeOf μ d u) ∧
    ‖U‖^2 = Slice.J d (slices μ u) + ‖U - lift (slopeOf μ d u)‖^2 := by
  obtain ⟨hi,hb,hm⟩ := design_admissible μ u
  obtain ⟨hx,_,h1,hx',hi'⟩ := flow_facts hd hi hb hm
  obtain ⟨hg,hg',he⟩ := Slab.restricted_test hd _ _ hi hx h1 (by
    filter_upwards [hb,hx'] with t ht hh h using ⟨(ht h).1,hh h⟩) hi'
  have hgood : Good d (slices μ u) (slopeOf μ d u) := ⟨hg,hg'⟩
  change Slab.trial d (slices μ u) (slopeOf μ d u) = Slice.J d (slices μ u) at he
  exact ⟨hgood, (trial_gap hd.le hK hU hL hgood).trans (congrArg (· + _) he)⟩

theorem slice_bound (hd : 0 < d) (hK : Weighted S d u) (hU : Weak S u U)
    (hL : Lifts S lift) : Slice.J d (slices μ u) ≤ ‖U‖^2 := by
  rw [(floor_identity hd hK hU hL).2]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem strict_binary {r f : ℝ} (hr : 2 < r) (hf : 0 < f) (hf' : f < 1)
    (hvol : fractionOf μ u = f) (hK : Weighted S (r-1) u) (hU : Weak S u U)
    (hL : Lifts S lift) (hden : DenseRange (projection S)) :
    Slice.value r f < ‖U‖^2 :=
  Slice.strict_binary hr hf hf' hvol (realization (by linarith) hK hU hL hden)


section TestValues

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [InnerProductSpace ℝ H]

omit [IsProbabilityMeasure μ] in
/-- Equality of representatives is enough to recover a prescribed column
derivative. This also allows Sobolev inclusions stated using values alone. -/
theorem derivative_of_values {ψ : V} {w f : X × ℝ → ℝ}
    (hw : Function.uncurry (S.val ψ) =ᵐ[μ.prod height] w)
    (hc : ∀ᵐ x ∂μ, ContinuousOn (fun t => w (x,t)) (Ioc (0 : ℝ) 1))
    (hd : ∀ᵐ x ∂μ, ∀ᵐ t ∂height, HasDerivAt (fun s => w (x,s)) (f (x,t)) t)
    (hf : AEMeasurable f (μ.prod height)) :
    Function.uncurry (S.Z ψ) =ᵐ[μ.prod height] f := by
  refine ae_prod_eq (S.square_Z _).aemeasurable hf ?_
  filter_upwards [S.trace ψ, Measure.ae_ae_of_ae_prod hw, hc, hd] with x hx he hx' hD
  have hcont : ContinuousOn (S.val ψ x) (Ioc (0 : ℝ) 1) := by
    apply hx.1.continuousOn.mono
    rw [uIcc_of_le zero_le_one]
    exact Ioc_subset_Icc_self
  have hval : EqOn (S.val ψ x) (fun s => w (x,s)) (Ioc (0 : ℝ) 1) :=
    Measure.eqOn_Ioc_of_ae_eq volume he hcont hx'
  have hn : ∀ᵐ t : ℝ, t ≠ 1 := by rw [ae_iff]; simp
  filter_upwards [hx.2.2,hD,ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae hn] with t ht ht' hm ht1
  have hmem : t ∈ Ioo (0 : ℝ) 1 := ⟨hm.1, lt_of_le_of_ne hm.2 ht1⟩
  have hl : S.val ψ x =ᶠ[𝓝 t] fun s => w (x,s) := by
    filter_upwards [isOpen_Ioo.mem_nhds hmem] with s hs using hval (Ioo_subset_Ioc_self hs)
  exact ht.unique (ht'.congr_of_eventuallyEq hl)

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
/-- Change the moving upper limit to a parameter in an integral over [0,1]. -/
theorem primitive_contDiff {f : X × ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (fun p : X × ℝ => ∫ t in (0 : ℝ)..p.2, f (p.1,t)) := by
  let k : X × ℝ → ℝ → ℝ := fun p t => f (p.1,t*p.2)
  have hk : ContDiff ℝ 1 (Function.uncurry k) := by
    exact hf.comp (contDiff_fst.fst.prodMk (contDiff_snd.mul contDiff_fst.snd))
  have hc : ContDiff ℝ 1 (fun p => ∫ t in Ioc (0 : ℝ) 1, k p t) :=
    ContDiff.parametric_integral (n := 1) (f := k) isCompact_Icc Ioc_subset_Icc_self
      (by simp [Real.volume_Ioc]) hk
  have he : (fun p : X × ℝ => ∫ t in (0 : ℝ)..p.2, f (p.1,t)) =
      fun p => p.2 • ∫ t in Ioc (0 : ℝ) 1, k p t := by
    funext p
    rw [← intervalIntegral.integral_of_le zero_le_one]
    dsimp only [k]
    simpa only [zero_mul,one_mul] using
      (intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1)
        (fun t => f (p.1,t)) p.2).symm
  rw [he]
  exact contDiff_snd.smul hc

theorem dense_of_smooth (hs : SmoothTests S) : DenseRange (projection S) := by
  apply Dense.mono _ (Lp.dense_hasCompactSupport_contDiff (F := ℝ) (μ := μ.prod height)
    (p := 2) (by norm_num))
  rintro z ⟨f, hz, _, hf⟩
  obtain ⟨ψ, hψ⟩ := hs _ (primitive_contDiff (f := f) (hf.of_le (by simp))) (by simp)
  have hc (x : X) : Continuous (fun t => f (x,t)) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  have hZ : Function.uncurry (S.Z ψ) =ᵐ[μ.prod height] f := by
    apply derivative_of_values hψ _ _ hf.continuous.aemeasurable
    · filter_upwards with x
      intro t _
      exact ((hc x).integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt.continuousWithinAt
    · filter_upwards with x
      filter_upwards with t using ((hc x).integral_hasStrictDerivAt 0 t).hasDerivAt
  exact ⟨ψ, Lp.ext ((S.square_Z ψ).coeFn_toLp.trans (hZ.trans hz.symm))⟩

end TestValues


/-! ## Construction in a complete energy space -/

section Gradient

theorem root_pos (hd : 0 ≤ d) (u : Design X) (p : X × ℝ) : 0 < rootK d u p := by
  apply Real.sqrt_pos.mpr
  rcases u.binary p.1 p.2 with h|h <;> rw [h] <;> positivity

theorem root_top (μ : Measure X) (d : ℝ) (u : Design X) :
    MemLp (rootK d u) ∞ (μ.prod height) := by
  have hm : Measurable (rootK d u) :=
    (measurable_const.add (measurable_const.mul u.measurable)).sqrt
  refine memLp_top_of_bound hm.aestronglyMeasurable (max 1 (Real.sqrt (1+d))) ?_
  filter_upwards with p
  rcases u.binary p.1 p.2 with h|h <;> simp [rootK, h, Real.norm_eq_abs, abs_of_nonneg]

theorem inv_root_top (μ : Measure X) (d : ℝ) (u : Design X) :
    MemLp (fun p => (rootK d u p)⁻¹) ∞ (μ.prod height) := by
  have hm : Measurable (rootK d u) :=
    (measurable_const.add (measurable_const.mul u.measurable)).sqrt
  refine memLp_top_of_bound hm.inv.aestronglyMeasurable
    (max 1 ‖(Real.sqrt (1+d))⁻¹‖) ?_
  filter_upwards with p
  rcases u.binary p.1 p.2 with h|h <;> simp [rootK, h]

/-- Embed the gradient in an ordinary product of L² spaces by absorbing
the square root of the conductivity in both factors. -/
def gradient (S : Sobolev μ V H) (d : ℝ) (u : Design X) (ψ : V) : GradientSpace μ H :=
  WithLp.toLp 2 (((root_top μ d u).smul (S.square_D ψ) (r := 2)).toLp,
    ((root_top μ d u).mul (S.square_Z ψ) (r := 2)).toLp)

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [IsProbabilityMeasure μ] in
theorem gradient_spec (S : Sobolev μ V H) (d : ℝ) (u : Design X) (ψ : V) :
    ∀ᵐ p ∂μ.prod height,
      (gradient S d u ψ).fst p = rootK d u p • S.D ψ p.1 p.2 ∧
      (gradient S d u ψ).snd p = rootK d u p * S.Z ψ p.1 p.2 :=
  ((root_top μ d u).smul (S.square_D ψ) (r := 2)).coeFn_toLp.and
    ((root_top μ d u).mul (S.square_Z ψ) (r := 2)).coeFn_toLp

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [IsProbabilityMeasure μ] in
theorem gradient_integral (hd : 0 ≤ d) (S : Sobolev μ V H) (u : Design X) (v ψ : V) :
    ⟪gradient S d u v, gradient S d u ψ⟫ = ∫ p, (1+d*u.metal p.1 p.2) *
      (⟪S.D v p.1 p.2, S.D ψ p.1 p.2⟫ + S.Z v p.1 p.2 * S.Z ψ p.1 p.2) ∂μ.prod height := by
  let a := gradient S d u v
  let b := gradient S d u ψ
  change ⟪a.fst,b.fst⟫ + ⟪a.snd,b.snd⟫ = _
  rw [L2.inner_def, L2.inner_def, ← integral_add
    (L2.integrable_inner (𝕜 := ℝ) a.fst b.fst) (L2.integrable_inner (𝕜 := ℝ) a.snd b.snd)]
  apply integral_congr_ae
  filter_upwards [gradient_spec S d u v, gradient_spec S d u ψ] with p hv hψ
  have hk : rootK d u p ^ 2 = 1 + d*u.metal p.1 p.2 := by
    apply Real.sq_sqrt
    rcases u.binary p.1 p.2 with h|h <;> rw [h] <;> positivity
  dsimp only [a,b]
  rw [hv.1,hv.2,hψ.1,hψ.2,real_inner_smul_left,real_inner_smul_right,Real.inner_apply,← hk]
  ring

omit [IsProbabilityMeasure μ] in
theorem gradient_inner (hd : 0 ≤ d) (hK : Weighted S d u) (v ψ : V) :
    ⟪gradient S d u v, gradient S d u ψ⟫ = ⟪v, ψ⟫ :=
  (gradient_integral hd S u v ψ).trans (hK v ψ).symm

/-- Preservation of all inner products already implies linearity. -/
theorem linear_of_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : V → E) (hf : ∀ x y, ⟪f x, f y⟫ = ⟪x,y⟫) : IsLinearMap ℝ f := by
  constructor
  · intro x y
    rw [← sub_eq_zero, ← @inner_self_eq_zero ℝ]
    simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,hf]
    ring
  · intro a x
    rw [← sub_eq_zero, ← @inner_self_eq_zero ℝ]
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,hf]
    ring

def gradIsometry (hd : 0 ≤ d) (hK : Weighted S d u) : V →ₗᵢ[ℝ] GradientSpace μ H :=
  ((linear_of_inner _ (gradient_inner hd hK)).mk' _).isometryOfInner (gradient_inner hd hK)

end Gradient

/-- Riesz representation on the energy space, with the source represented
by the column load divided by the square root of K. -/
theorem exists_unique_weak [CompleteSpace V] (hd : 0 ≤ d) (hK : Weighted S d u) :
    ∃! U : V, Weak S u U := by
  let hm := (inv_root_top μ d u).mul (square_column μ u) (r := 2)
  let b : GradientSpace μ H := WithLp.toLp 2 (0, hm.toLp)
  let L : StrongDual ℝ V := (InnerProductSpace.toDualMap ℝ _ b).comp
    (gradIsometry hd hK).toContinuousLinearMap
  let v := (InnerProductSpace.toDual ℝ V).symm L
  have hv : Weak S u v := by
    intro ψ
    rw [volume_eq_column, load_product S (square_column μ u)]
    unfold v
    rw [InnerProductSpace.toDual_symm_apply]
    change ⟪(0 : Lp H 2 (μ.prod height)), (gradient S d u ψ).fst⟫ +
      ⟪hm.toLp, (gradient S d u ψ).snd⟫ = _
    rw [inner_zero_left,zero_add,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp, gradient_spec S d u ψ] with p hp hψ
    rw [Real.inner_apply,hp,hψ.2]
    change (rootK d u p)⁻¹ * column u p.1 p.2 * (rootK d u p * S.Z ψ p.1 p.2) = _
    have hn := (root_pos hd u p).ne'
    field_simp
  exact ⟨v,hv,fun y hy => ext_inner_right ℝ (fun ψ => (hy ψ).trans (hv ψ).symm)⟩


section Extension

/-- Isometric pullback in height followed by multiplication by the square
root of the conductivity. -/
def scaleHeight (μ : Measure X) [IsProbabilityMeasure μ] (d : ℝ) (u : Design X) :
    Lp ℝ 2 height →L[ℝ] Lp ℝ 2 (μ.prod height) :=
  ((ContinuousLinearMap.mul ℝ ℝ).holderL (μ.prod height) ∞ 2 2
    (root_top μ d u).toLp).comp
    (Lp.compMeasurePreservingₗᵢ ℝ Prod.snd measurePreserving_snd).toContinuousLinearMap

theorem scaleHeight_spec (μ : Measure X) [IsProbabilityMeasure μ] (d : ℝ) (u : Design X)
    (z : Lp ℝ 2 height) :
    scaleHeight μ d u z =ᵐ[μ.prod height] fun p => rootK d u p * z p.2 := by
  let hz : MeasurePreserving Prod.snd (μ.prod height) height := measurePreserving_snd
  refine EventuallyEq.trans
    ((ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2)
      (root_top μ d u).toLp (Lp.compMeasurePreserving Prod.snd hz z)) ?_
  filter_upwards [(root_top μ d u).coeFn_toLp, Lp.coeFn_compMeasurePreserving z hz]
    with p hp hp'
  rw [hp,hp']
  rfl

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem vertical_gradient_iff (hd : 0 ≤ d) (S : Sobolev μ V H) (u : Design X)
    (ψ : V) (z : Lp ℝ 2 height) {g : ℝ → ℝ} (hg : z =ᵐ[height] g) :
    gradient S d u ψ = WithLp.toLp 2 (0,scaleHeight μ d u z) ↔
    ∀ᵐ p ∂μ.prod height, S.Z ψ p.1 p.2 = g p.2 ∧ S.D ψ p.1 p.2 = 0 := by
  have hscaled : scaleHeight μ d u z =ᵐ[μ.prod height] fun p => rootK d u p * g p.2 := by
    refine (scaleHeight_spec μ d u z).trans ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae_eq_comp hg] with p hp
    exact congrArg (rootK d u p * ·) hp
  have h0 : ∀ᵐ p ∂μ.prod height, (0 : Lp H 2 (μ.prod height)) p = 0 := Lp.coeFn_zero _ _ _
  constructor
  · intro he
    have he' := gradient_spec S d u ψ
    rw [he] at he'
    filter_upwards [he',hscaled,h0] with p hp hs hz
    have hn := (root_pos hd u p).ne'
    refine ⟨mul_left_cancel₀ hn (hp.2.symm.trans hs), ?_⟩
    exact (smul_eq_zero.mp (hp.1.symm.trans hz)).resolve_left hn
  · intro he
    have h1 : (gradient S d u ψ).fst = 0 := by
      apply Lp.ext
      filter_upwards [gradient_spec S d u ψ,he,h0] with p hp hp' hz
      rw [hp.1,hp'.2,smul_zero,hz]
    have h2 : (gradient S d u ψ).snd = scaleHeight μ d u z := by
      apply Lp.ext
      filter_upwards [gradient_spec S d u ψ,he,hscaled] with p hp hp' hs
      rw [hp.2,hp'.1,hs]
    exact congrArg (WithLp.toLp 2) (Prod.ext h1 h2)

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [InnerProductSpace ℝ H]
    [IsProbabilityMeasure μ] in
theorem smooth_vertical (hT : VerticalTests S) (g : ℝ → ℝ) (hg : Continuous g) :
    ∃ ψ, ∀ᵐ p ∂μ.prod height, S.Z ψ p.1 p.2 = g p.2 ∧ S.D ψ p.1 p.2 = 0 := by
  have hd (t : ℝ) : HasDerivAt (Slab.primitive g) (g t) t :=
    (hg.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hc : ContDiff ℝ 1 (Slab.primitive g) := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun t => (hd t).differentiableAt, (funext fun t => (hd t).deriv).symm ▸ hg⟩
  obtain ⟨ψ,hψ,hD⟩ := hT _ hc (by simp [Slab.primitive])
  have hz : Function.uncurry (S.Z ψ) =ᵐ[μ.prod height] fun p => g p.2 :=
    derivative_of_values hψ (.of_forall fun _ => hc.continuous.continuousOn)
      (.of_forall fun _ => .of_forall hd) (hg.measurable.comp measurable_snd).aemeasurable
  exact ⟨ψ,hz.and hD⟩

end Extension


/-- The range of the isometric gradient is closed. Approximation of the
slope in L² therefore gives a lift for every square-integrable slope. -/
theorem exists_lifts [CompleteSpace V] (hd : 0 ≤ d) (hK : Weighted S d u)
    (hT : VerticalTests S) : ∃ lift, Lifts S lift := by
  let P : Lp ℝ 2 height → GradientSpace μ H :=
    fun z => WithLp.toLp 2 (0, scaleHeight μ d u z)
  have hc : Continuous P := by
    unfold P
    fun_prop
  have hcl : IsClosed (P ⁻¹' Set.range (gradient S d u)) :=
    (gradIsometry hd hK).isometry.isClosedEmbedding.isClosed_range.preimage hc
  have hden := Lp.dense_hasCompactSupport_contDiff (F := ℝ) (μ := height) (p := 2)
    (by norm_num)
  have hall (z : Lp ℝ 2 height) : P z ∈ Set.range (gradient S d u) := by
    refine closure_minimal ?_ hcl (hden z)
    rintro w ⟨f,hw,_,hf⟩
    obtain ⟨ψ,hψ⟩ := smooth_vertical hT f hf.continuous
    exact ⟨ψ,(vertical_gradient_iff hd S u ψ w hw).mpr hψ⟩
  choose T hT' using hall
  classical
  refine ⟨fun g => if hg : MemLp g 2 height then T hg.toLp else 0, ?_⟩
  intro g hg
  simp only [dite_eq_left hg]
  exact (vertical_gradient_iff hd S u _ _ hg.coeFn_toLp).mp (hT' hg.toLp)

/-- Full realization for a specified weak solution from smooth vertical
test inclusion and density of the projected tests. -/
theorem nonempty_realization [CompleteSpace V] (hd : 0 ≤ d) (hK : Weighted S d u)
    (hU : Weak S u U) (hT : VerticalTests S) (hden : DenseRange (projection S)) :
    Nonempty (Realization μ d u U) := by
  obtain ⟨_,hL⟩ := exists_lifts hd hK hT
  exact ⟨realization hd hK hU hL hden⟩

/-- The floor from the raw form and smooth height-test values alone. -/
theorem floor_of_vertical_tests [CompleteSpace V] (hd : 0 < d) (hK : Weighted S d u)
    (hT : VerticalTests S) :
    ∃! U : V, Weak S u U ∧ Slice.J d (slices μ u) ≤ ‖U‖^2 := by
  obtain ⟨U,hU,hu⟩ := exists_unique_weak hd.le hK
  obtain ⟨_,hL⟩ := exists_lifts hd.le hK hT
  exact ⟨U,⟨hU,slice_bound hd hK hU hL⟩,fun v hv => hu v hv.1⟩

section Euclidean

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [BorelSpace X]
  [CompleteSpace V]

/-- On an ambient finite-dimensional cross-section, both solution and all
the fields of the slice realization follow from the weighted Sobolev space
and inclusions of C¹ tests. -/
theorem realization_of_smooth (hd : 0 ≤ d) (hK : Weighted S d u)
    (hT : VerticalTests S) (hs : SmoothTests S) :
    ∃! U : V, Weak S u U ∧ Nonempty (Realization μ d u U) := by
  obtain ⟨U,hU,hu⟩ := exists_unique_weak hd hK
  exact ⟨U,⟨hU,nonempty_realization hd hK hU hT (dense_of_smooth hs)⟩,fun v hv => hu v hv.1⟩

theorem strict_of_smooth {r f : ℝ} (hr : 2 < r) (hf : 0 < f) (hf' : f < 1)
    (hvol : fractionOf μ u = f) (hK : Weighted S (r-1) u)
    (hT : VerticalTests S) (hs : SmoothTests S) :
    ∃! U : V, Weak S u U ∧ Slice.value r f < ‖U‖^2 := by
  obtain ⟨U,⟨hU,⟨A⟩⟩,_⟩ := realization_of_smooth (by linarith) hK hT hs
  refine ⟨U,⟨hU,Slice.strict_binary hr hf hf' hvol A⟩,?_⟩
  intro v hv
  exact ext_inner_right ℝ (fun ψ => (hv.1 ψ).trans (hU ψ).symm)

end Euclidean


section Layers

/-- For a stack of layers the column flux itself is the flux of the
optimal one-dimensional lift. No separation or completeness is required. -/
theorem layered_exact (hd : 0 < d) (hK : Weighted S d u) (hU : Weak S u U)
    (hL : Lifts S lift) {a : ℝ → ℝ} (ha : ∀ x, u.metal x = a) :
    U = lift (slopeOf μ d u) ∧ ‖U‖^2 = Slice.J d a := by
  have hs : slices μ u = a := by
    funext t
    simp [slices,FlowMean.slice,ha]
  obtain ⟨hg, hid⟩ := floor_identity hd hK hU hL
  have he : verticalFlux d u (slopeOf μ d u) = column u := by
    funext x t
    have hpos : 0 < 1+d*u.metal x t := by
      rcases u.binary x t with h|h <;> rw [h] <;> positivity
    unfold verticalFlux slopeOf Slab.slope column
    rw [hs,← ha x]
    field_simp
  have hu : U = lift (slopeOf μ d u) := by
    refine ext_inner_right ℝ (fun ψ => ?_)
    rw [weak_column hU,vertical hd.le hK hL hg,he]
  refine ⟨hu,?_⟩
  rw [← hu, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, hs] at hid
  exact hid

theorem half_flow_top {t : ℝ} (ht : t ∈ Icc (1/2 : ℝ) 1) :
    flow halfProfile t = 1-t := by
  unfold flow
  rw [intervalIntegral.integral_of_le ht.2]
  calc
    _ = ∫ _s in Ioc t 1, (1 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      simp only [halfProfile, ite_eq_right (not_le.mpr (lt_of_le_of_lt ht.1 hs.1)), sub_zero]
    _ = 1-t := by rw [← intervalIntegral.integral_of_le ht.2]; simp

theorem half_flow_bottom {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1/2)) :
    flow halfProfile t = 1/2 := by
  have hi : IntervalIntegrable (fun s => 1-halfProfile s) volume 0 1 :=
    intervalIntegrable_const.sub (metal_integrable (halfSlab Unit) ())
  have h₁ : IntervalIntegrable (fun s => 1-halfProfile s) volume t (1/2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2]
    exact hi.1.mono_set (Ioc_subset_Ioc ht.1 (by norm_num))
  have h₂ : IntervalIntegrable (fun s => 1-halfProfile s) volume (1/2) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (1/2 : ℝ) ≤ 1)]
    exact hi.1.mono_set (Ioc_subset_Ioc (by norm_num) le_rfl)
  have hz : (∫ s in t..1/2, 1-halfProfile s) = 0 := by
    rw [intervalIntegral.integral_of_le ht.2]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro s hs
    rw [halfProfile,ite_eq_left hs.2,sub_self]
  unfold flow
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂, hz,zero_add]
  exact (half_flow_top ⟨le_rfl,by norm_num⟩).trans (by norm_num)

theorem half_cost (hd : 0 < d) :
    Slice.J d halfProfile = 1/(8*(1+d)) + 1/24 := by
  have hb : ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) 1 → halfProfile t ∈ Icc (0 : ℝ) 1 := by
    filter_upwards with t _
    unfold halfProfile
    split <;> simp
  have hi : IntervalIntegrable halfProfile volume 0 1 := metal_integrable (halfSlab Unit) ()
  obtain ⟨_,_,_,_,hi'⟩ := flow_facts hd hi hb rfl
  have h₁ : IntervalIntegrable (density d halfProfile) volume 0 (1/2) := by
    apply hi'.mono_set
    norm_num [uIcc]
    exact Icc_subset_Icc le_rfl (by norm_num)
  have h₂ : IntervalIntegrable (density d halfProfile) volume (1/2) 1 := by
    apply hi'.mono_set
    norm_num [uIcc]
    exact Icc_subset_Icc (by norm_num) le_rfl
  rw [Slice.J, ← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  congr 1
  · calc
      _ = ∫ _t in (0 : ℝ)..1/2, (1/2)^2/(1+d) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1/2)]
        intro t ht
        rw [density,half_flow_bottom ht,halfProfile,ite_eq_left ht.2,mul_one]
      _ = _ := by
        rw [intervalIntegral.integral_const,smul_eq_mul]
        field_simp
        norm_num
  · calc
      _ = ∫ t in (1/2 : ℝ)..1, (1-t)^2 := by
        rw [intervalIntegral.integral_of_le (by norm_num : (1/2 : ℝ) ≤ 1),
          intervalIntegral.integral_of_le (by norm_num : (1/2 : ℝ) ≤ 1)]
        apply setIntegral_congr_fun measurableSet_Ioc
        intro t ht
        rw [density,half_flow_top (Ioc_subset_Icc_self ht),halfProfile,
          ite_eq_right (not_le.mpr ht.1),mul_zero,add_zero,div_one]
      _ = _ := by
        rw [intervalIntegral.integral_comp_sub_left (fun t => t^2) 1,integral_pow]
        norm_num

/-- An exact two-phase check on an arbitrary probability cross-section.
Both the lower conducting layer and the upper source layer contribute. -/
theorem half_energy [CompleteSpace V] (hd : 0 < d) (hK : Weighted S d (halfSlab X))
    (hT : VerticalTests S) :
    ∃! U : V, Weak S (halfSlab X) U ∧ ‖U‖^2 = 1/(8*(1+d)) + 1/24 := by
  obtain ⟨U,hU,hu⟩ := exists_unique_weak hd.le hK
  obtain ⟨_,hL⟩ := exists_lifts hd.le hK hT
  have he := (layered_exact hd hK hU hL (a := halfProfile) (fun _ => rfl)).2
  exact ⟨U,⟨hU,he.trans (half_cost hd)⟩,fun v hv => hu v hv.1⟩

end Layers


/-! ## A concrete one-dimensional realization -/

namespace OneColumn

theorem slope_mem (d : ℝ) (u : Design ℝ) (v : Space) :
    MemLp (slope d u v) 2 height := by
  have h := inv_root_top area d u
  rw [area, Measure.dirac_prod, (measurableEmbedding_prodMk_left _).memLp_map_measure_iff] at h
  exact h.mul (Lp.memLp v)

theorem mem_of_continuous {w : ℝ → ℝ} (hw : ContinuousOn w (uIcc 0 1)) :
    MemLp w 2 height := by
  have hi : Integrable w height := hw.intervalIntegrable.1
  exact (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr
    (hw.pow 2).intervalIntegrable.1

def space (d : ℝ) (u : Design ℝ) : Sobolev area Space ℝ where
  val v _ := Slab.primitive (slope d u v)
  Z v _ := slope d u v
  D _ _ _ := 0
  square_val v :=
    (mem_of_continuous (ac_primitive (slope_mem d u v)).1.continuousOn).comp_snd area
  square_Z v := (slope_mem d u v).comp_snd area
  square_D _ := memLp_const (0 : ℝ)
  trace v := by
    filter_upwards with x
    obtain ⟨hac,hZ⟩ := ac_primitive (slope_mem d u v)
    exact ⟨hac,by simp [Slab.primitive],hZ⟩

theorem weighted (hd : 0 ≤ d) (u : Design ℝ) :
    Weighted (space d u) d u := by
  intro v ψ
  rw [L2.inner_def,Measure.dirac_prod,(measurableEmbedding_prodMk_left _).integral_map]
  apply integral_congr_ae
  filter_upwards with t
  have hpos : 0 < 1+d*u.metal 0 t := by
    rcases u.binary 0 t with h|h <;> rw [h] <;> positivity
  have hn := (root_pos hd u (0,t)).ne'
  have he : rootK d u (0,t)^2 = 1+d*u.metal 0 t := Real.sq_sqrt hpos.le
  simp only [Real.inner_apply,space,zero_mul,zero_add,slope,← he]
  field_simp

theorem slope_onto (hd : 0 ≤ d) (u : Design ℝ) {g : ℝ → ℝ} (hg : MemLp g 2 height) :
    ∃ v : Space, slope d u v =ᵐ[height] g := by
  have h := root_top area d u
  rw [area, Measure.dirac_prod, (measurableEmbedding_prodMk_left _).memLp_map_measure_iff] at h
  let hv := h.mul hg (r := 2)
  refine ⟨hv.toLp,?_⟩
  filter_upwards [hv.coeFn_toLp] with t ht
  change (rootK d u (0,t))⁻¹ * (hv.toLp : Space) t = g t
  rw [ht]
  exact inv_mul_cancel_left₀ (root_pos hd u (0,t)).ne' _

theorem vertical_tests (hd : 0 ≤ d) (u : Design ℝ) : VerticalTests (space d u) := by
  intro w hw h0
  obtain ⟨hw',hc⟩ := contDiff_one_iff_deriv.mp hw
  obtain ⟨v,hv⟩ := slope_onto hd u (mem_of_continuous hc.continuousOn)
  refine ⟨v,?_,.of_forall fun _ => rfl⟩
  have he : Slab.primitive (slope d u v) =ᵐ[height] w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    calc
      _ = ∫ s in (0 : ℝ)..t, deriv w s := by
        apply intervalIntegral.integral_congr_ae_restrict
        rw [uIoc_of_le ht.1.le]
        exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl ht.2) hv
      _ = w t - w 0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => (hw' s).hasDerivAt) (hc.intervalIntegrable _ _)
      _ = w t := by rw [h0,sub_zero]
  exact Measure.quasiMeasurePreserving_snd.ae_eq_comp he

theorem smooth_tests (hd : 0 ≤ d) (u : Design ℝ) : SmoothTests (space d u) := by
  intro w hw h0
  have hc : ContDiff ℝ 1 (fun t => w (0,t)) :=
    hw.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨ψ,hψ,_⟩ := vertical_tests hd u _ hc (h0 0)
  refine ⟨ψ, hψ.trans ?_⟩
  have hx : ∀ᵐ p ∂area.prod height, p.1 = 0 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_eq_dirac (a := (0 : ℝ)) id)
  filter_upwards [hx] with p hp using congrArg w (Prod.ext hp.symm rfl)

/-- A fully instantiated check at conductivity ratio 3. Half metal at the
driven end gives 1/24 from each half of the column. -/
theorem half_example :
    ∃ U : Space, Weak (space 2 (halfSlab ℝ)) (halfSlab ℝ) U ∧
      Nonempty (Realization area 2 (halfSlab ℝ) U) ∧ ‖U‖^2 = 1/12 := by
  have hd : (0 : ℝ) < 2 := by norm_num
  have hk := weighted hd.le (halfSlab ℝ)
  have ht := vertical_tests hd.le (halfSlab ℝ)
  obtain ⟨U,⟨hU,he⟩,_⟩ := half_energy hd hk ht
  exact ⟨U,hU,nonempty_realization hd.le hk hU ht (dense_of_smooth (smooth_tests hd.le _)),
    he.trans (by norm_num)⟩

end OneColumn

end Melting.Elliptic
