-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions
public import Melting.Normalize

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Concrete
open Slice Elliptic Normalize

/-! Theorem 2, Step 2. Complete the actual test gradients in the normalized
energy norm. The base uses the product topology, while horizontal gradients
use the Euclidean norm. Only the bottom over A carries a trace condition. -/

variable {A : Set Plane} {d : ℝ} {u : Body}

section Construction

abbrev Horizontal := WithLp 2 (ℝ × ℝ)

def horizontal (ψ : TestField) (p : Plane × ℝ) : Horizontal :=
  WithLp.toLp 2 (dx ψ p, dy ψ p)

/-- The domain of the classical gradient, with exactly the paper's tests. -/
def core (hb : Bornology.IsBounded A) (d : ℝ) (u : Body) : Submodule ℝ TestField where
  carrier := {ψ | Slice.Test A d u ψ}
  zero_mem' := test_of_contDiff hb (contDiff_const (c := (0 : ℝ))) (fun _ _ => rfl) d u
  add_mem' := by
    intro ψ χ (hψ : Slice.Test A d u ψ) (hχ : Slice.Test A d u χ)
    refine test_of_contDiff hb (ψ := ψ + χ) (hψ.smooth.add hχ.smooth) ?_ d u
    intro s hs
    change ψ s.2 (s.1,0) + χ s.2 (s.1,0) = 0
    rw [hψ.bottom s hs, hχ.bottom s hs, zero_add]
  smul_mem' := by
    intro c ψ (hψ : Slice.Test A d u ψ)
    refine test_of_contDiff hb (ψ := c • ψ) (hψ.smooth.const_smul c) ?_ d u
    intro s hs
    change c • ψ s.2 (s.1,0) = 0
    rw [hψ.bottom s hs, smul_zero]


theorem area_mem (ha : IsOpen A) : ∀ᵐ s ∂Surface.area A, s ∈ A :=
  Measure.ae_smul_measure (ae_restrict_mem ha.measurableSet) (volume A)⁻¹

section Gradient
variable [IsProbabilityMeasure (Surface.area A)]

theorem square (ha : IsOpen A) (hb : Bornology.IsBounded A)
    {E : Type*} [NormedAddCommGroup E] {f : Plane × ℝ → E} (hf : Continuous f) :
    MemLp f 2 ((Surface.area A).prod height) := by
  obtain ⟨C,hC⟩ := (hb.isCompact_closure.prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn hf.continuousOn
  have hx : ∀ᵐ p ∂(Surface.area A).prod height, p.1 ∈ A :=
    Measure.quasiMeasurePreserving_fst.ae (area_mem ha)
  have ht : ∀ᵐ p ∂(Surface.area A).prod height, p.2 ∈ Ioc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [hx,ht] with p hp hp' using hC p ⟨subset_closure hp,Ioc_subset_Icc_self hp'⟩

theorem horizontal_mem (ha : IsOpen A) (hb : Bornology.IsBounded A) (ψ : Tests A d u) :
    MemLp (fun p => rootK d u p • horizontal ψ.val p) 2 ((Surface.area A).prod height) := by
  obtain ⟨hx,hy,_⟩ := partials_continuous (ψ.property.smooth.of_le (by norm_num))
  apply (root_top (Surface.area A) d u).smul (square ha hb _)
  unfold horizontal
  fun_prop

theorem vertical_mem (ha : IsOpen A) (hb : Bornology.IsBounded A) (ψ : Tests A d u) :
    MemLp (fun p => rootK d u p * dz ψ.val p) 2 ((Surface.area A).prod height) :=
  (root_top (Surface.area A) d u).mul
    (square ha hb (partials_continuous (ψ.property.smooth.of_le (by norm_num))).2.2)

omit [IsProbabilityMeasure (Surface.area A)] in
theorem partials_add {ψ χ : TestField} (hψ : ContDiff ℝ 1 (Function.uncurry ψ))
    (hχ : ContDiff ℝ 1 (Function.uncurry χ)) (p : Plane × ℝ) :
    horizontal (ψ + χ) p = horizontal ψ p + horizontal χ p ∧
    dz (ψ + χ) p = dz ψ p + dz χ p := by
  have hs : ContDiff ℝ 1 (Function.uncurry (ψ + χ)) := hψ.add hχ
  have h (q) : fderiv ℝ (Function.uncurry (ψ + χ)) q =
      fderiv ℝ (Function.uncurry ψ) q + fderiv ℝ (Function.uncurry χ) q :=
    fderiv_add (hψ.differentiable one_ne_zero q) (hχ.differentiable one_ne_zero q)
  unfold horizontal dx dz Trial.X Trial.Z
  rw [dy_eq hs, dy_eq hψ, dy_eq hχ]
  simp only [slice_fderiv hs, slice_fderiv hψ, slice_fderiv hχ, h]
  exact ⟨rfl,rfl⟩

omit [IsProbabilityMeasure (Surface.area A)] in
theorem partials_smul {ψ : TestField} (hψ : ContDiff ℝ 1 (Function.uncurry ψ))
    (c : ℝ) (p : Plane × ℝ) :
    horizontal (c • ψ) p = c • horizontal ψ p ∧ dz (c • ψ) p = c • dz ψ p := by
  have hs : ContDiff ℝ 1 (Function.uncurry (c • ψ)) := hψ.const_smul c
  have h (q) : fderiv ℝ (Function.uncurry (c • ψ)) q =
      c • fderiv ℝ (Function.uncurry ψ) q :=
    fderiv_const_smul (hψ.differentiable one_ne_zero q) c
  unfold horizontal dx dz Trial.X Trial.Z
  rw [dy_eq hs, dy_eq hψ]
  simp only [slice_fderiv hs, slice_fderiv hψ, h]
  exact ⟨rfl,rfl⟩

/-- Absorb the square root of the conductivity into all three partials. -/
def weightedGradient (ha : IsOpen A) (hb : Bornology.IsBounded A) (d : ℝ) (u : Body) :
    core hb d u →ₗ[ℝ] GradientSpace (Surface.area A) Horizontal where
  toFun ψ := WithLp.toLp 2 ((horizontal_mem ha hb ψ).toLp, (vertical_mem ha hb ψ).toLp)
  map_add' ψ χ := by
    have h := partials_add (ψ := ψ.val) (χ := χ.val)
      (ψ.property.smooth.of_le (by norm_num)) (χ.property.smooth.of_le (by norm_num))
    refine congrArg (WithLp.toLp 2) (Prod.ext
      ((horizontal_mem ha hb (ψ + χ)).toLp_congr
        ((horizontal_mem ha hb ψ).add (horizontal_mem ha hb χ)) ?_)
      ((vertical_mem ha hb (ψ + χ)).toLp_congr
        ((vertical_mem ha hb ψ).add (vertical_mem ha hb χ)) ?_))
    · filter_upwards with p
      exact (congrArg (rootK d u p • ·) (h p).1).trans (smul_add _ _ _)
    · filter_upwards with p
      exact (congrArg (rootK d u p * ·) (h p).2).trans (mul_add _ _ _)
  map_smul' c ψ := by
    have h := partials_smul (ψ := ψ.val) (ψ.property.smooth.of_le (by norm_num)) c
    refine congrArg (WithLp.toLp 2) (Prod.ext
      ((horizontal_mem ha hb (c • ψ)).toLp_congr
        ((horizontal_mem ha hb ψ).const_smul c) ?_)
      ((vertical_mem ha hb (c • ψ)).toLp_congr
        ((vertical_mem ha hb ψ).const_smul c) ?_))
    · filter_upwards with p
      exact (congrArg (rootK d u p • ·) (h p).1).trans (smul_comm _ _ _)
    · filter_upwards with p
      exact (congrArg (rootK d u p * ·) (h p).2).trans (mul_left_comm _ _ _)

/-- The energy space is the closure of the range itself. -/
def domain (ha : IsOpen A) (hb : Bornology.IsBounded A) (d : ℝ) (u : Body) :
    Submodule ℝ (GradientSpace (Surface.area A) Horizontal) :=
  (LinearMap.range (weightedGradient ha hb d u)).topologicalClosure

def restrict (ha : IsOpen A) (hb : Bornology.IsBounded A) (ψ : Tests A d u) :
    domain ha hb d u :=
  ⟨weightedGradient ha hb d u ψ, Submodule.le_topologicalClosure _ ⟨ψ, rfl⟩⟩

theorem dense_restrict (ha : IsOpen A) (hb : Bornology.IsBounded A) (d : ℝ) (u : Body) :
    DenseRange (restrict (d := d) (u := u) ha hb) := by
  intro x
  apply closure_subtype.mpr
  exact closure_mono (s := Set.range (weightedGradient ha hb d u))
    (by rintro _ ⟨ψ,rfl⟩; exact ⟨restrict ha hb ψ,⟨ψ,rfl⟩,rfl⟩) x.property

theorem domain_complete (ha : IsOpen A) (hb : Bornology.IsBounded A) (d : ℝ) (u : Body) :
    CompleteSpace (domain ha hb d u) := by
  unfold domain
  infer_instance

theorem restrict_vertical (ha : IsOpen A) (hb : Bornology.IsBounded A) (hd : 0 ≤ d)
    (ψ : Tests A d u) :
    Function.uncurry (Energy.Z d u (restrict ha hb ψ).val) =ᵐ[(Surface.area A).prod height]
      dz ψ.val := by
  filter_upwards [(vertical_mem ha hb ψ).coeFn_toLp] with p hp
  change (rootK d u p)⁻¹ * (restrict ha hb ψ).val.snd p = _
  change (restrict ha hb ψ).val.snd p = rootK d u p * dz ψ.val p at hp
  rw [hp, inv_mul_cancel_left₀ (root_pos hd u p).ne']

theorem restrict_horizontal (ha : IsOpen A) (hb : Bornology.IsBounded A) (hd : 0 ≤ d)
    (ψ : Tests A d u) :
    Function.uncurry (Energy.D d u (restrict ha hb ψ).val) =ᵐ[(Surface.area A).prod height]
      horizontal ψ.val := by
  filter_upwards [(horizontal_mem ha hb ψ).coeFn_toLp] with p hp
  change (rootK d u p)⁻¹ • (restrict ha hb ψ).val.fst p = _
  change (restrict ha hb ψ).val.fst p = rootK d u p • horizontal ψ.val p at hp
  rw [hp, inv_smul_smul₀ (root_pos hd u p).ne']

/-- Integrating the vertical component recovers the original test on
almost every column, since its value at height zero vanishes over A. -/
theorem restrict_value (ha : IsOpen A) (hb : Bornology.IsBounded A) (hd : 0 ≤ d)
    (ψ : Tests A d u) :
    Function.uncurry (Energy.val d u (restrict ha hb ψ).val) =ᵐ[(Surface.area A).prod height]
      field ψ.val := by
  have h : ContDiff ℝ 1 (Function.uncurry ψ.val) := ψ.property.smooth.of_le (by norm_num)
  apply ae_prod_eq (Energy.measurable_val d u _).aemeasurable (field_continuous h).aemeasurable
  filter_upwards [area_mem ha, Measure.ae_ae_of_ae_prod (restrict_vertical ha hb hd ψ)]
    with x hx hz
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  change Slab.primitive (Energy.Z d u (restrict ha hb ψ).val x) t = field ψ.val (x,t)
  have hi : Continuous (fun s => dz ψ.val (x,s)) :=
    (partials_continuous h).2.2.comp (continuous_const.prodMk continuous_id)
  calc
    _ = ∫ s in (0 : ℝ)..t, dz ψ.val (x,s) := by
      apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le ht.1.le]
      exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl ht.2) hz
    _ = field ψ.val (x,t) - field ψ.val (x,0) := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => field ψ.val (x,s)) (fun s _ => hasDerivAt_height h x s)
      (hi.intervalIntegrable _ _)
    _ = field ψ.val (x,t) := sub_eq_self.mpr (ψ.property.bottom x hx)

/-- The exact classical tests are dense, with their values and all partials. -/
def testMap (ha : IsOpen A) (hb : Bornology.IsBounded A) (hd : 0 ≤ d) (u : Body) :
    TestMap (Energy.fields d u (domain ha hb d u)) d u where
  restrict := restrict ha hb
  value := restrict_value ha hb hd
  vertical := restrict_vertical ha hb hd
  horizontal ψ := by
    filter_upwards [restrict_horizontal ha hb hd ψ] with p hp
    change Energy.D d u (restrict ha hb ψ).val p.1 p.2 = horizontal ψ.val p at hp
    change ‖Energy.D d u (restrict ha hb ψ).val p.1 p.2‖ ^ 2 = _
    rw [hp, WithLp.prod_norm_sq_eq_of_L2]
    simp [horizontal, Real.norm_eq_abs]
  dense := dense_restrict ha hb d u

end Gradient
end Construction

section Results

/-- The normalized resistance is simultaneously realized by a weak
solution and characterized by the supremum over the given C² tests. -/
theorem exists_resistance (ha : IsOpen A) (hb : Bornology.IsBounded A) (hn : A.Nonempty)
    (hd : 0 < d) :
    ∃ D : Slice.Body → ℝ, Slice.Realized (Surface.area A) d D ∧ Slice.Dirichlet A d D := by
  let _ : IsProbabilityMeasure (Surface.area A) := (Surface.normalize ha hb hn).1
  have h (u : Body) : ∃ U : domain ha hb d u,
      Weak (Energy.fields d u (domain ha hb d u)) u U := by
    let _ := domain_complete ha hb d u
    exact (exists_unique_weak hd.le (Energy.weighted hd.le u (domain ha hb d u))).exists
  choose U hU using h
  refine ⟨fun u => ‖U u‖ ^ 2, Normalize.packet ha hb hn hd ?_⟩
  intro u
  exact ⟨domain ha hb d u, Horizontal, inferInstance, inferInstance, domain_complete ha hb d u,
    inferInstance, inferInstance, Energy.fields d u (domain ha hb d u), U u,
    Energy.weighted hd.le u _, hU u, ⟨testMap ha hb hd.le u⟩, rfl⟩

/-- Two-layer example. Metal fills the lower half of the slab. The
unnormalized supremum includes contributions from both layers. -/
theorem half_slab_supremum (ha : IsOpen A) (hb : Bornology.IsBounded A) (hn : A.Nonempty)
    (hd : 0 < d) :
    IsLUB {L | ∃ ψ, Slice.Test A d (halfSlab Plane) ψ ∧
      L = (∫ s in A, Box.gain d (halfSlab Plane).metal ψ s) -
        (∫ s in A, yEnergy d (halfSlab Plane) ψ s)}
      (volume.real A * (1 / (8 * (1 + d)) + 1 / 24)) := by
  let _ : IsProbabilityMeasure (Surface.area A) := (Surface.normalize ha hb hn).1
  let _ := domain_complete ha hb d (halfSlab Plane)
  have hk := Energy.weighted hd.le (halfSlab Plane) (domain ha hb d (halfSlab Plane))
  let T := testMap ha hb hd.le (halfSlab Plane)
  obtain ⟨U,hU,_⟩ := exists_unique_weak hd.le hk
  obtain ⟨_,hL⟩ := T.lifts ha hb hn hd hk
  have he := (layered_exact hd hk hU hL (a := halfProfile) (fun _ => rfl)).2
  rw [← half_cost hd, ← he]
  exact Normalize.isLUB ha hb hn T hk hU

end Results
end Melting.Concrete
