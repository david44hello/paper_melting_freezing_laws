-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions
public import Melting.Elliptic
public import Melting.Surface

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace Melting.Normalize
open Slice Trial Elliptic

/-! Theorem 2, Step 2. The energy space uses probability area on the base.
The exact test set in `Slice.Dirichlet` instead integrates against area, with
the y derivative separated from the x,z derivatives. -/

section Definitions

def load (u : Body) (ψ : TestField) (p : Plane × ℝ) : ℝ :=
  (1 - u.metal p.1 p.2) * field ψ p
def xz (d : ℝ) (u : Body) (ψ : TestField) (p : Plane × ℝ) : ℝ :=
  (1 + d*u.metal p.1 p.2) * (dx ψ p ^ 2 + dz ψ p ^ 2)
def yy (d : ℝ) (u : Body) (ψ : TestField) (p : Plane × ℝ) : ℝ :=
  (1 + d*u.metal p.1 p.2) * dy ψ p ^ 2

abbrev Tests (A : Set Plane) (d : ℝ) (u : Body) :=
  {ψ : TestField // Slice.Test A d u ψ}

/-- The restriction map on exactly the tests quantified in `Slice.Dirichlet`. -/
structure TestMap {A : Set Plane} {V H : Type*} [TopologicalSpace V] [NormedAddCommGroup H]
    (S : Sobolev (Surface.area A) V H) (d : ℝ) (u : Body) where
  restrict : Tests A d u → V
  value : ∀ ψ, Function.uncurry (S.val (restrict ψ)) =ᵐ[(Surface.area A).prod height] field ψ.val
  vertical : ∀ ψ, Function.uncurry (S.Z (restrict ψ)) =ᵐ[(Surface.area A).prod height] dz ψ.val
  horizontal : ∀ ψ, ∀ᵐ p ∂(Surface.area A).prod height,
    ‖S.D (restrict ψ) p.1 p.2‖ ^ 2 = dx ψ.val p ^ 2 + dy ψ.val p ^ 2
  dense : DenseRange restrict

/-- A single C¹ test inclusion from which we also obtain the two inclusions
for `Elliptic.realization_of_smooth`. Only the C² restrictions need be dense.
The column derivative will follow from the value and the Sobolev trace. -/
abbrev Ambient (A : Set Plane) :=
  {ψ : TestField // ContDiff ℝ 1 (Function.uncurry ψ) ∧ ∀ s ∈ A, ψ s.2 (s.1,0) = 0}

structure SmoothCore {A : Set Plane} {V H : Type*} [TopologicalSpace V] [NormedAddCommGroup H]
    (S : Sobolev (Surface.area A) V H) where
  restrict : Ambient A → V
  value : ∀ ψ, Function.uncurry (S.val (restrict ψ)) =ᵐ[(Surface.area A).prod height] field ψ.val
  horizontal : ∀ ψ, ∀ᵐ p ∂(Surface.area A).prod height,
    ‖S.D (restrict ψ) p.1 p.2‖ ^ 2 = dx ψ.val p ^ 2 + dy ψ.val p ^ 2
  dense : Dense (restrict '' {ψ | ContDiff ℝ 2 (Function.uncurry ψ.val)})

end Definitions

variable {A : Set Plane} {d : ℝ} {u : Body} {ψ : TestField}

section Calculus

theorem slices_contDiff {n : WithTop ℕ∞} (h : ContDiff ℝ n (Function.uncurry ψ)) (y : ℝ) :
    ContDiff ℝ n (ψ y) :=
  h.comp (contDiff_const.prodMk contDiff_id)

theorem field_continuous (h : ContDiff ℝ 1 (Function.uncurry ψ)) : Continuous (field ψ) :=
  h.continuous.comp (continuous_fst.snd.prodMk (continuous_fst.fst.prodMk continuous_snd))

theorem slice_fderiv (h : ContDiff ℝ 1 (Function.uncurry ψ)) (y : ℝ) (q v : ℝ × ℝ) :
    fderiv ℝ (ψ y) q v = fderiv ℝ (Function.uncurry ψ) (y,q) (0,v) := by
  have hc := (hasFDerivAt_const (𝕜 := ℝ) y q).prodMk (hasFDerivAt_id (𝕜 := ℝ) q)
  have ht := ((h.differentiable one_ne_zero) (y,q)).hasFDerivAt.comp q hc
  exact DFunLike.congr_fun ht.fderiv v

theorem dy_eq (h : ContDiff ℝ 1 (Function.uncurry ψ)) (p : Plane × ℝ) :
    dy ψ p = fderiv ℝ (Function.uncurry ψ) (p.1.2,(p.1.1,p.2)) (1,0) := by
  have hc := (hasDerivAt_id' p.1.2).prodMk (hasDerivAt_const p.1.2 (p.1.1,p.2))
  exact (((h.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt _ hc).deriv

theorem partials_continuous (h : ContDiff ℝ 1 (Function.uncurry ψ)) :
    Continuous (dx ψ) ∧ Continuous (dy ψ) ∧ Continuous (dz ψ) := by
  have hc (v : ℝ × ℝ × ℝ) :
      Continuous (fun p : Plane × ℝ =>
        fderiv ℝ (Function.uncurry ψ) (p.1.2,(p.1.1,p.2)) v) :=
    (h.continuous_fderiv_apply one_ne_zero).comp
      ((continuous_fst.snd.prodMk (continuous_fst.fst.prodMk continuous_snd)).prodMk
        continuous_const)
  unfold dx dz X Z
  simp only [slice_fderiv h, show dy ψ =
    fun p => fderiv ℝ (Function.uncurry ψ) (p.1.2,(p.1.1,p.2)) (1,0) from funext (dy_eq h)]
  exact ⟨hc _, hc _, hc _⟩

theorem hasDerivAt_height (h : ContDiff ℝ 1 (Function.uncurry ψ)) (s : Plane) (t : ℝ) :
    HasDerivAt (fun z => field ψ (s,z)) (dz ψ (s,t)) t := by
  have hc := (hasDerivAt_const t s.1).prodMk (hasDerivAt_id' t)
  exact (((slices_contDiff h s.2).differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t hc

end Calculus

section Integration

theorem volume_finite (hb : Bornology.IsBounded A) : volume A < ⊤ :=
  (measure_mono subset_closure).trans_lt hb.isCompact_closure.measure_lt_top

theorem volume_pos (ha : IsOpen A) (hb : Bornology.IsBounded A) (hn : A.Nonempty) :
    0 < volume.real A :=
  ENNReal.toReal_pos (ha.measure_pos volume hn).ne' (volume_finite hb).ne

theorem slab_integrable (hb : Bornology.IsBounded A) {f : Plane × ℝ → ℝ}
    (hf : Continuous f) : Integrable f ((volume.restrict A).prod height) := by
  rw [height, Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact
    (hb.isCompact_closure.prod (isCompact_Icc (a := (0:ℝ)) (b := 1)))).mono_set
      (Set.prod_mono subset_closure Ioc_subset_Icc_self)

theorem terms_integrable (hb : Bornology.IsBounded A)
    (h : ContDiff ℝ 1 (Function.uncurry ψ)) (d : ℝ) (u : Body) :
    Integrable (load u ψ) ((volume.restrict A).prod height) ∧
    Integrable (xz d u ψ) ((volume.restrict A).prod height) ∧
    Integrable (yy d u ψ) ((volume.restrict A).prod height) := by
  let _ : IsFiniteMeasure (volume.restrict A) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact volume_finite hb
  have hc : MemLp (fun p => 1-u.metal p.1 p.2) ∞ ((volume.restrict A).prod height) :=
    (memLp_const (1 : ℝ)).sub (metal_top _ u)
  have hk := coefficient_top (volume.restrict A) d u
  obtain ⟨hx,hy,hz⟩ := partials_continuous h
  exact ⟨(slab_integrable hb (field_continuous h)).mul_of_top_right hc,
    (slab_integrable hb ((hx.pow 2).add (hz.pow 2))).mul_of_top_right hk,
    (slab_integrable hb (hy.pow 2)).mul_of_top_right hk⟩

/-- The integrability clauses of `Slice.Test` follow from ordinary smoothness. -/
theorem test_of_contDiff (hb : Bornology.IsBounded A)
    (h : ContDiff ℝ 2 (Function.uncurry ψ)) (h0 : ∀ s ∈ A, ψ s.2 (s.1,0) = 0)
    (d : ℝ) (u : Body) : Slice.Test A d u ψ := by
  have h1 : ContDiff ℝ 1 (Function.uncurry ψ) := h.of_le (by norm_num)
  obtain ⟨hl,he,hy⟩ := terms_integrable hb h1 d u
  obtain ⟨hx,_,hz⟩ := partials_continuous h1
  refine ⟨h, slices_contDiff h, h0, ?_, hy.integral_prod_left, ?_, ?_⟩
  · exact (hl.integral_prod_left.const_mul 2).sub he.integral_prod_left
  · intro s _
    exact ((hx.comp (continuous_const (y := s) |>.prodMk continuous_id)).pow 2).integrableOn_Ioc
  · intro s _
    exact ((hz.comp (continuous_const (y := s) |>.prodMk continuous_id)).pow 2).integrableOn_Ioc

theorem area_scale (ha : IsOpen A) (hb : Bornology.IsBounded A) (hn : A.Nonempty)
    (f : Plane × ℝ → ℝ) :
    (∫ p, f p ∂(volume.restrict A).prod height) =
      volume.real A * ∫ p, f p ∂(Surface.area A).prod height := by
  rw [Surface.area, Measure.prod_smul_left, integral_smul_measure,
    ENNReal.toReal_inv, smul_eq_mul, ← mul_assoc]
  rw [show (volume A).toReal = volume.real A from rfl,
    mul_inv_cancel₀ (volume_pos ha hb hn).ne', one_mul]

/-- Fubini for the unnormalized area, expressed as a multiple of the
probability-area integral used by the weak equation. -/
theorem area_fubini (ha : IsOpen A) (hb : Bornology.IsBounded A) (hn : A.Nonempty)
    {f : Plane × ℝ → ℝ} (hi : Integrable f ((volume.restrict A).prod height)) :
    (∫ s in A, ∫ t, f (s,t) ∂height) =
      volume.real A * ∫ p, f p ∂(Surface.area A).prod height := by
  rw [← integral_prod f hi, area_scale ha hb hn]

end Integration

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] {S : Sobolev (Surface.area A) V H} {U : V}

section Comparison

/-- The actual volume pairing with one smooth restriction. -/
theorem pairing (ha : IsOpen A) (hb : Bornology.IsBounded A) (hn : A.Nonempty)
    (T : TestMap S d u) (hU : Weak S u U) (ψ : Tests A d u) :
    (∫ s in A, ∫ t, (1-u.metal s t) * ψ.val s.2 (s.1,t) ∂axis) =
      volume.real A * ⟪U, T.restrict ψ⟫ := by
  have hl := (terms_integrable hb (ψ.property.smooth.of_le (by norm_num)) d u).1
  change (∫ s in A, ∫ t, load u ψ.val (s,t) ∂height) = _
  rw [area_fubini ha hb hn hl, hU]
  congr 1
  apply integral_congr_ae
  filter_upwards [T.value ψ] with p hp
  exact congrArg ((1 - u.metal p.1 p.2) * ·) hp.symm

variable [InnerProductSpace ℝ H]

/-- Restore the y term, perform Fubini and recover the weighted norm. -/
theorem energy (ha : IsOpen A) (hb : Bornology.IsBounded A) (hn : A.Nonempty)
    (T : TestMap S d u) (hK : Weighted S d u) (ψ : Tests A d u) :
    (∫ s in A, ∫ t, (1+d*u.metal s t) *
        (X (ψ.val s.2) (s.1,t) ^ 2 + Z (ψ.val s.2) (s.1,t) ^ 2) ∂axis) +
      (∫ s in A, yEnergy d u ψ.val s) =
      volume.real A * ‖T.restrict ψ‖ ^ 2 := by
  obtain ⟨_,he,hy⟩ := terms_integrable hb (ψ.property.smooth.of_le (by norm_num)) d u
  change (∫ s in A, ∫ t, xz d u ψ.val (s,t) ∂height) +
    (∫ s in A, ∫ t, yy d u ψ.val (s,t) ∂height) = _
  rw [← integral_prod _ he, ← integral_prod _ hy, ← integral_add he hy,
    area_scale ha hb hn, ← real_inner_self_eq_norm_sq, hK]
  congr 1
  apply integral_congr_ae
  filter_upwards [T.vertical ψ, T.horizontal ψ] with p hz hd
  change S.Z (T.restrict ψ) p.1 p.2 = dz ψ.val p at hz
  rw [real_inner_self_eq_norm_sq, hd, hz]
  unfold xz yy
  ring

/-- The loss on a smooth test is exactly the squared energy distance from U,
multiplied by the area. No optimizer in the smooth class is required. -/
theorem test_gap (ha : IsOpen A) (hb : Bornology.IsBounded A) (hn : A.Nonempty)
    (T : TestMap S d u) (hK : Weighted S d u) (hU : Weak S u U) (ψ : Tests A d u) :
    (∫ s in A, Box.gain d u.metal ψ.val s) - (∫ s in A, yEnergy d u ψ.val s) =
      volume.real A * (‖U‖ ^ 2 - ‖U - T.restrict ψ‖ ^ 2) := by
  obtain ⟨hl,he,_⟩ := terms_integrable hb (ψ.property.smooth.of_le (by norm_num)) d u
  have hg := dirichlet_gap hU (T.restrict ψ)
  rw [Elliptic.dirichlet, ← hU] at hg
  unfold Box.gain
  erw [integral_sub (hl.integral_prod_left.const_mul 2) he.integral_prod_left,
    integral_const_mul, pairing ha hb hn T hU ψ, sub_sub, energy ha hb hn T hK ψ, hg]
  ring

/-- The exact per-body supremum in `Slice.Dirichlet`. Completeness and
positivity of d are unnecessary once a weighted form and weak solution are given. -/
theorem isLUB (ha : IsOpen A) (hb : Bornology.IsBounded A) (hn : A.Nonempty)
    (T : TestMap S d u) (hK : Weighted S d u) (hU : Weak S u U) :
    IsLUB {L | ∃ ψ, Slice.Test A d u ψ ∧
      L = (∫ s in A, Box.gain d u.metal ψ s) - (∫ s in A, yEnergy d u ψ s)}
      (volume.real A * ‖U‖ ^ 2) := by
  constructor
  · rintro _ ⟨ψ,hψ,rfl⟩
    rw [test_gap ha hb hn T hK hU ⟨ψ,hψ⟩]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (volume_pos ha hb hn).le
  · intro b h
    have h' : volume.real A * (‖U‖ ^ 2 - ‖U - U‖ ^ 2) ≤ b := by
      refine T.dense.induction_on (p := fun v => volume.real A *
        (‖U‖ ^ 2 - ‖U - v‖ ^ 2) ≤ b) U (isClosed_le (by fun_prop) continuous_const) ?_
      intro ψ
      rw [← test_gap ha hb hn T hK hU ψ]
      exact h ⟨ψ.val, ψ.property, rfl⟩
    simpa using h'

end Comparison

section Restrictions

omit [InnerProductSpace ℝ V]

omit [NormedAddCommGroup V] in
/-- A classical restriction already determines its z derivative. -/
theorem vertical_of_value {v : V} (h : ContDiff ℝ 1 (Function.uncurry ψ))
    (he : Function.uncurry (S.val v) =ᵐ[(Surface.area A).prod height] field ψ) :
    Function.uncurry (S.Z v) =ᵐ[(Surface.area A).prod height] dz ψ := by
  apply derivative_of_values he _ _ (partials_continuous h).2.2.aemeasurable
  · filter_upwards with s
    exact ((field_continuous h).comp (continuous_const.prodMk continuous_id)).continuousOn
  · filter_upwards with s
    exact Eventually.of_forall (hasDerivAt_height h s)

/-- Build the precise test map, discharging both the derivative and all
integrability requirements from C¹ inclusion and C² density. -/
def SmoothCore.testMap (C : SmoothCore S) (hb : Bornology.IsBounded A)
    (d : ℝ) (u : Body) : TestMap S d u := by
  let ι : Tests A d u → Ambient A := fun ψ =>
    ⟨ψ.val, ψ.property.smooth.of_le (by norm_num), ψ.property.bottom⟩
  refine ⟨fun ψ => C.restrict (ι ψ), fun ψ => C.value (ι ψ),
    fun ψ => vertical_of_value (ι ψ).property.1 (C.value (ι ψ)),
    fun ψ => C.horizontal (ι ψ), ?_⟩
  apply Dense.mono _ C.dense
  rintro _ ⟨ψ,hψ,rfl⟩
  exact ⟨⟨ψ.val, test_of_contDiff hb hψ ψ.property.2 d u⟩, rfl⟩

theorem SmoothCore.smoothTests (C : SmoothCore S) : SmoothTests S := by
  intro w hw h0
  let ψ : TestField := fun y q => w ((q.1,y),q.2)
  have h : ContDiff ℝ 1 (Function.uncurry ψ) :=
    hw.comp ((contDiff_snd.fst.prodMk contDiff_fst).prodMk contDiff_snd.snd)
  let a : Ambient A := ⟨ψ,h,fun s _ => h0 s⟩
  exact ⟨C.restrict a, C.value a⟩

omit [NormedAddCommGroup V] in
theorem horizontal_zero {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) (p : Plane × ℝ) :
    dx (fun _ q => w q.2) p = 0 ∧ dy (fun _ q => w q.2) p = 0 := by
  refine ⟨?_,deriv_const _ _⟩
  have he := ((hw.differentiable one_ne_zero) p.2).hasFDerivAt.comp
    (p.1.1,p.2) hasFDerivAt_snd
  exact (DFunLike.congr_fun he.fderiv (1,0)).trans (map_zero (fderiv ℝ w p.2))

theorem SmoothCore.verticalTests (C : SmoothCore S) : VerticalTests S := by
  intro w hw h0
  let ψ : TestField := fun _ q => w q.2
  let a : Ambient A := ⟨ψ,hw.comp contDiff_snd.snd,fun _ _ => h0⟩
  refine ⟨C.restrict a, C.value a, ?_⟩
  filter_upwards [C.horizontal a] with p hp
  obtain ⟨hx,hy⟩ := horizontal_zero hw p
  change dx a.val p = 0 at hx
  change dy a.val p = 0 at hy
  rw [hx, hy, zero_pow (by decide), zero_add] at hp
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hp)

end Restrictions

section Packet

variable [InnerProductSpace ℝ H] [CompleteSpace V]

/-- A single smooth core gives the two conclusions for the same U. The
weak solution itself is supplied by the Riesz argument in Elliptic. -/
theorem solution_of_smooth (ha : IsOpen A) (hb : Bornology.IsBounded A) (hn : A.Nonempty)
    (hd : 0 < d) (hK : Weighted S d u) (C : SmoothCore S) :
    ∃! U : V, Weak S u U ∧ Nonempty (Realization (Surface.area A) d u U) ∧
      IsLUB {L | ∃ ψ, Slice.Test A d u ψ ∧
        L = (∫ s in A, Box.gain d u.metal ψ s) - (∫ s in A, yEnergy d u ψ s)}
        (volume.real A * ‖U‖ ^ 2) := by
  let _ : IsProbabilityMeasure (Surface.area A) := (Surface.normalize ha hb hn).1
  obtain ⟨v,⟨hv,hr⟩,hu⟩ := realization_of_smooth hd.le hK C.verticalTests C.smoothTests
  exact ⟨v,⟨hv,hr,isLUB ha hb hn (C.testMap hb d u) hK hv⟩,
    fun w hw => hu w ⟨hw.1,hw.2.1⟩⟩

/-- With the separate C¹ inclusions from Elliptic, a prescribed weak
solution is the unique one returned by `realization_of_smooth`. -/
theorem realization_of_weak (ha : IsOpen A) (hb : Bornology.IsBounded A) (hn : A.Nonempty)
    (hd : 0 < d) (hK : Weighted S d u) (hU : Weak S u U)
    (hT : VerticalTests S) (hs : SmoothTests S) :
    Nonempty (Realization (Surface.area A) d u U) := by
  let _ : IsProbabilityMeasure (Surface.area A) := (Surface.normalize ha hb hn).1
  obtain ⟨v,⟨hv,hr⟩,_⟩ := realization_of_smooth hd.le hK hT hs
  have he : v = U := ext_inner_right ℝ fun w => (hv w).trans (hU w).symm
  exact he ▸ hr

end Packet

section Families

variable {D : Body → ℝ}

/-- The energy space, its inner product and the horizontal gradient space
can all depend on the body. No completeness or C¹ inclusion is needed here. -/
theorem dirichlet (ha : IsOpen A) (hb : Bornology.IsBounded A) (hn : A.Nonempty)
    (h : ∀ u : Body, ∃ (V H : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
      (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (S : Sobolev (Surface.area A) V H) (U : V),
      Weighted S d u ∧ Weak S u U ∧ Nonempty (TestMap S d u) ∧ D u = ‖U‖ ^ 2) :
    Slice.Dirichlet A d D := by
  intro u
  obtain ⟨V',H',_,_,_,_,S',U',hk,hw,⟨t⟩,he⟩ := h u
  rw [he]
  exact isLUB ha hb hn t hk hw

/-- Full packet with the explicit test inclusion hypotheses of Elliptic. -/
theorem packet_of_inclusions (ha : IsOpen A) (hb : Bornology.IsBounded A) (hn : A.Nonempty)
    (hd : 0 < d)
    (h : ∀ u : Body, ∃ (V H : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
      (_ : CompleteSpace V) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (S : Sobolev (Surface.area A) V H) (U : V),
      Weighted S d u ∧ Weak S u U ∧ Nonempty (TestMap S d u) ∧
      VerticalTests S ∧ SmoothTests S ∧ D u = ‖U‖ ^ 2) :
    Slice.Realized (Surface.area A) d D ∧ Slice.Dirichlet A d D := by
  constructor
  · intro u
    obtain ⟨V',H',_,_,_,_,_,S',U',hk,hw,_,ht,hs,he⟩ := h u
    exact ⟨V',inferInstance,inferInstance,U',realization_of_weak ha hb hn hd hk hw ht hs,he⟩
  · apply dirichlet ha hb hn
    intro u
    obtain ⟨V',H',_,_,_,_,_,S',U',hk,hw,t,_,_,he⟩ := h u
    exact ⟨V',H',inferInstance,inferInstance,inferInstance,inferInstance,S',U',hk,hw,t,he⟩

/-- One classical restriction map suffices in place of all three inclusions. -/
theorem packet_of_smooth (ha : IsOpen A) (hb : Bornology.IsBounded A) (hn : A.Nonempty)
    (hd : 0 < d)
    (h : ∀ u : Body, ∃ (V H : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
      (_ : CompleteSpace V) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (S : Sobolev (Surface.area A) V H) (U : V),
      Weighted S d u ∧ Weak S u U ∧ Nonempty (SmoothCore S) ∧ D u = ‖U‖ ^ 2) :
    Slice.Realized (Surface.area A) d D ∧ Slice.Dirichlet A d D := by
  apply packet_of_inclusions ha hb hn hd
  intro u
  obtain ⟨V',H',_,_,_,_,_,S',U',hk,hw,⟨C⟩,he⟩ := h u
  exact ⟨V',H',inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,S',U',hk,hw,
    ⟨C.testMap hb d u⟩,C.verticalTests,C.smoothTests,he⟩

end Families

section ExactTests

/-! We can dispense with both additional C¹ inclusions. Smooth compactly
supported data are dense in the two L² spaces in the proof in Elliptic.
Their primitives already belong to the exact C² class. -/

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem primitive_contDiff_two {f : Plane × ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (fun p : Plane × ℝ => ∫ t in (0 : ℝ)..p.2, f (p.1,t)) := by
  let k : Plane × ℝ → ℝ → ℝ := fun p t => f (p.1,t*p.2)
  have hk : ContDiff ℝ 2 (Function.uncurry k) :=
    hf.comp (contDiff_fst.fst.prodMk (contDiff_snd.mul contDiff_fst.snd))
  have hc : ContDiff ℝ 2 (fun p => ∫ t in Ioc (0 : ℝ) 1, k p t) :=
    ContDiff.parametric_integral (n := 2) (f := k) isCompact_Icc Ioc_subset_Icc_self
      (by simp [Real.volume_Ioc]) hk
  have he : (fun p : Plane × ℝ => ∫ t in (0 : ℝ)..p.2, f (p.1,t)) =
      fun p => p.2 • ∫ t in Ioc (0 : ℝ) 1, k p t := by
    funext p
    rw [← intervalIntegral.integral_of_le zero_le_one]
    dsimp only [k]
    simpa only [zero_mul,one_mul] using
      (intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1)
        (fun t => f (p.1,t)) p.2).symm
  rw [he]
  exact contDiff_snd.smul hc

omit [InnerProductSpace ℝ V] in
theorem TestMap.primitive (T : TestMap S d u) (hb : Bornology.IsBounded A)
    {f : Plane × ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ∃ ψ : Tests A d u, (Function.uncurry (S.Z (T.restrict ψ)) =ᵐ[(Surface.area A).prod height] f)
      ∧ ∀ y q, ψ.val y q = ∫ t in (0 : ℝ)..q.2, f ((q.1,y),t) := by
  let w : TestField := fun y q => ∫ t in (0 : ℝ)..q.2, f ((q.1,y),t)
  have hw : ContDiff ℝ 2 (Function.uncurry w) :=
    (primitive_contDiff_two hf).comp
      ((contDiff_snd.fst.prodMk contDiff_fst).prodMk contDiff_snd.snd)
  let a : Tests A d u := ⟨w, test_of_contDiff hb hw (by simp [w]) d u⟩
  refine ⟨a, (T.vertical a).trans ?_, fun _ _ => rfl⟩
  filter_upwards with p
  have hc : Continuous (fun t => f (p.1,t)) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  exact (hasDerivAt_height (hw.of_le (by norm_num)) p.1 p.2).unique
    (hc.integral_hasStrictDerivAt 0 p.2).hasDerivAt

omit [InnerProductSpace ℝ V] in
theorem TestMap.dense_projection (T : TestMap S d u) (ha : IsOpen A)
    (hb : Bornology.IsBounded A) (hn : A.Nonempty) : DenseRange (projection S) := by
  let _ : IsProbabilityMeasure (Surface.area A) := (Surface.normalize ha hb hn).1
  apply Dense.mono _ (Lp.dense_hasCompactSupport_contDiff (F := ℝ)
    (μ := (Surface.area A).prod height) (p := 2) (by norm_num))
  rintro z ⟨f,hz,_,hf⟩
  obtain ⟨ψ,hψ,_⟩ := T.primitive hb (f := f) (hf.of_le (by simp))
  exact ⟨T.restrict ψ,Lp.ext ((S.square_Z _).coeFn_toLp.trans (hψ.trans hz.symm))⟩

omit [InnerProductSpace ℝ V] in
theorem TestMap.vertical_slope (T : TestMap S d u) (hb : Bornology.IsBounded A)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    ∃ v : V, ∀ᵐ p ∂(Surface.area A).prod height, S.Z v p.1 p.2 = g p.2 ∧ S.D v p.1 p.2 = 0 := by
  obtain ⟨ψ,hz,hψ⟩ := T.primitive hb (f := fun p => g p.2) (hg.comp contDiff_snd)
  have h : ψ.val = fun _ q => Slab.primitive g q.2 := funext fun y => funext (hψ y)
  have hc : ContDiff ℝ 1 (Slab.primitive g) :=
    ((primitive_contDiff_two (f := fun p => g p.2) (hg.comp contDiff_snd)).of_le
      (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp
        ((contDiff_const (c := (0 : Plane))).prodMk contDiff_id)
  refine ⟨T.restrict ψ, hz.and ?_⟩
  filter_upwards [T.horizontal ψ] with p hp
  obtain ⟨hx,hy⟩ := horizontal_zero hc p
  rw [h, hx, hy, zero_pow (by decide), zero_add] at hp
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hp)

variable [InnerProductSpace ℝ H] [CompleteSpace V]

theorem TestMap.lifts (T : TestMap S d u) (ha : IsOpen A)
    (hb : Bornology.IsBounded A) (hn : A.Nonempty) (hd : 0 < d) (hk : Weighted S d u) :
    ∃ lift, Lifts S lift := by
  let μ := Surface.area A
  let _ : IsProbabilityMeasure μ := (Surface.normalize ha hb hn).1
  let P : Lp ℝ 2 height → GradientSpace μ H :=
    fun z => WithLp.toLp 2 (0, scaleHeight μ d u z)
  have hc : Continuous P := by unfold P; fun_prop
  have hcl : IsClosed (P ⁻¹' Set.range (gradient S d u)) :=
    (gradIsometry hd.le hk).isometry.isClosedEmbedding.isClosed_range.preimage hc
  have hden := Lp.dense_hasCompactSupport_contDiff (F := ℝ) (μ := height) (p := 2)
    (by norm_num)
  have hall (z : Lp ℝ 2 height) : P z ∈ Set.range (gradient S d u) := by
    refine closure_minimal ?_ hcl (hden z)
    rintro w ⟨g,hw,_,hg⟩
    obtain ⟨ψ,hψ⟩ := T.vertical_slope hb (g := g) (hg.of_le (by simp))
    exact ⟨ψ,(vertical_gradient_iff hd.le S u ψ w hw).mpr hψ⟩
  choose R hR using hall
  classical
  refine ⟨fun g => if hg : MemLp g 2 height then R hg.toLp else 0, ?_⟩
  intro g hg
  simp only [dite_eq_left hg]
  exact (vertical_gradient_iff hd.le S u _ _ hg.coeFn_toLp).mp (hR hg.toLp)

theorem TestMap.realized (T : TestMap S d u) (ha : IsOpen A)
    (hb : Bornology.IsBounded A) (hn : A.Nonempty) (hd : 0 < d)
    (hk : Weighted S d u) (hw : Weak S u U) :
    Nonempty (Realization (Surface.area A) d u U) := by
  let _ : IsProbabilityMeasure (Surface.area A) := (Surface.normalize ha hb hn).1
  obtain ⟨_,hl⟩ := T.lifts ha hb hn hd hk
  exact ⟨realization hd.le hk hw hl (T.dense_projection ha hb hn)⟩

end ExactTests

/-- Both conclusions from the exact C² tests alone in a complete energy space. -/
theorem packet {D : Body → ℝ} (ha : IsOpen A) (hb : Bornology.IsBounded A) (hn : A.Nonempty)
    (hd : 0 < d)
    (h : ∀ u : Body, ∃ (V H : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
      (_ : CompleteSpace V) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (S : Sobolev (Surface.area A) V H) (U : V),
      Weighted S d u ∧ Weak S u U ∧ Nonempty (TestMap S d u) ∧ D u = ‖U‖ ^ 2) :
    Slice.Realized (Surface.area A) d D ∧ Slice.Dirichlet A d D := by
  constructor
  · intro u
    obtain ⟨V',H',_,_,_,_,_,S',U',hk,hw,⟨T⟩,he⟩ := h u
    exact ⟨V',inferInstance,inferInstance,U',T.realized ha hb hn hd hk hw,he⟩
  · apply dirichlet ha hb hn
    intro u
    obtain ⟨V',H',_,_,_,_,_,S',U',hk,hw,t,he⟩ := h u
    exact ⟨V',H',inferInstance,inferInstance,inferInstance,inferInstance,S',U',hk,hw,t,he⟩

end Melting.Normalize
