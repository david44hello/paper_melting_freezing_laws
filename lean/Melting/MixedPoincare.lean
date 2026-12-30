-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Melting.Composite

@[expose] public section

/-!
## Section 2, mixed Friedrichs–Poincaré

We realize H¹ as the graph of the distributional gradient in the Hilbert
product of scalar and vector L². The compact embedding concerns only the
first coordinate. The second coordinate converges by construction.

The main result is `section_two`. The external analytic inputs are
`ComponentRellich` and a bounded linear `Trace` satisfying `ClassicalTrace`
(Adams–Fournier, Theorems 6.3 and 5.36 as cited in OUTSIDE_THEOREMS.md).
For the bounded open body we spell out the local connectedness property
`ConnectedNeighborhoods` used from the boundary charts. The driven
`Patch` need only have positive Hausdorff 2-measure on each component.
The proof of `component_constants` uses mollification.

`mixed_friedrichs` and `equivalent_norms` also apply with a global compact
embedding and the trace rule for componentwise constants. For the supplied
field predicate see `spatial_friedrichs_of_classical`.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open Melting.Composite

namespace Melting.MixedPoincare

section Definitions

abbrev bulk (Ω : Set Vec) : Measure Vec := volume.restrict Ω
abbrev surface (D : Set Vec) : Measure Vec := (μH[2]).restrict D
abbrev Scalar (Ω : Set Vec) := Lp ℝ 2 (bulk Ω)
abbrev Vector (Ω : Set Vec) := Lp Vec 2 (bulk Ω)
abbrev Pair (Ω : Set Vec) := WithLp 2 (Scalar Ω × Vector Ω)

/-- A scalar distributional test and a direction in three-space. -/
structure Probe (Ω : Set Vec) where
  φ : Vec → ℝ
  smooth : ContDiff ℝ (↑(⊤ : ENat)) φ
  compact : HasCompactSupport φ
  support : tsupport φ ⊆ Ω
  e : Vec

variable {Ω : Set Vec}

def Probe.derivative (p : Probe Ω) : Scalar Ω :=
  MemLp.toLp (fun x => fderiv ℝ p.φ x p.e)
    (((p.smooth.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (p.compact.fderiv_apply ℝ p.e))

def Probe.weight (p : Probe Ω) : Vector Ω :=
  MemLp.toLp (fun x => p.φ x • p.e)
    ((p.smooth.continuous.smul continuous_const).memLp_of_hasCompactSupport
      p.compact.smul_right)

/-- The weak derivative equation is the vanishing of this functional,
i.e. the integral of u ∂ₑφ + φ ⟪e, g⟫ is zero. -/
def Probe.equation (p : Probe Ω) : Pair Ω →L[ℝ] ℝ :=
  (innerSL ℝ p.derivative).comp (WithLp.fstL 2 ℝ _ _) +
  (innerSL ℝ p.weight).comp (WithLp.sndL 2 ℝ _ _)

def H1 (Ω : Set Vec) : Submodule ℝ (Pair Ω) :=
  ⨅ p : Probe Ω, LinearMap.ker p.equation.toLinearMap

def value (Ω : Set Vec) : H1 Ω →L[ℝ] Scalar Ω :=
  (WithLp.fstL 2 ℝ _ _).comp (H1 Ω).subtypeL

def grad (Ω : Set Vec) : H1 Ω →L[ℝ] Vector Ω :=
  (WithLp.sndL 2 ℝ _ _).comp (H1 Ω).subtypeL

/-- Rellich–Kondrachov for the bulk L² projection. -/
def Rellich (Ω : Set Vec) : Prop := IsCompactOperator (value Ω)

/-- Rellich–Kondrachov on each component separately. -/
def ComponentRellich (Ω : Set Vec) : Prop :=
  ∀ x ∈ Ω, Rellich (connectedComponentIn Ω x)

abbrev Component (Ω : Set Vec) :=
  {C : Set Vec // ∃ x ∈ Ω, C = connectedComponentIn Ω x}

/-- Zero extension from an open subdomain, used only for bulk L² values. -/
def extend {U : Set Vec} (hU : IsOpen U) (h : U ⊆ Ω) (f : Scalar U) : Scalar Ω :=
  MemLp.toLp (U.indicator f) (by
    rw [memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet]
    unfold bulk
    rw [Measure.restrict_restrict hU.measurableSet, inter_eq_left.mpr h]
    exact Lp.memLp f)

/-- A bounded linear trace on the full boundary, as in the L² trace theorem. -/
abbrev Trace (Ω : Set Vec) := H1 Ω →L[ℝ] Lp ℝ 2 (surface (frontier Ω))

/-- The L² trace agrees with boundary restriction for continuous representatives. -/
def ClassicalTrace (T : Trace Ω) : Prop :=
  ∀ (u : H1 Ω) (f : Vec → ℝ), ContinuousOn f (closure Ω) →
    ⇑(value Ω u) =ᵐ[bulk Ω] f → ⇑(T u) =ᵐ[surface (frontier Ω)] f

/-- A local geometric consequence of the boundary charts of a Lipschitz domain.
One connected interior neighborhood at each point of the closure suffices. -/
def ConnectedNeighborhoods (Ω : Set Vec) : Prop :=
  ∀ z ∈ closure Ω, ∃ U : Set Vec, IsOpen U ∧ z ∈ U ∧ IsPreconnected (U ∩ Ω)

/-- Almost everywhere constant on each component, with potentially different values. -/
def ConstantOnComponents (u : H1 Ω) : Prop :=
  ∀ x ∈ Ω, ∃ c : ℝ, ⇑(value Ω u) =ᵐ[bulk (connectedComponentIn Ω x)] (fun _ => c)

/-- The trace of a componentwise constant function takes the same constants
on the respective boundaries. Proved below from agreement on continuous functions. -/
def TraceConstants (T : Trace Ω) : Prop :=
  ∀ u : H1 Ω, ConstantOnComponents u → ∀ x ∈ Ω, ∀ c : ℝ,
    ⇑(value Ω u) =ᵐ[bulk (connectedComponentIn Ω x)] (fun _ => c) →
    ⇑(T u) =ᵐ[surface (frontier (connectedComponentIn Ω x))] (fun _ => c)

/-- A distribution with vanishing first derivatives is locally constant. -/
def ComponentConstants (Ω : Set Vec) : Prop :=
  ∀ u : H1 Ω, grad Ω u = 0 → ConstantOnComponents u

/-- Only the size of the intersection with each component boundary is needed. -/
structure Patch (Ω : Set Vec) where
  D : Set Vec
  boundary : D ⊆ frontier Ω
  positive : ∀ x ∈ Ω, 0 < (μH[2]) (D ∩ frontier (connectedComponentIn Ω x))

/-- The zero-trace subspace on the driven patch. -/
def V (T : Trace Ω) (P : Patch Ω) : Submodule ℝ (H1 Ω) where
  carrier := {u | ⇑(T u) =ᵐ[surface P.D] 0}
  zero_mem' := by
    rw [mem_ofPred_eq, map_zero]
    exact ae_restrict_of_ae_restrict_of_subset P.boundary (Lp.coeFn_zero _ _ _)
  add_mem' := by
    intro u v hu hv
    rw [mem_ofPred_eq, map_add]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset P.boundary (Lp.coeFn_add (T u) (T v)),
      hu, hv] with x hx hx₁ hx₂
    simpa only [Pi.add_apply, hx₁, hx₂, Pi.zero_apply, add_zero] using hx
  smul_mem' := by
    intro a u hu
    rw [mem_ofPred_eq, map_smul]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset P.boundary (Lp.coeFn_smul a (T u)),
      hu] with x hx hx₁
    simpa only [Pi.smul_apply, hx₁, Pi.zero_apply, smul_zero] using hx

/-- The gradient restricted to the mixed test subspace. -/
def testGradient (T : Trace Ω) (P : Patch Ω) : V T P →L[ℝ] Vector Ω :=
  (grad Ω).comp (V T P).subtypeL

/-- A supplied pair of representatives belongs to the mixed Sobolev test space. -/
def Test (T : Trace Ω) (P : Patch Ω) (v : Composite.Field Vec) : Prop :=
  ∃ u : H1 Ω, u ∈ V T P ∧ v.val =ᵐ[bulk Ω] ⇑(value Ω u) ∧ v.grad =ᵐ[bulk Ω] ⇑(grad Ω u)

/-- A fixed approximate identity with ratio two between the radii. -/
def bump (n : ℕ) : ContDiffBump (0 : Vec) :=
  ⟨(1 / ((n : ℝ) + 1)) / 2, 1 / ((n : ℝ) + 1), by positivity,
    half_lt_self (by positivity)⟩

open scoped Convolution in
/-- Convolve the zero extension. Only balls contained in Ω will be differentiated. -/
def regularize (u : H1 Ω) (b : ContDiffBump (0 : Vec)) : Vec → ℝ :=
  Ω.indicator (value Ω u) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip] b.normed volume

end Definitions

variable {Ω : Set Vec} {T : Trace Ω} {P : Patch Ω}

theorem mem_H1 (z : Pair Ω) : z ∈ H1 Ω ↔ ∀ p : Probe Ω, p.equation z = 0 := by
  simp only [H1, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]

theorem isClosed_H1 (Ω : Set Vec) : IsClosed (H1 Ω : Set (Pair Ω)) := by
  have h : (H1 Ω : Set (Pair Ω)) = ⋂ p : Probe Ω, {z | p.equation z = 0} := by
    ext z
    simp only [SetLike.mem_coe, mem_H1, mem_iInter, mem_ofPred_eq]
  rw [h]
  exact isClosed_iInter fun p => isClosed_eq p.equation.continuous continuous_const

theorem norm_sq (u : H1 Ω) : ‖u‖ ^ 2 = ‖value Ω u‖ ^ 2 + ‖grad Ω u‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 u.val

/-- Strong H¹ convergence preserves the zero trace. Pass to an a.e. convergent
subsequence of traces, then use the countable intersection of full-measure sets. -/
theorem isClosed_V (T : Trace Ω) (P : Patch Ω) : IsClosed (V T P : Set (H1 Ω)) := by
  refine isSeqClosed_iff_isClosed.mp ?_
  intro u v hu huv
  have ht : Tendsto (fun n => T (u n)) atTop (𝓝 (T v)) := (T.continuous.tendsto v).comp huv
  obtain ⟨k, -, hk⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hz : ∀ᵐ x ∂surface P.D, ∀ n, T (u (k n)) x = 0 :=
    ae_all_iff.mpr fun n => hu (k n)
  change ⇑(T v) =ᵐ[surface P.D] 0
  filter_upwards [ae_restrict_of_ae_restrict_of_subset P.boundary hk, hz] with x hx hx₀
  exact tendsto_nhds_unique hx (tendsto_const_nhds.congr (fun n => (hx₀ n).symm))

section Distributions

open Metric
open scoped Convolution

/-- Expand the L² pairings back into the distributional test equation. -/
theorem Probe.equation_eq (p : Probe Ω) (z : Pair Ω) {f : Vec → ℝ} {g : Vec → Vec}
    (hf : ⇑z.fst =ᵐ[bulk Ω] f) (hg : ⇑z.snd =ᵐ[bulk Ω] g) :
    p.equation z = (∫ y in Ω, f y * fderiv ℝ p.φ y p.e) +
      ∫ y in Ω, ⟪g y, p.e⟫ * p.φ y := by
  change ⟪p.derivative, z.fst⟫ + ⟪p.weight, z.snd⟫ = _
  rw [L2.inner_def, L2.inner_def]
  congr 1
  · have hd : ⇑p.derivative =ᵐ[bulk Ω] (fun y => fderiv ℝ p.φ y p.e) := MemLp.coeFn_toLp _
    apply integral_congr_ae
    filter_upwards [hf, hd] with y hy hy'
    rw [Real.inner_apply, hy, hy', mul_comm]
  · have hw : ⇑p.weight =ᵐ[bulk Ω] (fun y => p.φ y • p.e) := MemLp.coeFn_toLp _
    apply integral_congr_ae
    filter_upwards [hg, hw] with y hy hy'
    rw [hy, hy', real_inner_smul_left, real_inner_comm, mul_comm]

theorem integral_derivative_zero (u : H1 Ω) (hg : grad Ω u = 0) (p : Probe Ω) :
    (∫ y in Ω, value Ω u y * fderiv ℝ p.φ y p.e) = 0 := by
  have hz : ⇑u.val.snd =ᵐ[bulk Ω] (0 : Vec → Vec) := by
    change ⇑(grad Ω u) =ᵐ[bulk Ω] _
    rw [hg]
    exact Lp.coeFn_zero _ _ _
  have h := (mem_H1 u.val).mp u.property p
  rw [p.equation_eq u.val (f := value Ω u) EventuallyEq.rfl hz] at h
  simpa using h

/-- Uniqueness of the weak gradient. The value projection really is an embedding
of vector spaces. Its compactness as an operator is the Rellich input. -/
theorem value_injective (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    Function.Injective (value Ω) := by
  have : IsFiniteMeasure (bulk Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have uniq : ∀ u : H1 Ω, value Ω u = 0 → grad Ω u = 0 := by
    intro u hz
    have hi : IntegrableOn (grad Ω u) Ω := (Lp.memLp (grad Ω u)).integrable (by norm_num)
    refine Lp.ext (EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm)
    apply (ae_restrict_iff' ho.measurableSet).mpr
    refine ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrableOn ?_
    intro φ hφ hc hs
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) ?_]
    · have hi' : Integrable (fun x => φ x • grad Ω u x) (bulk Ω) :=
        Integrable.smul_of_top_right hi (hφ.continuous.memLp_of_hasCompactSupport hc)
      apply integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _ hi'
      intro e
      let p : Probe Ω := ⟨φ, hφ, hc, hs, e⟩
      have hv : ⇑u.val.fst =ᵐ[bulk Ω] (0 : Vec → ℝ) := by
        change ⇑(value Ω u) =ᵐ[bulk Ω] _
        rw [hz]
        exact Lp.coeFn_zero _ _ _
      have he := (mem_H1 _).mp u.property p
      rw [p.equation_eq u.val hv (g := grad Ω u) EventuallyEq.rfl] at he
      simp only [Pi.zero_apply, zero_mul, integral_zero, zero_add] at he
      refine Eq.trans (integral_congr_ae ?_) he
      filter_upwards with y
      rw [real_inner_smul_right, real_inner_comm, mul_comm]
    · intro y hy
      rw [show φ y = 0 from image_eq_zero_of_notMem_tsupport fun h => hy (hs h), zero_smul]
  intro u v huv
  have hval : value Ω (u - v) = 0 := by rw [map_sub, huv, sub_self]
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sq, uniq _ hval, hval]
  simp

theorem extension_integrable (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (u : H1 Ω) :
    Integrable (Ω.indicator (value Ω u)) volume := by
  have : IsFiniteMeasure (bulk Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  exact (integrable_indicator_iff ho.measurableSet).mpr
    ((Lp.memLp (value Ω u)).integrable (by norm_num))

/-- Test against the reflected, translated mollifier. The direction -e cancels
the sign from the reflection. -/
theorem regularize_deriv (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (u : H1 Ω)
    (hg : grad Ω u = 0) (b : ContDiffBump (0 : Vec)) {x : Vec}
    (hx : closedBall x b.rOut ⊆ Ω) : HasFDerivAt (regularize u b) (0 : Vec →L[ℝ] ℝ) x := by
  let φ : Vec → ℝ := fun y => b.normed volume (x - y)
  have hs : tsupport φ ⊆ closedBall x b.rOut := by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    have hxy : x - y ∈ Function.support (b.normed volume) := hy
    rw [b.support_normed_eq, mem_ball, dist_zero_right] at hxy
    rw [mem_closedBall, dist_eq_norm_sub']
    exact hxy.le
  have hc : HasCompactSupport φ :=
    (isCompact_closedBall x b.rOut).of_isClosed_subset (isClosed_tsupport _) hs
  have hd : ContDiff ℝ (↑(⊤ : ENat)) φ :=
    b.contDiff_normed.comp (contDiff_const.sub contDiff_id)
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have hi := (extension_integrable ho hb u).locallyIntegrable
  have hb' : HasCompactSupport (b.normed volume) := b.hasCompactSupport_normed
  have h1 : ContDiff ℝ 1 (b.normed volume) := b.contDiff_normed
  have h := hb'.hasFDerivAt_convolution_right L hi h1 x
  suffices he : (Ω.indicator (value Ω u) ⋆[L.precompR Vec] fderiv ℝ (b.normed volume)) x = 0 by
    rw [he] at h
    exact h
  apply ContinuousLinearMap.ext
  intro e
  rw [convolution_precompR_apply L hi (hb'.fderiv ℝ) (h1.continuous_fderiv (by simp))]
  change (∫ y, fderiv ℝ (b.normed volume) (x - y) e * Ω.indicator (value Ω u) y) = 0
  let p : Probe Ω := ⟨φ, hd, hc, hs.trans hx, -e⟩
  rw [← integral_derivative_zero u hg p, ← integral_indicator ho.measurableSet]
  apply integral_congr_ae
  filter_upwards with y
  have hdφ : fderiv ℝ φ y (-e) = fderiv ℝ (b.normed volume) (x - y) e := by
    have hsub := (hasFDerivAt_const (𝕜 := ℝ) x y).sub (hasFDerivAt_id y)
    have hdiff : DifferentiableAt ℝ (b.normed volume) (x - y) :=
      h1.differentiable (by simp) _
    have hcomp := (hdiff.hasFDerivAt.comp y hsub).fderiv
    change fderiv ℝ φ y = _ at hcomp
    rw [hcomp]
    simp
  rw [indicator_mul_left, mul_comm]
  exact congrArg (fun r => Ω.indicator (value Ω u) y * r) hdφ.symm

theorem bump_small : Tendsto (fun n => (bump n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- The mollifications at any two points in a component eventually agree.
First compare nearby points in a ball, then use preconnectedness. -/
theorem regularize_eventually_eq (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (u : H1 Ω)
    (hg : grad Ω u = 0) {s : Set Vec} (hs : IsPreconnected s) (hsΩ : s ⊆ Ω)
    {x y : Vec} (hx : x ∈ s) (hy : y ∈ s) :
    (fun n => regularize u (bump n) x) =ᶠ[atTop] (fun n => regularize u (bump n) y) := by
  refine hs.induction₂ (fun a b => (fun n => regularize u (bump n) a) =ᶠ[atTop]
    (fun n => regularize u (bump n) b)) ?_ (fun _ _ _ _ _ _ h h' => h.trans h')
    (fun _ _ _ _ h => h.symm) hx hy
  intro a ha
  obtain ⟨r, hr, hball⟩ := isOpen_iff.mp ho a (hsΩ ha)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a (half_pos hr))] with b hb'
  filter_upwards [bump_small.eventually (gt_mem_nhds (half_pos hr))] with n hn
  have hder : ∀ z ∈ ball a (r / 2),
      HasFDerivAt (regularize u (bump n)) (0 : Vec →L[ℝ] ℝ) z := by
    intro z hz
    apply regularize_deriv ho hb u hg
    apply Subset.trans _ hball
    exact closedBall_subset_ball' (by linarith [mem_ball.mp hz])
  exact isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℝ) (convex_ball a _).isPreconnected
    (fun z hz => (hder z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hder z hz).fderiv) (mem_ball_self (half_pos hr)) hb'

/-- The componentwise constant lemma follows from the weak derivative equations
and Mathlib's a.e. convergence theorem for normalized bump convolutions. -/
theorem component_constants (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    ComponentConstants Ω := by
  intro u hg x hx
  let s := connectedComponentIn Ω x
  have hs : IsOpen s := ho.connectedComponentIn
  have hsΩ : s ⊆ Ω := connectedComponentIn_subset _ _
  have hpos : 0 < volume s := hs.measure_pos volume ⟨x, mem_connectedComponentIn hx⟩
  have : NeBot (ae (bulk s)) := ae_restrict_neBot.mpr hpos.ne'
  have hratio : ∀ᶠ n in atTop, (bump n).rOut ≤ 2 * (bump n).rIn :=
    Eventually.of_forall fun n => le_of_eq (by dsimp [bump]; ring)
  have hlim := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    bump_small hratio (extension_integrable ho hb u).locallyIntegrable
  have hgood : ∀ᵐ y ∂bulk s, y ∈ s ∧
      Tendsto (fun n => regularize u (bump n) y) atTop (𝓝 (value Ω u y)) := by
    filter_upwards [ae_restrict_mem hs.measurableSet, ae_restrict_of_ae hlim] with y hy h
    rw [indicator_of_mem (hsΩ hy)] at h
    refine ⟨hy, ?_⟩
    simpa only [regularize, convolution_flip] using h
  obtain ⟨y, hy, hlimy⟩ := hgood.exists
  refine ⟨value Ω u y, ?_⟩
  filter_upwards [hgood] with z hz
  have he := regularize_eventually_eq ho hb u hg isPreconnected_connectedComponentIn hsΩ hz.1 hy
  exact tendsto_nhds_unique (hz.2.congr' he) hlimy

end Distributions

section Components

theorem ae_of_ae_on_components (ho : IsOpen Ω) {p : Vec → Prop}
    (h : ∀ x ∈ Ω, ∀ᵐ y ∂bulk (connectedComponentIn Ω x), p y) : ∀ᵐ y ∂bulk Ω, p y := by
  obtain ⟨s, hs, hsΩ, hcov⟩ := (HereditarilyLindelofSpace.isLindelof Ω).elim_nhds_subcover
    (connectedComponentIn Ω) fun x hx => connectedComponentIn_mem_nhds (ho.mem_nhds hx)
  apply ae_restrict_of_ae_restrict_of_subset hcov
  exact (ae_restrict_biUnion_iff _ hs _).mpr fun x hx => h x (hsΩ x hx)

theorem near_component (hn : ConnectedNeighborhoods Ω) {z : Vec} (hz : z ∈ closure Ω) :
    ∃ U : Set Vec, IsOpen U ∧ z ∈ U ∧ ∃ x ∈ Ω, U ∩ Ω ⊆ connectedComponentIn Ω x := by
  obtain ⟨U, hU, hzU, hp⟩ := hn z hz
  obtain ⟨x, hx⟩ := mem_closure_iff_nhds.mp hz U (hU.mem_nhds hzU)
  exact ⟨U, hU, hzU, x, hx.2, hp.subset_connectedComponentIn hx inter_subset_right⟩

theorem component_frontier_subset (ho : IsOpen Ω) (x : Vec) :
    frontier (connectedComponentIn Ω x) ⊆ frontier Ω := by
  intro z hz
  refine ⟨closure_mono (connectedComponentIn_subset _ _) hz.1, ?_⟩
  intro h
  have hzΩ : z ∈ Ω := interior_subset h
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.mp hz.1 (connectedComponentIn Ω z)
    (connectedComponentIn_mem_nhds (ho.mem_nhds hzΩ))
  have he : connectedComponentIn Ω x = connectedComponentIn Ω z :=
    (connectedComponentIn_eq hy').trans (connectedComponentIn_eq hy).symm
  apply hz.2
  rw [he, ho.connectedComponentIn.interior_eq]
  exact mem_connectedComponentIn hzΩ

/-- A componentwise constant value has a continuous representative on the
closure. Two possible local values at a point agree on a nonempty open set. -/
theorem continuous_representative (ho : IsOpen Ω) (hn : ConnectedNeighborhoods Ω)
    {u : H1 Ω} (hu : ConstantOnComponents u) :
    ∃ f : Vec → ℝ, ContinuousOn f (closure Ω) ∧ ⇑(value Ω u) =ᵐ[bulk Ω] f ∧
      ∀ x ∈ Ω, ∀ c : ℝ, ⇑(value Ω u) =ᵐ[bulk (connectedComponentIn Ω x)] (fun _ => c) →
        ∀ z ∈ closure (connectedComponentIn Ω x), f z = c := by
  have localValue : ∀ z : Vec, ∃ c : ℝ, z ∈ closure Ω →
      ∃ U : Set Vec, IsOpen U ∧ z ∈ U ∧ ⇑(value Ω u) =ᵐ[bulk (U ∩ Ω)] (fun _ => c) := by
    intro z
    by_cases hz : z ∈ closure Ω
    · obtain ⟨U, hU, hzU, x, hx, hsub⟩ := near_component hn hz
      obtain ⟨c, hc⟩ := hu x hx
      exact ⟨c, fun _ => ⟨U, hU, hzU, ae_restrict_of_ae_restrict_of_subset hsub hc⟩⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  choose f hf using localValue
  have hfc : ∀ x ∈ Ω, ∀ c : ℝ, ⇑(value Ω u) =ᵐ[bulk (connectedComponentIn Ω x)] (fun _ => c) →
      ∀ z ∈ closure (connectedComponentIn Ω x), f z = c := by
    intro x _ c hc z hz
    obtain ⟨U, hU, hzU, he⟩ := hf z (closure_mono (connectedComponentIn_subset _ _) hz)
    let W := U ∩ connectedComponentIn Ω x
    have hW : IsOpen W := hU.inter ho.connectedComponentIn
    have hne : W.Nonempty := mem_closure_iff_nhds.mp hz U (hU.mem_nhds hzU)
    have : NeBot (ae (bulk W)) := ae_restrict_neBot.mpr (hW.measure_ne_zero volume hne)
    have hfg : ∀ᵐ _ ∂bulk W, f z = c := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (show W ⊆ U ∩ Ω from fun _ h => ⟨h.1, connectedComponentIn_subset _ _ h.2⟩) he,
        ae_restrict_of_ae_restrict_of_subset inter_subset_right hc] with y hy hy'
      exact hy.symm.trans hy'
    exact hfg.exists.choose_spec
  refine ⟨f, ?_, ?_, hfc⟩
  · intro z hz
    obtain ⟨U, hU, hzU, x, hx, hsub⟩ := near_component hn hz
    obtain ⟨c, hc⟩ := hu x hx
    refine (continuousWithinAt_const (b := c)).congr_of_eventuallyEq_of_mem ?_ hz
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hzU),
      self_mem_nhdsWithin] with t ht ht'
    exact hfc x hx c hc t (closure_mono hsub (hU.inter_closure ⟨ht, ht'⟩))
  · apply ae_of_ae_on_components ho
    intro x hx
    obtain ⟨c, hc⟩ := hu x hx
    filter_upwards [hc, ae_restrict_mem ho.connectedComponentIn.measurableSet] with y hy hy'
    exact hy.trans (hfc x hx c hc y (subset_closure hy')).symm

theorem trace_constants (ho : IsOpen Ω) (hn : ConnectedNeighborhoods Ω)
    (hT : ClassicalTrace T) : TraceConstants T := by
  intro u hu x hx c hc
  obtain ⟨f, hf, he, hfc⟩ := continuous_representative ho hn hu
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (component_frontier_subset ho x)
    (hT u f hf he), ae_restrict_mem isClosed_frontier.measurableSet] with z hz hz'
  exact hz.trans (hfc x hx c hc z hz'.1)

end Components

/-- The two a.e. trace identities meet on a set of positive surface measure. -/
theorem constant_eq_zero (hT : TraceConstants T) {u : H1 Ω} (hu : u ∈ V T P)
    (hconst : ConstantOnComponents u)
    {x : Vec} (hx : x ∈ Ω) {c : ℝ}
    (hc : ⇑(value Ω u) =ᵐ[bulk (connectedComponentIn Ω x)] (fun _ => c)) : c = 0 := by
  have ht := hT u hconst x hx c hc
  have hz : ⇑(T u) =ᵐ[surface P.D] 0 := hu
  let S := P.D ∩ frontier (connectedComponentIn Ω x)
  have : NeBot (ae (surface S)) := ae_restrict_neBot.mpr (P.positive x hx).ne'
  have he : ∀ᵐ _ ∂surface S, c = 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right ht,
      ae_restrict_of_ae_restrict_of_subset inter_subset_left hz] with y hy hy'
    exact hy.symm.trans hy'
  exact he.exists.choose_spec

/-- Vanishing on all components gives vanishing almost everywhere on Ω.
The countable subcover avoids an uncountable union of exceptional sets. -/
theorem value_zero (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hT : TraceConstants T)
    {u : H1 Ω} (hu : u ∈ V T P) (hg : grad Ω u = 0) : value Ω u = 0 := by
  refine Lp.ext (EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm)
  apply ae_of_ae_on_components ho
  intro x hx
  have hconst := component_constants ho hb u hg
  obtain ⟨c, hc⟩ := hconst x hx
  rw [constant_eq_zero hT hu hconst hx hc] at hc
  exact hc

/-- Compactness is used only for the values. A converging sequence of gradients
then gives strong H¹ convergence along the very same subsequence. -/
theorem strong_subsequence (hR : Rellich Ω) (u : ℕ → H1 Ω)
    {B : ℝ} (hb : ∀ᶠ n in atTop, ‖u n‖ ≤ B) {g : Vector Ω} (hg : Tendsto (fun n => grad Ω (u n)) atTop (𝓝 g)) :
    ∃ v : H1 Ω, grad Ω v = g ∧ ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (u ∘ k) atTop (𝓝 v) := by
  obtain ⟨K, hK, sub⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f := (value Ω).toLinearMap) hR B
  have hmem : ∀ᶠ n in atTop, value Ω (u n) ∈ K := by
    filter_upwards [hb] with n hn
    exact sub ⟨u n, Metric.mem_closedBall.mpr (by simpa using hn), rfl⟩
  obtain ⟨f, -, k, hk, hf⟩ := hK.tendsto_subseq' hmem.frequently
  let z : Pair Ω := WithLp.toLp 2 (f, g)
  have hz : Tendsto (fun n => (u (k n)).val) atTop (𝓝 z) :=
    ((WithLp.prod_continuous_toLp 2 (Scalar Ω) (Vector Ω)).tendsto (f, g)).comp
      (hf.prodMk_nhds (hg.comp hk.tendsto_atTop))
  have hz' : z ∈ H1 Ω := (isClosed_H1 Ω).mem_of_tendsto hz
    (Eventually.of_forall fun n => (u (k n)).property)
  exact ⟨⟨z, hz'⟩, rfl, k, hk, tendsto_subtype_rng.mpr hz⟩

/-- The normalized sequence in the manuscript cannot exist. -/
theorem no_normalized_sequence (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hR : Rellich Ω)
    (hT : TraceConstants T) (u : ℕ → H1 Ω) (hu : ∀ n, u n ∈ V T P)
    (hone : ∀ n, ‖value Ω (u n)‖ = 1)
    (hg : Tendsto (fun n => ‖grad Ω (u n)‖) atTop (𝓝 0)) : False := by
  have hbound : ∀ᶠ n in atTop, ‖u n‖ ≤ 2 := by
    filter_upwards [hg.eventually (gt_mem_nhds zero_lt_one)] with n hn
    have hsq := norm_sq (u n)
    rw [hone n] at hsq
    nlinarith [sq_le_sq₀ (norm_nonneg (grad Ω (u n))) zero_le_one |>.mpr hn.le]
  obtain ⟨v, hv, k, -, hlim⟩ := strong_subsequence hR u hbound
    (g := 0) (tendsto_zero_iff_norm_tendsto_zero.mpr hg)
  have hvV : v ∈ V T P := (isClosed_V T P).mem_of_tendsto hlim
    (Eventually.of_forall fun n => hu (k n))
  have hz := value_zero ho hb hT hvV hv
  have hnorm : ‖value Ω v‖ = 1 := tendsto_nhds_unique
    (((value Ω).continuous.tendsto v).comp hlim).norm
    (tendsto_const_nhds.congr (fun n => (hone (k n)).symm))
  simp [hz] at hnorm

/-- Failure at a given constant produces a unit-L² test with small gradient. -/
theorem normalize {u : H1 Ω} (hu : u ∈ V T P) {C : ℝ} (hC : 0 < C)
    (h : C * ‖grad Ω u‖ < ‖value Ω u‖) :
    ∃ v ∈ V T P, ‖value Ω v‖ = 1 ∧ ‖grad Ω v‖ < 1 / C := by
  have hp := lt_of_le_of_lt (mul_nonneg hC.le (norm_nonneg _)) h
  refine ⟨‖value Ω u‖⁻¹ • u, (V T P).smul_mem _ hu, ?_, ?_⟩
  · rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  · rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      inv_mul_eq_div, div_lt_div_iff₀ hp hC, one_mul, mul_comm]
    exact h

/-- Section 2, the mixed Friedrichs–Poincaré inequality. -/
theorem mixed_friedrichs (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hR : Rellich Ω)
    (hT : TraceConstants T) (P : Patch Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ V T P, ‖value Ω u‖ ≤ C * ‖grad Ω u‖ := by
  by_contra! h
  have bad : ∀ n : ℕ, ∃ u ∈ V T P, ‖value Ω u‖ = 1 ∧ ‖grad Ω u‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    have hn : 0 < (n : ℝ) + 1 := by positivity
    obtain ⟨u, hu, hlt⟩ := h _ hn
    exact normalize hu hn hlt
  choose u hu hone hsmall using bad
  exact no_normalized_sequence ho hb hR hT u hu hone
    (squeeze_zero (fun n => norm_nonneg _) (fun n => (hsmall n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)

/-- The H¹ norm and the L² norm of the gradient bound each other on V. -/
theorem equivalent_norms (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hR : Rellich Ω)
    (hT : TraceConstants T) (P : Patch Ω) :
    ∃ B : ℝ, 0 < B ∧ ∀ u ∈ V T P, ‖grad Ω u‖ ≤ ‖u‖ ∧ ‖u‖ ≤ B * ‖grad Ω u‖ := by
  obtain ⟨C, hpos, hC'⟩ := mixed_friedrichs ho hb hR hT P
  refine ⟨C + 1, by positivity, fun u hu => ⟨?_, ?_⟩⟩
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  calc
    ‖u‖ ≤ ‖value Ω u‖ + ‖grad Ω u‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp
      rw [norm_sq]
      nlinarith [mul_nonneg (norm_nonneg (value Ω u)) (norm_nonneg (grad Ω u))]
    _ ≤ (C + 1) * ‖grad Ω u‖ := by rw [add_mul, one_mul]; exact add_le_add_left (hC' _ hu) _

section Representatives

variable {v : Composite.Field Vec}

theorem Test.val_L2 (hv : Test T P v) : MemLp v.val 2 (bulk Ω) := by
  obtain ⟨u, -, h, -⟩ := hv
  exact (Lp.memLp (value Ω u)).ae_eq h.symm

theorem Test.grad_L2 (hv : Test T P v) : MemLp v.grad 2 (bulk Ω) := by
  obtain ⟨u, -, -, h⟩ := hv
  exact (Lp.memLp (grad Ω u)).ae_eq h.symm

/-- Quantitative inequality for representatives, with a single constant for all tests. -/
theorem mixed_friedrichs_fields (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hR : Rellich Ω)
    (hT : TraceConstants T) (P : Patch Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ v, Test T P v →
      (eLpNorm v.val 2 (bulk Ω)).toReal ≤ C * (eLpNorm v.grad 2 (bulk Ω)).toReal := by
  obtain ⟨C, hp, h⟩ := mixed_friedrichs ho hb hR hT P
  refine ⟨C, hp, ?_⟩
  rintro v ⟨u, hu, hf, hg⟩
  rw [eLpNorm_congr_ae hf, eLpNorm_congr_ae hg, ← Lp.norm_def, ← Lp.norm_def]
  exact h u hu

/-- For the zero-gradient implication one can dispense with compactness. -/
theorem Test.friedrichs (hv : Test T P v) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hT : TraceConstants T) (hz : v.grad =ᵐ[bulk Ω] 0) : v.val =ᵐ[bulk Ω] 0 := by
  obtain ⟨u, hu, hf, hg⟩ := hv
  have he : grad Ω u = 0 := Lp.ext (hg.symm.trans (hz.trans (Lp.coeFn_zero _ _ _).symm))
  rw [value_zero ho hb hT hu he] at hf
  exact hf.trans (Lp.coeFn_zero _ _ _)

/-- Exactly the field required by Melting.Composite.Spatial.friedrichs.
The supplied test predicate may be any subspace of the mixed tests. -/
theorem spatial_friedrichs (M : Model Vec) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hT : TraceConstants T) (P : Patch Ω) (tests : ∀ v, M.V v → Test T P v) :
    ∀ v, M.V v → v.grad =ᵐ[volume.restrict Ω] 0 → v.val =ᵐ[volume.restrict Ω] 0 :=
  fun v hv => (tests v hv).friedrichs ho hb hT

end Representatives

section Smooth

/-- A smooth function of compact support gives an actual member of the
weak-gradient graph, by integration by parts in three dimensions. -/
theorem smooth_H1 (Ω : Set Vec) {f : Vec → ℝ} (hf : ContDiff ℝ (↑(⊤ : ENat)) f)
    (hc : HasCompactSupport f) :
    ∃ u : H1 Ω, ⇑(value Ω u) =ᵐ[bulk Ω] f ∧ ⇑(grad Ω u) =ᵐ[bulk Ω] gradient f := by
  have hdf : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hgrad : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ Vec).symm.continuous.comp hdf
  have hgc : HasCompactSupport (gradient f) :=
    (hc.fderiv ℝ).comp_left (map_zero (InnerProductSpace.toDual ℝ Vec).symm)
  have hv : MemLp f 2 (bulk Ω) := hf.continuous.memLp_of_hasCompactSupport hc
  have hg : MemLp (gradient f) 2 (bulk Ω) := hgrad.memLp_of_hasCompactSupport hgc
  let z : Pair Ω := WithLp.toLp 2 (hv.toLp f, hg.toLp (gradient f))
  suffices hz : z ∈ H1 Ω from ⟨⟨z, hz⟩, hv.coeFn_toLp, hg.coeFn_toLp⟩
  refine (mem_H1 _).mpr fun p => ?_
  rw [p.equation_eq z hv.coeFn_toLp hg.coeFn_toLp]
  simp only [inner_gradient_left]
  have hdφ := (p.smooth.continuous_fderiv (by simp)).clm_apply (continuous_const (y := p.e))
  have hdf' := hdf.clm_apply (continuous_const (y := p.e))
  have h₁ : Integrable (fun x => fderiv ℝ f x p.e * p.φ x) volume :=
    (hdf'.mul p.smooth.continuous).integrable_of_hasCompactSupport p.compact.mul_left
  have h₂ : Integrable (fun x => f x * fderiv ℝ p.φ x p.e) volume :=
    (hf.continuous.mul hdφ).integrable_of_hasCompactSupport hc.mul_right
  have h₃ : Integrable (fun x => f x * p.φ x) volume :=
    (hf.continuous.mul p.smooth.continuous).integrable_of_hasCompactSupport hc.mul_right
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (f := fun x => f x * fderiv ℝ p.φ x p.e)
        (fun x hx => mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
          (f := fun y => fderiv ℝ p.φ y p.e) fun h => hx (p.support (tsupport_fderiv_apply_subset ℝ p.e h)))),
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (f := fun x => fderiv ℝ f x p.e * p.φ x)
        (fun x hx => mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
          fun h => hx (p.support h))),
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h₁ h₂ h₃
        (fun x _ => hf.differentiable (by simp) x) (fun x _ => p.smooth.differentiable (by simp) x),
      neg_add_cancel]

/-- In particular all smooth tests supported in the interior have zero trace. -/
theorem smooth_test (ho : IsOpen Ω) (hT : ClassicalTrace T) (P : Patch Ω)
    (f : Vec → ℝ) (hf : ContDiff ℝ (↑(⊤ : ENat)) f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ω) :
    Test T P ⟨f, gradient f⟩ := by
  obtain ⟨u, hu, hg⟩ := smooth_H1 Ω hf hc
  refine ⟨u, ?_, hu.symm, hg.symm⟩
  change ⇑(T u) =ᵐ[surface P.D] 0
  apply ae_restrict_of_ae_restrict_of_subset P.boundary
  filter_upwards [hT u f hf.continuous.continuousOn hu, ae_restrict_mem isClosed_frontier.measurableSet]
    with x hx hx'
  exact hx.trans (image_eq_zero_of_notMem_tsupport fun h =>
    Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho) hx' (hs h))

/-- Nontriviality on every nonempty open body. A smooth bump lies in V
and is positive throughout a ball of positive volume. -/
theorem exists_nonzero_test (ho : IsOpen Ω) (hne : Ω.Nonempty) (hT : ClassicalTrace T)
    (P : Patch Ω) :
    ∃ v : Composite.Field Vec, Test T P v ∧ ¬ v.val =ᵐ[bulk Ω] 0 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho x hx
  let b : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hs : tsupport (⇑b) ⊆ Ω := by
    rw [b.tsupport_eq]
    exact (Metric.closedBall_subset_ball (half_lt_self hr)).trans hsub
  refine ⟨⟨b, gradient (⇑b)⟩, smooth_test ho hT P b b.contDiff b.hasCompactSupport hs, ?_⟩
  intro hz
  have hpos : 0 < volume (Metric.ball x b.rOut) := Metric.isOpen_ball.measure_pos volume ⟨x, Metric.mem_ball_self b.rOut_pos⟩
  have : NeBot (ae (bulk (Metric.ball x b.rOut))) := ae_restrict_neBot.mpr hpos.ne'
  have hzero : ⇑b =ᵐ[bulk (Metric.ball x b.rOut)] 0 :=
    ae_restrict_of_ae_restrict_of_subset ((Metric.ball_subset_ball (half_lt_self hr).le).trans hsub) hz
  obtain ⟨y, hy, hy'⟩ := (hzero.and (ae_restrict_mem Metric.isOpen_ball.measurableSet)).exists
  exact (b.pos_of_mem_ball hy').ne' hy

/-- The same test space supplies the separation hypothesis of Spatial. -/
theorem separates (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hT : ClassicalTrace T) (P : Patch Ω) (f : Vec → ℝ) (hf : MemLp f 2 (bulk Ω))
    (hz : ∀ v, Test T P v → (∫ x in Ω, f x * v.val x) = 0) : f =ᵐ[bulk Ω] 0 :=
  Composite.separates_on_open ho hb (smooth_test ho hT P) f hf hz

end Smooth

section ComponentCompactness

/-- Connected interior neighborhoods cover the compact closure. A finite
subcover meets every component, and each member meets only one component. -/
theorem finite_components (hb : Bornology.IsBounded Ω) (hn : ConnectedNeighborhoods Ω) :
    Finite (Component Ω) := by
  choose U hU hmem x hx hsub using fun z : closure Ω => near_component hn z.property
  obtain ⟨t, ht⟩ := hb.isCompact_closure.elim_finite_subcover U hU
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hmem _⟩)
  let c : t → Component Ω := fun i =>
    ⟨connectedComponentIn Ω (x i.val), x i.val, hx i.val, rfl⟩
  refine Finite.of_surjective c ?_
  rintro ⟨C, y, hy, rfl⟩
  obtain ⟨i, hit, hi⟩ := mem_iUnion₂.mp (ht (subset_closure hy))
  exact ⟨⟨i, hit⟩, Subtype.ext (connectedComponentIn_eq (hsub i ⟨hi, hy⟩))⟩

theorem extend_isometry {U : Set Vec} (hU : IsOpen U) (h : U ⊆ Ω) :
    Isometry (extend hU h) := by
  intro f g
  have he : (U.indicator f - U.indicator g) = U.indicator (⇑f - ⇑g) := by
    ext y
    by_cases hy : y ∈ U <;> simp [hy]
  unfold extend
  rw [Lp.edist_toLp_toLp, he, eLpNorm_indicator_eq_eLpNorm_restrict
      hU.measurableSet.nullMeasurableSet, Lp.edist_def]
  unfold bulk
  rw [Measure.restrict_restrict hU.measurableSet, inter_eq_left.mpr h]

/-- Restriction of a weak-gradient pair to a smaller open set is contractive. -/
theorem restrict_H1 {U : Set Vec} (hU : IsOpen U) (h : U ⊆ Ω) (u : H1 Ω) :
    ∃ v : H1 U, ‖v‖ ≤ ‖u‖ ∧ ⇑(value U v) =ᵐ[bulk U] ⇑(value Ω u) := by
  have hμ : bulk U ≤ bulk Ω := Measure.restrict_mono_set volume h
  have hf := (Lp.memLp (value Ω u)).mono_measure hμ
  have hg := (Lp.memLp (grad Ω u)).mono_measure hμ
  let z : Pair U := WithLp.toLp 2 (hf.toLp _, hg.toLp _)
  have hz : z ∈ H1 U := by
    refine (mem_H1 _).mpr fun p => ?_
    let q : Probe Ω := ⟨p.φ, p.smooth, p.compact, p.support.trans h, p.e⟩
    have he := (mem_H1 _).mp u.property q
    rw [q.equation_eq u.val (f := value Ω u) (g := grad Ω u) EventuallyEq.rfl EventuallyEq.rfl] at he
    rw [p.equation_eq z hf.coeFn_toLp hg.coeFn_toLp]
    have hset (f : Vec → ℝ) (hf : ∀ y, y ∉ U → f y = 0) :
        (∫ y in U, f y) = ∫ y in Ω, f y := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume.restrict Ω) hf,
        Measure.restrict_restrict hU.measurableSet, inter_eq_left.mpr h]
    rw [hset _ (fun y hy => mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
        (f := fun a => fderiv ℝ p.φ a p.e)
        fun hm => hy (p.support (tsupport_fderiv_apply_subset ℝ p.e hm)))),
      hset _ (fun y hy => mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
        fun hm => hy (p.support hm)))]
    exact he
  refine ⟨⟨z, hz⟩, ?_, hf.coeFn_toLp⟩
  have hv : ‖hf.toLp (value Ω u)‖ ≤ ‖value Ω u‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _ hμ)
  have hw : ‖hg.toLp (grad Ω u)‖ ≤ ‖grad Ω u‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _ hμ)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq, norm_sq]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hv 2)
    (pow_le_pow_left₀ (norm_nonneg _) hw 2)

/-- Compactness of the projection to a single component followed by extension
by zero. No global compact embedding is used here. -/
theorem compact_piece {U : Set Vec} (hU : IsOpen U) (h : U ⊆ Ω) (hR : Rellich U) :
    ∃ F : H1 Ω → Scalar Ω, IsCompactOperator F ∧
      ∀ u, ⇑(F u) =ᵐ[bulk Ω] U.indicator (value Ω u) := by
  choose v hv he using restrict_H1 hU h
  obtain ⟨K, hK, hsub⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f := (value U).toLinearMap) hR 1
  refine ⟨fun u => extend hU h (value U (v u)),
    ⟨extend hU h '' K, hK.image (extend_isometry hU h).continuous, ?_⟩, ?_⟩
  · apply mem_of_superset (Metric.ball_mem_nhds (0 : H1 Ω) zero_lt_one)
    intro u hu
    refine ⟨value U (v u), hsub ⟨v u, Metric.mem_closedBall.mpr ?_, rfl⟩, rfl⟩
    rw [dist_zero_right]
    exact (hv u).trans (by simpa using (Metric.mem_ball.mp hu).le)
  · intro u
    have he' : ⇑(extend hU h (value U (v u))) =ᵐ[bulk Ω] U.indicator (value U (v u)) :=
      MemLp.coeFn_toLp _
    refine he'.trans ?_
    filter_upwards [ae_restrict_of_ae (μ := volume) ((ae_restrict_iff' hU.measurableSet).mp
      (he u))] with y hy
    by_cases hmem : y ∈ U
    · rw [indicator_of_mem hmem, indicator_of_mem hmem, hy hmem]
    · rw [indicator_of_notMem hmem, indicator_of_notMem hmem]

/-- Assemble the compact embedding from Rellich–Kondrachov on each component
by summing the zero-extended restrictions. -/
theorem rellich_of_components (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hn : ConnectedNeighborhoods Ω) (hR : ComponentRellich Ω) : Rellich Ω := by
  classical
  have := finite_components hb hn
  let : Fintype (Component Ω) := Fintype.ofFinite _
  have pieces : ∀ C : Component Ω, ∃ F : H1 Ω → Scalar Ω, IsCompactOperator F ∧
      ∀ u, ⇑(F u) =ᵐ[bulk Ω] C.val.indicator (value Ω u) := by
    rintro ⟨C, x, hx, rfl⟩
    exact compact_piece ho.connectedComponentIn (connectedComponentIn_subset _ _) (hR x hx)
  choose F hF he using pieces
  have hsum : ∀ s : Finset (Component Ω), IsCompactOperator (∑ i ∈ s, F i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact isCompactOperator_zero
    | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (hF i).add ih
  have hv : ⇑(value Ω) = ∑ i, F i := by
    funext u
    rw [Finset.sum_apply]
    apply Lp.ext
    have ha : ∀ᵐ y ∂bulk Ω, ∀ i : Component Ω, F i u y = i.val.indicator (value Ω u) y :=
      ae_all_iff.mpr fun i => he i u
    filter_upwards [ae_restrict_mem ho.measurableSet, ha,
      Lp.coeFn_fun_finsetSum Finset.univ (fun i => F i u)] with y hy hy' hy''
    let j : Component Ω := ⟨connectedComponentIn Ω y, y, hy, rfl⟩
    have hj : y ∈ j.val := mem_connectedComponentIn hy
    rw [hy'', Finset.sum_eq_single j, hy' j, indicator_of_mem hj]
    · intro i _ hij
      have hnot : y ∉ i.val := by
        intro hmem
        obtain ⟨x, -, hx⟩ := i.property
        rw [hx] at hmem
        exact hij (Subtype.ext (hx.trans (connectedComponentIn_eq hmem)))
      rw [hy' i, indicator_of_notMem hnot]
    · simp
  unfold Rellich
  rw [hv]
  exact hsum _

end ComponentCompactness

section SectionTwo

/-- Section 2, with only componentwise compactness and a trace
agreeing on continuous representatives. Both estimates hold with one constant. -/
theorem section_two (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hn : ConnectedNeighborhoods Ω) (hR : ComponentRellich Ω)
    (hT : ClassicalTrace T) (P : Patch Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ V T P,
      ‖value Ω u‖ ≤ C * ‖grad Ω u‖ ∧ ‖grad Ω u‖ ≤ ‖u‖ ∧ ‖u‖ ≤ C * ‖grad Ω u‖ := by
  obtain ⟨C, hpos, h⟩ := equivalent_norms ho hb (rellich_of_components ho hb hn hR)
    (trace_constants ho hn hT) P
  refine ⟨C, hpos, fun u hu => ⟨le_trans ?_ (h u hu).2, h u hu⟩⟩
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

open scoped NNReal in
/-- In particular the gradient induces the original H¹ topology on V. Its
image is closed in vector L², so the equivalent gradient norm is complete. -/
theorem gradient_embedding (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hn : ConnectedNeighborhoods Ω) (hR : ComponentRellich Ω)
    (hT : ClassicalTrace T) (P : Patch Ω) :
    LipschitzWith 1 (testGradient T P) ∧
    (∃ C : ℝ≥0, AntilipschitzWith C (testGradient T P)) ∧
    IsClosedEmbedding (testGradient T P) := by
  obtain ⟨C, hpos, h⟩ := section_two ho hb hn hR hT P
  have hanti : AntilipschitzWith ⟨C, hpos.le⟩ (testGradient T P) :=
    (testGradient T P).antilipschitz_of_bound fun u => (h u.val u.property).2.2
  have hLip : LipschitzWith 1 (testGradient T P) := by
    have hl : ∀ u : V T P, ‖testGradient T P u‖ ≤ (1 : ℝ) * ‖u‖ := by
      intro u
      rw [one_mul]
      exact (h u.val u.property).2.1
    simpa using AddMonoidHomClass.lipschitz_of_bound (testGradient T P) 1 hl
  have : CompleteSpace (H1 Ω) := (isClosed_H1 Ω).isComplete.completeSpace_coe
  have : CompleteSpace (V T P) := (isClosed_V T P).isComplete.completeSpace_coe
  exact ⟨hLip, ⟨_, hanti⟩, hanti.isClosedEmbedding hLip.uniformContinuous⟩

/-- The exact Spatial.friedrichs implication under the ordinary trace theorem.
This part does not require Rellich. -/
theorem spatial_friedrichs_of_classical (M : Model Vec) (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hn : ConnectedNeighborhoods Ω)
    (hT : ClassicalTrace T) (P : Patch Ω) (tests : ∀ v, M.V v → Test T P v) :
    ∀ v, M.V v → v.grad =ᵐ[volume.restrict Ω] 0 → v.val =ᵐ[volume.restrict Ω] 0 :=
  spatial_friedrichs M ho hb (trace_constants ho hn hT) P tests

/-- A nonzero interior bump also has nonzero weak gradient, for any nonempty
body with the stated trace and patch. -/
theorem exists_nontrivial_test (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hne : Ω.Nonempty) (hn : ConnectedNeighborhoods Ω) (hT : ClassicalTrace T)
    (P : Patch Ω) :
    ∃ v : Composite.Field Vec, Test T P v ∧ ¬ v.val =ᵐ[bulk Ω] 0 ∧ ¬ v.grad =ᵐ[bulk Ω] 0 := by
  obtain ⟨v, hv, hv'⟩ := exists_nonzero_test ho hne hT P
  exact ⟨v, hv, hv', fun h => hv' (hv.friedrichs ho hb (trace_constants ho hn hT) h)⟩

end SectionTwo

end Melting.MixedPoincare
