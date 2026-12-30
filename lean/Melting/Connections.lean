-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions
public import Melting.Convection
public import Melting.Gradient
public import Melting.Trace

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace Melting.Connections
open Convection

/-! # Connections for the Rayleigh–Bénard–Stefan bound
Version 1.00. The inputs are spatial L² derivatives, vertical tests of the
weak divergence equation with zero normal flux, and a weak L² time trace.
The time exceptional set of the divergence equation may depend on the test.
-/

section Definitions

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- First index = velocity component, second index = differentiation direction.
The entries are spatial L² classes at one time. -/
structure Derivatives (μ : Measure Ω) where
  xx : Lp ℝ 2 μ
  xy : Lp ℝ 2 μ
  xz : Lp ℝ 2 μ
  yx : Lp ℝ 2 μ
  yy : Lp ℝ 2 μ
  yz : Lp ℝ 2 μ
  zx : Lp ℝ 2 μ
  zy : Lp ℝ 2 μ
  zz : Lp ℝ 2 μ

variable {μ : Measure Ω}

/-- Pointwise Frobenius norm squared, using representatives of the entries. -/
def Derivatives.sumSq (D : Derivatives μ) (x : Ω) : ℝ :=
  D.xx x ^ 2 + D.xy x ^ 2 + D.xz x ^ 2 + D.yx x ^ 2 + D.yy x ^ 2 +
    D.yz x ^ 2 + D.zx x ^ 2 + D.zy x ^ 2 + D.zz x ^ 2

/-- The two mixed integration by parts identities of Lemma 3.1. -/
def Derivatives.MixedIBP (D : Derivatives μ) : Prop :=
  ⟪D.xx, D.yy⟫ = ⟪D.xy, D.yx⟫ ∧
  ⟪D.zz, D.xx + D.yy⟫ = ⟪D.zx, D.xz⟫ + ⟪D.zy, D.yz⟫

/-- Spatial identifications, zero divergence and mixed IBP at a.e. time.
No choice of a jointly measurable matrix of representatives is needed. -/
def GradientData (p : Params) (F : Flow X) : Prop :=
  ∀ᵐ t ∂seg p.T, ∃ D : Derivatives (F.space p.H),
    (∀ᵐ x ∂F.space p.H, F.uz (t,x) = D.zz x ∧ F.ugrad (t,x) ^ 2 = D.sumSq x) ∧
    D.xx + D.yy + D.zz = 0 ∧ D.MixedIBP

/-- Test the no-normal-flux divergence equation with a vertical primitive v.
Here w is its bounded measurable derivative, with no endpoint restriction on v. -/
def VerticalDivergence (p : Params) (F : Flow X) : Prop :=
  ∀ v w, Vertical p.H v w → ∀ᵐ t ∂seg p.T,
    (∫ x, F.u (t,x) * w x.2 ∂F.space p.H) = 0

/-- A smooth derivative which decreases from one to zero just above height a. -/
def cutoff (a : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  Real.smoothTransition (1 + (n : ℝ) * (a - z))

/-- The enthalpy used by the flow is the specified L² representative *at each time*. -/
def Represents (p : Params) (F : Flow X) (h : ℝ → TraceSpace.H (F.space p.H)) : Prop :=
  ∀ t ∈ Icc 0 p.T, (fun x => F.h p (t,x)) =ᵐ[F.space p.H] h t

end Definitions

section Gradient

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem integral_sq (f : Lp ℝ 2 μ) : (∫ x, f x ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [Real.inner_apply, sq]

/-- Switch between the trace of the L² matrix and pointwise divergence. -/
theorem Derivatives.div_free_iff (D : Derivatives μ) :
    D.xx + D.yy + D.zz = 0 ↔ ∀ᵐ x ∂μ, D.xx x + D.yy x + D.zz x = 0 := by
  have he : ⇑(D.xx + D.yy + D.zz) =ᵐ[μ] fun x => D.xx x + D.yy x + D.zz x := by
    filter_upwards [Lp.coeFn_add D.xx D.yy, Lp.coeFn_add (D.xx + D.yy) D.zz] with x hx hy
    simp only [hy, Pi.add_apply, hx]
  constructor
  · intro h
    rw [h] at he
    exact he.symm.trans (Lp.coeFn_zero ℝ 2 μ)
  · intro h
    exact Lp.ext ((he.trans h).trans (Lp.coeFn_zero ℝ 2 μ).symm)

/-- Match the two integral formulas in the manuscript, including the
single integral of the horizontal dot product in the second formula. -/
theorem Derivatives.mixedIBP_iff_integrals (D : Derivatives μ) :
    D.MixedIBP ↔
      (∫ x, D.xx x * D.yy x ∂μ) = (∫ x, D.xy x * D.yx x ∂μ) ∧
      (∫ x, D.zz x * (D.xx x + D.yy x) ∂μ) =
        ∫ x, D.zx x * D.xz x + D.zy x * D.yz x ∂μ := by
  have he : (∫ x, D.zz x * (D.xx + D.yy) x ∂μ) =
      ∫ x, D.zz x * (D.xx x + D.yy x) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add D.xx D.yy] with x hx
    rw [hx, Pi.add_apply]
  have prod (a b : Lp ℝ 2 μ) : Integrable (fun x => a x * b x) μ :=
    (Lp.memLp a).integrable_mul (Lp.memLp b)
  rw [integral_add (prod D.zx D.xz) (prod D.zy D.yz)]
  simp only [MixedIBP, L2.inner_def, Real.inner_apply, he]

theorem Derivatives.integral_sumSq (D : Derivatives μ) :
    (∫ x, D.sumSq x ∂μ) =
      ‖D.xx‖ ^ 2 + ‖D.xy‖ ^ 2 + ‖D.xz‖ ^ 2 + ‖D.yx‖ ^ 2 + ‖D.yy‖ ^ 2 +
        ‖D.yz‖ ^ 2 + ‖D.zx‖ ^ 2 + ‖D.zy‖ ^ 2 + ‖D.zz‖ ^ 2 := by
  have hi (f : Lp ℝ 2 μ) : Integrable (fun x => f x ^ 2) μ := (Lp.memLp f).integrable_sq
  have hadd {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
      Integrable (fun x => f x + g x) μ := hf.add hg
  simp (disch := repeat' first | apply hi | apply hadd) only [sumSq, integral_add, integral_sq]

/-- The squared Lemma 3.1 at one time, for the actual scalar fields
used in the dissipation and the boundary layer estimate. -/
theorem Derivatives.vertical_bound (D : Derivatives μ) {uz grad : Ω → ℝ}
    (fields : ∀ᵐ x ∂μ, uz x = D.zz x ∧ grad x ^ 2 = D.sumSq x)
    (div : D.xx + D.yy + D.zz = 0) (ibp : D.MixedIBP) :
    (∫ x, uz x ^ 2 ∂μ) ≤ (1 / 2 : ℝ) ^ 2 * ∫ x, grad x ^ 2 ∂μ := by
  have h := Melting.Gradient.vertical_gradient D.xx D.xy D.xz D.yx D.yy D.yz D.zx D.zy D.zz
    div ibp.1 ibp.2
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hs
  rw [integral_congr_ae (fields.mono fun x hx => congrArg (fun a : ℝ => a ^ 2) hx.1),
    integral_sq, integral_congr_ae (fields.mono fun _ hx => hx.2), D.integral_sumSq]
  exact hs

theorem incomp_of_gradient {X : Type*} [MeasurableSpace X] {p : Params} {F : Flow X}
    (data : GradientData p F) : Incomp p F := by
  filter_upwards [data] with t ht
  obtain ⟨D, fields, div, ibp⟩ := ht
  exact D.vertical_bound (uz := fun x => F.uz (t,x)) (grad := fun x => F.ugrad (t,x))
    fields div ibp

/-- Equality for nonzero L² data. This shows sharpness for the algebraic
IBP interface alone. It makes no assertion that the matrix is the gradient
of a compactly supported velocity. -/
theorem equality_example (f : Lp ℝ 2 μ) (hf : f ≠ 0) :
    ∃ D : Derivatives μ, D.xx + D.yy + D.zz = 0 ∧ D.MixedIBP ∧
      0 < (∫ x, D.zz x ^ 2 ∂μ) ∧
      (∫ x, D.zz x ^ 2 ∂μ) = (1 / 2 : ℝ) ^ 2 * ∫ x, D.sumSq x ∂μ := by
  let D : Derivatives μ := ⟨-f, 0, f, 0, 0, 0, -f, 0, f⟩
  refine ⟨D, by simp [D], ?_, ?_, ?_⟩
  · simp [Derivatives.MixedIBP, D, inner_neg_left, inner_neg_right]
  · rw [integral_sq]
    exact pow_pos (norm_pos_iff.mpr hf) 2
  · rw [integral_sq, D.integral_sumSq]
    simp only [D, norm_zero, norm_neg]
    ring

end Gradient

section Trace

variable {X E : Type*} [MeasurableSpace X] {p : Params} {F : Flow X}
    {h : ℝ → TraceSpace.H (F.space p.H)}

theorem timeTrace_of_weak
    (weak : ∀ v : TraceSpace.H (F.space p.H),
      ContinuousOn (fun t => ∫ x, h t x * v x ∂F.space p.H) (Icc 0 p.T))
    (rep : Represents p F h) : TimeTrace p F := by
  intro s hs
  have hfin := measure_ne_top (F.space p.H) s
  refine (weak (indicatorConstLp 2 hs hfin (1 : ℝ))).congr ?_
  intro t ht
  dsimp only
  rw [setIntegral_congr_ae hs ((rep t ht).mono fun _ hx _ => hx),
    ← L2.inner_indicatorConstLp_one hs hfin (h t), L2.inner_def]
  simp only [Real.inner_apply, mul_comm]

theorem timeTrace_of_rep [NormedAddCommGroup E] [NormedSpace ℝ E]
    {i : TraceSpace.H (F.space p.H) →L[ℝ] E} {raw : ℝ → TraceSpace.H (F.space p.H)}
    (canonical : Melting.Trace.Rep p.T i raw h) (rep : Represents p F h) :
    TimeTrace p F :=
  timeTrace_of_weak canonical.2.2 rep

end Trace

section SliceFlux

/-- Integrals on rational initial segments and the whole line determine an
integrable real density. This countable test family allows a common time set. -/
theorem zero_of_rational_cuts {ν : Measure ℝ} [IsFiniteMeasure ν] {f : ℝ → ℝ}
    (hi : Integrable f ν) (total : (∫ z, f z ∂ν) = 0)
    (cuts : ∀ a : ℚ, (∫ z in Iic (a : ℝ), f z ∂ν) = 0) :
    ∀ᵐ z ∂ν, f z = 0 := by
  have hz : ∀ s, MeasurableSet s → (∫ z in s, f z ∂ν) = 0 := by
    refine MeasurableSpace.induction_on_inter
      (C := fun s _ => (∫ z in s, f z ∂ν) = 0)
      (BorelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Iic_rat)
      Real.isPiSystem_Iic_rat ?_ ?_ ?_ ?_
    · simp
    · intro s hs
      obtain ⟨a, ha⟩ := mem_iUnion.mp hs
      rw [mem_singleton_iff.mp ha]
      exact cuts a
    · intro s hs h
      rw [setIntegral_compl hs hi, total, h, sub_zero]
    · intro s hd hm he
      rw [integral_iUnion hm hd hi.integrableOn]
      simp only [he, tsum_zero]
  exact ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (f := f)
    (fun _ _ _ => hi.integrableOn) (fun s hs _ => hz s hs)

/-- A primitive of the indicator of any measurable height set is a vertical test. -/
theorem vertical_indicator {s : Set ℝ} (H : ℝ) (hs : MeasurableSet s) :
    Vertical H (fun z => ∫ r in (0 : ℝ)..z, s.indicator (fun _ => (1 : ℝ)) r)
      (s.indicator fun _ => (1 : ℝ)) := by
  refine ⟨fun _ _ => by simp, measurable_const.indicator hs, 1, ?_⟩
  intro z
  by_cases hz : z ∈ s <;> simp [hz]

variable {X : Type*} [MeasurableSpace X] {p : Params} {F : Flow X}

/-- Fubini converts the divergence test of a primitive into the integral
of the horizontal flux over the corresponding set of heights. -/
theorem slice_integral_eq_zero (hu : Integrable F.u (F.cyl p.T p.H))
    {s : Set ℝ} (hs : MeasurableSet s)
    (div : ∀ᵐ t ∂seg p.T,
      (∫ x, F.u (t,x) * s.indicator (fun _ => (1 : ℝ)) x.2 ∂F.space p.H) = 0) :
    ∀ᵐ t ∂seg p.T, (∫ z in s, (∫ x, F.u (t,x,z) ∂F.area) ∂seg p.H) = 0 := by
  have hv := vertical_indicator p.H hs
  have hw := weight_int (F := F) (p := p) hv hu
  filter_upwards [div, hw.prod_right_ae] with t ht hi
  rw [integral_prod_symm _ hi] at ht
  rw [← integral_indicator hs, ← ht]
  apply integral_congr_ae
  filter_upwards with z
  rw [integral_mul_const]
  by_cases hz : z ∈ s <;> simp [hz]

/-- Rational cuts suffice. Each test is allowed its own null set of times. -/
theorem gaussGreen_of_cuts (hu : Integrable F.u (F.cyl p.T p.H))
    (div : ∀ a : ℚ, ∀ᵐ t ∂seg p.T,
      (∫ x, F.u (t,x) * (Iic (a : ℝ)).indicator (fun _ => (1 : ℝ)) x.2 ∂F.space p.H) = 0) :
    GaussGreen p F := by
  have hcuts : ∀ᵐ t ∂seg p.T, ∀ a : ℚ,
      (∫ z in Iic (a : ℝ), (∫ x, F.u (t,x,z) ∂F.area) ∂seg p.H) = 0 :=
    ae_all_iff.mpr fun a => slice_integral_eq_zero hu measurableSet_Iic (div a)
  obtain ⟨a, ha⟩ := exists_rat_gt p.H
  filter_upwards [hu.prod_right_ae, hcuts] with t hi hc
  refine zero_of_rational_cuts hi.integral_prod_right ?_ hc
  refine Eq.trans ?_ (hc a)
  symm
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [ae_seg p.H] with z hz
  exact fun hn => (hn (mem_Iic.mpr (hz.2.trans ha.le))).elim

/-- The slice statement of Step 1, without a normal-trace formula on
truncated subdomains. Only the no-flux weak identity on the full slab is used. -/
theorem gaussGreen_of_vertical (hu : Integrable F.u (F.cyl p.T p.H))
    (div : VerticalDivergence p F) : GaussGreen p F :=
  gaussGreen_of_cuts hu fun _ => div _ _ (vertical_indicator p.H measurableSet_Iic)

end SliceFlux

section SmoothTests

/-- Testing with a smooth potential also allows testing the velocity against
any smooth weight, by integrating the weight in the height variable. -/
theorem smooth_primitive {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) :
    ∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧ deriv v = w := by
  let v := fun z => ∫ r in (0 : ℝ)..z, w r
  have hv (z : ℝ) : HasDerivAt v (w z) z :=
    intervalIntegral.integral_hasDerivAt_right (hw.continuous.intervalIntegrable _ _)
      hw.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hw.continuous.continuousAt
  have hd : deriv v = w := funext fun z => (hv z).deriv
  exact ⟨v, contDiff_infty_iff_deriv.mpr
    ⟨fun z => (hv z).differentiableAt, hd.symm ▸ hw⟩, hd⟩

theorem cutoff_smooth (a : ℝ) (n : ℕ) : ContDiff ℝ ∞ (cutoff a n) := by
  unfold cutoff
  fun_prop

theorem cutoff_eventually (a z : ℝ) :
    ∀ᶠ n : ℕ in atTop, cutoff a n z = (Iic a).indicator (fun _ => (1 : ℝ)) z := by
  unfold cutoff
  rcases le_or_gt z a with hz | hz
  · rw [indicator_of_mem (mem_Iic.mpr hz)]
    exact Eventually.of_forall fun n =>
      Real.smoothTransition.one_of_one_le (le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hz)))
  · rw [indicator_of_notMem (not_le.mpr hz : z ∉ Iic a)]
    have hlarge : ∀ᶠ n : ℕ in atTop, 1 / (z - a) ≤ (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
    filter_upwards [hlarge] with n hn
    apply Real.smoothTransition.zero_of_nonpos
    linarith only [(div_le_iff₀ (sub_pos.mpr hz)).mp hn]

theorem cutoff_integral {X : Type*} [MeasurableSpace X]
    {μ : Measure (Point X)} {u : Point X → ℝ} (hi : Integrable u μ) (a : ℝ) :
    Tendsto (fun n => ∫ x, u x * cutoff a n x.2 ∂μ) atTop
      (𝓝 (∫ x, u x * (Iic a).indicator (fun _ => (1 : ℝ)) x.2 ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence
    (F := fun n x => u x * cutoff a n x.2) (fun x => ‖u x‖) ?_ hi.norm ?_ ?_
  · exact fun n => hi.aestronglyMeasurable.mul
      ((cutoff_smooth a n).continuous.measurable.comp measurable_snd).aestronglyMeasurable
  · intro n
    filter_upwards with x
    rw [norm_mul, Real.norm_eq_abs (cutoff _ _ _)]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    unfold cutoff
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · filter_upwards with x
    apply tendsto_const_nhds.congr'
    filter_upwards [cutoff_eventually a x.2] with n hn
    rw [hn]

/-- It suffices to know the full-slab divergence equation against smooth
potentials. Approximate each rational cutoff by derivatives of smooth tests. -/
theorem gaussGreen_of_smooth {X : Type*} [MeasurableSpace X] {p : Params} {F : Flow X}
    (hu : Integrable F.u (F.cyl p.T p.H))
    (div : ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v → ∀ᵐ t ∂seg p.T,
      (∫ x, F.u (t,x) * deriv v x.2 ∂F.space p.H) = 0) : GaussGreen p F := by
  apply gaussGreen_of_cuts hu
  intro a
  have hcut : ∀ᵐ t ∂seg p.T, ∀ n : ℕ, (∫ x, F.u (t,x) * cutoff a n x.2 ∂F.space p.H) = 0 := by
    apply ae_all_iff.mpr
    intro n
    obtain ⟨v, hv, hd⟩ := smooth_primitive (cutoff_smooth a n)
    rw [← hd]
    exact div v hv
  filter_upwards [hu.prod_right_ae, hcut] with t hi ht
  have hl := cutoff_integral hi (a : ℝ)
  exact tendsto_nhds_unique hl
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (ht n).symm))

end SmoothTests

section Main

variable {X E : Type*} [MeasurableSpace X] {p : Params} {F : Flow X}
    {wall : Wall} {h : ℝ → TraceSpace.H (F.space p.H)}

/-- Theorem 1 for the vertical weak formulation. Only bottom heating
requires the derivative matrix and its mixed integration by parts formulas. -/
theorem rb_stefan (W : Weak p F wall)
    (weak : ∀ v : TraceSpace.H (F.space p.H),
      ContinuousOn (fun t => ∫ x, h t x * v x ∂F.space p.H) (Icc 0 p.T))
    (rep : Represents p F h) (div : VerticalDivergence p F)
    (deriv : wall = .bottom → GradientData p F) :
    match wall with
    | .bottom => BottomConclusions p F
    | .top => TopConclusions p F := by
  have r := Convection.rb_stefan W (timeTrace_of_weak weak rep)
    (gaussGreen_of_vertical W.u_int div)
  cases wall with
  | bottom => exact r (incomp_of_gradient (deriv rfl))
  | top => exact r

/-- The same result with the weak continuity supplied by the canonical
representative of Lemma 2.1 (outside theorem 1). -/
theorem rb_stefan_of_rep [NormedAddCommGroup E] [NormedSpace ℝ E]
    {i : TraceSpace.H (F.space p.H) →L[ℝ] E} {raw : ℝ → TraceSpace.H (F.space p.H)}
    (W : Weak p F wall) (canonical : Melting.Trace.Rep p.T i raw h)
    (rep : Represents p F h) (div : VerticalDivergence p F)
    (deriv : wall = .bottom → GradientData p F) :
    match wall with
    | .bottom => BottomConclusions p F
    | .top => TopConclusions p F :=
  rb_stefan W canonical.2.2 rep div deriv

/-- An explicit version with only smooth scalar divergence tests, a.e.
pointwise matrix data and the two spatial integral identities. The top
case does not require the matrix data. -/
theorem rb_stefan_of_smooth (W : Weak p F wall)
    (weak : ∀ v : TraceSpace.H (F.space p.H),
      ContinuousOn (fun t => ∫ x, h t x * v x ∂F.space p.H) (Icc 0 p.T))
    (rep : ∀ t ∈ Icc 0 p.T, (fun x => F.h p (t,x)) =ᵐ[F.space p.H] h t)
    (div : ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v → ∀ᵐ t ∂seg p.T,
      (∫ x, F.u (t,x) * deriv v x.2 ∂F.space p.H) = 0)
    (derivData : wall = .bottom → ∀ᵐ t ∂seg p.T, ∃ D : Derivatives (F.space p.H),
      (∀ᵐ x ∂F.space p.H, F.uz (t,x) = D.zz x ∧ F.ugrad (t,x) ^ 2 = D.sumSq x ∧
        D.xx x + D.yy x + D.zz x = 0) ∧
      (∫ x, D.xx x * D.yy x ∂F.space p.H) = (∫ x, D.xy x * D.yx x ∂F.space p.H) ∧
      (∫ x, D.zz x * (D.xx x + D.yy x) ∂F.space p.H) =
        ∫ x, D.zx x * D.xz x + D.zy x * D.yz x ∂F.space p.H) :
    match wall with
    | .bottom => BottomConclusions p F
    | .top => TopConclusions p F := by
  have r := Convection.rb_stefan W (timeTrace_of_weak weak rep)
    (gaussGreen_of_smooth W.u_int div)
  cases wall with
  | top => exact r
  | bottom =>
    apply r
    apply incomp_of_gradient
    filter_upwards [derivData rfl] with t ht
    obtain ⟨D, hD, ibp⟩ := ht
    exact ⟨D, hD.mono fun _ hx => ⟨hx.1, hx.2.1⟩,
      D.div_free_iff.mpr (hD.mono fun _ hx => hx.2.2), D.mixedIBP_iff_integrals.mpr ibp⟩

end Main

end Melting.Connections
