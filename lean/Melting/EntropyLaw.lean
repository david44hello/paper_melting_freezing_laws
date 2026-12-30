-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions
public import Melting.Thermo

@[expose] public section

/-!
# Theorem 4, regular Clausius and Gouy–Stodola balance
Version 1.0. Phasewise transport and normal traces on a closed cut of the cycle.

Theorem 4, §6 Step 1. The ambient real inner product
space can in particular be Euclidean three-space. Use volume restricted to
the vessel for μ. Boundary and interface measures live on the same space.
A single representative of T carries the common continuous traces. No
point values of the (possibly discontinuous) h or K are read off the interface.

The external calculus inputs are `Reynolds` for **one** moving region and
`Green` for **one** vector field on **one** region. The latter is the weak
definition of divergence with specified normal traces, tested against
arbitrary spatial functions. This permits nonsmooth fluxes. The two-phase
balance follows by summing the phasewise laws.

The entropy density is a fixed state function of position, h and T.
The branch law ds = dh/T may be supplied in either h or T coordinates.
At an interface the two h-traces are separate data. For a smooth single phase
take the other region and the interface to be empty, with zero measures.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology

namespace Melting.EntropyLaw
open Melting.Thermo

/-! ## Definitions -/

/-- A finite subdivision, with the same values used at both sides of a knot. -/
inductive Pieces (P : ℝ → ℝ → Prop) : ℝ → ℝ → Prop
  | one {a b : ℝ} : a ≤ b → P a b → Pieces P a b
  | join {a b c : ℝ} : Pieces P a b → Pieces P b c → Pieces P a c

def PiecewiseC1 (f : ℝ → ℝ) := Pieces (fun a b => ContDiffOn ℝ 1 f (Icc a b))

inductive Side
  | solid | liquid

open Side

/-- Normal along Γ is always from solid to liquid. -/
def Side.sign : Side → ℝ
  | solid => 1
  | liquid => -1

variable {G : Type*} [MeasurableSpace G] [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- The two exterior patches of one phase, with the phase's interior. -/
structure Region (G : Type*) [MeasurableSpace G] where
  dom : Set G
  (driven insulated : Measure G)

/-- Exterior traces are outward. The internal trace uses the common normal,
including on the liquid side. Each trace is a scalar normal component. -/
structure Trace (G : Type*) where
  (wall sealed front : G → ℝ)

/-- Spatial Gauss–Green in normal-trace form. Here d is div J, v is ∇φ.
The displayed test class consists of continuous functions on the closure
that are C¹ inside and have square integrable gradient. On a bounded phase
these are legitimate H¹ tests. All surface densities are integrable.
This formulation uses no smooth extension of J through Γ. -/
structure Green (μ : Measure G) (R : Region G) (Γ : Measure G) (i : Side)
    (J : G → G) (d : G → ℝ) (N : Trace G) : Prop where
  field : MemLp J 2 (μ.restrict R.dom)
  div : Integrable d (μ.restrict R.dom)
  wall : Integrable N.wall R.driven
  sealed : Integrable N.sealed R.insulated
  front : Integrable N.front Γ
  formula : ∀ (φ : G → ℝ) (v : G → G), ContinuousOn φ (closure R.dom) →
    ContDiffOn ℝ 1 φ R.dom → MemLp v 2 (μ.restrict R.dom) →
    (∀ᵐ x ∂μ.restrict R.dom, HasFDerivAt φ (innerSL ℝ (v x)) x) →
    Integrable (fun x => φ x * d x + ⟪v x, J x⟫_ℝ) (μ.restrict R.dom) →
    Integrable (fun y => φ y * N.wall y) R.driven →
    Integrable (fun y => φ y * N.sealed y) R.insulated →
    Integrable (fun y => φ y * N.front y) Γ →
    (∫ x in R.dom, φ x * d x + ⟪v x, J x⟫_ℝ ∂μ) =
      (∫ y, φ y * N.wall y ∂R.driven) + (∫ y, φ y * N.sealed y ∂R.insulated) +
        i.sign * ∫ y, φ y * N.front y ∂Γ

def total (μ : Measure G) (u : ℝ → G → ℝ) (t : ℝ) : ℝ := ∫ x, u t x ∂μ

def partialTime (u : ℝ → G → ℝ) (t : ℝ) (x : G) : ℝ :=
  deriv (fun r => u r x) t

def regional (μ : Measure G) (R : ℝ → Region G) (u : ℝ → G → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (R t).dom, u t x ∂μ

/-- One instance of Reynolds transport on a moving region. The fixed exterior
has zero normal speed. The trace b is taken from inside this phase. -/
structure Reynolds (μ : Measure G) (R : ℝ → Region G) (Γ : Measure G)
    (i : Side) (V : G → ℝ) (u : ℝ → G → ℝ) (b : G → ℝ) (t : ℝ) : Prop where
  bulk : Integrable (partialTime u t) (μ.restrict (R t).dom)
  transport : Integrable (fun y => b y * V y) Γ
  formula : HasDerivAt (regional μ R u)
    ((∫ x in (R t).dom, partialTime u t x ∂μ) + i.sign * ∫ y, b y * V y ∂Γ) t

/-- State, moving geometry and physical fields. c is volumetric heat capacity,
L is latent heat per volume, and m and M are uniform temperature bounds. -/
structure Data (G : Type*) [MeasurableSpace G] [NormedAddCommGroup G] [InnerProductSpace ℝ G] where
  F : Medium G G
  h : ℝ → G → ℝ
  entropy : G → ℝ → ℝ → ℝ
  χ : ℝ → G → ℝ
  U : ℝ → G → G
  (divU divQ : ℝ → G → ℝ)
  R : Side → ℝ → Region G
  Γ : ℝ → Measure G
  V : ℝ → G → ℝ
  hΓ : Side → ℝ → G → ℝ
  (uN qN : Side → ℝ → Trace G)
  Tw : ℝ → ℝ
  (Tm c L ambient m M : ℝ)

namespace Data
variable (D : Data G)

def s (t : ℝ) (x : G) : ℝ := D.entropy x (D.h t x) (D.F.T t x)

def sΓ (i : Side) (t : ℝ) (y : G) : ℝ := D.entropy y (D.hΓ i t y) D.Tm

def Q (t : ℝ) (x : G) : G := D.F.K x (D.F.gradT t x)

def advected (t : ℝ) (x : G) : ℝ := D.c * D.F.T t x + D.L * D.χ t x

def adv (t : ℝ) (x : G) : ℝ := ⟪D.F.gradT t x, D.U t x⟫_ℝ

def input (t : ℝ) : ℝ :=
  (∫ y, (D.qN solid t).wall y ∂(D.R solid t).driven) +
  (∫ y, (D.qN liquid t).wall y ∂(D.R liquid t).driven)

def jump (t : ℝ) (y : G) : ℝ := (D.qN liquid t).front y - (D.qN solid t).front y

def account (μ : Measure G) : Boundary where
  ambient := D.ambient
  wall := D.Tw
  energy := total μ D.h
  heat := deriv (total μ D.h)

def slice (t : ℝ) : Slice G G where
  surface := D.Γ t
  hdot := partialTime D.h t
  sdot := partialTime D.s t
  divFlux := D.divQ t
  divU := D.divU t
  advT := D.adv t
  capacity := D.c
  wallFlux := D.input t
  Vn := D.V t
  jumpFlux := D.jump t
  latent := D.L
  melt := D.Tm
end Data

/-- Temperature hypotheses for Green. Control on the closure also makes the
composition trace unambiguous at walls and at Γ. -/
structure Temperature (μ : Measure G) (R : Region G) (F : Medium G G) (t m M : ℝ) : Prop where
  interior : IsOpen R.dom
  compact : IsCompact (closure R.dom)
  continuous : ContinuousOn (F.T t) (closure R.dom)
  smooth : ContDiffOn ℝ 1 (F.T t) R.dom
  positive : 0 < m
  range : MapsTo (F.T t) (closure R.dom) (Icc m M)
  gradient : ∀ᵐ x ∂μ.restrict R.dom, HasFDerivAt (F.T t) (innerSL ℝ (F.gradT t x)) x
  square : MemLp (F.gradT t) 2 (μ.restrict R.dom)

/-- The equilibrium constitutive differential at one material point.
The first variant uses entropy as a function of h. The second uses
h = H(T), s = S(T). Neither requires global invertibility. -/
def Branch (h s T : ℝ → ℝ) (t : ℝ) : Prop :=
  (DifferentiableAt ℝ h t ∧ ∃ S : ℝ → ℝ,
    s =ᶠ[𝓝 t] S ∘ h ∧ HasDerivAt S (T t)⁻¹ (h t)) ∨
  (DifferentiableAt ℝ T t ∧ ∃ H S : ℝ → ℝ,
    h =ᶠ[𝓝 t] H ∘ T ∧ s =ᶠ[𝓝 t] S ∘ T ∧
    DifferentiableAt ℝ H (T t) ∧ HasDerivAt S (deriv H (T t) / T t) (T t))

/-- Only the independent local physical equations and raw trace data. -/
structure Local (μ : Measure G) (D : Data G) (t : ℝ) : Prop where
  temperature : ∀ i, Temperature μ (D.R i t) D.F t D.m D.M
  thermo : ∀ᵐ x ∂μ, Branch (fun r => D.h r x) (fun r => D.s r x) (fun r => D.F.T r x) t
  fluid : ∀ᵐ x ∂μ, D.U t x = 0 ∨ ∀ᶠ z in 𝓝 x, D.χ t z = 1
  pde : ∀ᵐ x ∂μ, partialTime D.h t x + fderiv ℝ (D.advected t) x (D.U t x) = D.divQ t x
  incompressible : ∀ᵐ x ∂μ, D.divU t x = 0
  wall : ∀ i, ∀ᵐ y ∂(D.R i t).driven, D.F.T t y = D.Tw t
  insulation : ∀ i, ∀ᵐ y ∂(D.R i t).insulated, (D.qN i t).sealed y = 0
  noFlowD : ∀ i, ∀ᵐ y ∂(D.R i t).driven, (D.uN i t).wall y = 0
  noFlowN : ∀ i, ∀ᵐ y ∂(D.R i t).insulated, (D.uN i t).sealed y = 0
  transmission : ∀ᵐ y ∂D.Γ t, (D.uN liquid t).front y = (D.uN solid t).front y
  melt : ∀ᵐ y ∂D.Γ t, D.F.T t y = D.Tm
  enthalpy : ∀ᵐ y ∂D.Γ t, D.hΓ liquid t y - D.hΓ solid t y = D.L
  entropy : ∀ᵐ y ∂D.Γ t, D.sΓ liquid t y - D.sΓ solid t y = D.L / D.Tm
  stefan : ∀ᵐ y ∂D.Γ t, (D.qN liquid t).front y - (D.qN solid t).front y = -D.L * D.V t y

/-- The two external identities for the two fields and the two transported
densities individually. -/
structure Calculus (μ : Measure G) (D : Data G) (t : ℝ) : Prop where
  heat : ∀ i, Green μ (D.R i t) (D.Γ t) i (D.Q t) (D.divQ t) (D.qN i t)
  velocity : ∀ i, Green μ (D.R i t) (D.Γ t) i (D.U t) (D.divU t) (D.uN i t)
  h : ∀ i, Reynolds μ (D.R i) (D.Γ t) i (D.V t) D.h (D.hΓ i t) t
  s : ∀ i, Reynolds μ (D.R i) (D.Γ t) i (D.V t) D.s (D.sΓ i t) t

/-- Spatial integrability is imposed at *all* times of the closed cycle, even
at exceptional instants. The volume partition is an equality of measures,
so a null interface can be discarded without any choice of phase there. -/
structure States (μ : Measure G) (D : Data G) (a b : ℝ) : Prop where
  time : a < b
  partition : ∀ t ∈ Icc a b,
    μ.restrict (D.R solid t).dom + μ.restrict (D.R liquid t).dom = μ
  h : ∀ t ∈ Icc a b, Integrable (D.h t) μ
  s : ∀ t ∈ Icc a b, Integrable (D.s t) μ
  periodic : D.h b =ᵐ[μ] D.h a
  temperature_periodic : D.F.T b =ᵐ[μ] D.F.T a
  ambient : 0 < D.ambient
  latent : 0 < D.L ∨ (D.L = 0 ∧ ∀ᵐ t ∂volume.restrict (Ioc a b), D.Γ t = 0)
  capacity : 0 < D.c
  melt : 0 < D.Tm
  lower : 0 < D.m
  wall : ∀ᵐ t ∂volume.restrict (Ioc a b), D.Tw t ∈ Icc D.m D.M
  measurable : AEStronglyMeasurable D.Tw (volume.restrict (Ioc a b))
  conductivity : PositiveK μ D.F.K

/-- An alternative to any piecewise C¹ hypothesis on integrated quantities.
Energy AC and the L² spatial gradient are from H4.1. The norm bound on K
only needs to hold in quadratic form. The continuity and domination
hypotheses are one sufficient state-level way to rule out entropy jumps at
the finitely many cuts. For a moving front the exceptional null set in
`sections` can depend on t. -/
structure Slabs (μ : Measure G) (D : Data G) (a b : ℝ) : Prop where
  energy : AbsolutelyContinuousOnInterval (total μ D.h) a b
  upper : ∃ C : ℝ, ∀ᵐ x ∂μ, ∀ v : G, ⟪v, D.F.K x v⟫_ℝ ≤ C * ‖v‖ ^ 2
  gradient : IntegrableOn (fun r => ∫ x, ‖D.F.gradT r x‖ ^ 2 ∂μ) (Ioc a b)
  domination : ∃ B : G → ℝ, Integrable B μ ∧ ∀ t ∈ Icc a b, ∀ᵐ x ∂μ, ‖D.s t x‖ ≤ B x
  sections : ∀ t ∈ Icc a b, ∀ᵐ x ∂μ,
    ContinuousWithinAt (fun r => D.h r x) (Icc a b) t ∧
    ContinuousWithinAt (fun r => D.F.T r x) (Icc a b) t ∧
    ContinuousAt (Function.uncurry (D.entropy x)) (D.h t x, D.F.T t x)
  transport : Pieces (fun l r => ∀ t ∈ Ioo l r, ∀ i,
    Reynolds μ (D.R i) (D.Γ t) i (D.V t) D.h (D.hΓ i t) t ∧
    Reynolds μ (D.R i) (D.Γ t) i (D.V t) D.s (D.sΓ i t) t) a b
  heat : ∀ᵐ t ∂volume.restrict (Ioc a b), ∀ i,
    Green μ (D.R i t) (D.Γ t) i (D.Q t) (D.divQ t) (D.qN i t)
  velocity : ∀ᵐ t ∂volume.restrict (Ioc a b), ∀ i,
    Green μ (D.R i t) (D.Γ t) i (D.U t) (D.divU t) (D.uN i t)

/-! ### Data for a one-dimensional sign check -/

namespace Stroke

def rod : Measure ℝ := volume.restrict (Ioo 0 1)

def region : Side → ℝ → Region ℝ
  | solid, t => ⟨Ioo 0 t, Measure.dirac 0, 0⟩
  | liquid, t => ⟨Ioo t 1, 0, Measure.dirac 1⟩

def step (k t x : ℝ) : ℝ := if x < t then 0 else k

def value (k : ℝ) : Side → ℝ
  | solid => 0
  | liquid => k

def zeroTrace : Trace ℝ := ⟨0, 0, 0⟩

def fluxTrace : Side → Trace ℝ
  | solid => ⟨fun _ => -1, 0, fun _ => 1⟩
  | liquid => zeroTrace

/-- A latent-only quasi-steady freezing stroke. The front moves from
left to right at speed one. The solid has unit temperature slope.
The liquid is isothermal, the left face driven and the right insulated.
There is no advecting velocity or sensible storage on either branch. -/
def model : Data ℝ where
  F := ⟨fun _ => LinearMap.id, fun t x => 2 + min (x - t) 0, fun t x => if x < t then 1 else 0⟩
  h := step 1
  entropy := fun _ e _ => e / 2
  χ := step 1
  U := 0
  divU := 0
  divQ := 0
  R := region
  Γ := Measure.dirac
  V := fun _ _ => 1
  hΓ := fun i _ _ => value 1 i
  uN := fun _ _ => zeroTrace
  qN := fun i _ => fluxTrace i
  Tw := fun t => 2 - t
  Tm := 2
  c := 1
  L := 1
  ambient := 1
  m := 1
  M := 2

end Stroke

/-! ## Time regularity -/

variable {a b c t m M : ℝ} {f : ℝ → ℝ} {P : ℝ → ℝ → Prop}

theorem Pieces.le (hp : Pieces P a b) : a ≤ b := by
  induction hp with
  | one h _ => exact h
  | join _ _ hx hy => exact hx.trans hy

/-- Glue FTC identities first. This also works when a derivative has no
one-sided continuous extension but is integrable on each piece. -/
theorem Pieces.ftc (hp : Pieces P a b)
    (h : ∀ u v, u ≤ v → P u v → AbsolutelyContinuousOnInterval f u v) :
    IntervalIntegrable (deriv f) volume a b ∧
    ∀ x ∈ Icc a b, (∫ r in a..x, deriv f r) = f x - f a := by
  induction hp with
  | @one u v huv hp =>
    have hac := h u v huv hp
    refine ⟨hac.intervalIntegrable_deriv, fun x hx => ?_⟩
    apply AbsolutelyContinuousOnInterval.integral_deriv_eq_sub
    apply hac.mono
    rw [uIcc_of_le hx.1, uIcc_of_le huv]
    exact Icc_subset_Icc le_rfl hx.2
  | @join u v w hl hr hleft hright =>
    refine ⟨hleft.1.trans hright.1, fun x hx => ?_⟩
    rcases le_total x v with hxv | hvx
    · exact hleft.2 x ⟨hx.1, hxv⟩
    have hv : IntervalIntegrable (deriv f) volume v x := by
      apply hright.1.mono_set
      rw [uIcc_of_le hvx, uIcc_of_le hr.le]
      exact Icc_subset_Icc le_rfl hx.2
    rw [← intervalIntegral.integral_add_adjacent_intervals hleft.1 hv,
      hleft.2 v ⟨hl.le, le_rfl⟩, hright.2 x ⟨hvx, hx.2⟩]
    ring

theorem Pieces.ac (hp : Pieces P a b)
    (h : ∀ u v, u ≤ v → P u v → AbsolutelyContinuousOnInterval f u v) :
    AbsolutelyContinuousOnInterval f a b := by
  obtain ⟨hi, he⟩ := hp.ftc h
  have hg := hi.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc (a := a) (b := b))
  have hc : AbsolutelyContinuousOnInterval (fun _ => f a) a b :=
    contDiffOn_const.absolutelyContinuousOnInterval
  apply (hg.add hc).congr
  rw [uIcc_of_le hp.le]
  intro x hx
  simp only [Pi.add_apply, he x hx, sub_add_cancel]

theorem PiecewiseC1.ac (hp : PiecewiseC1 f a b) : AbsolutelyContinuousOnInterval f a b := by
  apply Pieces.ac hp
  intro u v huv hf
  rw [← uIcc_of_le huv] at hf
  exact hf.absolutelyContinuousOnInterval


/-! ## Adding phases and closing the cycle -/

variable {μ : Measure G} {D : Data G} {R : Side → ℝ → Region G}
  {u : ℝ → G → ℝ} {Γ : Measure G} {V : G → ℝ} {B : Side → G → ℝ} {L : ℝ}

section
omit [NormedAddCommGroup G] [InnerProductSpace ℝ G]

theorem combine_int {ν ξ : Measure G} {g : G → ℝ} (hp : ν + ξ = μ)
    (hν : Integrable g ν) (hξ : Integrable g ξ) : Integrable g μ :=
  hp ▸ integrable_add_measure.mpr ⟨hν, hξ⟩

theorem combine_ae {ν ξ : Measure G} {p : G → Prop} (hp : ν + ξ = μ)
    (hν : ∀ᵐ x ∂ν, p x) (hξ : ∀ᵐ x ∂ξ, p x) : ∀ᵐ x ∂μ, p x :=
  hp ▸ ae_add_measure_iff.mpr ⟨hν, hξ⟩

theorem split_total
    (hp : μ.restrict (R solid t).dom + μ.restrict (R liquid t).dom = μ)
    (hi : Integrable (u t) μ) :
    total μ u t = regional μ (R solid) u t + regional μ (R liquid) u t := by
  exact (congrArg (fun ν => ∫ x, u t x ∂ν) hp.symm).trans
    (integral_add_measure hi.restrict hi.restrict)

/-- The sum of the two phase integrals has an absolutely continuous
representative with the actual endpoint values. Partitions may differ. -/
theorem total_ac (hp : ∀ r ∈ Icc a b,
    μ.restrict (R solid r).dom + μ.restrict (R liquid r).dom = μ)
    (hi : ∀ r ∈ Icc a b, Integrable (u r) μ)
    (h : ∀ i, PiecewiseC1 (regional μ (R i) u) a b) :
    AbsolutelyContinuousOnInterval (total μ u) a b := by
  apply ((h solid).ac.add (h liquid).ac).congr
  rw [uIcc_of_le (Pieces.le (h solid))]
  exact fun r hr => (split_total (hp r hr) (hi r hr)).symm

end

theorem States.energy_periodic (hs : States μ D a b) :
    total μ D.h b = total μ D.h a :=
  integral_congr_ae hs.periodic

theorem States.entropy_periodic (hs : States μ D a b) :
    total μ D.s b = total μ D.s a := by
  apply integral_congr_ae
  filter_upwards [hs.periodic, hs.temperature_periodic] with x hx ht
  simp only [Data.s, hx, ht]

section
omit [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- The jump times speed is integrable by subtraction. -/
theorem transport_int (h : ∀ i, Reynolds μ (R i) Γ i V u (B i) t)
    (hj : ∀ᵐ y ∂Γ, B liquid y - B solid y = L) :
    Integrable (fun y => L * V y) Γ := by
  apply ((h liquid).transport.sub (h solid).transport).congr
  filter_upwards [hj] with y hy
  simp only [Pi.sub_apply, ← hy, sub_mul]

/-- Both Reynolds formulas follow from this lemma. The minus sign comes
from the outward speed of the liquid being -V. -/
theorem reynolds_sum
    (hp : ∀ r ∈ Icc a b, μ.restrict (R solid r).dom + μ.restrict (R liquid r).dom = μ)
    (hi : ∀ r ∈ Icc a b, Integrable (u r) μ) (ht : t ∈ Ioo a b)
    (h : ∀ i, Reynolds μ (R i) Γ i V u (B i) t)
    (hj : ∀ᵐ y ∂Γ, B liquid y - B solid y = L) :
    HasDerivAt (total μ u)
      ((∫ x, partialTime u t x ∂μ) - ∫ y, L * V y ∂Γ) t := by
  have hsum := (h solid).formula.add (h liquid).formula
  have hb : (∫ x, partialTime u t x ∂μ) =
      (∫ x in (R solid t).dom, partialTime u t x ∂μ) +
      (∫ x in (R liquid t).dom, partialTime u t x ∂μ) :=
    split_total (u := partialTime u) (hp t (mem_Icc_of_Ioo ht))
      (combine_int (hp t (mem_Icc_of_Ioo ht)) (h solid).bulk (h liquid).bulk)
  have hΓ : (∫ y, L * V y ∂Γ) =
      (∫ y, B liquid y * V y ∂Γ) - (∫ y, B solid y * V y ∂Γ) := by
    rw [← integral_sub (h liquid).transport (h solid).transport]
    apply integral_congr_ae
    filter_upwards [hj] with y hy
    rw [← hy, sub_mul]
  rw [hb, hΓ]
  have he : total μ u =ᶠ[𝓝 t] regional μ (R solid) u + regional μ (R liquid) u := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
    exact split_total (hp r hr) (hi r hr)
  convert (hsum.congr_of_eventuallyEq he) using 1
  simp only [Side.sign]
  ring

end

/-! ## Spatial tests, including all integrability estimates -/

variable {r : Region G} {F : Medium G G} {J : G → G} {d : G → ℝ}
  {N : Trace G} {i : Side} {w z : ℝ}

theorem paired_int {g : G → G} (hg : MemLp g 2 μ) (hJ : MemLp J 2 μ) :
    Integrable (fun x => ⟪g x, J x⟫_ℝ) μ :=
  (hg.norm.integrable_mul hJ.norm).mono'
    (hg.aestronglyMeasurable.inner hJ.aestronglyMeasurable)
    (.of_forall fun _ => norm_inner_le_norm _ _)

theorem Temperature.positive_on (hT : Temperature μ r F t m M) :
    MapsTo (F.T t) (closure r.dom) (Ioi 0) :=
  fun _ hx => lt_of_lt_of_le hT.positive (hT.range hx).1

variable [OpensMeasurableSpace G]

theorem Temperature.has_gradient (hT : Temperature μ r F t m M)
    (hf : ContDiffOn ℝ 1 f (Ioi 0)) :
    ∀ᵐ x ∂μ.restrict r.dom, HasFDerivAt (f ∘ F.T t)
      (innerSL ℝ (deriv f (F.T t x) • F.gradT t x)) x := by
  filter_upwards [hT.gradient, ae_restrict_mem hT.interior.measurableSet] with x hx hxr
  have hp := hT.positive_on (subset_closure hxr)
  have hd := (hf.differentiableOn_one (F.T t x) hp).differentiableAt (isOpen_Ioi.mem_nhds hp)
  rw [map_smul]
  exact hd.hasDerivAt.comp_hasFDerivAt x hx

/-- A continuous function of positive bounded temperature is an L∞
multiplier. This lemma also applies to the derivative of any allowed test. -/
theorem Temperature.weight (hT : Temperature μ r F t m M)
    (hf : ContinuousOn f (Ioi 0)) :
    MemLp (f ∘ F.T t) ⊤ (μ.restrict r.dom) := by
  have hc := hf.comp hT.continuous hT.positive_on
  obtain ⟨C, hC⟩ := hT.compact.exists_bound_of_continuousOn hc
  apply memLp_top_of_bound
    ((hc.mono subset_closure).aestronglyMeasurable hT.interior.measurableSet) C
  filter_upwards [ae_restrict_mem hT.interior.measurableSet] with x hx
  exact hC x (subset_closure hx)

theorem Green.test_int (hg : Green μ r Γ i J d N) (hT : Temperature μ r F t m M)
    (hf : ContDiffOn ℝ 1 f (Ioi 0)) :
    Integrable (fun x => f (F.T t x) * d x + deriv f (F.T t x) *
      ⟪F.gradT t x, J x⟫_ℝ) (μ.restrict r.dom) :=
  (hg.div.mul_of_top_right (hT.weight hf.continuousOn)).add
    ((paired_int hT.square hg.field).mul_of_top_right
      (hT.weight (hf.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl)))

/-- Test a single phase with the actual composition φ = f ∘ T. Its gradient
is obtained by the Fréchet chain rule. On the driven patch either T = w or
the normal flux vanishes. Both alternatives give the same tested formula. -/
theorem Green.test (hg : Green μ r Γ i J d N) (hT : Temperature μ r F t m M)
    (hw : ∀ᵐ y ∂r.driven, F.T t y = w ∨ N.wall y = 0)
    (hn : ∀ᵐ y ∂r.insulated, N.sealed y = 0)
    (hm : ∀ᵐ y ∂Γ, F.T t y = z)
    (hf : ContDiffOn ℝ 1 f (Ioi 0)) :
    (∫ x in r.dom, f (F.T t x) * d x + deriv f (F.T t x) * ⟪F.gradT t x, J x⟫_ℝ ∂μ) =
      f w * (∫ y, N.wall y ∂r.driven) + i.sign * ∫ y, f z * N.front y ∂Γ := by
  have hφ := hf.continuousOn.comp hT.continuous hT.positive_on
  have hφ' := hf.comp hT.smooth (hT.positive_on.mono_left subset_closure)
  have hv : MemLp (fun x => deriv f (F.T t x) • F.gradT t x) 2 (μ.restrict r.dom) :=
    (hT.weight (hf.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl)).smul hT.square
  have he := hg.formula _ _ hφ hφ' hv (hT.has_gradient hf)
  have hd : (fun y => f (F.T t y) * N.wall y) =ᵐ[r.driven] fun y => f w * N.wall y := by
    filter_upwards [hw] with y hy
    rcases hy with h | h <;> simp [h]
  have hs : (fun y => f (F.T t y) * N.sealed y) =ᵐ[r.insulated] fun _ => 0 := by
    filter_upwards [hn] with y hy
    simp [hy]
  have hi : (fun y => f (F.T t y) * N.front y) =ᵐ[Γ] fun y => f z * N.front y := by
    filter_upwards [hm] with y hy
    rw [hy]
  simp only [Function.comp_apply, real_inner_smul_left] at he
  specialize he (hg.test_int hT hf) ((hg.wall.const_mul _).congr hd.symm)
    (integrable_zero _ _ _ |>.congr hs.symm) ((hg.front.const_mul _).congr hi.symm)
  rw [he, integral_congr_ae hd, integral_congr_ae hs, integral_congr_ae hi,
    integral_zero, add_zero, integral_const_mul]

/-- The internal flux in the sum is minus the liquid-minus-solid jump. -/
theorem green_sum {N : Side → Trace G}
    (hp : μ.restrict (R solid t).dom + μ.restrict (R liquid t).dom = μ)
    (hg : ∀ i, Green μ (R i t) Γ i J d (N i))
    (hT : ∀ i, Temperature μ (R i t) F t m M)
    (hw : ∀ i, ∀ᵐ y ∂(R i t).driven, F.T t y = w ∨ (N i).wall y = 0)
    (hn : ∀ i, ∀ᵐ y ∂(R i t).insulated, (N i).sealed y = 0)
    (hm : ∀ᵐ y ∂Γ, F.T t y = z)
    (hf : ContDiffOn ℝ 1 f (Ioi 0)) :
    (∫ x, f (F.T t x) * d x + deriv f (F.T t x) * ⟪F.gradT t x, J x⟫_ℝ ∂μ) =
      f w * ((∫ y, (N solid).wall y ∂(R solid t).driven) +
        (∫ y, (N liquid).wall y ∂(R liquid t).driven)) -
      ∫ y, f z * ((N liquid).front y - (N solid).front y) ∂Γ := by
  have he := congrArg (fun ν => ∫ x, f (F.T t x) * d x +
    deriv f (F.T t x) * ⟪F.gradT t x, J x⟫_ℝ ∂ν) hp.symm
  refine he.trans ?_
  rw [integral_add_measure ((hg solid).test_int (hT solid) hf) ((hg liquid).test_int (hT liquid) hf),
      (hg solid).test (hT solid) (hw solid) (hn solid) hm hf,
      (hg liquid).test (hT liquid) (hw liquid) (hn liquid) hm hf]
  simp_rw [mul_sub (f z)]
  rw [integral_sub ((hg liquid).front.const_mul _) ((hg solid).front.const_mul _)]
  simp only [Side.sign]
  ring

/-! ## Physics at a regular instant -/

section
omit [OpensMeasurableSpace G]

theorem Branch.chain {h s T : ℝ → ℝ} (hb : Branch h s T t) :
    deriv s t = deriv h t / T t := by
  rcases hb with ⟨hd, S, hs, hS⟩ | ⟨hd, H, S, hh, hs, hH, hS⟩
  · rw [((hS.comp t hd.hasDerivAt).congr_of_eventuallyEq hs).deriv]
    ring
  · rw [((hS.comp t hd.hasDerivAt).congr_of_eventuallyEq hs).deriv,
      ((hH.hasDerivAt.comp t hd.hasDerivAt).congr_of_eventuallyEq hh).deriv]
    ring

/-- Local thermodynamic chain rule in the bulk, with physical time
derivatives and the material point fixed. -/
theorem Local.chain (hl : Local μ D t) :
    ∀ᵐ x ∂μ, partialTime D.s t x = partialTime D.h t x / D.F.T t x := by
  exact hl.thermo.mono fun _ he => he.chain

/-- Where the velocity is nonzero, the liquid fraction is locally one.
In the stationary region no differentiability of χ at x is needed. -/
theorem Local.advection (hl : Local μ D t)
    (hp : μ.restrict (D.R solid t).dom + μ.restrict (D.R liquid t).dom = μ) :
    ∀ᵐ x ∂μ, fderiv ℝ (D.advected t) x (D.U t x) = D.c * D.adv t x := by
  have hg := combine_ae hp (hl.temperature solid).gradient (hl.temperature liquid).gradient
  filter_upwards [hl.fluid, hg] with x hu hx
  rcases hu with h | h
  · simp [Data.adv, h]
  have hd : HasFDerivAt (D.advected t) (D.c • innerSL ℝ (D.F.gradT t x)) x := by
    apply ((hx.const_mul D.c).add_const D.L).congr_of_eventuallyEq
    filter_upwards [h] with y hy
    simp [Data.advected, hy]
  rw [hd.fderiv]
  rfl

theorem Local.heat_eq (hl : Local μ D t)
    (hp : μ.restrict (D.R solid t).dom + μ.restrict (D.R liquid t).dom = μ) :
    ∀ᵐ x ∂μ, partialTime D.h t x + D.c * D.adv t x = D.divQ t x := by
  filter_upwards [hl.pde, hl.advection hp] with x hx h
  rwa [← h]

end

theorem Local.range (hl : Local μ D t)
    (hp : μ.restrict (D.R solid t).dom + μ.restrict (D.R liquid t).dom = μ) :
    ∀ᵐ x ∂μ, D.F.T t x ∈ Icc D.m D.M := by
  have h : ∀ i, ∀ᵐ x ∂μ.restrict (D.R i t).dom, D.F.T t x ∈ Icc D.m D.M := by
    intro i
    filter_upwards [ae_restrict_mem (hl.temperature i).interior.measurableSet] with x hx
    exact (hl.temperature i).range (subset_closure hx)
  exact combine_ae hp (h solid) (h liquid)

theorem green_heat (hl : Local μ D t) (hc : Calculus μ D t)
    (hp : μ.restrict (D.R solid t).dom + μ.restrict (D.R liquid t).dom = μ)
    (hf : ContDiffOn ℝ 1 f (Ioi 0)) :
    (∫ x, f (D.F.T t x) * D.divQ t x + deriv f (D.F.T t x) * power D.F t x ∂μ) =
      f (D.Tw t) * D.input t - ∫ y, f D.Tm * D.jump t y ∂D.Γ t :=
  green_sum (N := fun i => D.qN i t) hp hc.heat hl.temperature
    (fun i => (hl.wall i).mono fun _ h => Or.inl h) hl.insulation hl.melt hf

theorem green_velocity (hl : Local μ D t) (hc : Calculus μ D t)
    (hp : μ.restrict (D.R solid t).dom + μ.restrict (D.R liquid t).dom = μ)
    (hf : ContDiffOn ℝ 1 f (Ioi 0)) :
    (∫ x, f (D.F.T t x) * D.divU t x + deriv f (D.F.T t x) * D.adv t x ∂μ) = 0 := by
  have he := green_sum (N := fun i => D.uN i t) (w := D.Tw t) hp hc.velocity hl.temperature
    (fun i => (hl.noFlowD i).mono fun _ h => Or.inr h) hl.noFlowN hl.melt hf
  have hz (i : Side) : (∫ y, (D.uN i t).wall y ∂(D.R i t).driven) = 0 :=
    integral_eq_zero_of_ae (hl.noFlowD i)
  have hi : (∫ y, f D.Tm * ((D.uN liquid t).front y - (D.uN solid t).front y) ∂D.Γ t) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hl.transmission] with y hy
    simp [hy]
  rw [hz, hz, hi, add_zero, mul_zero, sub_zero] at he
  exact he

/-- A single estimate covers u·∇T, u·∇T/T and (∇T·K∇T)/T². -/
theorem weighted_int (hl : Local μ D t)
    (hp : μ.restrict (D.R solid t).dom + μ.restrict (D.R liquid t).dom = μ)
    (hJ : ∀ i, MemLp J 2 (μ.restrict (D.R i t).dom))
    (hf : ContinuousOn f (Ioi 0)) :
    Integrable (fun x => f (D.F.T t x) * ⟪D.F.gradT t x, J x⟫_ℝ) μ := by
  have h (i : Side) := (paired_int (hl.temperature i).square (hJ i)).mul_of_top_right
    ((hl.temperature i).weight hf)
  exact combine_int hp (h solid) (h liquid)

theorem log_adv_int (hl : Local μ D t) (hc : Calculus μ D t)
    (hp : μ.restrict (D.R solid t).dom + μ.restrict (D.R liquid t).dom = μ) :
    Integrable (fun x => D.adv t x / D.F.T t x) μ := by
  have hi : ContinuousOn (fun v : ℝ => v⁻¹) (Ioi 0) :=
    continuousOn_id.inv₀ fun _ hx => (show (0 : ℝ) < _ from hx).ne'
  apply (weighted_int hl hp (fun i => (hc.velocity i).field) hi).congr
  exact .of_forall fun x => by simp only [Data.adv, div_eq_mul_inv, mul_comm]

theorem prod_int (hl : Local μ D t) (hc : Calculus μ D t)
    (hp : μ.restrict (D.R solid t).dom + μ.restrict (D.R liquid t).dom = μ) :
    Integrable (entropyDensity D.F t) μ := by
  have hi : ContinuousOn (fun v : ℝ => (v ^ 2)⁻¹) (Ioi 0) :=
    (continuousOn_id.pow 2).inv₀ fun _ hx => pow_ne_zero 2 (show (0 : ℝ) < _ from hx).ne'
  apply (weighted_int hl hp (fun i => (hc.heat i).field) hi).congr
  exact .of_forall fun x => by rw [entropyDensity, div_eq_mul_inv, mul_comm]; rfl

/-- The full Thermo interface also holds on a single stroke.
This local result has no periodicity or time integrability assumptions. -/
theorem phaseLaws_at
    (hpart : ∀ r ∈ Icc a b, μ.restrict (D.R solid r).dom + μ.restrict (D.R liquid r).dom = μ)
    (hh : ∀ r ∈ Icc a b, Integrable (D.h r) μ)
    (hs : ∀ r ∈ Icc a b, Integrable (D.s r) μ)
    (ht : t ∈ Ioo a b)
    (hl : Local μ D t) (hc : Calculus μ D t) :
    PhaseLaws μ D.F (D.account μ) (total μ D.s) t (D.slice t) := by
  have hp := hpart t (mem_Icc_of_Ioo ht)
  exact {
    heat_eq := hl.heat_eq hp
    chain := hl.chain
    incompressible := hl.incompressible
    stefan := hl.stefan
    reynolds_heat := (reynolds_sum (B := fun i => D.hΓ i t)
      hpart hh ht hc.h hl.enthalpy).deriv
    reynolds_entropy := (reynolds_sum (B := fun i => D.sΓ i t)
      hpart hs ht hc.s hl.entropy).deriv
    green_velocity := fun _ hf => green_velocity hl hc hp hf
    green_heat := fun _ hf => green_heat hl hc hp hf
    h_int := combine_int hp (hc.h solid).bulk (hc.h liquid).bulk
    s_int := combine_int hp (hc.s solid).bulk (hc.s liquid).bulk
    adv_int := combine_int hp
      (paired_int (hl.temperature solid).square (hc.velocity solid).field)
      (paired_int (hl.temperature liquid).square (hc.velocity liquid).field)
    log_adv_int := log_adv_int hl hc hp
    prod_int := prod_int hl hc hp
  }


theorem phaseLaws (hs : States μ D a b) (ht : t ∈ Ioo a b)
    (hl : Local μ D t) (hc : Calculus μ D t) :
    PhaseLaws μ D.F (D.account μ) (total μ D.s) t (D.slice t) :=
  phaseLaws_at hs.partition hs.h hs.s ht hl hc

/-! ## Passage to the cycle -/

section
omit [OpensMeasurableSpace G]

theorem interior_ae : ∀ᵐ t ∂volume.restrict (Ioc a b), t ∈ Ioo a b := by
  rw [← restrict_Ioo_eq_restrict_Ioc]
  exact ae_restrict_mem measurableSet_Ioo

/-- The only use of the wall's uniform positive lower bound in the
accounting argument is to control the reciprocal multiplier. -/
theorem States.accounting (hs : States μ D a b)
    (hac : AbsolutelyContinuousOnInterval (total μ D.h) a b) :
    Accounting (D.account μ) a b := by
  have hi : IntegrableOn (deriv (total μ D.h)) (Ioc a b) := hac.intervalIntegrable_deriv.1
  have hb : MemLp (fun r => (D.Tw r)⁻¹) ⊤ (volume.restrict (Ioc a b)) := by
    apply memLp_top_of_bound hs.measurable.inv₀ (D.m)⁻¹
    filter_upwards [hs.wall] with r hr
    change ‖(D.Tw r)⁻¹‖ ≤ D.m⁻¹
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hs.lower.trans_le hr.1))]
    simpa only [one_div] using one_div_le_one_div_of_le hs.lower hr.1
  refine ⟨hs.time, hs.ambient, hac, hs.energy_periodic, .of_forall (fun _ => rfl), ?_,
    hs.wall.mono (fun _ h => hs.lower.trans_le h.1)⟩
  apply (hi.sub ((hi.mul_of_top_right hb).const_mul D.ambient)).congr
  filter_upwards with r
  simp only [Pi.sub_apply, Pi.mul_apply, exergyFlux, Data.account, div_eq_mul_inv]
  ring

theorem accounting (hs : States μ D a b)
    (hh : ∀ i, PiecewiseC1 (regional μ (D.R i) D.h) a b) :
    Accounting (D.account μ) a b :=
  hs.accounting (total_ac hs.partition hs.h hh)

/-- No time integrability of the entropy production rate is built into
Thermo.Regular. The local balance and absolute continuity imply it. -/
theorem rate_integrable {A : Boundary} {S : ℝ → ℝ} {sl : ℝ → Slice G G}
    (ha : Accounting A a b) (hr : Regular μ F A a b S sl) :
    IntegrableOn (entropyRate μ F) (Ioc a b) := by
  apply (hr.ac.intervalIntegrable_deriv.1.sub ha.entropy_integrable).congr
  filter_upwards [hr.laws, ha.rate] with r hq he
  rw [Pi.sub_apply, hq.entropy_balance, he, add_sub_cancel_left]

end

theorem regular_of_ac (hs : States μ D a b)
    (hac : AbsolutelyContinuousOnInterval (total μ D.s) a b)
    (hl : ∀ᵐ r ∂volume.restrict (Ioc a b), Local μ D r)
    (hc : ∀ᵐ r ∂volume.restrict (Ioc a b), Calculus μ D r) :
    Regular μ D.F (D.account μ) a b (total μ D.s) D.slice := by
  refine ⟨hac, hs.entropy_periodic, ?_⟩
  filter_upwards [interior_ae, hl, hc] with r hr hlr hcr
  exact phaseLaws hs hr hlr hcr

/-- Stronger entry point for Thermo.Regular. No total entropy function,
its periodicity, or a tested PDE is provided by the caller. -/
theorem regular (hs : States μ D a b)
    (hs' : ∀ i, PiecewiseC1 (regional μ (D.R i) D.s) a b)
    (hl : ∀ᵐ r ∂volume.restrict (Ioc a b), Local μ D r)
    (hc : ∀ᵐ r ∂volume.restrict (Ioc a b), Calculus μ D r) :
    Regular μ D.F (D.account μ) a b (total μ D.s) D.slice :=
  regular_of_ac hs (total_ac hs.partition hs.s hs') hl hc

theorem physical (hs : States μ D a b)
    (hl : ∀ᵐ r ∂volume.restrict (Ioc a b), Local μ D r) :
    ∀ᵐ r ∂volume.restrict (Ioc a b), 0 < (D.slice r).melt ∧ ∀ᵐ x ∂μ, 0 < D.F.T r x := by
  filter_upwards [interior_ae, hl] with r hr hlr
  exact ⟨hs.melt, (hlr.range (hs.partition r (mem_Icc_of_Ioo hr))).mono
    fun _ h => hs.lower.trans_le h.1⟩

/-- All rates in the three cycle integrals are integrable. The inner
integrals of entropy production exist at almost every time by prod_int.
In particular rate measurability does not need a separate hypothesis. -/
theorem integrability (hs : States μ D a b)
    (hh : ∀ i, PiecewiseC1 (regional μ (D.R i) D.h) a b)
    (hs' : ∀ i, PiecewiseC1 (regional μ (D.R i) D.s) a b)
    (hl : ∀ᵐ r ∂volume.restrict (Ioc a b), Local μ D r)
    (hc : ∀ᵐ r ∂volume.restrict (Ioc a b), Calculus μ D r) :
    (∀ᵐ r ∂volume.restrict (Ioc a b), Integrable (entropyDensity D.F r) μ) ∧
    IntegrableOn (entropyRate μ D.F) (Ioc a b) ∧
    IntegrableOn (fun r => deriv (total μ D.h) r / D.Tw r) (Ioc a b) ∧
    IntegrableOn (fun r => max (exergyFlux (D.account μ) r) 0) (Ioc a b) ∧
    IntegrableOn (fun r => max (-(exergyFlux (D.account μ) r)) 0) (Ioc a b) := by
  have ha := accounting hs hh
  have hr := regular hs hs' hl hc
  exact ⟨hr.laws.mono fun _ h => h.prod_int, rate_integrable ha hr,
    ha.entropy_integrable, ha.flux.pos_part, ha.flux.neg_part⟩

omit [OpensMeasurableSpace G] in
/-- The normal traces give an integrable flux jump. Stefan then controls
the actual speed when the latent coefficient is positive. For a smooth
law with zero latent coefficient there is no phase interface. -/
theorem speed_integrable (hl : Local μ D t) (hc : Calculus μ D t)
    (hL : 0 < D.L ∨ D.Γ t = 0) :
    Integrable (D.V t) (D.Γ t) ∧ Integrable (D.jump t) (D.Γ t) := by
  have hj : Integrable (D.jump t) (D.Γ t) :=
    (hc.heat liquid).front.sub (hc.heat solid).front
  refine ⟨?_, hj⟩
  rcases hL with hL | hΓ
  · exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr
      (neg_ne_zero.mpr hL.ne')) _).mp (hj.congr hl.stefan)
  · rw [hΓ]
    exact integrable_zero_measure

/-- Supply the complete integrability premise of Thermo.cyclic_regular.
The two composition estimates use the bounded multiplier lemma for f
and f′ on the actual temperature range, and L² pairing in each phase. -/
theorem tests_integrable (hs : States μ D a b)
    (hl : ∀ᵐ t ∂volume.restrict (Ioc a b), Local μ D t)
    (hc : ∀ᵐ t ∂volume.restrict (Ioc a b), Calculus μ D t) :
    ∀ᵐ t ∂volume.restrict (Ioc a b),
      Integrable (D.slice t).Vn (D.slice t).surface ∧
      Integrable (D.slice t).jumpFlux (D.slice t).surface ∧
      ∀ f : ℝ → ℝ, ContDiffOn ℝ 1 f (Ioi 0) →
        Integrable (fun x => f (D.F.T t x) * (D.slice t).divU x +
          deriv f (D.F.T t x) * (D.slice t).advT x) μ ∧
        Integrable (fun x => f (D.F.T t x) * (D.slice t).divFlux x +
          deriv f (D.F.T t x) * power D.F t x) μ := by
  have hL : ∀ᵐ t ∂volume.restrict (Ioc a b), 0 < D.L ∨ D.Γ t = 0 := by
    rcases hs.latent with h | h
    · exact .of_forall fun _ => Or.inl h
    · exact h.2.mono fun _ hΓ => Or.inr hΓ
  filter_upwards [interior_ae, hl, hc, hL] with r hr hlr hcr hLr
  obtain ⟨hv, hj⟩ := speed_integrable hlr hcr hLr
  have hp := hs.partition r (mem_Icc_of_Ioo hr)
  refine ⟨hv, hj, fun f hf => ?_⟩
  exact ⟨combine_int hp ((hcr.velocity solid).test_int (hlr.temperature solid) hf)
    ((hcr.velocity liquid).test_int (hlr.temperature liquid) hf),
    combine_int hp ((hcr.heat solid).test_int (hlr.temperature solid) hf)
    ((hcr.heat liquid).test_int (hlr.temperature liquid) hf)⟩

/-- Equation (clausius) in Theorem 4 with Q̇in defined by the actual
energy derivative, independently of the wall flux. -/
theorem clausius (hs : States μ D a b)
    (hh : ∀ i, PiecewiseC1 (regional μ (D.R i) D.h) a b)
    (hs' : ∀ i, PiecewiseC1 (regional μ (D.R i) D.s) a b)
    (hl : ∀ᵐ r ∂volume.restrict (Ioc a b), Local μ D r)
    (hc : ∀ᵐ r ∂volume.restrict (Ioc a b), Calculus μ D r) :
    sigma μ D.F a b = -(∫ r in Ioc a b, deriv (total μ D.h) r / D.Tw r) ∧
    0 ≤ sigma μ D.F a b ∧
    xiIn (D.account μ) a b - xiOut (D.account μ) a b = D.ambient * sigma μ D.F a b :=
  cyclic_regular (accounting hs hh) (regular hs hs' hl hc) hs.conductivity (physical hs hl)
    (tests_integrable hs hl hc)

/-- Identification of the boundary heat input, also valid for convection. -/
theorem input_ae (hs : States μ D a b)
    (hl : ∀ᵐ r ∂volume.restrict (Ioc a b), Local μ D r)
    (hc : ∀ᵐ r ∂volume.restrict (Ioc a b), Calculus μ D r) :
    deriv (total μ D.h) =ᵐ[volume.restrict (Ioc a b)] D.input := by
  filter_upwards [interior_ae, hl, hc] with r hr hlr hcr
  exact (phaseLaws hs hr hlr hcr).wall_flux

/-! ## A second entry point from field regularity

Finite phasewise time slabs are enough even when derivatives grow near
the cuts. Absolute continuity uses the *open-interval* differentiability
from transport, together with integrability of the derivative furnished
by the entropy balance. An almost everywhere derivative by itself would
not justify this step.
-/

theorem Pieces.imply {Q : ℝ → ℝ → Prop} (hp : Pieces P a b)
    (h : ∀ l r, a ≤ l → l ≤ r → r ≤ b → P l r → Q l r) : Pieces Q a b := by
  induction hp with
  | one hlr hP => exact .one hlr (h _ _ le_rfl hlr le_rfl hP)
  | join hl hr ihl ihr =>
    exact .join (ihl fun l r al lr rb => h l r al lr (rb.trans hr.le))
      (ihr fun l r al lr rb => h l r (hl.le.trans al) lr rb)

theorem Pieces.ae {p : ℝ → Prop} (hp : Pieces (fun l r => ∀ t ∈ Ioo l r, p t) a b) :
    ∀ᵐ t ∂volume.restrict (Ioc a b), p t := by
  induction hp with
  | one _ h => exact interior_ae.mono h
  | join hl hr ihl ihr =>
    rw [← Ioc_union_Ioc_eq_Ioc hl.le hr.le, ae_restrict_union_iff]
    exact ⟨ihl, ihr⟩

theorem ac_of_open_deriv (hab : a ≤ b) (h : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ f t)
    (hi : IntervalIntegrable (deriv f) volume a b) :
    AbsolutelyContinuousOnInterval f a b := by
  have hg := hi.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc (a := a) (b := b))
  have hc : AbsolutelyContinuousOnInterval (fun _ => f a) a b :=
    contDiffOn_const.absolutelyContinuousOnInterval
  apply (hg.add hc).congr
  rw [uIcc_of_le hab]
  intro x hx
  have hsub : uIcc a x ⊆ uIcc a b := by
    rw [uIcc_of_le hx.1, uIcc_of_le hab]
    exact Icc_subset_Icc le_rfl hx.2
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    (h.mono (Icc_subset_Icc le_rfl hx.2))
    (fun t ht => (hd t (Ioo_subset_Ioo le_rfl hx.2 ht)).hasDerivAt) (hi.mono_set hsub)
  simp only [Pi.add_apply, he, sub_add_cancel]

theorem Pieces.ac_of_deriv (hp : Pieces P a b)
    (h : ContinuousOn f (Icc a b)) (hi : IntegrableOn (deriv f) (Ioc a b))
    (hd : ∀ l r, a ≤ l → r ≤ b → P l r → ∀ t ∈ Ioo l r, DifferentiableAt ℝ f t) :
    AbsolutelyContinuousOnInterval f a b := by
  have hac : Pieces (AbsolutelyContinuousOnInterval f) a b := by
    apply hp.imply
    intro l r al lr rb hP
    apply ac_of_open_deriv lr (h.mono (Icc_subset_Icc al rb)) (hd l r al rb hP)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le lr).mpr (hi.mono_set (Ioc_subset_Ioc al rb))
  exact hac.ac fun _ _ _ h => h

section
omit [OpensMeasurableSpace G]

theorem Slabs.calculus (hd : Slabs μ D a b) :
    ∀ᵐ t ∂volume.restrict (Ioc a b), Calculus μ D t := by
  filter_upwards [hd.transport.ae, hd.heat, hd.velocity] with t htr hq hu
  exact ⟨hq, hu, fun i => (htr i).1, fun i => (htr i).2⟩

theorem Slabs.entropy_continuous (hd : Slabs μ D a b) (hs : States μ D a b) :
    ContinuousOn (total μ D.s) (Icc a b) := by
  obtain ⟨B, hB, hb⟩ := hd.domination
  intro r hr
  apply tendsto_integral_filter_of_dominated_convergence (F := D.s) (f := D.s r) B _ _ hB
  · filter_upwards [hd.sections r hr] with x hx
    exact hx.2.2.tendsto.comp (hx.1.prodMk hx.2.1).tendsto
  · filter_upwards [self_mem_nhdsWithin] with v hv
    exact (hs.s v hv).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with v hv
    exact hb v hv

/-- Entropy is differentiable at each interior slab time by adding
Reynolds derivatives. No jump or Stefan assumption is needed for this. -/
theorem Slabs.entropy_ac_of_integrable (hd : Slabs μ D a b) (hs : States μ D a b)
    (hi : IntegrableOn (deriv (total μ D.s)) (Ioc a b)) :
    AbsolutelyContinuousOnInterval (total μ D.s) a b := by
  apply hd.transport.ac_of_deriv (hd.entropy_continuous hs) hi
  intro l r al rb htr v hv
  have hvl := al.trans_lt hv.1
  have hvr := hv.2.trans_le rb
  have h := (htr v hv solid).2.formula.add (htr v hv liquid).2.formula
  apply h.differentiableAt.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hvl hvr] with x hx
  exact split_total (hs.partition x hx) (hs.s x hx)

end

/-- Pointwise-in-time majorant for the entropy rate. -/
theorem rate_upper (hs : States μ D a b) (ht : t ∈ Ioo a b)
    (hl : Local μ D t) (hc : Calculus μ D t) {C : ℝ}
    (hK : ∀ᵐ x ∂μ, ∀ v : G, ⟪v, D.F.K x v⟫_ℝ ≤ C * ‖v‖ ^ 2) :
    ‖entropyRate μ D.F t‖ ≤ (C / D.m ^ 2) * ∫ x, ‖D.F.gradT t x‖ ^ 2 ∂μ := by
  have hp := hs.partition t (mem_Icc_of_Ioo ht)
  have hi := combine_int hp (hl.temperature solid).square.norm.integrable_sq
    (hl.temperature liquid).square.norm.integrable_sq
  rw [Real.norm_eq_abs, abs_of_nonneg (entropyRate_nonneg hs.conductivity t),
    ← integral_const_mul]
  apply integral_mono_ae (prod_int hl hc hp) (hi.const_mul _)
  filter_upwards [hl.range hp, hK, power_nonneg hs.conductivity t] with x hx hk he
  have hm := hs.lower
  unfold entropyDensity
  calc
    _ ≤ power D.F t x / D.m ^ 2 :=
      div_le_div_of_nonneg_left he (by positivity) (pow_le_pow_left₀ hm.le hx.1 2)
    _ ≤ (C * ‖D.F.gradT t x‖ ^ 2) / D.m ^ 2 :=
      div_le_div_of_nonneg_right (hk _) (sq_nonneg _)
    _ = _ := by ring

/-- Derive time measurability from the a.e. balance. Integrability follows
from the L² gradient bound, without an integral of a singular derivative. -/
theorem Slabs.rate_integrable (hd : Slabs μ D a b) (hs : States μ D a b)
    (hl : ∀ᵐ t ∂volume.restrict (Ioc a b), Local μ D t) :
    IntegrableOn (entropyRate μ D.F) (Ioc a b) := by
  have ha := hs.accounting hd.energy
  obtain ⟨C, hK⟩ := hd.upper
  apply (hd.gradient.const_mul (C / D.m ^ 2)).mono'
  · apply ((stronglyMeasurable_deriv (total μ D.s)).aestronglyMeasurable.sub
      ha.entropy_integrable.aestronglyMeasurable).congr
    filter_upwards [interior_ae, hl, hd.calculus] with r hr hlr hcr
    rw [Pi.sub_apply, (phaseLaws hs hr hlr hcr).entropy_balance]
    exact add_sub_cancel_left _ _
  · filter_upwards [interior_ae, hl, hd.calculus] with r hr hlr hcr
    exact rate_upper hs hr hlr hcr hK

theorem Slabs.entropy_ac (hd : Slabs μ D a b) (hs : States μ D a b)
    (hl : ∀ᵐ t ∂volume.restrict (Ioc a b), Local μ D t) :
    AbsolutelyContinuousOnInterval (total μ D.s) a b := by
  apply hd.entropy_ac_of_integrable hs
  apply ((hs.accounting hd.energy).entropy_integrable.add (hd.rate_integrable hs hl)).congr
  filter_upwards [interior_ae, hl, hd.calculus] with r hr hlr hcr
  exact (phaseLaws hs hr hlr hcr).entropy_balance.symm

/-- No regularity assumption on the total entropy or the phase integrals. -/
theorem regular_from_fields (hs : States μ D a b) (hd : Slabs μ D a b)
    (hl : ∀ᵐ t ∂volume.restrict (Ioc a b), Local μ D t) :
    Regular μ D.F (D.account μ) a b (total μ D.s) D.slice :=
  regular_of_ac hs (hd.entropy_ac hs hl) hl hd.calculus

theorem clausius_from_fields (hs : States μ D a b) (hd : Slabs μ D a b)
    (hl : ∀ᵐ t ∂volume.restrict (Ioc a b), Local μ D t) :
    sigma μ D.F a b = -(∫ r in Ioc a b, deriv (total μ D.h) r / D.Tw r) ∧
    0 ≤ sigma μ D.F a b ∧
    xiIn (D.account μ) a b - xiOut (D.account μ) a b = D.ambient * sigma μ D.F a b :=
  cyclic_regular (hs.accounting hd.energy) (regular_from_fields hs hd hl)
    hs.conductivity (physical hs hl) (tests_integrable hs hl hd.calculus)

/-! ## Moving front example, including both external identities in one dimension

This checks the *instantaneous* theorem on a nonperiodic stroke. No
Gauss–Green or Reynolds hypothesis remains here. A constant flux in the
solid lets us prove the normal-trace identity by the ordinary FTC, even
for tests whose derivative need not extend continuously to the endpoints.
-/

namespace Stroke

theorem solid_domain (ht : t ≤ 1) :
    rod.restrict (region solid t).dom = volume.restrict (Ioo 0 t) :=
  Measure.restrict_restrict_of_subset (Ioo_subset_Ioo le_rfl ht)

theorem liquid_domain (ht : 0 ≤ t) :
    rod.restrict (region liquid t).dom = volume.restrict (Ioo t 1) :=
  Measure.restrict_restrict_of_subset (Ioo_subset_Ioo ht le_rfl)

theorem partition (t : ℝ) (ht : t ∈ Icc 0 1) :
    rod.restrict (region solid t).dom + rod.restrict (region liquid t).dom = rod := by
  rw [solid_domain ht.2, liquid_domain ht.1, restrict_Ioo_eq_restrict_Ioc,
    restrict_Ioo_eq_restrict_Ioc,
    ← Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
    Ioc_union_Ioc_eq_Ioc ht.1 ht.2, rod, restrict_Ioo_eq_restrict_Ioc]

theorem entropy_state : model.s = step (1 / 2) := by
  funext t x
  simp only [Data.s, model, step]
  split <;> simp

theorem entropy_trace (i : Side) (t : ℝ) :
    model.sΓ i t = fun _ => value (1 / 2) i := by
  funext y
  cases i <;> simp [Data.sΓ, model, value]

theorem step_int (k t : ℝ) : Integrable (step k t) rod := by
  unfold rod
  simpa only [step] using
    (integrable_const (μ := volume.restrict (Ioo (0 : ℝ) 1)) k).indicator
      (measurableSet_Iio (a := t)).compl |>.congr
        (g := step k t) (.of_forall fun x => by
          by_cases h : x < t <;> simp [step, Set.indicator, h])

theorem away (t : ℝ) : ∀ᵐ x ∂rod, x ≠ t := (volume.ae_ne t).filter_mono (ae_mono Measure.restrict_le_self)

theorem step_fixed (k : ℝ) {x : ℝ} (hx : x ≠ t) :
    (fun r => step k r x) =ᶠ[𝓝 t] fun _ => step k t x := by
  rcases hx.lt_or_gt with h | h
  · filter_upwards [Ioi_mem_nhds h] with r hr
    simp [step, h, show x < r from hr]
  · filter_upwards [Iio_mem_nhds h] with r hr
    simp [step, h.not_gt, (show r < x from hr).not_gt]

theorem step_partial (k t : ℝ) : partialTime (step k) t =ᵐ[rod] 0 := by
  filter_upwards [away t] with x hx
  exact ((hasDerivAt_const t (step k t x)).congr_of_eventuallyEq (step_fixed k hx)).deriv

theorem step_region (k : ℝ) (i : Side) (ht : t ∈ Icc 0 1) :
    regional rod (region i) (step k) t = (1 - t) * value k i := by
  unfold regional
  cases i with
  | solid =>
    rw [solid_domain ht.2, value, mul_zero]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact ite_eq_left hx.2
  | liquid =>
    rw [liquid_domain ht.1, value]
    have he : step k t =ᵐ[volume.restrict (Ioo t 1)] fun _ => k := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact ite_eq_right hx.1.not_gt
    rw [integral_congr_ae he, setIntegral_const, Real.volume_real_Ioo_of_le ht.2, smul_eq_mul]

theorem step_reynolds (k : ℝ) (i : Side) (ht : t ∈ Ioo 0 1) :
    Reynolds rod (region i) (Measure.dirac t) i (fun _ => 1) (step k)
      (fun _ => value k i) t := by
  have hz := (step_partial k t).filter_mono (ae_mono
    (Measure.restrict_le_self (μ := rod) (s := (region i t).dom)))
  refine ⟨(integrable_zero _ _ _).congr hz.symm, integrable_const _, ?_⟩
  rw [integral_eq_zero_of_ae hz, integral_dirac, mul_one, zero_add]
  have hd := ((hasDerivAt_id' t).const_sub (1 : ℝ)).mul_const (value k i)
  have he : regional rod (region i) (step k) =ᶠ[𝓝 t] fun r => (1 - r) * value k i := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
    exact step_region k i hr
  convert hd.congr_of_eventuallyEq he using 1
  cases i <;> simp [value, Side.sign]

theorem green_zero {r : Region ℝ} {J : ℝ → ℝ} (i : Side)
    (h : J =ᵐ[rod.restrict r.dom] 0) :
    Green rod r (Measure.dirac t) i J 0 zeroTrace := by
  refine ⟨MemLp.zero.ae_eq h.symm, integrable_zero _ _ _, integrable_zero _ _ _,
    integrable_zero _ _ _, integrable_zero _ _ _, ?_⟩
  intro φ v _ _ _ _ _ _ _ _
  simp only [zeroTrace, Pi.zero_apply, mul_zero, integral_zero, zero_add, add_zero]
  apply integral_eq_zero_of_ae
  filter_upwards [h] with x hx
  simp [hx]

theorem flux_solid : model.Q t =ᵐ[rod.restrict (region solid t).dom] fun _ => 1 := by
  filter_upwards [ae_restrict_mem (show MeasurableSet (region solid t).dom from measurableSet_Ioo)]
    with x hx
  simp [Data.Q, model, (show x < t from hx.2)]

theorem green_solid (ht : t ∈ Ioo 0 1) :
    Green rod (region solid t) (Measure.dirac t) solid (model.Q t) 0 (fluxTrace solid) := by
  have hm : MemLp (model.Q t) 2 (rod.restrict (region solid t).dom) := by
    apply MemLp.ae_eq flux_solid.symm
    rw [solid_domain ht.2.le]
    exact memLp_const _
  refine ⟨hm, integrable_zero _ _ _, integrable_const (μ := Measure.dirac (0 : ℝ)) (-1 : ℝ),
    integrable_zero _ _ _, integrable_const _, ?_⟩
  intro φ v hφ hd _ hv hi _ _ _
  have he : (fun x => φ x * (0 : ℝ → ℝ) x + ⟪v x, model.Q t x⟫_ℝ) =ᵐ[
      rod.restrict (region solid t).dom] deriv φ := by
    filter_upwards [hv, flux_solid] with x hx hq
    rw [hx.hasDerivAt.deriv, hq, innerSL_apply_apply]
    simp
  have hint := hi.congr he
  rw [solid_domain ht.2.le, restrict_Ioo_eq_restrict_Ioc] at hint
  change ContinuousOn φ (closure (Ioo 0 t)) at hφ
  rw [closure_Ioo ht.1.ne] at hφ
  have hg : ∀ x ∈ Ioo 0 t, HasDerivAt φ (deriv φ x) x := by
    intro x hx
    exact ((hd.differentiableOn_one x hx).differentiableAt
      (isOpen_Ioo.mem_nhds hx)).hasDerivAt
  rw [integral_congr_ae he, solid_domain ht.2.le, restrict_Ioo_eq_restrict_Ioc,
    ← intervalIntegral.integral_of_le ht.1.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le hφ hg
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mpr hint)]
  simp [region, fluxTrace, Side.sign]
  ring


theorem flux_liquid : model.Q t =ᵐ[rod.restrict (region liquid t).dom] 0 := by
  filter_upwards [ae_restrict_mem (show MeasurableSet (region liquid t).dom from measurableSet_Ioo)]
    with x hx
  simp [Data.Q, model, (show t < x from hx.1).not_gt]

theorem calculus (ht : t ∈ Ioo 0 1) : Calculus rod model t := by
  constructor
  · rintro (_ | _)
    · exact green_solid ht
    · exact green_zero (r := region liquid t) liquid flux_liquid
  · intro i
    exact green_zero (r := region i t) i (.refl _ _)
  · intro i
    exact step_reynolds 1 i ht
  · intro i
    rw [entropy_state, entropy_trace]
    exact step_reynolds (1 / 2) i ht

theorem temp_solid {x : ℝ} (hx : x ≤ t) : model.F.T t x = 2 + (x - t) := by
  simp [model, min_eq_left (sub_nonpos.mpr hx)]

theorem temp_liquid {x : ℝ} (hx : t ≤ x) : model.F.T t x = 2 := by
  simp [model, min_eq_right (sub_nonneg.mpr hx)]

theorem temperature (ht : t ∈ Ioo 0 1) (i : Side) :
    Temperature rod (region i t) model.F t 1 2 := by
  have hgrad : ∀ᵐ x ∂rod.restrict (region i t).dom,
      HasFDerivAt (model.F.T t) (innerSL ℝ (model.F.gradT t x)) x := by
    filter_upwards [(away t).filter_mono (ae_mono Measure.restrict_le_self)] with x hx
    rw [hasFDerivAt_iff_hasDerivAt, innerSL_apply_apply, Real.inner_apply, mul_one]
    rcases hx.lt_or_gt with h | h
    · rw [show model.F.gradT t x = 1 by simp [model, h]]
      apply (((hasDerivAt_id' x).sub_const t).const_add 2).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds h] with y hy
      exact temp_solid (show y < t from hy).le
    · rw [show model.F.gradT t x = 0 by simp [model, h.not_gt]]
      apply (hasDerivAt_const x (2 : ℝ)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds h] with y hy
      exact temp_liquid (show t < y from hy).le
  have hs : MemLp (model.F.gradT t) 2 (rod.restrict (region i t).dom) :=
    ((calculus ht).heat i).field
  have hc : Continuous (model.F.T t) := by
    change Continuous (fun x : ℝ => 2 + min (x - t) 0)
    fun_prop
  refine ⟨?_, ?_, hc.continuousOn, ?_, one_pos, ?_, hgrad, hs⟩
  · cases i <;> exact isOpen_Ioo
  · cases i <;> exact isCompact_closure_Ioo
  · cases i with
    | solid =>
      have hf : ContDiff ℝ 1 (fun x : ℝ => 2 + (x - t)) := by fun_prop
      exact hf.contDiffOn.congr fun _ hx => temp_solid (show _ < t from hx.2).le
    | liquid =>
      exact (contDiffOn_const (c := (2 : ℝ))).congr fun _ hx =>
        temp_liquid (show t < _ from hx.1).le
  · intro x hx
    cases i with
    | solid =>
      change x ∈ closure (Ioo 0 t) at hx
      rw [closure_Ioo ht.1.ne] at hx
      rw [temp_solid hx.2]
      exact ⟨by linarith [ht.2, hx.1], by linarith [hx.2]⟩
    | liquid =>
      change x ∈ closure (Ioo t 1) at hx
      rw [closure_Ioo ht.2.ne] at hx
      rw [temp_liquid hx.1]
      exact ⟨by norm_num, le_rfl⟩

theorem thermal_branch {x : ℝ} (hx : x ≠ t) :
    Branch (fun r => model.h r x) (fun r => model.s r x) (fun r => model.F.T r x) t := by
  have hd : DifferentiableAt ℝ (fun r => model.F.T r x) t := by
    rcases hx.lt_or_gt with h | h
    · have hf : DifferentiableAt ℝ (fun r => 2 + (x - r)) t := by fun_prop
      apply hf.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds h] with y hy
      exact temp_solid (show x < y from hy).le
    · apply (differentiableAt_const (c := (2 : ℝ))).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds h] with y hy
      exact temp_liquid (show y < x from hy).le
  refine Or.inr ⟨hd, fun _ => step 1 t x, fun _ => step (1 / 2) t x,
    step_fixed 1 hx, ?_, differentiableAt_const _, ?_⟩
  · rw [entropy_state]
    exact step_fixed _ hx
  · simp only [deriv_const, zero_div]
    exact hasDerivAt_const _ _

theorem local_laws (ht : t ∈ Ioo 0 1) : Local rod model t := by
  refine {
    temperature := temperature ht
    thermo := (away t).mono fun _ hx => thermal_branch hx
    fluid := .of_forall fun _ => Or.inl rfl
    pde := ?_
    incompressible := .of_forall fun _ => rfl
    wall := ?_
    insulation := ?_
    noFlowD := fun _ => .of_forall fun _ => rfl
    noFlowN := fun _ => .of_forall fun _ => rfl
    transmission := .of_forall fun _ => rfl
    melt := ?_
    enthalpy := .of_forall fun _ => by norm_num [model, value]
    entropy := .of_forall fun _ => by norm_num [Data.sΓ, model, value]
    stefan := .of_forall fun _ => by norm_num [model, fluxTrace, zeroTrace]
  }
  · filter_upwards [step_partial 1 t] with x hx
    change partialTime (step 1) t x + fderiv ℝ (model.advected t) x 0 = 0
    rw [hx, map_zero, add_zero]
    rfl
  · rintro (_ | _)
    · change ∀ᵐ y ∂Measure.dirac (0 : ℝ), model.F.T t y = 2 - t
      rw [ae_dirac_iff₀ nullMeasurableSet_dirac, temp_solid ht.1.le]
      ring
    · simp [model, region]
  · rintro (_ | _) <;> exact .of_forall fun _ => rfl
  · change ∀ᵐ y ∂Measure.dirac t, model.F.T t y = 2
    rw [ae_dirac_iff₀ nullMeasurableSet_dirac]
    exact temp_liquid le_rfl

theorem laws (ht : t ∈ Ioo 0 1) :
    PhaseLaws rod model.F (model.account rod) (total rod model.s) t (model.slice t) := by
  apply phaseLaws_at (D := model) partition (fun r _ => step_int 1 r) _ ht
    (local_laws ht) (calculus ht)
  rw [entropy_state]
  exact fun r _ => step_int _ r

/-- The stroke has strictly positive entropy production, even though both
bulk time derivatives are zero. The interface supplies the -1/2 in S'. -/
theorem moving_front (ht : t ∈ Ioo 0 1) :
    deriv (total rod model.h) t = -1 ∧ deriv (total rod model.s) t = -1 / 2 ∧
    entropyRate rod model.F t = 1 / (2 - t) - 1 / 2 ∧ 0 < entropyRate rod model.F t := by
  have hl := laws ht
  have he : deriv (total rod model.h) t = -1 := by
    rw [show deriv (total rod model.h) t = model.input t from hl.wall_flux]
    simp [Data.input, model, region, fluxTrace, zeroTrace]
  have hs : deriv (total rod model.s) t = -1 / 2 := by
    rw [hl.reynolds_entropy]
    change (∫ x, partialTime model.s t x ∂rod) -
      (∫ _ : ℝ, (1 : ℝ) / 2 * 1 ∂Measure.dirac t) = -1 / 2
    rw [entropy_state, integral_eq_zero_of_ae (step_partial _ _), integral_dirac]
    ring
  have hb := hl.entropy_balance
  change deriv (total rod model.s) t = deriv (total rod model.h) t / (2 - t) +
    entropyRate rod model.F t at hb
  rw [he, hs, neg_div, neg_div] at hb
  have hp := one_div_lt_one_div_of_lt (show 0 < 2 - t by linarith [ht.2])
    (show 2 - t < 2 by linarith [ht.1])
  exact ⟨he, hs, by linarith, by linarith⟩

end Stroke

end Melting.EntropyLaw
