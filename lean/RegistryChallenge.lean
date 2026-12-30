-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Ring.Semireal.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Tactic
public import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Convection
section Definitions
structure Params where
  (ρ cp L k μ A H D T b K : ℝ)
  (ρpos : 0 < ρ) (cppos : 0 < cp) (Lpos : 0 < L) (kpos : 0 < k) (μpos : 0 < μ)
  (Apos : 0 < A) (Hpos : 0 < H) (Dpos : 0 < D) (Tpos : 0 < T) (bnn : 0 ≤ b) (Knn : 0 ≤ K)
namespace Params
variable (p : Params)
def EL := p.ρ * p.L * p.A * p.H
def α := p.k / (p.ρ * p.cp)
def ν := p.μ / p.ρ
def Ste := p.cp * p.D / p.L
def Ra := p.b * p.D * p.H ^ 3 / (p.ν * p.α)
def calK := 2 * p.ρ * p.cp * p.D * p.H ^ 2 * p.K / (p.μ * p.α * p.EL)
def tildeK := 2 * p.cp * p.K / (p.b * p.H * p.EL)
def rate (t : ℝ) := p.EL * p.H / (2 * p.k * p.A * p.D * t)
def enthalpy (θ χ : ℝ) := p.ρ * p.cp * θ + p.ρ * p.L * χ
def potential (θ χ : ℝ) := p.D * p.ρ * p.L * χ + p.ρ * p.cp * θ * (p.D - θ / 2)
end Params
def factor (Ra Ste K : ℝ) : ℝ := Real.sqrt 2 / Real.pi ^ 2 * Real.sqrt (((1 + Ste) * Ra + K) * (1 + Ste / 2))
def ceiling (Ra Ste η K : ℝ) : ℝ := (1 + 2 * factor Ra Ste K) / (1 - η) ^ 2
def Params.B (p : Params) := factor p.Ra p.Ste p.calK
def erf (x : ℝ) := 2 / Real.sqrt Real.pi * ∫ y in (0 : ℝ)..x, Real.exp (-(y ^ 2))
def Neumann (S x : ℝ) : Prop := 0 < x ∧ x * Real.exp (x ^ 2) * erf x = S / Real.sqrt Real.pi

inductive Wall | bottom | top
abbrev seg (a : ℝ) := (volume : Measure ℝ).restrict (Ioc 0 a)
abbrev Point (X : Type*) := X × ℝ
abbrev Field (X : Type*) := ℝ × Point X → ℝ
structure Flow (X : Type*) [MeasurableSpace X] where
  (area : Measure X) (finite : IsFiniteMeasure area)
  (θ χ u speed θgrad ugrad θz uz : Field X)
attribute [instance] Flow.finite
variable {X : Type*} [MeasurableSpace X]
namespace Flow
variable (F : Flow X)
abbrev space (H : ℝ) := F.area.prod (seg H)
abbrev cyl (t d : ℝ) := (seg t).prod (F.space d)
abbrev face (t : ℝ) := (seg t).prod F.area
def h (p : Params) (q : ℝ × Point X) := p.enthalpy (F.θ q) (F.χ q)
def Ψ (p : Params) (q : ℝ × Point X) := p.potential (F.θ q) (F.χ q)
def traceT (z : ℝ) (q : ℝ × X) := F.θ (q.1, q.2, z)
def heat (p : Params) (t z : ℝ) := ∫ q, p.D - F.traceT z q ∂F.face t
def initial (p : Params) := ∫ x, F.h p (0,x) ∂F.space p.H
def eta (p : Params) := F.initial p / p.EL
def moment (p : Params) (t : ℝ) (v : ℝ → ℝ) := ∫ x, (F.h p (t,x) - F.h p (0,x)) * v x.2 ∂F.space p.H
def topInitial (p : Params) := ∫ x, (p.H - x.2) * F.h p (0,x) ∂F.space p.H
def muTop (p : Params) := 2 * F.topInitial p / (p.H * p.EL)
def work (p : Params) (t : ℝ) := ∫ q, F.θ q * F.u q ∂F.cyl t p.H
def kin (p : Params) (t : ℝ) := p.ρ / 2 * ∫ x, F.speed (t,x) ^ 2 ∂F.space p.H
def visc (p : Params) (t : ℝ) := p.μ * ∫ q, F.ugrad q ^ 2 ∂F.cyl t p.H
def diss (p : Params) (t : ℝ) := p.k * ∫ q, F.θgrad q ^ 2 ∂F.cyl t p.H
def melt (p : Params) := {t ∈ Icc 0 p.T | ∀ᵐ x ∂F.space p.H, p.ρ * p.L ≤ F.h p (t,x)}
def meltTime (p : Params) : Option ℝ := by
  classical
  exact if (F.melt p).Nonempty then some (sInf (F.melt p)) else none
def Nu (p : Params) := (F.meltTime p).elim 0 p.rate
end Flow

def Primitive (H : ℝ) (v w : ℝ → ℝ) : Prop := ∀ z ∈ Icc 0 H, v z - v 0 = ∫ r in 0..z, w r
def Vertical (H : ℝ) (v w : ℝ → ℝ) : Prop := Primitive H v w ∧ Measurable w ∧ ∃ C : ℝ, ∀ z, |w z| ≤ C
def drive (wall : Wall) (H : ℝ) := match wall with | .bottom => (0 : ℝ) | .top => H
def GaussGreen (p : Params) (F : Flow X) : Prop := ∀ᵐ s ∂seg p.T, ∀ᵐ z ∂seg p.H, (∫ x, F.u (s,x,z) ∂F.area) = 0
def Incomp (p : Params) (F : Flow X) : Prop :=
  ∀ᵐ s ∂seg p.T, (∫ x, F.uz (s,x) ^ 2 ∂F.space p.H) ≤
    (1 / 2 : ℝ) ^ 2 * ∫ x, F.ugrad (s,x) ^ 2 ∂F.space p.H
def TimeTrace (p : Params) (F : Flow X) : Prop :=
  ∀ s : Set (Point X), MeasurableSet s →
    ContinuousOn (fun t => ∫ x in s, F.h p (t,x) ∂F.space p.H) (Icc 0 p.T)

structure Weak (p : Params) (F : Flow X) (wall : Wall) : Prop where
  (area : F.area.real univ = p.A) (seed : F.eta p < 1)
  section_h : ∀ t ∈ Icc 0 p.T, Integrable (fun x => F.h p (t,x)) (F.space p.H)
  initial : ∀ᵐ x ∂F.space p.H, F.θ (0,x) ∈ Icc 0 p.D ∧ F.χ (0,x) ∈ Icc 0 1
  bulk : ∀ᵐ q ∂F.cyl p.T p.H, F.θ q ∈ Icc 0 p.D ∧ F.χ q ∈ Icc 0 1
  (initialL2 : MemLp (fun x => F.θ (0,x)) 2 (F.space p.H)) (initial_kin : F.kin p 0 = p.K)
  initialSpeed : MemLp (fun x => F.speed (0,x)) 2 (F.space p.H)
  speedL2 : MemLp F.speed 2 (F.cyl p.T p.H)
  component : ∀ᵐ s ∂seg p.T, ∀ᵐ x ∂F.space p.H, F.u (s,x) ^ 2 ≤ F.speed (s,x) ^ 2
  noSeep : ∀ᵐ q ∂F.cyl p.T p.H, F.χ q < 1 → F.u q = 0
  fibreθ : ∀ᵐ s ∂seg p.T, ∀ᵐ x ∂F.area,
    Primitive p.H (fun z => F.θ (s,x,z)) (fun z => F.θz (s,x,z)) ∧
    F.θ (s,x,drive wall p.H) = p.D
  fibreu : ∀ᵐ s ∂seg p.T, ∀ᵐ x ∂F.area,
    Primitive p.H (fun z => F.u (s,x,z)) (fun z => F.uz (s,x,z)) ∧ F.u (s,x,0) = 0
  face_meas : ∀ z ∈ Icc 0 p.H, AEStronglyMeasurable (F.traceT z) (F.face p.T)
  dz_le : ∀ᵐ q ∂F.cyl p.T p.H, F.θz q ^ 2 ≤ F.θgrad q ^ 2
  (uL2 : MemLp F.u 2 (F.cyl p.T p.H)) (θL2 : MemLp F.θ 2 (F.cyl p.T p.H))
  (uzL2 : MemLp F.uz 2 (F.cyl p.T p.H)) (θzL2 : MemLp F.θz 2 (F.cyl p.T p.H))
  (ugradL2 : MemLp F.ugrad 2 (F.cyl p.T p.H)) (θgradL2 : MemLp F.θgrad 2 (F.cyl p.T p.H))
  balance : ∀ t ∈ Icc 0 p.T, ∀ v w, Vertical p.H v w → v (drive wall p.H) = 0 →
    F.moment p t v - (∫ q, F.h p q * F.u q * w q.2.2 ∂F.cyl t p.H) =
      -p.k * ∫ q, F.θz q * w q.2.2 ∂F.cyl t p.H
  energy : ∀ᵐ s ∂seg p.T, F.diss p s ≤ ∫ x, F.Ψ p (s,x) - F.Ψ p (0,x) ∂F.space p.H
  leray : ∀ᵐ s ∂seg p.T, F.kin p s + F.visc p s ≤ p.K + p.ρ * p.b * F.work p s
def NeumannFront (p : Params) (F : Flow X) (x : ℝ) : Prop :=
  ∀ t ∈ Icc 0 p.T, 2 * x * Real.sqrt (p.α * t) ≤ p.H →
    ((∀ᵐ y ∂F.space p.H, p.ρ * p.L ≤ F.h p (t,y)) ↔ p.H = 2 * x * Real.sqrt (p.α * t))
end Definitions

section Statements
variable {X : Type*} [MeasurableSpace X]
structure BottomConclusions (p : Params) (F : Flow X) : Prop where
  time_floor : ∀ t, F.meltTime p = some t → t ∈ Ioc 0 p.T ∧
    p.ρ * p.L * p.H ^ 2 * (1 - F.eta p) ^ 2 / (2 * p.k * p.D) * (1 + 2 * p.B)⁻¹ ≤ t
  nu : F.Nu p ≤ 1 / (1 - F.eta p) ^ 2 * (1 + 2 * Real.sqrt 2 / Real.pi ^ 2 *
    Real.sqrt (((1 + p.Ste) * p.Ra + p.calK) * (1 + p.Ste / 2)))
  visc_all : ∀ t ∈ Icc 0 p.T, F.visc p t ≤ p.K + p.b / p.cp * (F.moment p t id - p.k * F.heat p t p.H)
  visc_ae : ∀ᵐ t ∂seg p.T, F.kin p t + F.visc p t ≤ p.K + p.b / p.cp * (F.moment p t id - p.k * F.heat p t p.H)
  visc_melt : ∀ t, F.meltTime p = some t → F.visc p t ≤ p.K + p.b / (2 * p.cp) * p.H * p.EL * (1 + p.Ste)
  breakthrough : ∀ t ∈ Ioc 0 p.T, (∀ᵐ q ∂F.face t, F.traceT p.H q = 0) →
    p.b / p.cp * p.k * p.A * p.D * t + F.visc p t ≤ p.K + p.b / p.cp * F.moment p t id
  breakthrough_time : ∀ t ∈ Ioc 0 p.T, (∀ᵐ q ∂F.face t, F.traceT p.H q = 0) →
    0 < p.b → p.K = 0 →
    t ≤ F.moment p t id / (p.k * p.A * p.D) ∧
    F.moment p t id / (p.k * p.A * p.D) ≤ p.ρ * p.L * p.H ^ 2 / (2 * p.k * p.D) * (1 + p.Ste) ∧
    (0 < (∫ q, F.ugrad q ^ 2 ∂F.cyl t p.H) → t < F.moment p t id / (p.k * p.A * p.D))

structure TopConclusions (p : Params) (F : Flow X) : Prop where
  budget : ∀ t ∈ Icc 0 p.T, p.b / p.cp * F.moment p t (fun z => p.H - z) +
    F.visc p t ≤ p.K + p.b / p.cp * p.k * F.heat p t 0
  budget_ae : ∀ᵐ t ∂seg p.T, p.b / p.cp * F.moment p t (fun z => p.H - z) +
    F.kin p t + F.visc p t ≤ p.K + p.b / p.cp * p.k * F.heat p t 0
  initial_moment : F.muTop p ∈ Icc 0 (2 * F.eta p)
  ratio : 0 < p.Ra → 0 ≤ p.tildeK ∧ p.tildeK = p.calK / p.Ra
  nu : 0 < p.Ra → F.muTop p + p.calK / p.Ra < 1 →
    F.Nu p ≤ 1 / (1 - F.muTop p - p.tildeK) ∧
      1 / (1 - F.muTop p - p.tildeK) = 1 / (1 - F.muTop p - p.calK / p.Ra)
  quiescent : (∀ᵐ x ∂F.space p.H, F.speed (0,x) = 0) → F.muTop p < 1 → F.Nu p ≤ (1 - F.muTop p)⁻¹
end Statements

section Limits
/-- High-Rayleigh asymptote of the bound at fixed Stefan number S ≥ 0, initial enthalpy
fraction η < 1 and dimensionless kinetic term K ≥ 0. -/
theorem rayleigh_limit (S η K : ℝ) (hs : 0 ≤ S) (_he : η < 1) (hk : 0 ≤ K) :
    Tendsto (fun R => ceiling R S η K / Real.sqrt R) atTop
      (𝓝 (2 * (Real.sqrt 2 / Real.pi ^ 2 * Real.sqrt ((1 + S) * (1 + S / 2))) /
        (1 - η) ^ 2)) := by sorry
end Limits

section Attainment
variable {X : Type*} [MeasurableSpace X] {p : Params} {F : Flow X} {x : ℝ}
/-- As Ste tends to zero, the rate tends to one given eventually a positive Neumann root, its
moving-front relation and a nonempty melt set. -/
theorem neumann_saturation {ι : Type*} {l : Filter ι} {a : ι → Params}
    {f : ι → Flow X} {root : ι → ℝ} (hS : Tendsto (fun i => (a i).Ste) l (𝓝 0))
    (sol : ∀ᶠ i in l, Neumann (a i).Ste (root i) ∧ NeumannFront (a i) (f i) (root i) ∧
      ((f i).melt (a i)).Nonempty) :
    Tendsto (fun i => (f i).Nu (a i)) l (𝓝 1) := by sorry
end Attainment

end Melting.Convection
end

noncomputable section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal
namespace Melting.Composite
abbrev Vec := EuclideanSpace ℝ (Fin 3)
structure Field (X : Type*) where
  (val : X → ℝ) (grad : X → Vec)
variable {X : Type*}
def Field.negative (v : Field X) : Field X where
  val x := max (-v.val x) 0
  grad x := if v.val x < 0 then -v.grad x else 0
def Field.drop (v : Field X) (wall : ℝ) : Field X where
  val x := wall - v.val x
  grad x := -v.grad x
def Heaviside (θ χ : ℝ) : Prop := (θ < 0 ∧ χ = 0) ∨ (θ = 0 ∧ χ ∈ Icc (0 : ℝ) 1) ∨ (0 < θ ∧ χ = 1)

structure Model (X : Type*) where
  (pcm : Set X) (ρ L wall T : ℝ) (C : X → ℝ) (K : X → Vec →L[ℝ] Vec)
  (V : Field X → Prop) (u : Field X) (θ : ℝ → Field X) (χ h : ℝ → X → ℝ)
variable [MeasurableSpace X] (μ : Measure X) (M : Model X)
def latent := M.ρ * M.L
def source : X → ℝ := M.pcm.indicator (fun _ => latent M)
def total := latent M * μ.real M.pcm
def density (v w : Field X) (x : X) : ℝ := ⟪v.grad x, M.K x (w.grad x)⟫
def energy (v w : Field X) := ∫ x, density M v w x ∂μ
def resistance := energy μ M M.u M.u
def dualNorm := sSup {q : ℝ | ∃ v, M.V v ∧ 0 < Real.sqrt (energy μ M v v) ∧
  q = (∫ x, source M x * v.val x ∂μ) / Real.sqrt (energy μ M v v)}
def melted (t : ℝ) := latent M * ∫ x in M.pcm, M.χ t x ∂μ
def fullMelt : Set ℝ := {t | t ∈ Icc 0 M.T ∧ source M ≤ᵐ[μ] M.h t}
open Classical in
def meltTime : EReal := if _ : (fullMelt μ M).Nonempty then ↑(sInf (fullMelt μ M)) else ⊤
def meanTime (t : ℝ) := (1 / total μ M) * ∫ τ in Icc (0 : ℝ) t, total μ M - melted μ M τ
def stefan (cp : ℝ) := cp * M.wall / M.L

structure Spatial : Prop where
  (pcm_meas : MeasurableSet M.pcm) (pcm_pos : 0 < μ M.pcm) (latent_pos : 0 < latent M) (wall_pos : 0 < M.wall)
  (C_nonneg : ∀ᵐ x ∂μ, 0 ≤ M.C x) (C_bdd : MemLp M.C ∞ μ) (K_bdd : MemLp M.K ∞ μ)
  elliptic : ∃ k : ℝ, 0 < k ∧ ∀ᵐ x ∂μ, ∀ ξ : Vec, k * ‖ξ‖ ^ 2 ≤ ⟪ξ, M.K x ξ⟫
  symmetric : ∀ᵐ x ∂μ, ∀ ξ η : Vec, ⟪ξ, M.K x η⟫ = ⟪η, M.K x ξ⟫
  (test_L2 : ∀ v, M.V v → MemLp v.val 2 μ) (grad_L2 : ∀ v, M.V v → MemLp v.grad 2 μ)
  friedrichs : ∀ v, M.V v → v.grad =ᵐ[μ] 0 → v.val =ᵐ[μ] 0
  separates : ∀ f : X → ℝ, MemLp f 2 μ → (∀ v, M.V v → (∫ x, f x * v.val x ∂μ) = 0) → f =ᵐ[μ] 0
  (truncation : ∀ v, M.V v → M.V v.negative) (solution : M.V M.u)
  elliptic_weak : ∀ v, M.V v → energy μ M M.u v = ∫ x in M.pcm, latent M * v.val x ∂μ

structure Evolution : Prop extends Spatial μ M where
  T_pos : 0 < M.T
  theta_meas : AEStronglyMeasurable (fun z : ℝ × X => (M.θ z.1).val z.2) ((volume.restrict (Icc 0 M.T)).prod μ)
  phase : ∀ᵐ z ∂(volume.restrict (Icc 0 M.T)).prod μ,
    (M.θ z.1).val z.2 ∈ Icc 0 M.wall ∧
    Heaviside ((M.θ z.1).val z.2) (M.χ z.1 z.2) ∧
    M.h z.1 z.2 = M.C z.2 * (M.θ z.1).val z.2 + source M z.2 * M.χ z.1 z.2
  wall_trace : ∀ᵐ τ ∂volume.restrict (Icc 0 M.T), M.V ((M.θ τ).drop M.wall)
  h_L2 : ∀ t ∈ Icc 0 M.T, MemLp (M.h t) 2 μ
  weak_cont : ∀ f : X → ℝ, MemLp f 2 μ → ContinuousOn (fun t => ∫ x, M.h t x * f x ∂μ) (Icc 0 M.T)
  weak : ∀ t ∈ Icc 0 M.T, ∀ v, M.V v →
    (∫ x, M.h t x * v.val x ∂μ) = -(∫ τ in Icc (0 : ℝ) t, energy μ M v (M.θ τ))

variable {μ M}
/-- On a finite measure space under Evolution, Spatial and integrable energy pairings, with
positive PCM measure, latent heat and wall rise, bounded nonnegative capacity and bounded
symmetric uniformly elliptic conductivity, derive the identity, positivity and dual
representation. At finite melting obtain both time bounds, with refinements for constant
PCM-only capacity and for zero capacity. -/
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
        resistance μ M / (M.wall * total μ M) ≤ t)) := by sorry
end Melting.Composite
end

noncomputable section
namespace Melting.Foam
open MeasureTheory Set
open scoped Real NNReal Topology
structure Params where
  (H A Δ ε ρ L cp C k μ μB perm gb CF K₀ : ℝ)
  (H_pos : 0 < H) (A_pos : 0 < A) (Δ_pos : 0 < Δ) (ε_pos : 0 < ε) (ε_le : ε ≤ 1)
  (ρ_pos : 0 < ρ) (L_pos : 0 < L) (cp_pos : 0 < cp) (C_pos : 0 < C) (k_pos : 0 < k) (μ_pos : 0 < μ)
  (μB_nn : 0 ≤ μB) (perm_pos : 0 < perm) (gb_nn : 0 ≤ gb) (CF_nn : 0 ≤ CF) (K₀_nn : 0 ≤ K₀)
namespace Params
variable (p : Params)
def latent := p.ε * p.ρ * p.L
def E := p.latent * p.A * p.H
def fluid := p.ρ * p.cp
def α := p.k / p.fluid
def Ste := p.C * p.Δ / p.latent
def Ra := p.ρ * p.gb * p.Δ * p.H ^ 3 / (p.μ * p.α)
def Da := p.perm / p.H ^ 2
def RaD := p.Da * p.Ra
def Λ := p.μB / p.μ
def kinetic := 2 * p.fluid * p.Δ * p.H ^ 2 * p.K₀ / (p.μ * p.α * p.E)
def rate (t : ℝ) := p.E * p.H / (2 * p.k * p.A * p.Δ * t)
def resistance (d : ℝ) := π ^ 2 * p.Λ / d ^ 2 + 1 / p.Da
def driving := (1 + p.Ste) * p.Ra + p.kinetic
def thermal := 1 + p.Ste / 2
def ADB (d : ℝ) := (p.driving / 2) / p.resistance d
def BDB (d : ℝ) := 2 / π * Real.sqrt (p.driving * p.thermal / (2 * p.resistance d))
def AD := ((1 + p.Ste) * p.RaD + p.Da * p.kinetic) / 2
end Params

def M (η d : ℝ) := 1 - η - d / 2
def widths (η : ℝ) := {d : ℝ | d ∈ Ioc 0 1 ∧ d < 2 * (1 - η)}
namespace Params
variable (p : Params)
def admissible (η : ℝ) := {d ∈ widths η | p.BDB d < M η d}
def boundB (η d : ℝ) := (Real.sqrt (p.ADB d) + Real.sqrt (p.ADB d + 4 * M η d)) ^ 2 / (8 * d * M η d ^ 2)
def boundA (η d : ℝ) := 1 / (2 * d * (M η d - p.BDB d))
def ceilingB (η : ℝ) : EReal := ⨅ d : widths η, (p.boundB η d : EReal)
def ceilingA (η : ℝ) : EReal := ⨅ d : p.admissible η, (p.boundA η d : EReal)
def darcyRoot (η : ℝ) := 27 / (64 * (1 - η) ^ 3) * (Real.sqrt p.AD + Real.sqrt (p.AD + 8 / 3 * (1 - η))) ^ 2
def darcyAffine (η : ℝ) := 27 / (32 * (1 - η) ^ 3) *
  ((1 + p.Ste) * p.RaD + p.Da * p.kinetic) + 9 / (4 * (1 - η) ^ 2)
def brinkman (η : ℝ) := 1 / (1 - η) ^ 2 *
  (1 + 2 * Real.sqrt 2 / (π ^ 2 * Real.sqrt p.Λ) * Real.sqrt (p.driving * p.thermal))
end Params

structure Flow (Ω : Type*) [MeasurableSpace Ω] where
  (p : Params) (T : ℝ) (vol : Measure Ω) (z : Ω → ℝ) (h : ℝ → Ω → ℝ)
  (θ w speed gradθ gradU θz wz : ℝ × Ω → ℝ) (sliceθ : ℝ → ℝ → ℝ) (kin : ℝ → ℝ)
variable {Ω : Type*} [MeasurableSpace Ω]
namespace Flow
variable (f : Flow Ω)
def layer (d : ℝ) := {x | f.z x ≤ d * f.p.H}
def Q (t d : ℝ) := (volume.restrict (Icc (0 : ℝ) t)).prod (f.vol.restrict (f.layer d))
def moment (t : ℝ) (ψ : ℝ → ℝ) := ∫ x, f.h t x * ψ (f.z x) ∂f.vol
def η := (∫ x, f.h 0 x ∂f.vol) / f.p.E
def topMoment := 2 / (f.p.H * f.p.E) * f.moment 0 (fun z => f.p.H - z)
def melted := {t ∈ Icc 0 f.T | ∀ᵐ x ∂f.vol, f.p.latent ≤ f.h t x}
def Nu : ℝ := by
  classical
  exact if f.melted.Nonempty then f.p.rate (sInf f.melted) else 0
def projects (u : Ω → ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ S : Set ℝ, MeasurableSet S →
    (∫ x in f.z ⁻¹' S, u x ∂f.vol) = ∫ z in S, g z ∂volume.restrict (Icc 0 f.p.H)
def spatialNorm (u : ℝ × Ω → ℝ) (s d : ℝ) := Real.sqrt (∫ x in f.layer d, u (s, x) ^ 2 ∂f.vol)
def work (t d : ℝ) := ∫ x, f.w x * f.θ x ∂f.Q t d
def energy (g : ℝ × Ω → ℝ) (t d : ℝ) := ∫ x, g x ^ 2 ∂f.Q t d
def drag (t : ℝ) := f.p.μB * f.energy f.gradU t 1 + f.p.μ / f.p.perm * f.energy f.speed t 1
def cubic (t : ℝ) := if f.p.CF = 0 then 0 else
  f.p.ρ * f.p.CF / Real.sqrt f.p.perm * (∫ x, |f.speed x| ^ 3 ∂f.Q t 1)
end Flow

def VerticalTest (ψ g : ℝ → ℝ) : Prop :=
  (∃ K : ℝ≥0, LipschitzWith K ψ) ∧ Measurable g ∧ ∀ᵐ z ∂volume, HasDerivAt ψ (g z) z
structure Weak (f : Flow Ω) (wall : ℝ) : Prop where
  (T_pos : 0 < f.T) (finite : IsFiniteMeasure f.vol)
  (height : ∀ x, f.z x ∈ Icc 0 f.p.H) (z_meas : Measurable f.z)
  geometry : Measure.map f.z f.vol = ENNReal.ofReal f.p.A • volume.restrict (Icc 0 f.p.H)
  initial : ∀ᵐ x ∂f.vol, ∃ θ₀ χ₀ : ℝ, θ₀ ∈ Icc 0 f.p.Δ ∧ χ₀ ∈ Icc 0 1 ∧ f.h 0 x = f.p.C * θ₀ + f.p.latent * χ₀
  enthalpy : ∀ᵐ x ∂f.Q f.T 1, ∃ χ : ℝ, χ ∈ Icc 0 1 ∧ f.h x.1 x.2 = f.p.C * f.θ x + f.p.latent * χ
  (η_lt : f.η < 1) (temp : ∀ᵐ x ∂f.Q f.T 1, f.θ x ∈ Icc 0 f.p.Δ)
  velocity : ∀ᵐ x ∂f.Q f.T 1, f.w x ^ 2 ≤ f.speed x ^ 2
  vertical : ∀ᵐ x ∂f.Q f.T 1, f.θz x ^ 2 ≤ f.gradθ x ^ 2
  (temp_L2 : MemLp f.θ 2 (f.Q f.T 1)) (w_L2 : MemLp f.w 2 (f.Q f.T 1)) (speed_L2 : MemLp f.speed 2 (f.Q f.T 1))
  cubic_L3 : 0 < f.p.CF → MemLp f.speed 3 (f.Q f.T 1)
  (temp_grad_L2 : MemLp f.gradθ 2 (f.Q f.T 1)) (vel_grad_L2 : MemLp f.gradU 2 (f.Q f.T 1))
  (wz_L2 : MemLp f.wz 2 (f.Q f.T 1)) (θz_L2 : MemLp f.θz 2 (f.Q f.T 1))
  wall_trace : ∀ᵐ s ∂volume.restrict (Icc 0 f.T), f.sliceθ s (wall * f.p.H) = f.p.A * f.p.Δ
  heat : ∀ t ∈ Icc 0 f.T, ∀ ψ g, VerticalTest ψ g → ψ (wall * f.p.H) = 0 →
    (∫ x, (f.h t x - f.h 0 x) * ψ (f.z x) ∂f.vol) -
    (∫ x, f.p.fluid * (f.w x * f.θ x) * g (f.z x.2) ∂f.Q t 1) =
    -(∫ x, f.p.k * f.θz x * g (f.z x.2) ∂f.Q t 1)
  dissipation : ∀ᵐ t ∂volume.restrict (Icc 0 f.T), f.p.k * f.energy f.gradθ t 1 ≤ f.p.Δ * f.p.E * f.p.thermal
  kinetic : ∀ᵐ t ∂volume.restrict (Icc 0 f.T),
    0 ≤ f.kin t ∧ f.kin t + f.drag t + f.cubic t ≤
      f.p.K₀ + f.p.ρ * f.p.gb * f.work t 1

end Melting.Foam
end

noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace Melting.Wulff
abbrev X := EuclideanSpace ℝ (Fin 3)
abbrev Tensor := X →ₗ[ℝ] X
abbrev H (μ : Measure X) := Lp ℝ 2 μ
structure Test (μ : Measure X) where
  (val : H μ) (grad : X → X) (trace : ℝ → X → ℝ) (wall : X → ℝ)

structure Flow where
  (stop : ℝ) (stop_pos : 0 < stop) (cap : ℝ) (cap_pos : 0 < cap) (latent : ℝ) (latent_pos : 0 < latent)
  (melt : ℝ) (melt_pos : 0 < melt) (subcool beta : ℝ) (beta_nn : 0 ≤ beta) (wallCost : ℝ)
  (μ : Measure X) (finite : IsFiniteMeasure μ) (solid : ℝ → Set X) (measurable : ∀ t, MeasurableSet (solid t))
  (wall : Measure X) (wallFinite : IsFiniteMeasure wall) (wet : ℝ → Set X) (driven : Set X) (wallNormal : X → X)
  (face : ℝ → Measure X) (faceFinite : ∀ t, IsFiniteMeasure (face t)) (line : ℝ → Measure X)
  (n conormal wallConormal : ℝ → X → X) (speed contactSpeed : ℝ → X → ℝ) (gamma : X → ℝ) (xi : ℝ → X → X)
  (temp : Bool → ℝ → X → ℝ) (theta : ℝ → H μ) (tensor : Bool → X → Tensor) (major : X → Tensor)

def orientation (s : Bool) : ℝ := if s then 1 else -1
def divergence (F : X → X) (x : X) : ℝ := LinearMap.trace ℝ X (fderiv ℝ F x).toLinearMap
namespace Flow
variable (u : Flow)
def times := Ioc 0 u.stop
def region (s : Bool) (t : ℝ) := if s then u.solid t else (u.solid t)ᶜ
def wallPart (s : Bool) (t : ℝ) := if s then u.wet t else (u.wet t)ᶜ
def chi (t : ℝ) : H u.μ :=
  letI := u.finite
  indicatorConstLp 2 (u.measurable t) (measure_ne_top _ _) 1
def vol (t : ℝ) := u.μ.real (u.solid t)
def gain (t : ℝ) := u.vol t - u.vol 0
def area (t : ℝ) := (u.face t).real univ
def wetted (t : ℝ) := u.wall.real (u.wet t)
def density (t : ℝ) (x : X) := u.gamma (u.n t x)
def anisotropic (t : ℝ) := ∫ x, u.density t x ∂u.face t
def surface (t : ℝ) := u.anisotropic t + u.wallCost * u.wetted t
def sensible (t : ℝ) := u.cap / 2 * ‖u.theta t‖ ^ 2
def excess (t : ℝ) := u.sensible t / u.melt
def drive := u.latent * u.subcool / u.melt
def free (t : ℝ) := u.surface t + u.excess t - u.drive * u.vol t
def enthalpy (t : ℝ) := u.cap • u.theta t - u.latent • u.chi t
def deltaH (t : ℝ) := u.enthalpy t - u.enthalpy 0

def phase (t : ℝ) (x : X) : Bool := by
  classical
  exact decide (x ∈ u.solid t)
def K (t : ℝ) (x : X) := u.tensor (u.phase t x) x
def grad (t : ℝ) (x : X) := gradient (u.temp (u.phase t x) t) x
def flux (s : Bool) (t : ℝ) (x : X) := u.tensor s x (gradient (u.temp s t) x)
def normalFlux (s : Bool) (t : ℝ) (x : X) := ⟪u.n t x, u.flux s t x⟫
def wallFlux (s : Bool) (t : ℝ) (x : X) := ⟪u.wallNormal x, u.flux s t x⟫
def rate (s : Bool) (t : ℝ) (x : X) := u.cap * derivWithin (fun r => u.temp s r x) u.times t
def power (t : ℝ) (x : X) := ⟪u.grad t x, u.K t x (u.grad t x)⟫
def bulk (t : ℝ) := ∫ x, u.power t x ∂u.μ
def speedSq (t : ℝ) := ∫ x, u.speed t x ^ 2 ∂u.face t
def sweep (t : ℝ) := ∫ x, u.speed t x ∂u.face t
def kappa (t : ℝ) (x : X) := divergence (u.xi t) x - ⟪u.n t x, fderiv ℝ (u.xi t) x (u.n t x)⟫
def curvatureWork (t : ℝ) := ∫ x, u.kappa t x * u.speed t x ∂u.face t
def lineForce (t : ℝ) (x : X) :=
  u.density t x • u.conormal t x -
    ⟪gradient u.gamma (u.n t x), u.conormal t x⟫ • u.n t x

def kinCoeff := u.latent * u.beta / u.melt
def diffusion (t : ℝ) := ∫ r in (0 : ℝ)..t, u.bulk r
def velocityIntegral (t : ℝ) := ∫ r in (0 : ℝ)..t, u.speedSq r
def kinetic (t : ℝ) := if u.beta = 0 then 0 else u.kinCoeff * u.velocityIntegral t
def areaIntegral (t : ℝ) := ∫ r in (0 : ℝ)..t, u.area r
def meanSpeed (t : ℝ) := u.gain t / u.areaIntegral t
def radius (σ : ℝ) := 2 * σ * u.melt / (u.latent * u.subcool)
def heatPart (s : Bool) (t : ℝ) := u.cap / 2 * ∫ x in u.region s t, ⟪u.theta t x, u.theta t x⟫ ∂u.μ
def testPart (ψ : Test u.μ) (s : Bool) (t : ℝ) := u.cap * ∫ x in u.region s t, ⟪u.theta t x, ψ.val x⟫ ∂u.μ
def cross (ψ : Test u.μ) (t : ℝ) (x : X) := ⟪ψ.grad x, u.K t x (u.grad t x)⟫
def form (ψ φ : Test u.μ) := ∫ x, ⟪ψ.grad x, u.major x (φ.grad x)⟫ ∂u.μ

structure Green (s : Bool) (t : ℝ) (f : X → ℝ) (g : X → X)
    (tr wallVal : X → ℝ) : Prop where
  divInt : IntegrableOn (fun x => f x * divergence (u.flux s t) x) (u.region s t) u.μ
  faceInt : Integrable (fun x => tr x * u.normalFlux s t x) (u.face t)
  identity :
    (∫ x in u.region s t, f x * divergence (u.flux s t) x ∂u.μ) +
    (∫ x in u.region s t, ⟪g x, u.K t x (u.grad t x)⟫ ∂u.μ) =
      orientation s * (∫ x, tr x * u.normalFlux s t x ∂u.face t) +
      ∫ x in u.wallPart s t, wallVal x * u.wallFlux s t x ∂u.wall

structure Transport : Prop where
  jumpInt : ∀ t ∈ u.times, ∀ s, Integrable (fun x => u.cap / 2 * u.temp s t x ^ 2 * u.speed t x) (u.face t)
  contactInt : ∀ t ∈ u.times, Integrable (u.contactSpeed t) (u.line t)
  heat : ∀ t ∈ u.times, ∀ s, HasDerivWithinAt (u.heatPart s)
    ((∫ x in u.region s t, u.theta t x * u.rate s t x ∂u.μ) +
      orientation s * ∫ x, u.cap / 2 * u.temp s t x ^ 2 * u.speed t x ∂u.face t) u.times t
  volume : ∀ t ∈ u.times, HasDerivWithinAt u.vol (u.sweep t) u.times t
  wall : ∀ t ∈ u.times, HasDerivWithinAt u.wetted (∫ x, u.contactSpeed t x ∂u.line t) u.times t
  firstVariation : ∀ t ∈ u.times, HasDerivWithinAt u.anisotropic
    (u.curvatureWork t +
      ∫ x, ⟪u.lineForce t x, u.contactSpeed t x • u.wallConormal t x⟫ ∂u.line t) u.times t

structure Laws : Prop where
  representative : ∀ t ∈ u.times, ∀ s, ∀ᵐ x ∂u.μ.restrict (u.region s t), u.theta t x = u.temp s t x
  heatEquation : ∀ t ∈ u.times, ∀ s, ∀ᵐ x ∂u.μ.restrict (u.region s t), u.rate s t x = divergence (u.flux s t) x
  dirichlet : ∀ t ∈ u.times, ∀ s, ∀ᵐ x ∂u.wall.restrict (u.wallPart s t), x ∈ u.driven → u.temp s t x = 0
  neumann : ∀ t ∈ u.times, ∀ s, ∀ᵐ x ∂u.wall.restrict (u.wallPart s t), x ∉ u.driven → u.wallFlux s t x = 0
  cahnHoffman : ∀ t ∈ u.times, ∀ᵐ x ∂u.face t,
    u.xi t x = gradient u.gamma (u.n t x) ∧ DifferentiableAt ℝ (u.xi t) x
  matching : ∀ t ∈ u.times, u.temp true t =ᵐ[u.face t] u.temp false t
  gibbsThomson : ∀ t ∈ u.times, ∀ᵐ x ∂u.face t,
    u.temp true t x = u.subcool - u.melt / u.latent * u.kappa t x - u.beta * u.speed t x
  stefan : ∀ t ∈ u.times, ∀ᵐ x ∂u.face t,
    u.normalFlux true t x - u.normalFlux false t x = u.latent * u.speed t x
  young : ∀ t ∈ u.times, ∀ᵐ x ∂u.line t, ⟪u.lineForce t x, u.wallConormal t x⟫ = -u.wallCost
  positive : ∀ s, ∀ᵐ x ∂u.μ, ∀ v, 0 ≤ ⟪v, u.tensor s x v⟫
  symmetric : ∀ s, ∀ᵐ x ∂u.μ, ∀ v w, ⟪v, u.tensor s x w⟫ = ⟪w, u.tensor s x v⟫
  dominates : ∀ s, ∀ᵐ x ∂u.μ, ∀ v, ⟪v, u.tensor s x v⟫ ≤ ⟪v, u.major x v⟫
  majorSymm : ∀ᵐ x ∂u.μ, ∀ v w, ⟪v, u.major x w⟫ = ⟪w, u.major x v⟫

structure Regular : Prop where
  (thetaLimit : Tendsto u.theta (𝓝[>] 0) (𝓝 (u.theta 0))) (chiLimit : Tendsto u.chi (𝓝[>] 0) (𝓝 (u.chi 0)))
  surfaceLimit : Tendsto u.surface (𝓝[>] 0) (𝓝 (u.surface 0))
  normal : ∀ t ∈ u.times, ∀ᵐ x ∂u.face t, ‖u.n t x‖ = 1
  (gammaPos : ∀ n : X, ‖n‖ = 1 → 0 < u.gamma n) (gammaContinuous : ContinuousOn u.gamma (Metric.sphere 0 1))
  densityInt : ∀ t ∈ u.times, Integrable (u.density t) (u.face t)
  powerInt : ∀ t ∈ u.times, Integrable (u.power t) u.μ
  speedInt : ∀ t ∈ u.times, Integrable (u.speed t) (u.face t)
  squareInt : ∀ t ∈ u.times, Integrable (fun x => u.speed t x ^ 2) (u.face t)
  curvInt : ∀ t ∈ u.times, Integrable (fun x => u.kappa t x * u.speed t x) (u.face t)
  (areaCont : ContinuousOn u.area u.times) (speedSqCont : ContinuousOn u.speedSq u.times)
  bulkCont : ContinuousOn u.bulk u.times
structure Evolution : Prop extends u.Laws, u.Regular, u.Transport where
  heatGreen : ∀ t ∈ u.times, ∀ s, u.Green s t (u.theta t) (u.grad t) (u.temp s t) (u.temp s t)

structure FixedTest (ψ : Test u.μ) : Prop where
  traceZero : ∀ t ∈ u.times, ∀ s, ∀ᵐ x ∂u.wall.restrict (u.wallPart s t), x ∈ u.driven → ψ.wall x = 0
  crossInt : ∀ t ∈ u.times, Integrable (u.cross ψ t) u.μ
  majorInt : Integrable (fun x => ⟪ψ.grad x, u.major x (ψ.grad x)⟫) u.μ
  green : ∀ t ∈ u.times, ∀ s, u.Green s t ψ.val ψ.grad (ψ.trace t) ψ.wall
  jumpInt : ∀ t ∈ u.times, ∀ s,
    Integrable (fun x => u.cap * u.temp s t x * ψ.trace t x * u.speed t x) (u.face t)
  traceInt : ∀ t ∈ u.times, Integrable (fun x => ψ.trace t x * u.speed t x) (u.face t)
  reynolds : ∀ t ∈ u.times, ∀ s, HasDerivWithinAt (u.testPart ψ s)
    ((∫ x in u.region s t, ψ.val x * u.rate s t x ∂u.μ) +
      orientation s * ∫ x, u.cap * u.temp s t x * ψ.trace t x * u.speed t x ∂u.face t)
    u.times t
  indicator : ∀ t ∈ u.times, HasDerivWithinAt (fun r => ∫ x in u.solid r, ψ.val x ∂u.μ)
    (∫ x, ψ.trace t x * u.speed t x ∂u.face t) u.times t

structure Elliptic where
  (V : Set (Test u.μ)) (tests : ∀ ψ ∈ V, u.FixedTest ψ)
  formInt : ∀ ψ ∈ V, ∀ φ ∈ V, Integrable (fun x => ⟪ψ.grad x, u.major x (φ.grad x)⟫) u.μ
  (solve : H u.μ → Test u.μ) (mem : ∀ f, solve f ∈ V)
  variational : ∀ f, ∀ φ ∈ V, u.form (solve f) φ = ⟪f, φ.val⟫
def negNorm (e : u.Elliptic) (f : H u.μ) := Real.sqrt (u.form (e.solve f) (e.solve f))
def correction (e : u.Elliptic) (t : ℝ) := 1 / (u.melt * t) * u.negNorm e (u.deltaH t) ^ 2
structure InteriorIsotropic (σ : ℝ) : Prop where
  (positive : 0 < σ) (density : ∀ t ∈ Icc 0 u.stop, ∀ᵐ x ∂u.face t, u.density t x = σ)
  noWall : ∀ t ∈ Icc 0 u.stop, u.wetted t = 0
end Flow

/-- Under Evolution, Elliptic and the initial density integrability, measurable wet sets, unit
contact normals, classical differentiability, positive continuous anisotropy on unit normals
and positive-time continuity of area, integrated squared speed and bulk power even at zero
kinetics, derive the driven balance and positive-time estimates. Kinetic control uses β > 0 and
the averaged version uses positive integrated area. The isotropic bound needs free interior
growth, positive subcooling and volume gain. Suppression uses the specified endpoint tests. -/
theorem dendrite (u : Flow) (h : u.Evolution) (e : u.Elliptic)
    (_initial : Integrable (u.density 0) (u.face 0))
    (_wet : ∀ t ∈ Icc 0 u.stop, MeasurableSet (u.wet t))
    (_anisotropy : ∀ n, n ≠ 0 → DifferentiableAt ℝ u.gamma n)
    (_boundary : ∀ t ∈ u.times, ∀ s,
      (∀ᵐ x ∂u.face t, DifferentiableAt ℝ (u.temp s t) x) ∧
      (∀ᵐ x ∂u.wall.restrict (u.wallPart s t), DifferentiableAt ℝ (u.temp s t) x))
    (_line : ∀ t ∈ u.times, ∀ᵐ x ∂u.line t, ‖u.n t x‖ = 1)
    (_classical : ∀ t ∈ u.times, ∀ s, ∀ᵐ x ∂u.μ.restrict (u.region s t),
      DifferentiableAt ℝ (u.temp s t) x ∧ DifferentiableAt ℝ (u.flux s t) x ∧
      DifferentiableWithinAt ℝ (fun r => u.temp s r x) u.times t) :
    AntitoneOn u.free (Icc 0 u.stop) ∧
    BddAbove (u.area '' u.times) ∧
    (∀ t ∈ Icc 0 u.stop,
      u.surface t - u.surface 0 + u.excess t + u.diffusion t / u.melt + u.kinetic t =
        u.drive * u.gain t + u.excess 0 ∧
      IntervalIntegrable u.bulk volume 0 t ∧
      IntervalIntegrable u.area volume 0 t ∧
      (0 < u.beta → IntervalIntegrable u.speedSq volume 0 t) ∧
      (u.beta = 0 → u.kinetic t = 0)) ∧
    (∀ t ∈ u.times,
      u.surface t - u.surface 0 ≤
        u.drive * u.gain t + u.excess 0 - u.correction e t - u.kinetic t ∧
      (0 < u.beta → u.gain t ^ 2 ≤ u.areaIntegral t * u.velocityIntegral t) ∧
      (0 < u.areaIntegral t → u.kinCoeff * u.gain t * u.meanSpeed t ≤ u.kinetic t) ∧
      (0 < u.gain t → 0 < u.areaIntegral t ∧ 0 < u.meanSpeed t) ∧
      (∀ σ, u.InteriorIsotropic σ → 0 < u.subcool → 0 < u.gain t →
        (u.area t - u.area 0) / u.gain t ≤
          2 / u.radius σ + u.excess 0 / (σ * u.gain t) -
          1 / (σ * u.melt * t * u.gain t) * u.negNorm e (u.deltaH t) ^ 2 -
          u.latent * u.beta / (σ * u.melt) * u.meanSpeed t) ∧
      (u.beta = 0 → u.drive * u.gain t + u.excess 0 ≤ u.correction e t →
        u.surface t ≤ u.surface 0) ∧
      (0 < u.beta → 0 < u.areaIntegral t →
        u.latent / u.melt * u.gain t * (u.subcool - u.beta * u.meanSpeed t) +
          u.excess 0 ≤ u.correction e t → u.surface t ≤ u.surface 0) ∧
      (0 < u.beta → u.excess 0 = 0 → 0 < u.gain t →
        u.subcool / u.beta ≤ u.meanSpeed t → u.surface t ≤ u.surface 0) ∧
      (u.gain t = 0 → u.excess 0 = 0 →
        u.surface t ≤ u.surface 0 - u.correction e t ∧
        u.surface 0 - u.correction e t ≤ u.surface 0 ∧
        (0 < u.negNorm e (u.deltaH t) → u.surface t < u.surface 0))) := by sorry
end Melting.Wulff
end

namespace Melting.Sharp
open Set MeasureTheory Filter
open scoped Interval Topology ContDiff
noncomputable section
def H1On (b : ℝ) (f : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval f 0 b ∧
    IntervalIntegrable (fun x => (deriv f x) ^ 2) volume 0 b
def threeHalves (s : ℝ → ℝ) (t : ℝ) : ℝ := (s t) ^ (3 / 2 : ℝ)
structure Admissible (H τ : ℝ) (s : ℝ → ℝ) : Prop where
  (ac : AbsolutelyContinuousOnInterval s 0 τ) (range : MapsTo s (Icc 0 τ) (Icc 0 H))
  (start : s 0 = 0) (finish : s τ = H) (regular : H1On τ (threeHalves s))

def powerFront (H τ p t : ℝ) : ℝ := H * (t / τ) ^ p
def optimalFront (H τ : ℝ) : ℝ → ℝ := powerFront H τ (2 / 3)
def action (τ : ℝ) (s : ℝ → ℝ) : ℝ := ∫ t in (0 : ℝ)..τ, s t * (deriv s t) ^ 2
def dissipation (m k τ : ℝ) (s : ℝ → ℝ) : ℝ := m ^ 2 / k * action τ s
def temperature (Tm m k : ℝ) (s : ℝ → ℝ) (t z : ℝ) : ℝ :=
  if s t ≤ z then Tm else Tm + m / k * deriv s t * (s t - z)
def spatialDissipation (Tm m k H τ : ℝ) (s : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..τ, ∫ z in (0 : ℝ)..H, k * deriv (temperature Tm m k s t) z ^ 2
def testNorm (k H : ℝ) (v : ℝ → ℝ) : ℝ := Real.sqrt (k * ∫ z in (0 : ℝ)..H, (deriv v z) ^ 2)
def dualNorm (m k H : ℝ) : ℝ :=
  sSup {x : ℝ | ∃ v : ℝ → ℝ, H1On H v ∧ v 0 = 0 ∧ 0 < testNorm k H v ∧
    x = (∫ z in (0 : ℝ)..H, m * v z) / testNorm k H v}

variable {m k H τ p t : ℝ} {s : ℝ → ℝ}
/-- For positive m,k,H,τ the admissible optimum is attained and unique on [0,τ]. -/
theorem unique_minimizer (hm : 0 < m) (hk : 0 < k) (hH : 0 < H) (hτ : 0 < τ) :
    Admissible H τ (optimalFront H τ) ∧
    ∀ r, Admissible H τ r →
      (dissipation m k τ (optimalFront H τ) ≤ dissipation m k τ r ∧
       (dissipation m k τ r = dissipation m k τ (optimalFront H τ) ↔
         EqOn r (optimalFront H τ) (Icc 0 τ))) := by sorry
/-- For m,k,H,τ > 0 and an admissible full stroke, the reduced spatial integral has minimum
4m²H³/(9kτ), equal to 4/3 times the squared dual norm divided by τ. Equality holds exactly on
the power 2/3 front throughout [0,τ]. -/
theorem sharp_43 (Tm : ℝ) (hm : 0 < m) (hk : 0 < k) (hH : 0 < H) (hτ : 0 < τ)
    (hs : Admissible H τ s) :
    spatialDissipation Tm m k H τ s = m ^ 2 / k * (∫ t in (0 : ℝ)..τ, s t * deriv s t ^ 2) ∧
    4 / 9 * (m ^ 2 * H ^ 3) / (k * τ) ≤ spatialDissipation Tm m k H τ s ∧
    4 / 9 * (m ^ 2 * H ^ 3) / (k * τ) = 4 / 3 * (dualNorm m k H ^ 2 / τ) ∧
    (spatialDissipation Tm m k H τ s = 4 / 3 * (dualNorm m k H ^ 2 / τ) ↔
      ∀ t ∈ Icc 0 τ, s t = H * (t / τ) ^ (2 / 3 : ℝ)) := by sorry
/-- Cube-root wall superheat and bounds on [0,τ] for positive m,k,H,τ, with the initial value
at the melting point. -/
theorem optimal_wall_law (Tm : ℝ) (hm : 0 < m) (hk : 0 < k) (hH : 0 < H)
    (hτ : 0 < τ) (ht : t ∈ Icc 0 τ) :
    temperature Tm m k (optimalFront H τ) t 0 - Tm =
      2 / 3 * (m * H ^ 2) / (k * τ) * (t / τ) ^ (1 / 3 : ℝ) ∧
    temperature Tm m k (optimalFront H τ) t 0 - Tm ∈
      Icc 0 (2 / 3 * (m * H ^ 2) / (k * τ)) := by sorry
/-- For positive m,k,H,τ the optimal energy equals 8/9 of the energy of either comparison
stroke H(t/τ)^(1/2) or H(t/τ). -/
theorem savings_ratio (hm : 0 < m) (hk : 0 < k) (hH : 0 < H) (hτ : 0 < τ) :
    dissipation m k τ (optimalFront H τ) / dissipation m k τ (powerFront H τ (1 / 2)) =
      8 / 9 ∧
    dissipation m k τ (optimalFront H τ) / dissipation m k τ (powerFront H τ 1) =
      8 / 9 := by sorry
end
end Melting.Sharp

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
namespace Melting.Thermo
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
def potential (d : StrongDual ℝ V) : V := (InnerProductSpace.toDual ℝ V).symm d
structure Path (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  (h : ℝ → StrongDual ℝ V) (u : ℝ → V)
def swing (p : Path V) (a b : ℝ) : StrongDual ℝ V := p.h b - p.h a
structure Conducts (p : Path V) (a b : ℝ) : Prop where
  L2 : MemLp p.u 2 (volume.restrict (Ioc a b))
  ac : ∀ v : V, AbsolutelyContinuousOnInterval (fun t => p.h t v) a b
  pde : ∀ v : V, ∀ᵐ t ∂volume.restrict (Ioc a b), deriv (fun s => p.h s v) t = -⟪p.u t, v⟫_ℝ
structure Cycle (p : Path V) (a b c : ℝ) : Prop where
  (ab : a < b) (bc : b < c) (charge : Conducts p a b) (discharge : Conducts p b c) (close : p.h c = p.h a)
def phi (p : Path V) (a b : ℝ) : ℝ := ∫ t in Ioc a b, ‖p.u t‖ ^ 2
def sawtooth (a b c t : ℝ) : ℝ := if t ≤ b then (t - a) / (b - a) else (c - t) / (c - b)
def relaxed (a b c : ℝ) (base d : StrongDual ℝ V) : Path V where
  h t := base + sawtooth a b c t • d
  u t := if t ≤ b then -((b - a)⁻¹ • potential d) else (c - b)⁻¹ • potential d

variable {X G : Type*} [MeasurableSpace X] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
structure Medium (X G : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G] where
  (K : X → G →ₗ[ℝ] G) (T : ℝ → X → ℝ) (gradT : ℝ → X → G)
def power (F : Medium X G) (t : ℝ) (x : X) : ℝ := ⟪F.gradT t x, F.K x (F.gradT t x)⟫_ℝ
def dissipation (μ : Measure X) (F : Medium X G) (a c : ℝ) : ℝ := ∫ t in Ioc a c, ∫ x, power F t x ∂μ
def entropyDensity (F : Medium X G) (t : ℝ) (x : X) : ℝ := power F t x / (F.T t x) ^ 2
def entropyRate (μ : Measure X) (F : Medium X G) (t : ℝ) : ℝ := ∫ x, entropyDensity F t x ∂μ
def sigma (μ : Measure X) (F : Medium X G) (a c : ℝ) : ℝ := ∫ t in Ioc a c, entropyRate μ F t
def PositiveK (μ : Measure X) (K : X → G →ₗ[ℝ] G) : Prop := ∀ᵐ x ∂μ, ∀ z : G, 0 ≤ ⟪z, K x z⟫_ℝ

structure Space (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (μ : Measure X) (G : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G] where
  (value : V →ₗ[ℝ] (X → ℝ)) (grad : V →ₗ[ℝ] (X → G)) (K : X → G →ₗ[ℝ] G) (positive : PositiveK μ K)
  inner : ∀ u v : V, (∫ x, ⟪grad u x, K x (grad v x)⟫_ℝ ∂μ) = ⟪u, v⟫_ℝ
  const_grad : ∀ (v : V) (k : ℝ), (∀ᵐ x ∂μ, value v x = k) → ∀ᵐ x ∂μ, grad v x = 0
variable {μ : Measure X}
def physical (S : Space V μ G) (p : Path V) (wall : ℝ → ℝ) : Medium X G where
  K := S.K
  T t x := wall t + S.value (p.u t) x
  gradT t := S.grad (p.u t)
structure Bounds (μ : Measure X) (F : Medium X G) (a b M : ℝ) : Prop where
  upper_pos : 0 < M
  range : ∃ m : ℝ, 0 < m ∧ ∀ᵐ t ∂volume.restrict (Ioc a b), ∀ᵐ x ∂μ, m ≤ F.T t x ∧ F.T t x ≤ M
  density_meas : ∀ᵐ t ∂volume.restrict (Ioc a b), AEStronglyMeasurable (entropyDensity F t) μ
  rate_meas : AEStronglyMeasurable (entropyRate μ F) (volume.restrict (Ioc a b))

structure Boundary where
  (ambient : ℝ) (wall energy heat : ℝ → ℝ)
def exergyFlux (A : Boundary) (t : ℝ) : ℝ := (1 - A.ambient / A.wall t) * A.heat t
def xiIn (A : Boundary) (a c : ℝ) : ℝ := ∫ t in Ioc a c, max (exergyFlux A t) 0
def xiOut (A : Boundary) (a c : ℝ) : ℝ := ∫ t in Ioc a c, max (-(exergyFlux A t)) 0
def efficiency (A : Boundary) (a c : ℝ) : ℝ := xiOut A a c / xiIn A a c
def boundaryEntropy (A : Boundary) (a c : ℝ) : ℝ := -(∫ t in Ioc a c, A.heat t / A.wall t)
structure Accounting (A : Boundary) (a c : ℝ) : Prop where
  (time : a < c) (ambient_pos : 0 < A.ambient) (ac : AbsolutelyContinuousOnInterval A.energy a c)
  (periodic : A.energy c = A.energy a) (rate : ∀ᵐ t ∂volume.restrict (Ioc a c), deriv A.energy t = A.heat t)
  flux : IntegrableOn (exergyFlux A) (Ioc a c)
  wall_pos : ∀ᵐ t ∂volume.restrict (Ioc a c), 0 < A.wall t
def Clausius (μ : Measure X) (F : Medium X G) (A : Boundary) (a c : ℝ) : Prop :=
  sigma μ F a c ≤ boundaryEntropy A a c

variable {Y : Type*} [MeasurableSpace Y]
structure Slice (X Y : Type*) [MeasurableSpace Y] where
  (surface : Measure Y) (hdot sdot divFlux divU advT : X → ℝ)
  (capacity wallFlux : ℝ) (Vn jumpFlux : Y → ℝ) (latent melt : ℝ)
structure PhaseLaws (μ : Measure X) (F : Medium X G) (A : Boundary)
    (totalS : ℝ → ℝ) (t : ℝ) (D : Slice X Y) : Prop where
  heat_eq : ∀ᵐ x ∂μ, D.hdot x + D.capacity * D.advT x = D.divFlux x
  chain : ∀ᵐ x ∂μ, D.sdot x = D.hdot x / F.T t x
  (incompressible : ∀ᵐ x ∂μ, D.divU x = 0) (stefan : ∀ᵐ y ∂D.surface, D.jumpFlux y = -D.latent * D.Vn y)
  reynolds_heat : deriv A.energy t = (∫ x, D.hdot x ∂μ) - ∫ y, D.latent * D.Vn y ∂D.surface
  reynolds_entropy : deriv totalS t = (∫ x, D.sdot x ∂μ) - ∫ y, D.latent / D.melt * D.Vn y ∂D.surface
  green_velocity : ∀ f : ℝ → ℝ, ContDiffOn ℝ 1 f (Ioi 0) →
    (∫ x, f (F.T t x) * D.divU x + deriv f (F.T t x) * D.advT x ∂μ) = 0
  green_heat : ∀ f : ℝ → ℝ, ContDiffOn ℝ 1 f (Ioi 0) →
    (∫ x, f (F.T t x) * D.divFlux x + deriv f (F.T t x) * power F t x ∂μ) =
      f (A.wall t) * D.wallFlux - ∫ y, f D.melt * D.jumpFlux y ∂D.surface
  (h_int : Integrable D.hdot μ) (s_int : Integrable D.sdot μ) (adv_int : Integrable D.advT μ)
  (log_adv_int : Integrable (fun x => D.advT x / F.T t x) μ) (prod_int : Integrable (entropyDensity F t) μ)
structure Regular (μ : Measure X) (F : Medium X G) (A : Boundary) (a c : ℝ)
    (totalS : ℝ → ℝ) (D : ℝ → Slice X Y) : Prop where
  (ac : AbsolutelyContinuousOnInterval totalS a c) (periodic : totalS c = totalS a)
  laws : ∀ᵐ t ∂volume.restrict (Ioc a c), PhaseLaws μ F A totalS t (D t)

structure TraceLaw (S : Space V μ G) (p : Path V) (wall : ℝ → ℝ)
    (test : V → Lp ℝ 2 μ) (H : ℝ → Lp ℝ 2 μ) (Θ : X → ℝ → ℝ) (a c : ℝ) : Prop where
  dense : DenseRange test
  sections : ∀ᵐ t ∂volume.restrict (Ioc a c),
    (∀ v : V, p.h t v = ⟪H t, test v⟫_ℝ) ∧
    ∀ᵐ x ∂μ, (physical S p wall).T t x = Θ x (H t x)
def repeatPath {a c : ℝ} (hac : a < c) (p : Path V) : Path V where
  h t := p.h (toIocMod (sub_pos.mpr hac) a t)
  u t := p.u (toIocMod (sub_pos.mpr hac) a t)

variable {a b c : ℝ} {p : Path V}
/-- Equality criterion for a closed conductive Cycle with two positive leg durations, in the
Hilbert energy space. -/
theorem cyclic_profiles (hc : Cycle p a b c) :
    phi p a c = (1 / (b - a) + 1 / (c - b)) * ‖swing p a b‖ ^ 2 ↔
    (∀ᵐ t ∂volume.restrict (Ioc a b),
      p.u t = -((b - a)⁻¹ • potential (swing p a b))) ∧
    (∀ᵐ t ∂volume.restrict (Ioc b c),
      p.u t = (c - b)⁻¹ • potential (swing p a b)) := by sorry
variable {S : Space V μ G} {wall : ℝ → ℝ} {F : Medium X G} {m M U W : ℝ}
/-- Legwise and full-period dissipation floors given a closed conductive Cycle with a < b < c
and its spatial energy representation. -/
theorem cyclic_dissipation (S : Space V μ G) (wall : ℝ → ℝ) (hc : Cycle p a b c) :
    (1 / (b - a) + 1 / (c - b)) * ‖swing p a b‖ ^ 2 ≤
      dissipation μ (physical S p wall) a c ∧
    4 / (c - a) * ‖swing p a b‖ ^ 2 ≤
      (1 / (b - a) + 1 / (c - b)) * ‖swing p a b‖ ^ 2 := by sorry
/-- Entropy floors given a conductive Cycle, spatial representation, legwise Bounds including
measurability and positive temperature cutoffs, and upper bounds U,W ≤ M. -/
theorem cyclic_sigma (hc : Cycle p a b c)
    (h₁ : Bounds μ (physical S p wall) a b U) (h₂ : Bounds μ (physical S p wall) b c W)
    (hU : U ≤ M) (hW : W ≤ M) :
    (1 / ((b - a) * U ^ 2) + 1 / ((c - b) * W ^ 2)) * ‖swing p a b‖ ^ 2 ≤
      sigma μ (physical S p wall) a c ∧
    4 / ((c - a) * M ^ 2) * ‖swing p a b‖ ^ 2 ≤
      (1 / ((b - a) * U ^ 2) + 1 / ((c - b) * W ^ 2)) * ‖swing p a b‖ ^ 2 := by sorry

variable {A : Boundary}
/-- Weak exergy balance given Accounting and Clausius, positive bulk temperature and
integrability of entropy density in space and rate in time. -/
theorem cyclic_weak (ha : Accounting A a c) (hw : Clausius μ F A a c)
    (_positive : ∀ᵐ t ∂volume.restrict (Ioc a c), ∀ᵐ x ∂μ, 0 < F.T t x)
    (_space : ∀ᵐ t ∂volume.restrict (Ioc a c), Integrable (entropyDensity F t) μ)
    (_time : IntegrableOn (entropyRate μ F) (Ioc a c)) :
    xiIn A a c - xiOut A a c = -A.ambient * (∫ t in Ioc a c, A.heat t / A.wall t) ∧
    A.ambient * sigma μ F a c ≤ xiIn A a c - xiOut A a c := by sorry
/-- Efficiency bounds given a conductive Cycle, spatial and legwise temperature Bounds with U,W
≤ M, Accounting, Clausius and positive input exergy. -/
theorem cyclic_eta (hc : Cycle p a b c)
    (h₁ : Bounds μ (physical S p A.wall) a b U) (h₂ : Bounds μ (physical S p A.wall) b c W)
    (hU : U ≤ M) (hW : W ≤ M)
    (ha : Accounting A a c) (hw : Clausius μ (physical S p A.wall) A a c)
    (hin : 0 < xiIn A a c) :
    efficiency A a c ∈ Icc (0 : ℝ) 1 ∧
    efficiency A a c ≤ 1 - A.ambient / xiIn A a c *
      (1 / ((b - a) * U ^ 2) + 1 / ((c - b) * W ^ 2)) * ‖swing p a b‖ ^ 2 ∧
    1 - A.ambient / xiIn A a c *
      (1 / ((b - a) * U ^ 2) + 1 / ((c - b) * W ^ 2)) * ‖swing p a b‖ ^ 2 ≤
    1 - 4 * A.ambient / ((c - a) * M ^ 2 * xiIn A a c) * ‖swing p a b‖ ^ 2 := by sorry

variable {totalS : ℝ → ℝ} {t : ℝ} {D : Slice X Y} {slices : ℝ → Slice X Y}
/-- Clausius equality and exergy balance given Accounting and Regular with absolutely
continuous periodic total energy and entropy, positive ambient temperature and integrable
exergy flux, PositiveK, positive bulk and melting temperatures and integrable interface speed,
flux jump and Green terms for each C¹ test on positive temperatures. -/
theorem cyclic_regular (ha : Accounting A a c)
    (hr : Regular μ F A a c totalS slices) (hK : PositiveK μ F.K)
    (_physical : ∀ᵐ t ∂volume.restrict (Ioc a c), 0 < (slices t).melt ∧ ∀ᵐ x ∂μ, 0 < F.T t x)
    (_integrable : ∀ᵐ t ∂volume.restrict (Ioc a c),
      Integrable (slices t).Vn (slices t).surface ∧ Integrable (slices t).jumpFlux (slices t).surface ∧
      ∀ f : ℝ → ℝ, ContDiffOn ℝ 1 f (Ioi 0) →
        Integrable (fun x => f (F.T t x) * (slices t).divU x +
          deriv f (F.T t x) * (slices t).advT x) μ ∧
        Integrable (fun x => f (F.T t x) * (slices t).divFlux x +
          deriv f (F.T t x) * power F t x) μ) :
    sigma μ F a c = -(∫ t in Ioc a c, A.heat t / A.wall t) ∧
    0 ≤ sigma μ F a c ∧
    xiIn A a c - xiOut A a c = A.ambient * sigma μ F a c := by sorry
/-- Strict legwise and full-period bounds given Cycle, nonzero swing, spatial realization
(constant representatives have zero gradient) and TraceLaw with dense tests and a fixed
constitutive map. -/
theorem cyclic_obstruction_L2 {test : V → Lp ℝ 2 μ} {H : ℝ → Lp ℝ 2 μ} {Θ : X → ℝ → ℝ}
    (hc : Cycle p a b c) (hd : swing p a b ≠ 0)
    (law : TraceLaw S p wall test H Θ a c) :
    (1 / (b - a) + 1 / (c - b)) * ‖swing p a b‖ ^ 2 <
      dissipation μ (physical S p wall) a c ∧
    4 / (c - a) * ‖swing p a b‖ ^ 2 < dissipation μ (physical S p wall) a c := by sorry

/-- For a < b < c in the given gradient representation, construct a periodic path attaining the
legwise floor. For nonzero swing the full-period constant is attained exactly for equal
durations. -/
theorem cyclic_periodic_saturation (S : Space V μ G) (wall : ℝ → ℝ)
    (hab : a < b) (hbc : b < c) (base d : StrongDual ℝ V) :
    let q := repeatPath (hab.trans hbc) (relaxed a b c base d)
    Function.Periodic q.h (c - a) ∧ Function.Periodic q.u (c - a) ∧
    Cycle q a b c ∧ swing q a b = d ∧
    dissipation μ (physical S q wall) 0 (c - a) =
      (1 / (b - a) + 1 / (c - b)) * ‖d‖ ^ 2 ∧
    (d ≠ 0 → (dissipation μ (physical S q wall) 0 (c - a) = 4 / (c - a) * ‖d‖ ^ 2 ↔
      b - a = c - b ∧ b - a = (c - a) / 2)) := by sorry
end Melting.Thermo
end

noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting
section Definitions
namespace VolumeCost
def flow (u : ℝ → ℝ) (t : ℝ) : ℝ := ∫ z in t..1, 1 - u z
def density (d : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ := flow u t ^ 2 / (1 + d * u t)
end VolumeCost
def Profiles.critical (r : ℝ) := (r-2)/(2*(r-1))
def Profiles.cut (r f : ℝ) := (r-1)*(Real.sqrt (f^2+2*f/(r-2))-f)
def Profiles.cap (r f : ℝ) := 2*(r-1)*(1-f)/r
def Taper.metal (d b t : ℝ) := (d-1)/(2*d) * (1 - (d*(1-b)/(b+d*(1-b)-t))^2)
def Slab.primitive (g : ℝ → ℝ) (t : ℝ) := ∫ s in (0:ℝ)..t, g s
namespace FlowMean
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
def slice (u : X → ℝ → ℝ) (t : ℝ) := ∫ x, u x t ∂μ
def fraction (u : X → ℝ → ℝ) :=
  ∫ p, u p.1 p.2 ∂(μ.prod (volume.restrict (Ioc (0:ℝ) 1)))
end FlowMean
namespace Surface
abbrev Plane := ℝ × ℝ
def area (A : Set Plane) := (volume A)⁻¹ • (volume.restrict A)
end Surface

namespace Trial
abbrev axis := (volume : Measure ℝ).restrict (Ioc 0 1)
abbrev square := axis.prod axis
abbrev Field := ℝ × ℝ → ℝ
def metal (a : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := if p.1 < a p.2 then 1 else 0
def conductivity (d : ℝ) (u : Field) (p : ℝ × ℝ) : ℝ := 1 + d * u p
def X (ψ : Field) (p : ℝ × ℝ) : ℝ := fderiv ℝ ψ p (1,0)
def Z (ψ : Field) (p : ℝ × ℝ) : ℝ := fderiv ℝ ψ p (0,1)
def Binary (u : Field) : Prop := Measurable u ∧ ∀ p, u p = 0 ∨ u p = 1
def Admissible (ℓ : ℝ) (u jx jz : Field) : Prop :=
  MemLp jx 2 square ∧ MemLp jz 2 square ∧
  ∀ ψ : Field, ContDiff ℝ 2 ψ → (∀ x ∈ Icc (0:ℝ) 1, ψ (x,0) = 0) →
    (∫ p, jx p / ℓ * X ψ p + jz p * Z ψ p ∂square) =
      ∫ p, (1 - u p) * ψ p ∂square
def energy (d : ℝ) (u jx jz : Field) : ℝ :=
  ∫ p, (jx p ^ 2 + jz p ^ 2) / conductivity d u p ∂square
def Thomson (D : ℝ → ℝ → Field → ℝ) : Prop :=
  ∀ (ℓ d : ℝ) (u jx jz : Field), 0 < ℓ → 0 < d → Binary u →
    Admissible ℓ u jx jz → D ℓ d u ≤ energy d u jx jz
end Trial
namespace Box
open Trial
abbrev Base := ℝ × ℝ
def gain (d : ℝ) (v : Base → ℝ → ℝ) (ψ : ℝ → Trial.Field) (s : Base) :=
  2 * (∫ z, (1-v s z) * ψ s.2 (s.1,z) ∂axis) -
    ∫ z, (1+d*v s z) * ((X (ψ s.2) (s.1,z))^2 + (Z (ψ s.2) (s.1,z))^2) ∂axis
end Box

namespace Slice
open VolumeCost Profiles
def Admissible (f : ℝ) (a : ℝ → ℝ) : Prop :=
  IntervalIntegrable a volume 0 1 ∧
  (∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 → a t ∈ Icc (0:ℝ) 1) ∧
  (∫ t in (0:ℝ)..1, a t) = f
def J (d : ℝ) (a : ℝ → ℝ) := ∫ t in (0:ℝ)..1, density d a t
def Optimum (d f value : ℝ) (a : ℝ → ℝ) : Prop :=
  Admissible f a ∧ J d a = value ∧
  ∀ u, Admissible f u → value ≤ J d u ∧
    (J d u = value → ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 → u t = a t)
def join (b : ℝ) (l r : ℝ → ℝ) (t : ℝ) := if t ≤ b then l t else r t
def layer (b a : ℝ) := join b (fun _ => a) (fun _ => 1)
def tapered (d b : ℝ) := join b (Taper.metal d b) (fun _ => 0)
def taperValue (d b : ℝ) :=
  1/3 - (d-1)/(2*d)*b^2 + 2/3*((d-1)/(2*d))^2*b^3
def value (r f : ℝ) :=
  if r ≤ 2 ∨ f = 0 then (1-f)^3/3
  else if f < critical r then taperValue (r-1) (cut r f)
  else 4*(r-1)/(3*r^2)*(1-f)^3
def profile (r f : ℝ) :=
  if r ≤ 2 ∨ f = 0 then layer (1-f) 0
  else if f < critical r then tapered (r-1) (cut r f)
  else layer (cap r f) (critical r)
def eff (r f : ℝ) := (1+(r-1)*f)/r

open scoped RealInnerProductSpace
open FlowMean
section
variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
structure Design (X : Type*) [MeasurableSpace X] where
  metal : X → ℝ → ℝ
  measurable : Measurable (Function.uncurry metal)
  binary : ∀ x t, metal x t = 0 ∨ metal x t = 1
def fractionOf (μ : Measure X) (u : Design X) := fraction μ u.metal
def slices (μ : Measure X) (u : Design X) := slice μ u.metal
def colLoad (μ : Measure X) (Z : V → X → ℝ → ℝ) (F : X → ℝ → ℝ) (ψ : V) :=
  ∫ x, (∫ t in (0:ℝ)..1, F x t * Z ψ x t) ∂μ
def column (u : Design X) (x : X) := flow (u.metal x)
def verticalFlux (d : ℝ) (u : Design X) (g : ℝ → ℝ) (x : X) (t : ℝ) :=
  (1+d*u.metal x t)*g t
def Good (d : ℝ) (a g : ℝ → ℝ) :=
  IntervalIntegrable g volume 0 1 ∧ IntervalIntegrable (fun t => (1+d*a t)*g t^2) volume 0 1
structure Realization (μ : Measure X) (d : ℝ) (u : Design X) (U : V) where
  Z : V → X → ℝ → ℝ
  lift : (ℝ → ℝ) → V
  weak : ∀ ψ, ⟪U, ψ⟫ = colLoad μ Z (column u) ψ
  vertical : ∀ g, Good d (slices μ u) g → ∀ ψ,
    ⟪lift g, ψ⟫ = colLoad μ Z (verticalFlux d u g) ψ
  source : ∀ g, Good d (slices μ u) g →
    2*⟪U, lift g⟫ = ∫ t in (0:ℝ)..1, 2*(1-slices μ u t)*Slab.primitive g t
  energy : ∀ g, Good d (slices μ u) g →
    ‖lift g‖^2 = ∫ t in (0:ℝ)..1, (1+d*slices μ u t)*g t^2
  square_Z : ∀ ψ, MemLp (Function.uncurry (Z ψ)) 2 (μ.prod (volume.restrict (Ioc (0:ℝ) 1)))
  square_column : MemLp (Function.uncurry (column u)) 2 (μ.prod (volume.restrict (Ioc (0:ℝ) 1)))
  square_flux : ∀ g, Good d (slices μ u) g →
    MemLp (Function.uncurry (verticalFlux d u g)) 2 (μ.prod (volume.restrict (Ioc (0:ℝ) 1)))
  separates : ∀ F G : X → ℝ → ℝ, MemLp (Function.uncurry F) 2 (μ.prod (volume.restrict (Ioc (0:ℝ) 1))) →
    MemLp (Function.uncurry G) 2 (μ.prod (volume.restrict (Ioc (0:ℝ) 1))) →
    (∀ ψ, colLoad μ Z F ψ = colLoad μ Z G ψ) →
    ∀ᵐ x ∂μ, ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 → F x t = G x t
def Realized (μ : Measure X) (d : ℝ) (D : Design X → ℝ) : Prop :=
  ∀ u, ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (U : V),
    Nonempty (Realization μ d u U) ∧ D u = ‖U‖^2
def packed (X : Type*) [MeasurableSpace X] (f : ℝ) : Design X where
  metal := fun _ => layer (1-f) 0
  measurable := by
    apply Measurable.ite (measurableSet_le measurable_snd measurable_const)
      measurable_const measurable_const
  binary := by
    intro x t
    unfold layer join
    split <;> simp
end

open Box Trial
abbrev Plane := ℝ × ℝ
abbrev Body := Design Plane
abbrev TestField := ℝ → Trial.Field
def yEnergy (d : ℝ) (u : Body) (ψ : TestField) (s : Plane) :=
  ∫ t, (1+d*u.metal s t) * (deriv (fun y => ψ y (s.1,t)) s.2)^2 ∂axis
structure Test (A : Set Plane) (d : ℝ) (u : Body) (ψ : TestField) : Prop where
  smooth : ContDiff ℝ 2 (Function.uncurry ψ)
  slices : ∀ y, ContDiff ℝ 2 (ψ y)
  bottom : ∀ s ∈ A, ψ s.2 (s.1,0) = 0
  total : IntegrableOn (gain d u.metal ψ) A
  omitted : IntegrableOn (yEnergy d u ψ) A
  lineX : ∀ s ∈ A, Integrable (fun z => (X (ψ s.2) (s.1,z))^2) axis
  lineZ : ∀ s ∈ A, Integrable (fun z => (Z (ψ s.2) (s.1,z))^2) axis
def Dirichlet (A : Set Plane) (d : ℝ) (D : Body → ℝ) : Prop :=
  ∀ u, IsLUB {L | ∃ ψ, Test A d u ψ ∧
    L = (∫ s in A, gain d u.metal ψ s) - (∫ s in A, yEnergy d u ψ s)}
      (volume.real A * D u)
end Slice
def Contrast.opt (f : ℝ) := (3-4*f)/(12*f)
def Contrast.uniform (f : ℝ) := (1-f)^2/(3*f)
def Contrast.linear (f : ℝ) := ∫ t in (0:ℝ)..1, (1-t)*(1-f*(1-t))^2/(2*f)
end Definitions
section Statements
namespace Slice
open Profiles
/-- On a nonempty bounded open planar cross-section for r > 1 and 0 < f < 1, assume Realized
and Dirichlet. The infimum is recovered at exact fraction, unattained for r > 2, and below the
packed cost exactly for r > 2. -/
theorem architectural_infimum {r f : ℝ} {A : Set Plane}
    (hA : IsOpen A) (hbd : Bornology.IsBounded A) (hn : A.Nonempty)
    (hr : 1 < r) (hf : 0 < f) (hf' : f < 1)
    {D : Body → ℝ} (hD : Realized (Surface.area A) (r-1) D) (hdir : Dirichlet A (r-1) D) :
    IsGLB (D '' {u | fractionOf (Surface.area A) u = f}) (value r f) ∧
    Optimum (r-1) f (value r f) (profile r f) ∧
    (∃ u : ℕ → Body, (∀ n, fractionOf (Surface.area A) (u n) = f) ∧
      Tendsto (fun n => D (u n)) atTop (𝓝 (value r f))) ∧
    fractionOf (Surface.area A) (packed Plane f) = f ∧ D (packed Plane f) = (1-f)^3/3 ∧
    (D (packed Plane f) = value r f ↔ r ≤ 2) ∧
    (2 < r → ∀ u, fractionOf (Surface.area A) u = f → value r f < D u) ∧
    ((∃ u, fractionOf (Surface.area A) u = f ∧ D u < D (packed Plane f)) ↔ 2 < r) := by sorry
variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {μ : Measure X} [IsProbabilityMeasure μ] {d : ℝ} {u : Design X} {U : V}
/-- Normalized slice floor for a measurable binary design on a probability cross-section given
d > 0 and a Realization. -/
theorem slice_bound (hd : 0 < d) (A : Realization μ d u U) :
    J d (slices μ u) ≤ ‖U‖^2 := by sorry
open Trial in
/-- Given Thomson, r > 1 and 0 ≤ f < 1, construct the binary half-cell of width w/2 with cost
at most the slice optimum plus Cw² for every full pitch w > 0. -/
theorem pitch {r f : ℝ} (hr : 1 < r) (hf : 0 ≤ f) (hf' : f < 1)
    (D : ℝ → ℝ → Trial.Field → ℝ) (ht : Trial.Thomson D) :
    ∃ C : ℝ, 0 ≤ C ∧ Trial.Binary (metal (profile r f)) ∧
      (∫ p, metal (profile r f) p ∂Trial.square) = f ∧
      ∀ w : ℝ, 0 < w → D (w/2) (r-1) (metal (profile r f)) ≤ value r f + C*w^2 := by sorry
/-- For r > 1 and 0 ≤ f < 1, exact optimum of J on admissible profiles of mean f and uniqueness
almost everywhere. -/
theorem diagram {r f : ℝ} (hr : 1 < r) (hf : 0 ≤ f) (hf' : f < 1) :
    Optimum (r-1) f (value r f) (profile r f) := by sorry
/-- For r > 2, C² matching at the critical fraction and the exact jump of the one-sided third
derivatives. -/
theorem phase_transition {r : ℝ} (hr : 2 < r) :
    cut r (critical r) = 1 ∧ cap r (critical r) = 1 ∧
    ContDiffAt ℝ 2 (value r) (critical r) ∧
    deriv (value r) (critical r) = -(1/(r-1)) ∧
    deriv (deriv (value r)) (critical r) = 4/r ∧
    ∃ left right : ℝ,
      HasDerivWithinAt (deriv (deriv (value r))) left (Iic (critical r)) (critical r) ∧
      HasDerivWithinAt (deriv (deriv (value r))) right (Ici (critical r)) (critical r) ∧
      right - left = 16*(r-1)^3/(r^3*(r-2)) ∧ 0 < right-left := by sorry
/-- For 0 < f < 1/2 and r tending to infinity, limits of the switch position, scaled cost and
profile at every height in [0,1). -/
theorem contrast {f : ℝ} (hf : 0 < f) (hf' : f < 1/2) :
    Tendsto (fun r => cut r f) atTop (𝓝 1) ∧
    Tendsto (fun r => r * value r f) atTop (𝓝 ((3-4*f)/(12*f))) ∧
    ∀ t ∈ Ico (0:ℝ) 1, Tendsto (fun r => profile r f t) atTop
      (𝓝 (1/2 * (1-((1-2*f)/(1-2*f*t))^2))) := by sorry
/-- For r > 2 and 0 < f < critical r, lower bound for every admissible profile with mean f. -/
theorem universal_floor {r f : ℝ} {a : ℝ → ℝ} (hr : 2 < r) (hf : 0 < f)
    (hc : f < critical r) (ha : Admissible f a) :
    r/(r-1)^2 * ((3-4*eff r f)/(12*eff r f)) ≤ J (r-1) a := by sorry
end Slice
namespace Contrast
/-- At 0 < f < 1/2 compare the high-contrast limits of the scaled costs for the optimal
profile, the linear taper 2f(1−z) and the constant profile f. The savings against uniform fins
tend to 1/4 as f decreases to zero. -/
theorem comparison :
    (∀ f ∈ Ioo (0:ℝ) (1/2), opt f < linear f ∧ opt f < uniform f ∧
      1-opt f/uniform f < 1/4) ∧
    Tendsto (fun f => 1-opt f/uniform f) (𝓝[>] (0:ℝ)) (𝓝 (1/4:ℝ)) := by sorry
end Contrast
end Statements
end Melting
end

noncomputable section
open MeasureTheory Set Filter Topology

section Definitions

/-! ## Lemma 2.1. Enthalpy sections and their time traces -/

namespace Melting.TraceSpace
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
abbrev H := Lp ℝ 2 μ
end Melting.TraceSpace

namespace Melting.Trace
open TraceSpace

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

def sectionLE (u v : H μ) := ∀ᵐ x ∂μ, u x ≤ v x

/-- E represents the dual of the Sobolev test space. -/
def Rep (T : ℝ) (i : H μ →L[ℝ] E) (raw : ℝ → H μ) (h : ℝ → H μ) : Prop :=
  (∀ᵐ t : ℝ, t ∈ Ioo 0 T → h t = raw t) ∧
  ContinuousOn (fun t => i (h t)) (Icc 0 T) ∧
  ∀ v : H μ, ContinuousOn (fun t => ∫ x, h t x * v x ∂μ) (Icc 0 T)
end Melting.Trace

/-! ## Lemma 3.1. The vertical derivative and the full velocity gradient

The Jacobian is indexed first by velocity component, then by coordinate.
The estimate uses the graph closure of smooth test functions in H¹.
Sharpness is tested on smooth, compactly supported, divergence-free fields.
-/

namespace Melting.GradientIBP
open TopologicalSpace
open scoped Distributions

abbrev R3 := EuclideanSpace ℝ (Fin 3)

abbrev L2On (Ω : Opens R3) : Type := Lp ℝ 2 (volume.restrict (Ω : Set R3))

variable {Ω : Opens R3}

/-- Coordinate unit vector, with indices 0, 1, 2 for x, y, z. -/
def axis (i : Fin 3) : R3 := EuclideanSpace.single i 1

/-- Classical coordinate derivative of a smooth compactly supported function. -/
def pd (i : Fin 3) : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ) :=
  TestFunction.lineDerivCLM ℝ (axis i)

/-- Restrict a test function to Ω and take its L² class. -/
def toL2 (f : 𝓓(Ω, ℝ)) : L2On Ω :=
  (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport).toLp f

/-- A scalar H¹₀ function together with its gradient, by simultaneous strong
L² approximation of the value and all three first derivatives. -/
def HasH10Gradient (u : L2On Ω) (du : Fin 3 → L2On Ω) : Prop :=
  ∃ f : ℕ → 𝓓(Ω, ℝ), Tendsto (fun n ↦ toL2 (f n)) atTop (𝓝 u) ∧
    ∀ i, Tendsto (fun n ↦ toL2 (pd i (f n))) atTop (𝓝 (du i))

/-- Componentwise H¹₀ data. No divergence condition on the approximants. -/
def HasH10Jacobian (u : Fin 3 → L2On Ω) (G : Fin 3 → Fin 3 → L2On Ω) : Prop :=
  ∀ i, HasH10Gradient (u i) (G i)
end Melting.GradientIBP

namespace Melting.Rolls
open scoped ContDiff

abbrev X := EuclideanSpace ℝ (Fin 3)
abbrev Scalar := X → ℝ
abbrev Field := Fin 3 → Scalar
abbrev Smooth (f : Scalar) := ContDiff ℝ ∞ f

def axis (i : Fin 3) : X := EuclideanSpace.single i 1

def D (i : Fin 3) (f : Scalar) : Scalar := fun p => fderiv ℝ f p (axis i)

def Test (Ω : Set X) (f : Scalar) : Prop :=
  Smooth f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω

def Solenoidal (Ω : Set X) (u : Field) : Prop :=
  (∀ j, Test Ω (u j)) ∧ ∀ p, ∑ i, D i (u i) p = 0

def sqL2 (Ω : Set X) (f : Scalar) : ℝ := ∫ p in Ω, (f p)^2

def vertical (Ω : Set X) (u : Field) : ℝ := sqL2 Ω (D 2 (u 2))

def energy (Ω : Set X) (u : Field) : ℝ := ∑ j, ∑ i, sqL2 Ω (D i (u j))
end Melting.Rolls

namespace Melting.Slow
open scoped Real

/-! ## Theorem 4. Slow sensible heating and cooling

Space is measured in units of H and time in units of the diffusion time.
The temperature unit is q₀ H/k with its sign. Reflecting the cooling leg
about its starting mean gives the two normalized legs the same wall flux.
All integrals are per unit area. -/

def b (x : ℝ) := (1-x)^2/2-1/6

def half (e : ℝ) := 1 / (2 * e)

def energy (f : ℝ → ℝ) := ∫ x in (0:ℝ)..1, f x ^ 2

/-- Temperature, spatial derivative, time derivative and mixed derivative.
Extensions away from the slab merely simplify derivative notation. -/
structure Flow where
  u : ℝ → ℝ → ℝ
  v : ℝ → ℝ → ℝ
  a : ℝ → ℝ → ℝ
  j : ℝ → ℝ → ℝ

/-- Classical heat equation on the open half-cycle. No compatibility of
the initial spatial derivative with the new wall flux is required. -/
structure Heat (L σ : ℝ) (f : Flow) : Prop where
  cu : Continuous f.u.uncurry
  cv : ContinuousOn f.v.uncurry (Ioi 0 ×ˢ univ)
  ca : ContinuousOn f.a.uncurry (Ioi 0 ×ˢ univ)
  cj : ContinuousOn f.j.uncurry (Ioi 0 ×ˢ univ)
  dx : ∀ t ∈ Ioc 0 L, ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt (f.u t) (f.v t x) x
  dt : ∀ t ∈ Ioo 0 L, ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt (fun s => f.u s x) (f.a t x) t
  pde : ∀ t ∈ Ioo 0 L, ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt (f.v t) (f.a t x) x
  dtx : ∀ t ∈ Ioo 0 L, ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt (f.a t) (f.j t x) x
  dxt : ∀ t ∈ Ioo 0 L, ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt (fun s => f.v s x) (f.j t x) t
  wall : ∀ t ∈ Ioo 0 L, f.v t 0 = -σ
  back : ∀ t ∈ Ioo 0 L, f.v t 1 = 0

structure Cycle where
  plus : Flow
  minus : Flow

/-- The actual temperatures relative to baseline are plus.u and L - minus.u.
Only the first mean is prescribed. -/
structure Periodic (L : ℝ) (c : Cycle) : Prop where
  up : Heat L 1 c.plus
  down : Heat L 1 c.minus
  mean : (∫ x in (0:ℝ)..1, c.plus.u 0 x) = 0
  mid : ∀ x ∈ Icc (0:ℝ) 1, c.plus.u L x = L - c.minus.u 0 x
  endpt : ∀ x ∈ Icc (0:ℝ) 1, c.plus.u 0 x = L - c.minus.u L x

def diss (L : ℝ) (f : Flow) := ∫ t in (0:ℝ)..L, energy (f.v t)

def swing (L : ℝ) (c : Cycle) (x : ℝ) := c.plus.u L x - c.plus.u 0 x

/-- Mixed-boundary inverse energy in 1D, computed via the tail primitive. -/
def dualSq (f : ℝ → ℝ) := energy (fun x => ∫ s in x..1, f s)

structure Slab where
  C : ℝ
  H : ℝ
  k : ℝ
  q : ℝ
  Cpos : 0 < C
  Hpos : 0 < H
  kpos : 0 < k
  qne : q ≠ 0

def Slab.diff (p : Slab) := p.C * p.H^2 / p.k

def Slab.period (p : Slab) (e : ℝ) := p.diff / e

def Slab.phi (p : Slab) (e : ℝ) (c : Cycle) :=
  p.q^2 * p.H / p.k * p.diff * (diss (half e) c.plus + diss (half e) c.minus)

def Slab.delta (p : Slab) (e : ℝ) (c : Cycle) (x : ℝ) :=
  p.C * (p.q * p.H / p.k) * swing (half e) c x

def Slab.floor (p : Slab) (e : ℝ) (c : Cycle) :=
  4 / p.period e * (p.H^3 / p.k * dualSq (p.delta e c))

def Slab.ratio (p : Slab) (e : ℝ) (c : Cycle) := p.phi e c / p.floor e c

/-! An explicit periodic solution. Time is clipped at zero only to
give a continuous extension of the initial trace. The n = 0 mode vanishes. -/

def wave (n : ℕ) := (n : ℝ) * π

/-- The transient has mean zero. Only positive cosine modes carry weight. -/
def weight (n : ℕ) := if n = 0 then 0 else (4 / π^2) * (1 / (n : ℝ)^2)

def coefficient (L : ℝ) (n : ℕ) := -weight n / (1 + Real.exp (-(wave n)^2 * L))

def amplitude (L : ℝ) (n : ℕ) (t : ℝ) :=
  coefficient L n * Real.exp (-(wave n)^2 * max t 0)

def mode (L : ℝ) (n : ℕ) : Flow where
  u t x := amplitude L n t * Real.cos (wave n * x)
  v t x := -(amplitude L n t * wave n) * Real.sin (wave n * x)
  a t x := -(amplitude L n t * wave n ^ 2) * Real.cos (wave n * x)
  j t x := amplitude L n t * wave n ^ 3 * Real.sin (wave n * x)

def series (L : ℝ) : Flow where
  u t x := ∑' n, (mode L n).u t x
  v t x := ∑' n, (mode L n).v t x
  a t x := ∑' n, (mode L n).a t x
  j t x := ∑' n, (mode L n).j t x

def driven (w : Flow) : Flow where
  u t x := w.u t x + t + b x
  v t x := w.v t x + (x - 1)
  a t x := w.a t x + 1
  j := w.j

def explicitCycle (e : ℝ) : Cycle :=
  ⟨driven (series (half e)), driven (series (half e))⟩
end Melting.Slow

end Definitions

section Statements

namespace Melting.Trace
open TraceSpace

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For T > 0 on a finite measure space, assume an injective continuous linear embedding and
existence of a continuous dual and weak L² representative. Prove uniqueness on [0,T],
propagation of almost-everywhere bounds, closedness and a positive first hit if initially below
threshold and a hit occurs. -/
theorem canonical {T : ℝ} (hT : 0 < T) (i : H μ →L[ℝ] E) (hi : Function.Injective i)
    (raw : ℝ → H μ) (temam : ∃ h, Rep T i raw h) :
    ∃ h, Rep T i raw h ∧ (∀ k, Rep T i raw k → EqOn h k (Icc 0 T)) ∧
      (∀ a b : H μ, (∀ᵐ t : ℝ, t ∈ Ioo 0 T →
        sectionLE a (raw t) ∧ sectionLE (raw t) b) →
        ∀ t ∈ Icc 0 T, sectionLE a (h t) ∧ sectionLE (h t) b) ∧
      (∀ g : H μ, IsClosed {t | t ∈ Icc 0 T ∧ sectionLE g (h t)}) ∧
      (∀ g : H μ, ¬ sectionLE g (h 0) → (∃ t ∈ Icc 0 T, sectionLE g (h t)) →
        ∃ m, 0 < m ∧ IsLeast {t | t ∈ Icc 0 T ∧ sectionLE g (h t)} m) := by sorry
end Melting.Trace

namespace Melting.GradientIBP
open TopologicalSpace
variable {Ω : Opens R3}
variable {u : Fin 3 → L2On Ω} {G : Fin 3 → Fin 3 → L2On Ω}

/-- The L² norm of ∂z u_z is at most half the L² norm of the full Jacobian for divergence-free
H¹₀ fields on an open subset of three-space using strong smooth approximation. -/
theorem vertical_gradient_integral (hu : HasH10Jacobian u G)
    (hdiv : ∀ᵐ x ∂volume.restrict (Ω : Set R3), G 0 0 x + G 1 1 x + G 2 2 x = 0) :
    Real.sqrt (∫ x in (Ω : Set R3), G 2 2 x ^ 2) ≤
      1 / 2 * Real.sqrt (∫ x in (Ω : Set R3), ∑ i, ∑ j, G i j x ^ 2) := by sorry
end Melting.GradientIBP

namespace Melting.Rolls
variable {Ω : Set X}

/-- On every nonempty open subset of three-space any constant bounding the L² norm of ∂z u_z by
that multiple of the L² norm of the full Jacobian for all compactly supported smooth solenoidal
fields is at least 1/2. -/
theorem sharpness_integral (ho : IsOpen Ω) (hne : Ω.Nonempty) {c : ℝ}
    (h : ∀ u : Field, Solenoidal Ω u →
      Real.sqrt (vertical Ω u) ≤ c * Real.sqrt (energy Ω u)) : 1/2 ≤ c := by sorry
end Melting.Rolls

namespace Melting.Slow
open Asymptotics
variable {e : ℝ}

/-- Construction of the explicit periodic heat cycle for every positive diffusion-to-cycle time
ratio. -/
theorem explicit_periodic (he : 0 < e) : Periodic (half e) (explicitCycle e) := by sorry

/-- For the explicit periodic slab cycle with positive heat capacity, thickness and
conductivity and nonzero flux of opposite signs on the two equal legs, full-cycle dissipation
divided by its dual floor is 1 + 4e/15 + O(e²) and tends to one from above as e = diffusion
time / full period decreases to zero. -/
theorem Slab.theorem4 (p : Slab) :
    (fun e => p.ratio e (explicitCycle e) - (1 + 4/15 * e))
      =O[𝓝[>] (0:ℝ)] (fun e => e^2) ∧
    Tendsto (fun e => p.ratio e (explicitCycle e)) (𝓝[>] (0:ℝ)) (𝓝[>] 1) := by sorry
end Melting.Slow

end Statements

namespace Melting.Slice

/-- Resistance for a slab of height one, divided by the area of its cross-section.
The PCM conductivity and volumetric heat of fusion are one. -/
def resistance (A : Set Plane) (d : ℝ) (u : Body) : ℝ :=
  sSup {L | ∃ ψ, Test A d u ψ ∧
    L = (∫ s in A, Box.gain d u.metal ψ s) - (∫ s in A, yEnergy d u ψ s)} /
      volume.real A

/-- For r > 1, slice floor for the C² Dirichlet supremum per unit area of each globally Borel
binary design on a nonempty bounded open planar cross-section. -/
theorem exact_floor {A : Set Plane} (hA : IsOpen A) (hbd : Bornology.IsBounded A)
    (hn : A.Nonempty) {r : ℝ} (hr : 1 < r) (u : Body) :
    J (r-1) (slices (Surface.area A) u) ≤ resistance A (r-1) u := by sorry

/-- On a nonempty bounded open planar cross-section for r > 1 and 0 < f < 1, determine the
binary infimum and construct a recovery sequence. Above two no design attains the infimum.
Strict improvement over the packed design is possible exactly for r > 2. -/
theorem exact_design {r f : ℝ} {A : Set Plane}
    (hA : IsOpen A) (hbd : Bornology.IsBounded A) (hn : A.Nonempty)
    (hr : 1 < r) (hf : 0 < f) (hf' : f < 1) :
    let D := resistance A (r-1)
    IsGLB (D '' {u | fractionOf (Surface.area A) u = f}) (value r f) ∧
    Optimum (r-1) f (value r f) (profile r f) ∧
    (∃ u : ℕ → Body, (∀ n, fractionOf (Surface.area A) (u n) = f) ∧
      Tendsto (fun n => D (u n)) atTop (𝓝 (value r f))) ∧
    fractionOf (Surface.area A) (packed Plane f) = f ∧ D (packed Plane f) = (1-f)^3/3 ∧
    (D (packed Plane f) = value r f ↔ r ≤ 2) ∧
    (2 < r → ∀ u, fractionOf (Surface.area A) u = f → value r f < D u) ∧
    ((∃ u, fractionOf (Surface.area A) u = f ∧ D u < D (packed Plane f)) ↔ 2 < r) := by sorry

/-- For a rectangle of positive dimensions, r > 1, 0 ≤ f < 1 and every positive integer cell
count, construct one-sided plates on the cell interiors, matching the slice fractions
throughout [0,1] with a quadratic upper bound on excess resistance. -/
theorem plates {r f L B : ℝ} (hr : 1 < r) (hf : 0 ≤ f) (hf' : f < 1)
    (hL : 0 < L) (hB : 0 < B) :
    let A := Ioo (0:ℝ) L ×ˢ Ioo (0:ℝ) B
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      ∃ u, fractionOf (Surface.area A) u = f ∧
        resistance A (r-1) u ≤ value r f + C*(L/n)^2 ∧
        (∀ i : Fin n, ∀ x ∈ Ioo ((i.val:ℝ)*(L/n)) (((i.val:ℝ)+1)*(L/n)),
          ∀ y ∈ Ioo (0:ℝ) B, ∀ z, u.metal (x,y) z =
            if (x - (i.val:ℝ)*(L/n))/(L/n) < profile r f z then 1 else 0) ∧
        ∀ z ∈ Icc (0:ℝ) 1, slices (Surface.area A) u z = profile r f z := by sorry

end Melting.Slice

namespace Melting.ExampleRB
open Melting.Convection
abbrev Plane := ℝ × ℝ

/-- For every positive Stefan number construct a joint example of the two projected heating
problems on a unit-square base, each melting at time one. The witness uses height one. -/
theorem rb_joint_witness {S : ℝ} (hS : 0 < S) :
    ∃ (p : Params) (F G : Flow Plane) (x : ℝ),
      p.Ste = S ∧ 0 < p.Ra ∧ p.K = 0 ∧ p.T = 1 ∧
      F.area = (seg 1).prod (seg 1) ∧ G.area = F.area ∧
      F.speed = 0 ∧ G.speed = 0 ∧
      (∀ q, 0 < F.θ q → F.χ q = 1) ∧ (∀ q, 0 < G.θ q → G.χ q = 1) ∧
      F.eta p = 0 ∧ G.eta p = 0 ∧ G.muTop p = 0 ∧
      Weak p F .bottom ∧ TimeTrace p F ∧ GaussGreen p F ∧ Incomp p F ∧
      Weak p G .top ∧ TimeTrace p G ∧ GaussGreen p G ∧
      Neumann S x ∧ NeumannFront p F x ∧ NeumannFront p G x ∧
      F.meltTime p = some 1 ∧ G.meltTime p = some 1 ∧
      F.Nu p = 2 * x ^ 2 / S ∧ G.Nu p = 2 * x ^ 2 / S ∧
      BottomConclusions p F ∧ TopConclusions p G := by sorry

end Melting.ExampleRB
end

noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace Melting.Periodic

/-! The periodic rectangular cell. Coordinates 0, 1, 2 are x, y, z.
The closed representative of the cell and its open interior carry the same measure. -/

abbrev Point := Fin 3 → ℝ

abbrev cell (L : Point) : Measure Point := volume.restrict (Icc 0 L)

abbrev Space (L : Point) := Lp ℝ 2 (cell L)

def D (i : Fin 3) (f : Point → ℝ) (p : Point) : ℝ :=
  fderiv ℝ f p (Pi.single i 1)

/-- A smooth scalar on the horizontally periodic cover, zero on both wall planes. -/
structure Smooth (L : Point) (f : Point → ℝ) : Prop where
  regular : ContDiff ℝ ∞ f
  per : ∀ i : Fin 3, i ≠ 2 → Function.Periodic f (Pi.single i (L i))
  wall : ∀ p, p 2 = 0 ∨ p 2 = L 2 → f p = 0

/-- The graph of the classical gradient, viewed in the cell's L² spaces. -/
def Classical (L : Point) (u : Space L) (g : Fin 3 → Space L) : Prop :=
  ∃ f, Smooth L f ∧ (⇑u =ᵐ[cell L] f) ∧ ∀ i, ⇑(g i) =ᵐ[cell L] D i f

/-- Graph closure with no-slip walls and periodic sides. No solenoidality
is imposed on the approximating functions. -/
def H1 (L : Point) (u : Space L) (g : Fin 3 → Space L) : Prop :=
  ∃ (v : ℕ → Space L) (d : ℕ → Fin 3 → Space L),
    (∀ n, Classical L (v n) (d n)) ∧ Tendsto v atTop (𝓝 u) ∧
    ∀ i, Tendsto (fun n => d n i) atTop (𝓝 (g i))

end Melting.Periodic
end

noncomputable section

open MeasureTheory Set Filter
open scoped Real RealInnerProductSpace Topology

namespace Melting.FoamLink
open Foam


section Definitions

abbrev segment (b : ℝ) := (volume : Measure ℝ).restrict (Icc 0 b)
abbrev Point (X : Type*) := X × ℝ
abbrev Field (X : Type*) := ℝ × Point X → ℝ
/-- Row = velocity component, column = differentiation coordinate, in x,y,z order. -/
abbrev Jacobian (Y : Type*) := Fin 3 → Fin 3 → Y → ℝ

variable {Y : Type*}

/-- Squared Frobenius norm, in the order used in `Gradient.vertical_gradient`. -/
def sumSq (D : Jacobian Y) (q : Y) : ℝ :=
  D 0 0 q ^ 2 + D 0 1 q ^ 2 + D 0 2 q ^ 2 +
  D 1 0 q ^ 2 + D 1 1 q ^ 2 + D 1 2 q ^ 2 +
  D 2 0 q ^ 2 + D 2 1 q ^ 2 + D 2 2 q ^ 2

def frobenius (D : Jacobian Y) (q : Y) := Real.sqrt (sumSq D q)

/-- The two identities from H¹₀ density, in ordinary spatial integrals.
They also apply when the horizontal boundary terms cancel by periodicity. -/
structure MixedIBP [MeasurableSpace Y] (μ : Measure Y) (D : Jacobian Y) : Prop where
  horizontal : (∫ x, D 0 0 x * D 1 1 x ∂μ) = ∫ x, D 0 1 x * D 1 0 x ∂μ
  vertical : (∫ x, D 2 2 x * (D 0 0 x + D 1 1 x) ∂μ) =
    ∫ x, D 2 0 x * D 0 2 x + D 2 1 x * D 1 2 x ∂μ

/-- One vertical Sobolev section with a specified derivative representative. -/
def Line (H : ℝ) (u v : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval u 0 H ∧
  ∀ᵐ z ∂segment H, HasDerivAt u (v z) z

/-- Slab data. The measure is supported on the physical heights [0,H].
The horizontal section can carry either periodic or side-wall data.
`velocityDeriv` has empty domain in Darcy flow. -/
structure Slab (X : Type*) [MeasurableSpace X] where
  p : Params
  T : ℝ
  area : Measure X
  finite : IsFiniteMeasure area
  mass : area.real univ = p.A
  h : ℝ → Point X → ℝ
  θ : Field X
  θz : Field X
  gradθ : Field X
  w : Field X
  speed : Field X
  velocityDeriv : 0 < p.Λ → Jacobian (ℝ × Point X)
  kin : ℝ → ℝ

attribute [instance] Slab.finite

variable {X : Type*} [MeasurableSpace X]

namespace Slab
variable (F : Slab X)

abbrev vol := F.area.prod (segment F.p.H)
abbrev cyl (t : ℝ) := (segment t).prod F.vol

/-- The zero matrix in Darcy flow just fills the unused slots of `Foam.Flow`.
It makes no assertion about differentiability of the Darcy velocity. -/
def D : Jacobian (ℝ × Point X) :=
  if h : 0 < F.p.Λ then F.velocityDeriv h else 0

def spatialD (s : ℝ) : Jacobian (Point X) := fun i j x => F.D i j (s,x)

/-- Clip the height only off the support of the product measure, as the
abstract slab has a pointwise height constraint. -/
def flow : Flow (Point X) where
  p := F.p
  T := F.T
  vol := F.vol
  z := fun x => min (max x.2 0) F.p.H
  h := F.h
  θ := F.θ
  w := F.w
  speed := F.speed
  gradθ := F.gradθ
  gradU := frobenius F.D
  θz := F.θz
  wz := F.D 2 2
  sliceθ := fun s z => ∫ x, F.θ (s,x,z) ∂F.area
  kin := F.kin

/-- Section and weak-continuity data on the canonical enthalpy, outside theorem 1. -/
structure TimeTrace : Prop where
  section_L2 : ∀ t ∈ Icc 0 F.T, MemLp (F.h t) 2 F.vol
  weak_cont : ∀ S : Set (Point X), MeasurableSet S →
    ContinuousOn (fun t => ∫ x in S, F.h t x ∂F.vol) (Icc 0 F.T)

/-- The horizontal slice form of the impermeable normal trace, outside theorem 3. -/
def GaussGreen : Prop :=
  ∀ᵐ s ∂segment F.T, ∀ᵐ z ∂segment F.p.H, (∫ x, F.w (s,x,z) ∂F.area) = 0

/-- Velocity regularity used in the Brinkman case. -/
structure Brinkman : Prop where
  L2 : ∀ i j, MemLp (F.D i j) 2 (F.cyl F.T)
  div_free : ∀ᵐ q ∂F.cyl F.T, F.D 0 0 q + F.D 1 1 q + F.D 2 2 q = 0
  no_slip : ∀ᵐ s ∂segment F.T, ∀ᵐ x ∂F.area,
    Line F.p.H (fun z => F.w (s,x,z)) (fun z => F.D 2 2 (s,x,z)) ∧ F.w (s,x,0) = 0

/-- The portion of H3.0–H3.2 used by the proof, in dimensional variables.
`gradθ` and `speed` are magnitudes. The heat balance uses precisely the
vertical Lipschitz tests, in physical coordinates. `kin` can be zero in
the inertialess convention with zero initial kinetic energy. -/
structure H3 (wall : ℝ) : Prop where
  T_pos : 0 < F.T
  initial : ∀ᵐ x ∂F.vol, ∃ θ₀ χ₀ : ℝ, θ₀ ∈ Icc 0 F.p.Δ ∧ χ₀ ∈ Icc 0 1 ∧
    F.h 0 x = F.p.C * θ₀ + F.p.latent * χ₀
  η_lt : F.flow.η < 1
  enthalpy : ∀ᵐ q ∂F.cyl F.T, ∃ χ : ℝ, χ ∈ Icc 0 1 ∧
    F.h q.1 q.2 = F.p.C * F.θ q + F.p.latent * χ
  temp : ∀ᵐ q ∂F.cyl F.T, F.θ q ∈ Icc 0 F.p.Δ
  velocity : ∀ᵐ q ∂F.cyl F.T, F.w q ^ 2 ≤ F.speed q ^ 2
  vertical : ∀ᵐ q ∂F.cyl F.T, F.θz q ^ 2 ≤ F.gradθ q ^ 2
  temp_L2 : MemLp F.θ 2 (F.cyl F.T)
  θz_L2 : MemLp F.θz 2 (F.cyl F.T)
  temp_grad_L2 : MemLp F.gradθ 2 (F.cyl F.T)
  w_L2 : MemLp F.w 2 (F.cyl F.T)
  speed_L2 : MemLp F.speed 2 (F.cyl F.T)
  cubic_L3 : 0 < F.p.CF → MemLp F.speed 3 (F.cyl F.T)
  temperature : ∀ᵐ s ∂segment F.T, ∀ᵐ x ∂F.area,
    Line F.p.H (fun z => F.θ (s,x,z)) (fun z => F.θz (s,x,z)) ∧
      F.θ (s,x,wall * F.p.H) = F.p.Δ
  brinkman : 0 < F.p.Λ → F.Brinkman
  heat : ∀ t ∈ Icc 0 F.T, ∀ ψ g, VerticalTest ψ g → ψ (wall * F.p.H) = 0 →
    (∫ x, (F.h t x - F.h 0 x) * ψ x.2 ∂F.vol) -
    (∫ q, F.p.fluid * (F.w q * F.θ q) * g q.2.2 ∂F.cyl t) =
    -(∫ q, F.p.k * F.θz q * g q.2.2 ∂F.cyl t)
  dissipation : ∀ᵐ t ∂segment F.T,
    F.p.k * (∫ q, F.gradθ q ^ 2 ∂F.cyl t) ≤ F.p.Δ * F.p.E * F.p.thermal
  kinetic : ∀ᵐ t ∂segment F.T, 0 ≤ F.kin t ∧
    F.kin t + (F.p.μB * (∫ q, frobenius F.D q ^ 2 ∂F.cyl t) +
      F.p.μ / F.p.perm * (∫ q, F.speed q ^ 2 ∂F.cyl t)) +
      (if F.p.CF = 0 then 0 else F.p.ρ * F.p.CF / Real.sqrt F.p.perm *
        (∫ q, |F.speed q| ^ 3 ∂F.cyl t)) ≤
    F.p.K₀ + F.p.ρ * F.p.gb * (∫ q, F.w q * F.θ q ∂F.cyl t)

end Slab
end Definitions
end Melting.FoamLink
end

noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped RealInnerProductSpace ContDiff
namespace Melting.SobolevFlow
open FoamLink

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]

/-- The projected matrix agrees with the weak derivatives in spatial
coordinates. Two boundary conditions are allowed, zero trace everywhere
or periodic sides with zero trace on the horizontal walls. -/
def SpatialJacobian (μ : Measure Y) (D : Jacobian Y) : Prop :=
  (∃ (Ω : Opens GradientIBP.R3) (e : GradientIBP.R3 ≃ᵐ Y)
     (u : Fin 3 → GradientIBP.L2On Ω) (G : Fin 3 → Fin 3 → GradientIBP.L2On Ω),
    Measure.map e (volume.restrict (Ω : Set GradientIBP.R3)) = μ ∧
    GradientIBP.HasH10Jacobian u G ∧
    ∀ᵐ x ∂volume.restrict (Ω : Set GradientIBP.R3), ∀ i j, D i j (e x) = G i j x) ∨
  (∃ (L : Periodic.Point) (e : Periodic.Point ≃ᵐ Y)
     (u : Fin 3 → Periodic.Space L) (G : Fin 3 → Fin 3 → Periodic.Space L),
    (∀ i, 0 < L i) ∧ Measure.map e (Periodic.cell L) = μ ∧
    (∀ i, Periodic.H1 L (u i) (G i)) ∧
    ∀ᵐ x ∂Periodic.cell L, ∀ i j, D i j (e x) = G i j x)


variable {X : Type*} [MeasurableSpace X]

section Bottom
open Convection

/-- The vertical velocity derivative and the squared gradient magnitude
come from the same solenoidal H¹ field at almost every time. -/
def Solenoidal (p : Params) (F : Flow X) : Prop :=
  ∀ᵐ s ∂seg p.T, ∃ D : Jacobian (Convection.Point X),
    SpatialJacobian (F.space p.H) D ∧
    (∀ i j, MemLp (D i j) 2 (F.space p.H)) ∧
    ∀ᵐ x ∂F.space p.H, D 0 0 x + D 1 1 x + D 2 2 x = 0 ∧
      F.uz (s,x) = D 2 2 x ∧ F.ugrad (s,x) ^ 2 = sumSq D x


/-- Under Weak, TimeTrace, smooth no-flux divergence tests and, for bottom heating, Solenoidal
(the spatial H¹ Jacobian with zero divergence), bound both orientations. The time floor
requires a finite hit. For breakthrough the top trace vanishes before the chosen time. Its time
bound needs positive buoyancy and zero initial kinetic energy and its first inequality is
strict with positive viscous dissipation. The general top rate bound requires Ra > 0 and μ₀ +
𝒦₀/Ra < 1. At rest μ₀ < 1 suffices for Ra ≥ 0. -/
theorem rb_stefan {p : Params} {F : Flow X} {wall : Wall}
    (W : Weak p F wall) (T : TimeTrace p F)
    (div : ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v → ∀ᵐ t ∂seg p.T,
      (∫ x, F.u (t,x) * deriv v x.2 ∂F.space p.H) = 0)
    (velocity : wall = .bottom → Solenoidal p F) :
    match wall with
    | .bottom => BottomConclusions p F
    | .top => TopConclusions p F := by sorry

end Bottom

/-- For a product slab with H3, TimeTrace, smooth no-flux divergence tests and spatial H¹
velocity gradients at positive Brinkman viscosity, both infima bound the bottom rate. This uses
positive permeability and effective capacity, porosity in (0,1] and initial enthalpy fraction
below one. Conduction uses zero driving and kinetic input, Darcy uses Λ = 0 and Brinkman uses Λ
> 0. At the top require the corresponding data, zero initial kinetic input and initial top
moment below one. -/
theorem thm_darcy (F : Slab X) (T : F.TimeTrace)
    (div : ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v → ∀ᵐ t ∂segment F.T,
      (∫ x, F.w (t,x) * deriv v x.2 ∂F.vol) = 0)
    (velocity : 0 < F.p.Λ → ∀ᵐ t ∂segment F.T, SpatialJacobian F.vol (F.spatialD t)) :
    (F.H3 0 →
      ((F.flow.Nu : EReal) ≤ F.p.ceilingB F.flow.η ∧ F.p.ceilingB F.flow.η < ⊤) ∧
      (F.p.Ra = 0 → F.p.kinetic = 0 → F.flow.Nu ≤ 1 / (1 - F.flow.η) ^ 2) ∧
      (F.p.Λ = 0 → F.flow.Nu ≤ F.p.darcyRoot F.flow.η ∧
        F.p.darcyRoot F.flow.η ≤ F.p.darcyAffine F.flow.η) ∧
      (F.flow.Nu : EReal) ≤ F.p.ceilingA F.flow.η ∧
      (F.flow.Nu : EReal) ≤ min (F.p.ceilingA F.flow.η) (F.p.ceilingB F.flow.η) ∧
      (0 < F.p.Λ → F.flow.Nu ≤ F.p.brinkman F.flow.η)) ∧
    (F.H3 1 → F.p.K₀ = 0 → F.flow.topMoment < 1 →
      F.flow.Nu ≤ 1 / (1 - F.flow.topMoment)) := by sorry

end Melting.SobolevFlow
end

noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Elliptic
abbrev height : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
end Melting.Elliptic

namespace Melting.Normalize
open Slice Trial
def field (ψ : TestField) (p : Plane × ℝ) : ℝ := ψ p.1.2 (p.1.1,p.2)
def dx (ψ : TestField) (p : Plane × ℝ) : ℝ := X (ψ p.1.2) (p.1.1,p.2)
def dy (ψ : TestField) (p : Plane × ℝ) : ℝ :=
  deriv (fun y => ψ y (p.1.1,p.2)) p.1.2
def dz (ψ : TestField) (p : Plane × ℝ) : ℝ := Z (ψ p.1.2) (p.1.1,p.2)

end Melting.Normalize

namespace Melting.Dimensional
open Slice Normalize

/-! Theorem 2, parts 2 and 3. Write Ω for the horizontal section in coordinates
(X/H,Y/H), and t = Z/H. The pulled-back indicator is u.metal (x,y) t. A physical
test v still has its dimensional values at (Hx,Hy,Ht). The conductivity is kp
in the PCM and r * kp in the metal, and m is the volumetric latent heat ρL.

We work with the supremum on ambient C² tests vanishing on the heated face.
Identification with the usual mixed-boundary H¹ problem on a Lipschitz slab
by the dimensional change of coordinates and Sobolev density is external. -/

/-- Physical area of the heated face. -/
def area (Ω : Set Plane) (H : ℝ) := H^2 * volume.real Ω

/-- Physical metal volume divided by the physical slab volume. -/
def fraction (Ω : Set Plane) (H : ℝ) (u : Body) :=
  (H^3 * ∫ p, u.metal p.1 p.2 ∂(volume.restrict Ω).prod Elliptic.height) / (area Ω H * H)

/-- Area fraction at dimensional height Z. -/
def sliceFraction (Ω : Set Plane) (H : ℝ) (u : Body) (Z : ℝ) :=
  (H^2 * ∫ s in Ω, u.metal s (Z/H)) / area Ω H

/-- Only the bottom face carries a boundary constraint. -/
def WallTest (Ω : Set Plane) (v : TestField) : Prop :=
  ContDiff ℝ 2 (Function.uncurry v) ∧ ∀ s ∈ Ω, v s.2 (s.1,0) = 0

/-- The Jacobian is H³ and each physical derivative contributes a factor 1/H. -/
def density (m H kp r : ℝ) (u : Body) (v : TestField) (p : Plane × ℝ) : ℝ :=
  let χ := u.metal p.1 p.2
  H^3 * (2 * m * (1 - χ) * field v p -
    (kp * (1 - χ) + r * kp * χ) *
      ((dx v p / H)^2 + (dy v p / H)^2 + (dz v p / H)^2))

def functional (Ω : Set Plane) (m H kp r : ℝ) (u : Body) (v : TestField) : ℝ :=
  ∫ p, density m H kp r u v p ∂(volume.restrict Ω).prod Elliptic.height

def gains (Ω : Set Plane) (m H kp r : ℝ) (u : Body) : Set ℝ :=
  {L | ∃ v, WallTest Ω v ∧ L = functional Ω m H kp r u v}

/-- Dimensional Dirichlet supremum over unscaled test values. -/
def resistance (Ω : Set Plane) (m H kp r : ℝ) (u : Body) : ℝ :=
  sSup (gains Ω m H kp r u)

def factor (Ω : Set Plane) (m H kp : ℝ) := m^2 * area Ω H * H^3 / kp

variable {Ω : Set Plane} {m H kp r f : ℝ} {u : Body} {ψ : TestField}

/-- For a bounded nonempty open planar section in coordinates divided by H, positive m,H,kp and r > 1, the dimensional Dirichlet supremum of each binary design dominates m²AH³/kp times its slice cost. -/
theorem exact_floor (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hn : Ω.Nonempty)
    (hm : 0 < m) (hH : 0 < H) (hk : 0 < kp) (hr : 1 < r) (u : Body) :
    factor Ω m H kp * J (r-1) (fun t => sliceFraction Ω H u (H*t)) ≤
      resistance Ω m H kp r u := by sorry

/-- Under the same geometric and material conditions and 0 < f < 1, the dimensional infimum is m²AH³/kp times the slice optimum. Recovery preserves f. The packed design is optimal through r = 2. Above two it can be beaten and no binary design attains the infimum. -/
theorem exact_design (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hn : Ω.Nonempty)
    (hm : 0 < m) (hH : 0 < H) (hk : 0 < kp) (hr : 1 < r) (hf : 0 < f) (hf' : f < 1) :
    let D := resistance Ω m H kp r
    let K := factor Ω m H kp
    IsGLB (D '' {u | fraction Ω H u = f}) (K * value r f) ∧
    Optimum (r-1) f (value r f) (profile r f) ∧
    (∃ u : ℕ → Body, (∀ n, fraction Ω H (u n) = f) ∧
      Tendsto (fun n => D (u n)) atTop (𝓝 (K * value r f))) ∧
    fraction Ω H (packed Plane f) = f ∧ D (packed Plane f) = K * ((1-f)^3/3) ∧
    (D (packed Plane f) = K * value r f ↔ r ≤ 2) ∧
    (2 < r → ∀ u, fraction Ω H u = f → K * value r f < D u) ∧
    ((∃ u, fraction Ω H u = f ∧ D u < D (packed Plane f)) ↔ 2 < r) := by sorry

end Melting.Dimensional
end
