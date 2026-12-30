-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions
public import Melting.Architecture

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Melting.Elliptic
open Slice VolumeCost

open scoped ENNReal

variable {X V H : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The horizontal gradient can take values in any real inner product space.
The coordinates are normalized, with the aspect ratio included in D. -/
structure Sobolev (μ : Measure X) (V H : Type*) [NormedAddCommGroup H] where
  val : V → X → ℝ → ℝ
  Z : V → X → ℝ → ℝ
  D : V → X → ℝ → H
  square_val : ∀ ψ, MemLp (Function.uncurry (val ψ)) 2 (μ.prod height)
  square_Z : ∀ ψ, MemLp (Function.uncurry (Z ψ)) 2 (μ.prod height)
  square_D : ∀ ψ, MemLp (Function.uncurry (D ψ)) 2 (μ.prod height)
  trace : ∀ ψ, ∀ᵐ x ∂μ, AbsolutelyContinuousOnInterval (val ψ x) 0 1 ∧
    val ψ x 0 = 0 ∧ ∀ᵐ t ∂height, HasDerivAt (val ψ x) (Z ψ x t) t

variable {μ : Measure X} {d : ℝ} {u : Design X} {U : V}

/-- The normalized isotropic Dirichlet form. -/
def Weighted (S : Sobolev μ V H) (d : ℝ) (u : Design X) : Prop :=
  ∀ v ψ : V, ⟪v, ψ⟫ = ∫ p, (1+d*u.metal p.1 p.2) *
    (⟪S.D v p.1 p.2, S.D ψ p.1 p.2⟫ + S.Z v p.1 p.2 * S.Z ψ p.1 p.2) ∂(μ.prod height)

/-- The volume source in the weak equation, before any integration by parts. -/
def Weak (S : Sobolev μ V H) (u : Design X) (U : V) : Prop :=
  ∀ ψ : V, ⟪U, ψ⟫ = ∫ p, (1-u.metal p.1 p.2) * S.val ψ p.1 p.2 ∂(μ.prod height)

/-- Inclusion of one-dimensional Sobolev tests, stated only on derivatives. -/
def Lifts (S : Sobolev μ V H) (lift : (ℝ → ℝ) → V) : Prop :=
  ∀ g, MemLp g 2 height → ∀ᵐ p ∂μ.prod height,
    S.Z (lift g) p.1 p.2 = g p.2 ∧ S.D (lift g) p.1 p.2 = 0

def projection (S : Sobolev μ V H) (ψ : V) : Lp ℝ 2 (μ.prod height) :=
  (S.square_Z ψ).toLp

/-- Value of the normalized Dirichlet functional on an arbitrary test. -/
def dirichlet (S : Sobolev μ V H) (u : Design X) (ψ : V) :=
  2*(∫ p, (1-u.metal p.1 p.2) * S.val ψ p.1 p.2 ∂(μ.prod height)) - ‖ψ‖^2

/-- Only smooth height tests, with their ordinary horizontal derivative.
No value of their vertical derivative is requested. -/
def VerticalTests (S : Sobolev μ V H) : Prop :=
  ∀ w : ℝ → ℝ, ContDiff ℝ 1 w → w 0 = 0 →
    ∃ ψ : V, (Function.uncurry (S.val ψ) =ᵐ[μ.prod height] fun p => w p.2) ∧
      (∀ᵐ p ∂μ.prod height, S.D ψ p.1 p.2 = 0)

def rootK (d : ℝ) (u : Design X) (p : X × ℝ) : ℝ :=
  Real.sqrt (1+d*u.metal p.1 p.2)

abbrev GradientSpace (μ : Measure X) (H : Type*) [NormedAddCommGroup H] :=
  WithLp 2 (Lp H 2 (μ.prod height) × Lp ℝ 2 (μ.prod height))

section
variable [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Inclusion of restrictions of ambient C¹ functions with zero lower trace.
The area measure may be normalized restricted volume on a bounded base. -/
def SmoothTests (S : Sobolev μ V H) : Prop :=
  ∀ w : X × ℝ → ℝ, ContDiff ℝ 1 w → (∀ x, w (x,0) = 0) →
    ∃ ψ : V, Function.uncurry (S.val ψ) =ᵐ[μ.prod height] w

end

/-- Metal below the midpoint and PCM above. -/
def halfProfile (t : ℝ) : ℝ := if t ≤ 1/2 then 1 else 0

def halfSlab (X : Type*) [MeasurableSpace X] : Design X where
  metal _ := halfProfile
  measurable := by
    change Measurable (fun p : X × ℝ => if p.2 ≤ 1/2 then (1 : ℝ) else 0)
    exact Measurable.ite (measurableSet_le measurable_snd measurable_const)
      measurable_const measurable_const
  binary := by
    intro x t
    unfold halfProfile
    split <;> simp

namespace OneColumn

/-- One column with unit mass, viewed in the ambient line. There are no
horizontal derivatives in this model. The coordinate in L² is √K times
the vertical derivative, so it has precisely the energy norm. -/
abbrev area : Measure ℝ := Measure.dirac 0

abbrev Space := Lp ℝ 2 height

def slope (d : ℝ) (u : Design ℝ) (v : Space) (t : ℝ) :=
  (rootK d u (0,t))⁻¹ * v t

end OneColumn

namespace Energy

/-- A bounded base carrying the area distribution, up to null sets. -/
def BoundedBase (μ : Measure X) [TopologicalSpace X] : Prop :=
  ∃ K : Set X, IsCompact K ∧ ∀ᵐ x ∂μ, x ∈ K

def Z (d : ℝ) (u : Design X) (P : GradientSpace μ H) (x : X) (t : ℝ) :=
  (rootK d u (x,t))⁻¹ * P.snd (x,t)

def D (d : ℝ) (u : Design X) (P : GradientSpace μ H) (x : X) (t : ℝ) :=
  (rootK d u (x,t))⁻¹ • P.fst (x,t)

def val (d : ℝ) (u : Design X) (P : GradientSpace μ H) (x : X) :=
  Slab.primitive (Z d u P x)

variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

/-- Horizontal gradient of an ambient test in coordinates scaled by slab height. -/
def horizontal (w : X × ℝ → ℝ) (p : X × ℝ) :=
  (InnerProductSpace.toDual ℝ X).symm
    ((fderiv ℝ w p).comp (ContinuousLinearMap.inl ℝ X ℝ))

def vertical (w : X × ℝ → ℝ) (p : X × ℝ) :=
  fderiv ℝ w p (0,1)

/-- The set of actual weighted gradients of C¹ tests vanishing on the bottom face. -/
def tests (μ : Measure X) (d : ℝ) (u : Design X) : Set (GradientSpace μ X) :=
  {P | ∃ w : X × ℝ → ℝ, ContDiff ℝ 1 w ∧ (∀ x, w (x,0) = 0) ∧
    ∀ᵐ p ∂μ.prod height, P.fst p = rootK d u p • horizontal w p ∧
      P.snd p = rootK d u p * vertical w p}

/-- The energy completion, embedded by the weighted gradient. -/
def domain (μ : Measure X) (d : ℝ) (u : Design X) : Submodule ℝ (GradientSpace μ X) :=
  (Submodule.span ℝ (tests μ d u)).topologicalClosure

/-- Normalized area on a planar cross-section. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

def area (Ω : Set Plane) : Measure Plane := ProbabilityTheory.cond volume Ω

def disk := Metric.ball (0 : Plane) 1

end Energy

end Melting.Elliptic
