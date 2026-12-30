-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions
public import Melting.Flux

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Trial

/-! The physical coordinate is (ℓ x,z). The half width ℓ is measured in
units of height. The pushforward to the reference square is normalized by
the area, so the horizontal derivative in the weak law carries 1/ℓ. -/

def tail (a : ℝ → ℝ) (z : ℝ) : ℝ := ∫ t in z..1, 1 - a t

def q (d : ℝ) (a : ℝ → ℝ) (z : ℝ) : ℝ := tail a z / (1 + d * a z)

/-- Only the quotient needs absolute continuity. In particular a cap jump
in the metal fraction at vanishing tail is allowed. -/
structure Profile (d : ℝ) (a : ℝ → ℝ) (V : ℝ) : Prop where
  pos : 0 < d
  meas : Measurable a
  range : ∀ z ∈ Icc (0:ℝ) 1, a z ∈ Icc (0:ℝ) 1
  regular : ∀ᵐ z ∂axis, DifferentiableAt ℝ a z ∧ |deriv a z| ≤ V
  ac : AbsolutelyContinuousOnInterval (q d a) 0 1

def stream (d : ℝ) (a : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  q d a p.2 * (p.1 + d * min p.1 (a p.2))

def pcm (a : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := p.1 - min p.1 (a p.2)

def vertical (d : ℝ) (a : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  conductivity d (metal a) p * q d a p.2

/-- The explicit representative for Jx / ℓ. -/
def transverse (d : ℝ) (a : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Flux.lateral d (a p.2) (q d a p.2) (deriv (q d a) p.2) (deriv a p.2) p.1

def horizontal (ℓ d : ℝ) (a : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ℓ * transverse d a p

def sliceCost (d : ℝ) (a : ℝ → ℝ) : ℝ :=
  ∫ z in (0:ℝ)..1, tail a z ^ 2 / (1 + d * a z)

def lateralCost (d : ℝ) (a : ℝ → ℝ) : ℝ :=
  ∫ p, transverse d a p ^ 2 / conductivity d (metal a) p ∂square

def errorBound (d V : ℝ) : ℝ := Flux.bound d (1 + d * V) V 1 ^ 2

/- For the explicit r = 3 example the front-zone fraction is 1/4. -/
def capped (s z : ℝ) : ℝ := if z < s then 1/4 else 1

end Melting.Trial
