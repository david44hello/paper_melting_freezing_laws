-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions
public import Melting.TrialDefs

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Box
open Trial

def rect (p q : Base) := Ioo p.1 q.1 ×ˢ Ioo p.2 q.2
def copyCell (p q : Base) (u : Trial.Field) (s : Base) (z : ℝ) :=
  u ((s.1-p.1)/(q.1-p.1),z)
def mass (v : Base → ℝ → ℝ) (s : Base) := ∫ z, v s z ∂axis
def localGain (d ℓ : ℝ) (u ψ : Trial.Field) :=
  2 * (∫ p, (1-u p) * ψ p ∂Trial.square) -
    ∫ p, conductivity d u p * ((X ψ p / ℓ)^2 + (Z ψ p)^2) ∂Trial.square

end Melting.Box
