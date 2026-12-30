-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.CellDual

theorem young_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (a j k x z : X → ℝ) (L : ℝ)
    (ha : ∀ᵐ t ∂μ, 0 < a t) (hw : (∫ t, j t * x t + k t * z t ∂μ) = L)
    (hi : Integrable (fun t => j t * x t + k t * z t) μ)
    (he : Integrable (fun t => a t * (x t ^ 2 + z t ^ 2)) μ)
    (hc : Integrable (fun t => (j t ^ 2 + k t ^ 2) / a t) μ) :
    2*L - (∫ t, a t * (x t ^ 2 + z t ^ 2) ∂μ) ≤
    ∫ t, (j t ^ 2 + k t ^ 2) / a t ∂μ := by
  rw [← hw, sub_le_iff_le_add, ← integral_const_mul, ← integral_add hc he]
  refine integral_mono_ae (hi.const_mul (2 : ℝ)) (hc.add he) ?_
  filter_upwards [ha] with t ht
  change 2 * (j t * x t + k t * z t) ≤
    (j t ^ 2 + k t ^ 2) / a t + a t * (x t ^ 2 + z t ^ 2)
  apply (mul_le_mul_iff_of_pos_right ht).mp
  rw [add_mul, div_mul_cancel₀ _ ht.ne']
  nlinarith only [sq_nonneg (j t - a t * x t), sq_nonneg (k t - a t * z t)]

end Melting.CellDual
