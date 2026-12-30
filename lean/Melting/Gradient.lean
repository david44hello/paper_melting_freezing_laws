-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Gradient

open scoped RealInnerProductSpace

theorem vertical_gradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (xx xy xz yx yy yz zx zy zz : E)
    (div_free : xx + yy + zz = 0)
    (horizontal_ibp : ⟪xx, yy⟫ = ⟪xy, yx⟫)
    (vertical_ibp : ⟪zz, xx + yy⟫ = ⟪zx, xz⟫ + ⟪zy, yz⟫) :
    ‖zz‖ ≤ 1/2 * Real.sqrt (‖xx‖^2 + ‖xy‖^2 + ‖xz‖^2 + ‖yx‖^2 + ‖yy‖^2 +
      ‖yz‖^2 + ‖zx‖^2 + ‖zy‖^2 + ‖zz‖^2) := by
  have hdiv : xx + yy = -zz := by
    calc
      xx + yy = (xx + yy + zz) - zz := by rw [add_sub_cancel_right]
      _ = -zz := by rw [div_free, zero_sub]
  have hh := norm_add_sq_real xx yy
  rw [hdiv, norm_neg, horizontal_ibp] at hh
  have hv := norm_add_sq_real zz (xx + yy)
  rw [vertical_ibp, hdiv, add_neg_cancel, norm_zero, norm_neg] at hv
  have hxy := sq_nonneg ‖xy - yx‖
  rw [norm_sub_sq_real] at hxy
  have hxz := sq_nonneg ‖zx + xz‖
  have hyz := sq_nonneg ‖zy + yz‖
  rw [norm_add_sq_real] at hxz hyz
  suffices h : 2 * ‖zz‖ ≤ Real.sqrt (‖xx‖^2 + ‖xy‖^2 + ‖xz‖^2 + ‖yx‖^2 +
      ‖yy‖^2 + ‖yz‖^2 + ‖zx‖^2 + ‖zy‖^2 + ‖zz‖^2) by
    linarith only [h]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow]
  linarith only [hh, hv, hxy, hxz, hyz]

end Melting.Gradient
