-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.TraceSpace

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
abbrev Test := {w : H μ // ∀ᵐ x ∂μ, 0 ≤ w x}
def pairing (u : H μ) (w : Test μ) : ℝ := ∫ x, u x * w.val x ∂μ

private theorem integrable_product (a b : H μ) :
    Integrable (fun x => a x * b x) μ :=
  MemLp.integrable (le_refl 1) ((Lp.memLp a).mul (Lp.memLp b))

theorem dual_order (u v : H μ) :
    (∀ w : Test μ, pairing μ u w ≤ pairing μ v w) ↔ ∀ᵐ x ∂μ, u x ≤ v x := by
  constructor
  · intro h
    let f : Ω → ℝ := fun x => u x - v x
    have hf : MemLp f 2 μ := (Lp.memLp u).sub (Lp.memLp v)
    let g : Ω → ℝ := fun x => ‖f x‖ + f x
    have hg : MemLp g 2 μ := hf.norm.add hf
    let w : H μ := hg.toLp g
    have hw : ∀ᵐ x ∂μ, w x = g x := hg.coeFn_toLp
    have hw0 : ∀ᵐ x ∂μ, 0 ≤ w x := by
      filter_upwards [hw] with x hx
      rw [hx]
      change 0 ≤ ‖f x‖ + f x
      rw [Real.norm_eq_abs]
      linarith [neg_le_abs (f x)]
    have hiu : Integrable (fun x => u x * w x) μ :=
      integrable_product μ u w
    have hiv : Integrable (fun x => v x * w x) μ :=
      integrable_product μ v w
    have hi : Integrable (fun x => u x * w x - v x * w x) μ :=
      hiu.sub hiv
    have hnonneg : 0 ≤ᵐ[μ] (fun x => u x * w x - v x * w x) := by
      filter_upwards [hw, hw0] with x hx hx0
      change 0 ≤ u x * w x - v x * w x
      rw [← sub_mul]
      rcases le_total (v x) (u x) with hpos | hneg
      · exact mul_nonneg (sub_nonneg.mpr hpos) hx0
      · have hz : w x = 0 := by
          rw [hx]
          change ‖u x - v x‖ + (u x - v x) = 0
          rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hneg),
            neg_add_cancel]
        simp [hz]
    have hle : (∫ x, u x * w x ∂μ) ≤ ∫ x, v x * w x ∂μ :=
      h ⟨w, hw0⟩
    have hzero : (∫ x, (u x * w x - v x * w x) ∂μ) = 0 := by
      refine le_antisymm ?_ (integral_nonneg_of_ae hnonneg)
      rw [integral_sub hiu hiv]
      exact sub_nonpos.mpr hle
    have heq := (integral_eq_zero_iff_of_nonneg_ae hnonneg hi).mp hzero
    filter_upwards [hw, heq] with x hx hxz
    change u x * w x - v x * w x = 0 at hxz
    rw [← sub_mul] at hxz
    by_contra! hlt
    have hd : 0 < f x := sub_pos.mpr hlt
    have hwpos : 0 < w x := by
      rw [hx]
      exact add_pos_of_nonneg_of_pos (norm_nonneg (f x)) hd
    exact (mul_pos hd hwpos).ne' hxz
  · intro huv w
    unfold pairing
    refine integral_mono_ae (integrable_product μ u w.val)
      (integrable_product μ v w.val) ?_
    filter_upwards [huv, w.property] with x hx hw
    exact mul_le_mul_of_nonneg_right hx hw

end Melting.TraceSpace
