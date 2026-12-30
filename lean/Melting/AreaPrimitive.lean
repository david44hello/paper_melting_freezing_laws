-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.AreaPrimitive

private theorem ac_of_c1 {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ContDiffOn ℝ 1 F (Icc a b)) :
    AbsolutelyContinuousOnInterval F a b := by
  rw [← uIcc_of_le hab] at hF
  exact hF.absolutelyContinuousOnInterval

private theorem ac_piece {F D : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : AbsolutelyContinuousOnInterval F a b)
    (hD : EqOn D (deriv F) (Ioc a b)) :
    IntervalIntegrable D volume a b ∧
      ∀ x ∈ Icc a b, (∫ t in a..x, D t) = F x - F a := by
  constructor
  · apply hF.intervalIntegrable_deriv.congr
    rw [uIoc_of_le hab]
    exact hD.symm
  · intro x hx
    have hax := hF.mono (uIcc_subset_uIcc_left (Icc_subset_uIcc hx))
    calc
      (∫ t in a..x, D t) = ∫ t in a..x, deriv F t := by
        rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1]
        apply setIntegral_congr_fun measurableSet_Ioc
        intro t ht
        exact hD ⟨ht.1, ht.2.trans hx.2⟩
      _ = F x - F a := hax.integral_deriv_eq_sub

theorem join_ac {f g : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hf : ContDiffOn ℝ 1 f (Icc 0 b))
    (hg : ContDiffOn ℝ 1 g (Icc b 1)) (hm : f b = g b) :
    AbsolutelyContinuousOnInterval (fun t => if t ≤ b then f t else g t) 0 1 := by
  let D : ℝ → ℝ := fun t => if t ≤ b then deriv f t else deriv g t
  have hleft : EqOn D (deriv f) (Ioc 0 b) := by
    intro t ht
    exact ite_eq_left ht.2
  have hright : EqOn D (deriv g) (Ioc b 1) := by
    intro t ht
    exact ite_eq_right (not_le.mpr ht.1)
  obtain ⟨hil, hfl⟩ := ac_piece hb (ac_of_c1 hb hf) hleft
  obtain ⟨hir, hgr⟩ := ac_piece hb' (ac_of_c1 hb' hg) hright
  have hi : IntervalIntegrable D volume 0 1 := hil.trans hir
  have hp : AbsolutelyContinuousOnInterval
      (fun x => ∫ t in (0 : ℝ)..x, D t) 0 1 :=
    hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => f 0) 0 1 :=
    ac_of_c1 zero_le_one contDiffOn_const
  have hs : AbsolutelyContinuousOnInterval
      (fun x => f 0 + ∫ t in (0 : ℝ)..x, D t) 0 1 :=
    hc.add hp
  have he : EqOn (fun x => f 0 + ∫ t in (0 : ℝ)..x, D t)
      (fun t => if t ≤ b then f t else g t) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro x hx
    change f 0 + (∫ t in (0 : ℝ)..x, D t) = if x ≤ b then f x else g x
    by_cases hxb : x ≤ b
    · rw [ite_eq_left hxb, hfl x ⟨hx.1, hxb⟩]
      ring
    · have hbx : b ≤ x := (lt_of_not_ge hxb).le
      have hix := hir.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ⟨hbx, hx.2⟩))
      rw [ite_eq_right hxb, ← intervalIntegral.integral_add_adjacent_intervals hil hix,
        hfl b ⟨hb, le_rfl⟩, hgr x ⟨hbx, hx.2⟩, hm]
      ring
  exact hs.congr he

end Melting.AreaPrimitive
