-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions
public import Melting.Optimal

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Slice
open VolumeCost


def line (m c t : ℝ) := m * (c-t)
def price (m c k t : ℝ) := k - m*(c-t)^2
def work (m c k t : ℝ) := k*t + (m+m^2)*(c-t)^3/3

theorem price_deriv (m c k t : ℝ) : HasDerivAt (price m c k) (2*line m c t) t := by
  unfold price line
  convert (((((hasDerivAt_id' t).const_sub c).pow 2).const_mul m).const_sub k) using 1
  ring

theorem work_deriv (m c k t : ℝ) :
    HasDerivAt (work m c k) (price m c k t - line m c t ^ 2) t := by
  unfold work price line
  convert ((hasDerivAt_id' t).const_mul k).add
    (((((hasDerivAt_id' t).const_sub c).pow 3).const_mul (m+m^2)).div_const 3) using 1
  ring

theorem layer_min {b m a d : ℝ} (hb : 0 < b) (hb' : b ≤ 1)
    (hd : 0 < d) (ha : a ∈ Icc (0:ℝ) 1)
    (hm : 0 < m) (hlim : d*m ≤ 1)
    (he : 1-a = m*(1+d*a)) (hc : (d*m-1)*a = 0) :
    Optimum d (1-(1-a)*b) ((1-a)*m*b^3/3) (layer b a) := by
  let zero : ℝ → ℝ := fun _ => 0
  let q := join b (line m b) zero
  let P := join b (price m b 0) zero
  let W := join b (work m b 0) zero
  let x := join b (line (1-a) b) zero
  have hz : ContDiffOn ℝ 1 zero (Icc b 1) := contDiffOn_const
  have cal : Calibration d q P W := by
    constructor
    · apply AreaPrimitive.join_ac hb.le hb' _ hz
      · simp [price,zero]
      · unfold price
        fun_prop
    · apply AreaPrimitive.join_ac hb.le hb' _ hz
      · simp [work,zero]
      · unfold work
        fun_prop
    apply split_at b
    · intro t ht
      have hq : q t = line m b t := ite_eq_left ht.2.le
      have hp : P t = price m b 0 t := ite_eq_left ht.2.le
      rw [hq,hp]
      refine ⟨join_left ht.2 (price_deriv ..),join_left ht.2 (work_deriv ..),
        mul_nonneg hm.le (sub_nonneg.mpr ht.2.le),?_⟩
      unfold price line
      convert mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlim)
        (mul_nonneg hm.le (sq_nonneg (b-t))) using 1
      ring
    · intro t ht
      have hq : q t = 0 := ite_eq_right (not_le.mpr ht.1)
      have hp : P t = 0 := ite_eq_right (not_le.mpr ht.1)
      rw [hq,hp]
      have hzero : HasDerivAt zero 0 t := hasDerivAt_const t 0
      refine ⟨join_right ht.1 ?_,join_right ht.1 ?_, le_rfl, by simp⟩ <;> simpa using hzero
  apply optimal (x := x) hd cal
  · apply AreaPrimitive.join_ac hb.le hb' _ hz
    · simp [line,zero]
    · unfold line
      fun_prop
  · simp [x,join,line,hb.le]
  · rcases hb'.eq_or_lt with h|h
    · simp [x,join,line,h]
    · simp [x,join,zero,not_le.mpr h]
  · have hw : W 1 = 0 := by
      rcases hb'.eq_or_lt with h|h
      · simp [W,join,work,h]
      · simp [W,join,zero,not_le.mpr h]
    rw [hw]
    simp only [W,P,join,ite_eq_left hb.le,work,price]
    have hh : 1-a = (1+m)/2 ∨ a = 0 := by
      rcases mul_eq_zero.mp hc with hh|hh
      · left
        nlinarith [congrArg (fun v : ℝ => v*a) hh]
      · exact Or.inr hh
    rcases hh with h|h
    · linear_combination (2*m*b^3/3)*h
    · subst a
      simp at he
      rw [← he]
      ring
  · apply split_at b
    · intro t ht
      have hl : layer b a t = a := ite_eq_left ht.2.le
      have hq : q t = line m b t := ite_eq_left ht.2.le
      have hp : P t = price m b 0 t := ite_eq_left ht.2.le
      have hx : x t = line (1-a) b t := ite_eq_left ht.2.le
      rw [hl,hq,hp,hx]
      refine ⟨ha,join_left ht.2 ?_,?_,?_⟩
      · unfold line
        convert ((hasDerivAt_id' t).const_sub b).const_mul (1-a) using 1
        ring
      · unfold line
        rw [he]
        ring
      · unfold price line
        linear_combination m*(b-t)^2*hc
    · intro t ht
      have hl : layer b a t = 1 := ite_eq_right (not_le.mpr ht.1)
      have hq : q t = 0 := ite_eq_right (not_le.mpr ht.1)
      have hp : P t = 0 := ite_eq_right (not_le.mpr ht.1)
      have hx : x t = 0 := ite_eq_right (not_le.mpr ht.1)
      rw [hl,hq,hp,hx,sub_self]
      exact ⟨⟨zero_le_one,le_rfl⟩,join_right ht.1 (hasDerivAt_const t 0),by simp,by simp⟩

end Melting.Slice
