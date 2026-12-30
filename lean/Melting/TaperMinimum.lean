-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions
public import Melting.Layer

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Slice
open VolumeCost


theorem taper_min {b d f : ℝ} (hb : 0 < b) (hb' : b < 1)
    (hd : 1 < d) (hf : f = (d-1)/(2*d)*b^2/(b+d*(1-b))) :
    Optimum d f (taperValue d b) (tapered d b) := by
  let c := b+d*(1-b)
  let k := -(d-1)*(1-b)^2
  let q := join b (line (1/d) c) (line 1 1)
  let P := join b (price (1/d) c 0) (price 1 1 k)
  let w := work (1/d) c 0 b - work 1 1 k b
  let W := join b (work (1/d) c 0) (fun t => work 1 1 k t + w)
  let x := join b (Taper.tailMass d b) (fun t => 1-t)
  have hd0 : 0 < d := by linarith
  have hc : b < c := lt_add_of_pos_right b (mul_pos hd0 (by linarith))
  have cal : Calibration d q P W := by
    constructor
    · apply AreaPrimitive.join_ac hb.le hb'.le
      · unfold price
        fun_prop
      · unfold price
        fun_prop
      · dsimp [price,c,k]
        field_simp
        ring
    · apply AreaPrimitive.join_ac hb.le hb'.le
      · unfold work
        fun_prop
      · unfold work
        fun_prop
      · dsimp [w]
        ring
    apply split_at b
    · intro t ht
      have hq : q t = line (1/d) c t := ite_eq_left ht.2.le
      have hp : P t = price (1/d) c 0 t := ite_eq_left ht.2.le
      rw [hq,hp]
      refine ⟨join_left ht.2 (price_deriv ..),join_left ht.2 (work_deriv ..),
        mul_nonneg (by positivity) (sub_nonneg.mpr (ht.2.trans hc).le),?_⟩
      apply le_of_eq
      unfold price line
      field_simp
      ring
    · intro t ht
      have hq : q t = line 1 1 t := ite_eq_right (not_le.mpr ht.1)
      have hp : P t = price 1 1 k t := ite_eq_right (not_le.mpr ht.1)
      rw [hq,hp]
      refine ⟨join_right ht.1 (price_deriv ..),
        join_right ht.1 ((work_deriv 1 1 k t).add_const w),
        mul_nonneg zero_le_one (sub_nonneg.mpr ht.2.le),?_⟩
      dsimp [price,line,k]
      have hs : (1-t)^2 ≤ (1-b)^2 := by
        exact pow_le_pow_left₀ (by linarith [ht.2]) (by linarith [ht.1]) _
      linarith only [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hd.le)]
  obtain ⟨htc,ht0,htb,hder⟩ := Taper.taper hd hb hb'
  apply optimal (x := x) hd0 cal
  · apply AreaPrimitive.join_ac hb.le hb'.le htc _ htb
    fun_prop
  · simp [x,join,hb.le,ht0,hf]
  · simp [x,join,not_le.mpr hb']
  · have hcp : 0 < b+d*(1-b) := hb.trans hc
    simp only [W,P,join,ite_eq_right (not_le.mpr hb'),ite_eq_left hb.le,w,
      work,price,c,k,hf,taperValue]
    field_simp
    ring
  · apply split_at b
    · intro t ht
      have hl : tapered d b t = Taper.metal d b t := ite_eq_left ht.2.le
      have hq : q t = line (1/d) c t := ite_eq_left ht.2.le
      have hp : P t = price (1/d) c 0 t := ite_eq_left ht.2.le
      have hx : x t = Taper.tailMass d b t := ite_eq_left ht.2.le
      rw [hl,hq,hp,hx]
      obtain ⟨hmem,hdt⟩ := hder t ht
      refine ⟨Ioo_subset_Icc_self hmem,join_left ht.2 hdt,?_,?_⟩
      · dsimp [Taper.tailMass,line,c]
        ring
      · unfold price line
        field_simp
        ring
    · intro t ht
      have hl : tapered d b t = 0 := ite_eq_right (not_le.mpr ht.1)
      have hq : q t = line 1 1 t := ite_eq_right (not_le.mpr ht.1)
      have hx : x t = 1-t := ite_eq_right (not_le.mpr ht.1)
      rw [hl,hq,hx]
      exact ⟨⟨le_rfl,zero_le_one⟩, join_right ht.1 (by simpa using (hasDerivAt_id' t).const_sub (1:ℝ)),
        by simp [line],by simp⟩

end Melting.Slice
