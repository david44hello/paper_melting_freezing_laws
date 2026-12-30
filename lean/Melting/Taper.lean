-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Taper

def tailMass (d b t : ℝ) := (b+d*(1-b)-t)/d * (1+d*metal d b t)

theorem taper {d b : ℝ} (hd : 1 < d) (hb : 0 < b) (hb' : b < 1) :
    ContDiffOn ℝ 1 (tailMass d b) (Icc 0 b) ∧
    tailMass d b 0 = 1 - (d-1)/(2*d)*b^2/(b+d*(1-b)) ∧
    tailMass d b b = 1-b ∧
    ∀ t ∈ Ioo (0:ℝ) b, metal d b t ∈ Ioo (0:ℝ) 1 ∧
      HasDerivAt (tailMass d b) (metal d b t - 1) t := by
  have hd0 : 0 < d := by linarith
  have hD : 0 < d * (1-b) := mul_pos hd0 (sub_pos.mpr hb')
  have hc : 0 < b + d * (1-b) := add_pos hb hD
  have hden : ∀ t ∈ Icc (0:ℝ) b, b + d * (1-b) - t ≠ 0 := by
    intro t ht
    exact ne_of_gt (by linarith [ht.2])
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hu : ContDiffOn ℝ 1 (fun t : ℝ => b + d * (1-b) - t) (Icc 0 b) :=
      contDiffOn_const.sub contDiffOn_id
    have hv : ContDiffOn ℝ 1
        (fun t : ℝ => d * (1-b) / (b + d * (1-b) - t)) (Icc 0 b) :=
      contDiffOn_const.div hu hden
    have hw : ContDiffOn ℝ 1 (metal d b) (Icc 0 b) := by
      unfold metal
      simp only [pow_two]
      exact contDiffOn_const.mul (contDiffOn_const.sub (hv.mul hv))
    have hx : ContDiffOn ℝ 1
        (fun t : ℝ => (b + d * (1-b) - t) / d) (Icc 0 b) :=
      hu.div contDiffOn_const (fun _ _ => hd0.ne')
    unfold tailMass
    exact hx.mul (contDiffOn_const.add (contDiffOn_const.mul hw))
  · unfold tailMass metal
    simp only [sub_zero]
    field_simp [hd0.ne', hc.ne']
    ring
  · unfold tailMass metal
    rw [add_sub_cancel_left, div_self hD.ne']
    simp only [one_pow, sub_self, mul_zero, add_zero, mul_one]
    field_simp [hd0.ne']
  · intro t ht
    have hu : d * (1-b) < b + d * (1-b) - t := by
      linarith [ht.2]
    have hu0 : 0 < b + d * (1-b) - t := hD.trans hu
    constructor
    · have hr0 := div_pos hD hu0
      have hr1 := (div_lt_one hu0).mpr hu
      have hq0 : 0 < (d-1)/(2*d) :=
        div_pos (sub_pos.mpr hd) (by positivity)
      have hq1 : (d-1)/(2*d) < 1 := by
        apply (div_lt_one (by positivity : (0:ℝ) < 2*d)).mpr
        linarith
      have hs : 0 < 1 - (d*(1-b)/(b+d*(1-b)-t))^2 := by
        apply sub_pos.mpr
        rw [pow_two]
        exact (mul_lt_mul_of_pos_right hr1 hr0).trans
          (by simpa only [one_mul] using hr1)
      have hs' : 1 - (d*(1-b)/(b+d*(1-b)-t))^2 ≤ 1 :=
        sub_le_self _ (sq_nonneg _)
      unfold metal
      exact ⟨mul_pos hq0 hs,
        (mul_le_of_le_one_right hq0.le hs').trans_lt hq1⟩
    · have hlin : HasDerivAt
          (fun s : ℝ => b + d * (1-b) - s) (0-1) t :=
        (hasDerivAt_const t (b + d * (1-b))).sub (hasDerivAt_id' t)
      have hrat :=
        (hasDerivAt_const t (d * (1-b))).div hlin hu0.ne'
      have hmetal :=
        (hasDerivAt_const t ((d-1)/(2*d))).mul
          ((hasDerivAt_const t (1:ℝ)).sub (hrat.mul hrat))
      have hx :=
        (hlin.div_const d).mul
          ((hasDerivAt_const t (1:ℝ)).add
            ((hasDerivAt_const t d).mul hmetal))
      unfold tailMass metal
      simp only [pow_two]
      convert hx using 1
      norm_num
      field_simp [hd0.ne', hu0.ne']
      ring

end Melting.Taper
