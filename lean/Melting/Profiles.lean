-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Profiles

theorem low_fraction {r f : ℝ} (hr : 2 < r) (hf : 0 < f) (hc : f < critical r) :
    0 < cut r f ∧ cut r f < 1 ∧
    cut r f = 2*(r-1)*f/((r-2)*(Real.sqrt (f^2+2*f/(r-2))+f)) ∧
    f = critical r * cut r f ^ 2 / ((r-1)-(r-2)*cut r f) ∧
    ∀ z : ℝ, 0 < z → f * ((r-1)-(r-2)*z) = critical r*z^2 → z = cut r f := by
  have hr1 : 0 < r - 1 := by linarith
  have hr2 : 0 < r - 2 := by linarith
  have hd : 0 < 2 * (r - 1) := by positivity
  have hcrit : 0 < critical r := div_pos hr2 hd
  let s : ℝ := Real.sqrt (f ^ 2 + 2 * f / (r - 2))
  have hfrac : 0 < 2 * f / (r - 2) := by positivity
  have hrad : 0 ≤ f ^ 2 + 2 * f / (r - 2) :=
    add_nonneg (sq_nonneg f) hfrac.le
  have hs : s ^ 2 = f ^ 2 + 2 * f / (r - 2) :=
    Real.sq_sqrt hrad
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsum : 0 < s + f := add_pos_of_nonneg_of_pos hs0 hf
  have hprod : (s - f) * (s + f) = 2 * f / (r - 2) := by
    calc
      _ = s ^ 2 - f ^ 2 := by ring
      _ = _ := by rw [hs]; ring
  have hdiff : 0 < s - f := by
    by_contra! h
    have hbad := mul_nonpos_of_nonpos_of_nonneg h hsum.le
    rw [hprod] at hbad
    exact (not_le_of_gt hfrac) hbad
  have hcut : 0 < cut r f := mul_pos hr1 hdiff
  have hmul : (s - f) * (s + f) * (r - 2) = 2 * f :=
    (eq_div_iff hr2.ne').mp hprod
  have hrat : cut r f = 2 * (r - 1) * f / ((r - 2) * (s + f)) := by
    apply (eq_div_iff (mul_pos hr2 hsum).ne').mpr
    change (r - 1) * (s - f) * ((r - 2) * (s + f)) = 2 * (r - 1) * f
    calc
      _ = (r - 1) * ((s - f) * (s + f) * (r - 2)) := by ring
      _ = _ := by rw [hmul]; ring
  have heq : f * ((r - 1) - (r - 2) * cut r f) =
      critical r * cut r f ^ 2 := by
    change f * ((r - 1) - (r - 2) * ((r - 1) * (s - f))) =
      (r - 2) / (2 * (r - 1)) * ((r - 1) * (s - f)) ^ 2
    rw [div_mul_eq_mul_div, eq_div_iff hd.ne']
    symm
    linear_combination (r - 1) ^ 2 * hmul
  have hlt : cut r f < 1 := by
    by_contra! h
    have hden : (r - 1) - (r - 2) * cut r f ≤ 1 := by
      linarith only [mul_le_mul_of_nonneg_left h hr2.le]
    have hsq : 1 ≤ cut r f ^ 2 := by
      linarith only [h, sq_nonneg (cut r f - 1)]
    have hl := mul_le_mul_of_nonneg_left hden hf.le
    have hu := mul_le_mul_of_nonneg_left hsq hcrit.le
    rw [← heq] at hu
    rw [mul_one] at hl hu
    exact (not_le_of_gt hc) (hu.trans hl)
  have hdenpos : 0 < (r - 1) - (r - 2) * cut r f := by
    linarith only [mul_lt_mul_of_pos_left hlt hr2]
  refine ⟨hcut, hlt, hrat, (eq_div_iff hdenpos.ne').mpr heq, ?_⟩
  intro z hz hzeq
  have hp : 0 < f * (r - 2) + critical r * (z + cut r f) :=
    add_pos (mul_pos hf hr2) (mul_pos hcrit (add_pos hz hcut))
  have hzero :
      (z - cut r f) * (f * (r - 2) + critical r * (z + cut r f)) = 0 := by
    linear_combination heq - hzeq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hp.ne')

theorem high_fraction {r f : ℝ} (hr : 2 < r) (hc : critical r ≤ f) (hf : f < 1) :
    0 < cap r f ∧ cap r f ≤ 1 ∧
    (cap r f = 1 ↔ f = critical r) ∧
    critical r * cap r f + (1 - cap r f) = f ∧
    4*(r-1)/(3*r^2)*(1-f)^3 < (1-f)^3/3 := by
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hr2 : 0 < r - 2 := by linarith
  have hd : 0 < 2 * (r - 1) := by positivity
  have hcap : 0 < cap r f :=
    div_pos (mul_pos hd (sub_pos.mpr hf)) hr0
  have hle : cap r f ≤ 1 := by
    unfold cap
    apply (div_le_iff₀ hr0).mpr
    have h : r - 2 ≤ f * (2 * (r - 1)) :=
      (div_le_iff₀ hd).mp hc
    linarith only [h]
  have hone : cap r f = 1 ↔ f = critical r := by
    unfold cap critical
    rw [div_eq_iff hr0.ne', eq_div_iff hd.ne']
    constructor <;> intro h <;> linarith only [h]
  have hid : critical r * cap r f + (1 - cap r f) = f := by
    have hm : critical r * (2 * (r - 1)) = r - 2 :=
      div_mul_cancel₀ _ hd.ne'
    have hcapmul : cap r f * r = 2 * (r - 1) * (1 - f) :=
      div_mul_cancel₀ _ hr0.ne'
    apply mul_right_cancel₀ hr0.ne'
    rw [add_mul, sub_mul, mul_assoc (critical r), hcapmul,
      ← mul_assoc (critical r), hm]
    ring
  have hcoeff : 4 * (r - 1) / (3 * r ^ 2) < 1 / 3 := by
    have hs : 0 < (r - 2) ^ 2 := pow_pos hr2 2
    rw [div_lt_iff₀ (show 0 < 3 * r ^ 2 by positivity)]
    linarith only [hs]
  refine ⟨hcap, hle, hone, hid, ?_⟩
  calc
    _ < 1 / 3 * (1 - f) ^ 3 :=
      mul_lt_mul_of_pos_right hcoeff (pow_pos (sub_pos.mpr hf) 3)
    _ = _ := by ring

end Melting.Profiles
