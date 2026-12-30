-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions

@[expose] public section

/-!
# High-contrast slice costs for the two comparison profiles

Theorem 2, Part 3. The argument of `Slice.J` is the conductivity increment
`r - 1`, whereas the multiplier in the limit is the ratio `r`.
-/

noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.FiniteComparison

open VolumeCost

variable {f r : ℝ}

/-- Uniform fins have the prescribed metal fraction. -/
theorem uniform_admissible (hf : 0 < f) (hf' : f < 1 / 2) :
    Slice.Admissible f (fun _ => f) := by
  refine ⟨continuous_const.intervalIntegrable _ _, Eventually.of_forall ?_, ?_⟩
  · exact fun _ _ => ⟨hf.le, by linarith⟩
  · simp

/-- The mass above height `t` of a linear metal profile. -/
theorem integral_linear (f t : ℝ) :
    (∫ s in t..1, 2 * f * (1 - s)) = f * (1 - t) ^ 2 := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun z : ℝ => z) 1, integral_id]
  ring

/-- The taper never needs truncation in the stated range of fractions. -/
theorem linear_admissible (hf : 0 < f) (hf' : f < 1 / 2) :
    Slice.Admissible f (fun t => 2 * f * (1 - t)) := by
  refine ⟨Continuous.intervalIntegrable (by fun_prop) _ _, Eventually.of_forall ?_, ?_⟩
  · intro t ht
    have ht₀ := sub_nonneg.mpr ht.2.le
    exact ⟨by positivity, (mul_le_of_le_one_right (by positivity)
      (sub_le_self 1 ht.1.le)).trans (by linarith)⟩
  · rw [integral_linear]
    simp

theorem uniform_flow (f t : ℝ) : flow (fun _ => f) t = (1 - t) * (1 - f) := by
  rw [flow, intervalIntegral.integral_const, smul_eq_mul]

theorem linear_flow (f t : ℝ) :
    flow (fun s => 2 * f * (1 - s)) t = (1 - t) * (1 - f * (1 - t)) := by
  rw [flow, intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    integral_linear, smul_eq_mul]
  ring

/-- Exact unscaled uniform cost at finite contrast. -/
theorem uniform_J (r f : ℝ) :
    Slice.J (r - 1) (fun _ => f) = (1 - f) ^ 2 / (3 * (1 + (r - 1) * f)) := by
  simp only [Slice.J, density, uniform_flow, mul_pow]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_sub_left (fun z : ℝ => z ^ 2) 1, sub_self, sub_zero,
    integral_pow]
  norm_num
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The scaled cost of the actual uniform profile has the stated limit. -/
theorem tendsto_uniform (hf : 0 < f) :
    Tendsto (fun r : ℝ => r * Slice.J (r - 1) (fun _ => f)) atTop (𝓝 (Contrast.uniform f)) := by
  have h : Tendsto (fun r : ℝ => f + (1 - f) / r) atTop (𝓝 f) := by
    have hzero : Tendsto (fun r : ℝ => (1 - f) / r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using hzero.const_add f
  unfold Contrast.uniform
  refine ((tendsto_const_nhds (x := (1 - f) ^ 2)).div (h.const_mul 3)
    (by positivity)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  simp only [Pi.div_apply]
  rw [uniform_J, show f + (1 - f) / r = (1 + (r - 1) * f) / r by field_simp; ring,
    ← mul_div_assoc, div_div_eq_mul_div]
  ring

/-- Exact density error, with no division by `1 - t` at the tip. -/
theorem linear_density_gap (hf : 0 < f) (hr : 1 < r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) * (1 - f * (1 - t)) ^ 2 / (2 * f) -
      r * density (r - 1) (fun s => 2 * f * (1 - s)) t =
    (1 - t) * (1 - 2 * f * (1 - t)) * (1 - f * (1 - t)) ^ 2 /
      (2 * f * (1 + (r - 1) * (2 * f * (1 - t)))) := by
  have hz : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hd : 0 < r - 1 := sub_pos.mpr hr
  have hden : 0 < 1 + (r - 1) * (2 * f * (1 - t)) := by positivity
  rw [density, linear_flow]
  field_simp
  ring

/-- The estimate is uniform in the height, including both endpoints. -/
theorem linear_density_bound (hf : 0 < f) (hf' : f < 1 / 2) (hr : 1 < r)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) * (1 - f * (1 - t)) ^ 2 / (2 * f) -
      r * density (r - 1) (fun s => 2 * f * (1 - s)) t ∈
    Icc 0 (1 / (4 * f ^ 2 * (r - 1))) := by
  rw [linear_density_gap hf hr ht]
  let z := 1 - t
  have hz : 0 ≤ z := sub_nonneg.mpr ht.2
  have hfz : f * z ≤ f := mul_le_of_le_one_right hf.le (sub_le_self 1 ht.1)
  have h₁ : 0 ≤ 1 - f * z := by linarith
  have h₂ : 0 ≤ 1 - 2 * f * z := by linarith
  have hd : 0 < r - 1 := sub_pos.mpr hr
  have hnum : z * (1 - 2 * f * z) * (1 - f * z) ^ 2 ≤ z := by
    refine (mul_le_of_le_one_right (mul_nonneg hz h₂)
      (pow_le_one₀ h₁ (sub_le_self 1 (by positivity)))).trans ?_
    exact mul_le_of_le_one_right hz (sub_le_self 1 (by positivity))
  change z * (1 - 2 * f * z) * (1 - f * z) ^ 2 / (2 * f * (1 + (r - 1) * (2 * f * z))) ∈ _
  refine ⟨by positivity, (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_⟩
  refine (mul_le_mul_of_nonneg_right hnum (by positivity)).trans ?_
  linarith only [hf]

/-- Quantitative control of the error in the scaled slice cost. -/
theorem linear_J_bound (hf : 0 < f) (hf' : f < 1 / 2) (hr : 1 < r) :
    Contrast.linear f - r * Slice.J (r - 1) (fun t => 2 * f * (1 - t)) ∈
      Icc 0 (1 / (4 * f ^ 2 * (r - 1))) := by
  have hlim : IntervalIntegrable (fun t : ℝ =>
      (1 - t) * (1 - f * (1 - t)) ^ 2 / (2 * f)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hfin : IntervalIntegrable
      (density (r - 1) (fun s => 2 * f * (1 - s))) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    unfold density
    simp only [linear_flow]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro t ht
    have hz := sub_nonneg.mpr ht.2
    have hd := sub_pos.mpr hr
    positivity
  rw [Contrast.linear, Slice.J, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hlim (hfin.const_mul r)]
  constructor
  · exact intervalIntegral.integral_nonneg zero_le_one fun _ ht =>
      (linear_density_bound hf hf' hr ht).1
  · have h := intervalIntegral.integral_mono_on zero_le_one (hlim.sub (hfin.const_mul r))
      (intervalIntegrable_const (c := 1 / (4 * f ^ 2 * (r - 1))))
      (fun _ ht => (linear_density_bound hf hf' hr ht).2)
    simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using h

/-- High-contrast limit for the linear taper at fixed metal fraction. -/
theorem tendsto_linear (hf : 0 < f) (hf' : f < 1 / 2) :
    Tendsto (fun r : ℝ => r * Slice.J (r - 1) (fun t => 2 * f * (1 - t)))
      atTop (𝓝 (Contrast.linear f)) := by
  have hd : Tendsto (fun r : ℝ => r - 1) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using
      (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)
  have hzero : Tendsto (fun r : ℝ => 1 / (4 * f ^ 2 * (r - 1))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hd.const_mul_atTop (by positivity))
  have hlower := tendsto_const_nhds (x := Contrast.linear f) |>.sub hzero
  rw [sub_zero] at hlower
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
    exact sub_le_comm.mp (linear_J_bound hf hf' hr).2
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
    exact sub_nonneg.mp (linear_J_bound hf hf' hr).1

/-- At a quarter metal fraction and contrast 401 the absolute error is at most 0.01. -/
example : Contrast.linear (1 / 4) - 401 * Slice.J 400 (fun t => (1 - t) / 2) ∈
    Icc 0 (1 / 100 : ℝ) := by
  have h := linear_J_bound (f := 1 / 4) (r := 401) (by norm_num) (by norm_num) (by norm_num)
  rw [show (fun t : ℝ => 2 * (1 / 4) * (1 - t)) = (fun t => (1 - t) / 2) by
    funext t; ring] at h
  norm_num at h ⊢
  exact h

end Melting.FiniteComparison
end
