-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Limits

def z (r f : ℝ) := (r-1)*(Real.sqrt (f^2+2*f/(r-2))-f)
def c (r f : ℝ) := (r-1)-(r-2)*z r f
def p (r : ℝ) := (r-2)/(2*(r-1))
def J (r f : ℝ) := 1/3 - p r * z r f ^ 2 + 2/3*(p r)^2 * z r f ^ 3
def a (r f t : ℝ) := if t ≤ z r f then
  p r * (1 - ((r-1)*(1-z r f)/(c r f-t))^2) else 0

private lemma const_limit (x : ℝ) :
    Tendsto (fun _ : ℝ => x) atTop (𝓝 x) :=
  tendsto_const_nhds

private lemma inv_shift_limit (b : ℝ) :
    Tendsto (fun r : ℝ => (r - b)⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => r - b) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro x
    filter_upwards [eventually_ge_atTop (x + b)] with r hr
    exact le_sub_iff_add_le.mpr hr
  exact tendsto_inv_atTop_zero.comp h

private lemma p_limit :
    Tendsto p atTop (𝓝 (1 / 2)) := by
  have h := ((const_limit 1).sub (inv_shift_limit 1)).div_const 2
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with r hr
  have hr1 : r - 1 ≠ 0 := by linarith
  unfold p
  field_simp
  ring

private lemma z_limit {f : ℝ} (hf : 0 < f) :
    Tendsto (fun r => z r f) atTop (𝓝 1) := by
  have hrad : Tendsto (fun r : ℝ => f ^ 2 + 2 * f / (r - 2))
      atTop (𝓝 (f ^ 2)) := by
    simpa only [div_eq_mul_inv, mul_zero, add_zero] using
      (const_limit (f ^ 2)).add ((const_limit (2 * f)).mul (inv_shift_limit 2))
  have hs : Tendsto (fun r : ℝ => Real.sqrt (f ^ 2 + 2 * f / (r - 2)))
      atTop (𝓝 f) := by
    simpa only [Function.comp_def, Real.sqrt_sq hf.le] using
      (Real.continuous_sqrt.tendsto (f ^ 2)).comp hrad
  have h := (((const_limit 1).add (inv_shift_limit 2)).mul
    (const_limit (2 * f))).div (hs.add (const_limit f))
      (show f + f ≠ 0 by positivity)
  have hl : (1 + (0 : ℝ)) * (2 * f) / (f + f) = 1 := by
    field_simp
    ring
  rw [hl] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with r hr
  have hr2 : 0 < r - 2 := by linarith
  have hnn : 0 ≤ f ^ 2 + 2 * f / (r - 2) := by positivity
  have hne : Real.sqrt (f ^ 2 + 2 * f / (r - 2)) + f ≠ 0 := by
    positivity
  have hprod :
      (Real.sqrt (f ^ 2 + 2 * f / (r - 2)) - f) *
        (Real.sqrt (f ^ 2 + 2 * f / (r - 2)) + f) =
      2 * f / (r - 2) := by
    nlinarith only [Real.sq_sqrt hnn]
  apply (div_eq_iff hne).mpr
  unfold z
  rw [mul_assoc, hprod]
  field_simp
  ring

private lemma c_identity {r f : ℝ} (hf : 0 < f) (hr : 2 < r) :
    c r f = p r * z r f ^ 2 / f := by
  have hr1 : 0 < r - 1 := by linarith
  have hr2 : 0 < r - 2 := by linarith
  have hnn : 0 ≤ f ^ 2 + 2 * f / (r - 2) := by positivity
  have hq :
      (r - 2) * (Real.sqrt (f ^ 2 + 2 * f / (r - 2)) ^ 2 - f ^ 2) =
        2 * f := by
    rw [Real.sq_sqrt hnn]
    field_simp
    ring
  apply (eq_div_iff hf.ne').mpr
  rw [p, div_mul_eq_mul_div]
  apply (eq_div_iff (show 2 * (r - 1) ≠ 0 by positivity)).mpr
  unfold c z
  linear_combination -((r - 1) ^ 2) * hq

private lemma c_limit {f : ℝ} (hf : 0 < f)
    (hz : Tendsto (fun r => z r f) atTop (𝓝 1)) :
    Tendsto (fun r => c r f) atTop (𝓝 (1 / (2 * f))) := by
  have h := (p_limit.mul (hz.pow 2)).div_const f
  have hl : (1 / 2 : ℝ) * 1 ^ 2 / f = 1 / (2 * f) := by
    field_simp
  rw [hl] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with r hr
  exact (c_identity hf hr).symm

private lemma J_identity {r : ℝ} (hr : 2 < r) (f : ℝ) :
    r * J r f =
      (2 - 2 * p r) *
        (c r f - z r f + z r f * c r f * (1 - p r * z r f)) / 3 := by
  have hr1 : r - 1 ≠ 0 := by linarith
  unfold J p c
  field_simp
  ring

private lemma J_limit {f : ℝ} (hf : 0 < f)
    (hz : Tendsto (fun r => z r f) atTop (𝓝 1))
    (hc : Tendsto (fun r => c r f) atTop (𝓝 (1 / (2 * f)))) :
    Tendsto (fun r => r * J r f) atTop (𝓝 ((3 - 4 * f) / (12 * f))) := by
  have h := (((const_limit 2).sub ((const_limit 2).mul p_limit)).mul
    ((hc.sub hz).add ((hz.mul hc).mul
      ((const_limit 1).sub (p_limit.mul hz))))).div_const 3
  have hl :
      (2 - 2 * (1 / 2 : ℝ)) *
        (1 / (2 * f) - 1 + 1 * (1 / (2 * f)) * (1 - (1 / 2) * 1)) / 3 =
      (3 - 4 * f) / (12 * f) := by
    field_simp
    ring
  rw [hl] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with r hr
  exact (J_identity hr f).symm

private lemma a_limit {f : ℝ} (hf : 0 < f) (hf2 : f < 1 / 2)
    (hz : Tendsto (fun r => z r f) atTop (𝓝 1))
    (hc : Tendsto (fun r => c r f) atTop (𝓝 (1 / (2 * f))))
    {t : ℝ} (ht : t < 1) :
    Tendsto (fun r => a r f t) atTop
      (𝓝 (1 / 2 * (1 - ((1 - 2 * f) / (1 - 2 * f * t)) ^ 2))) := by
  have hden : 0 < 1 / (2 * f) - t := by
    have hbig : 1 < 1 / (2 * f) := by
      rw [lt_div_iff₀ (show 0 < 2 * f by positivity)]
      linarith
    exact sub_pos.mpr (lt_trans ht hbig)
  have hden' : 0 < 1 - 2 * f * t := by
    nlinarith only [hf2, mul_pos hf (sub_pos.mpr ht)]
  have hratio :
      (1 / (2 * f) - 1) / (1 / (2 * f) - t) =
        (1 - 2 * f) / (1 - 2 * f * t) := by
    apply (div_eq_div_iff hden.ne' hden'.ne').mpr
    field_simp
  have h := p_limit.mul ((const_limit 1).sub
    (((hc.sub hz).div (hc.sub (const_limit t)) hden.ne').pow 2))
  rw [hratio] at h
  have he : ∀ᶠ r in atTop, t < z r f :=
    hz.eventually (show ∀ᶠ x : ℝ in 𝓝 1, t < x from Ioi_mem_nhds ht)
  refine h.congr' ?_
  filter_upwards [he] with r hr
  have hid : c r f - z r f = (r - 1) * (1 - z r f) := by
    unfold c
    ring
  change p r * (1 - ((c r f - z r f) / (c r f - t)) ^ 2) = a r f t
  rw [a, ite_eq_left hr.le, hid]

theorem contrast_limit {f : ℝ} (hf : 0 < f) (hf2 : f < 1/2) :
    Tendsto (fun r => z r f) atTop (𝓝 1) ∧
    Tendsto (fun r => r * J r f) atTop (𝓝 ((3-4*f)/(12*f))) ∧
    ∀ t ∈ Ico (0:ℝ) 1, Tendsto (fun r => a r f t) atTop
      (𝓝 (1/2 * (1-((1-2*f)/(1-2*f*t))^2))) := by
  have hz := z_limit hf
  have hc := c_limit hf hz
  refine ⟨hz, J_limit hf hz hc, ?_⟩
  intro t ht
  exact a_limit hf hf2 hz hc ht.2

end Melting.Limits
