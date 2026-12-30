-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.JetGlue

def p (d : ℝ) := (d-1)/(2*d)
def b (d f : ℝ) := d * (Real.sqrt (f^2 + 2*f/(d-1)) - f)
def L (d f : ℝ) := 1/3-p d*b d f^2+2/3*(p d)^2*b d f^3

private def c (d x : ℝ) := d + (1 - d) * x

private lemma c_one (d : ℝ) : c d 1 = 1 := by
  unfold c
  ring

private lemma p_pos {d : ℝ} (hd : 1 < d) : 0 < p d := by
  have hd0 : 0 < d := by linarith
  have hd1 : 0 < d - 1 := sub_pos.mpr hd
  unfold p
  positivity

private lemma p_scale {d : ℝ} (hd : 1 < d) :
    2 * d * p d = d - 1 := by
  have hd0 : 0 < d := by linarith
  unfold p
  field_simp

private lemma radicand_pos {d f : ℝ} (hd : 1 < d) (hf : 0 < f) :
    0 < f ^ 2 + 2 * f / (d - 1) := by
  have hd1 : 0 < d - 1 := sub_pos.mpr hd
  positivity

private lemma b_at_p {d : ℝ} (hd : 1 < d) :
    b d (p d) = 1 := by
  have hd0 : 0 < d := by linarith
  have hd1 : 0 < d - 1 := sub_pos.mpr hd
  have hp := p_pos hd
  have hrad : p d ^ 2 + 2 * p d / (d - 1) = (p d + 1 / d) ^ 2 := by
    unfold p
    field_simp
    ring
  have hn : 0 ≤ p d + 1 / d := by positivity
  unfold b
  rw [hrad, Real.sqrt_sq hn]
  field_simp
  ring

private lemma b_smooth {d f : ℝ} (hd : 1 < d) (hf : 0 < f) :
    ∀ n, ContDiffAt ℝ n (b d) f := by
  intro n
  have hd1 : 0 < d - 1 := sub_pos.mpr hd
  have hr : ContDiffAt ℝ n (fun x : ℝ => x ^ 2 + 2 * x / (d - 1)) f := by
    fun_prop (disch := positivity)
  have hs := hr.sqrt (radicand_pos hd hf).ne'
  have hk : ContDiffAt ℝ n (fun _ : ℝ => d) f := contDiffAt_const
  exact hk.mul (hs.sub contDiffAt_id)

private lemma b_hasDerivAt {d f : ℝ} (hd : 1 < d) (hf : 0 < f) :
    HasDerivAt (b d) (deriv (b d) f) f :=
  ((b_smooth hd hf 1).differentiableAt (by simp)).hasDerivAt

private lemma L_smooth {d f : ℝ} (hd : 1 < d) (hf : 0 < f) :
    ContDiffAt ℝ 3 (L d) f := by
  have hb := b_smooth hd hf 3
  unfold L
  fun_prop

private lemma b_relation {d f : ℝ} (hd : 1 < d) (hf : 0 < f) :
    p d * b d f ^ 2 = f * c d (b d f) := by
  have hd0 : 0 < d := by linarith
  have hd1 : 0 < d - 1 := sub_pos.mpr hd
  have hs := Real.sq_sqrt (radicand_pos hd hf).le
  have hsq :
      b d f ^ 2 + 2 * d * f * b d f = d ^ 2 * (2 * f / (d - 1)) := by
    unfold b
    linear_combination d ^ 2 * hs
  have hm : p d * (d ^ 2 * (2 * f / (d - 1))) = f * d := by
    unfold p
    field_simp
  unfold c
  linear_combination
    p d * hsq + hm - f * b d f * (p_scale hd)

private lemma denom_ne {d f : ℝ} (hd : 1 < d) (hf : 0 < f) :
    b d f * (d + c d (b d f)) ≠ 0 := by
  have hd0 : 0 < d := by linarith
  have hr := b_relation hd hf
  have hb : b d f ≠ 0 := by
    intro hz
    have he : 0 = f * d := by
      simpa [hz, c] using hr
    exact (mul_pos hf hd0).ne' he.symm
  have hprod : 0 < f * c d (b d f) := by
    rw [← hr]
    exact mul_pos (p_pos hd) (sq_pos_of_ne_zero hb)
  have hc : 0 < c d (b d f) := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hf.le hn)) hprod
  exact mul_ne_zero hb (add_pos hd0 hc).ne'

private lemma c_hasDerivAt {d f v : ℝ} (hb : HasDerivAt (b d) v f) :
    HasDerivAt (fun t => c d (b d t)) ((1 - d) * v) f := by
  unfold c
  exact (hb.const_mul (1 - d)).const_add d

private lemma differentiated_relation {d f v : ℝ}
    (hd : 1 < d) (hf : 0 < f) (hb : HasDerivAt (b d) v f) :
    2 * p d * b d f * v =
      c d (b d f) + f * ((1 - d) * v) := by
  have h₁ : HasDerivAt (fun t => p d * b d t ^ 2)
      (2 * p d * b d f * v) f := by
    convert (hb.pow 2).const_mul (p d) using 1
    norm_num
    ring
  have hi : HasDerivAt (fun t : ℝ => t) 1 f := hasDerivAt_id f
  have h₂ : HasDerivAt (fun t => t * c d (b d t))
      (c d (b d f) + f * ((1 - d) * v)) f := by
    convert hi.mul (c_hasDerivAt hb) using 1
    ring
  have he : (fun t => p d * b d t ^ 2) =ᶠ[𝓝 f]
      (fun t => t * c d (b d t)) := by
    filter_upwards [eventually_gt_nhds hf] with t ht
    exact b_relation hd ht
  exact h₁.unique (h₂.congr_of_eventuallyEq he)

private lemma b_deriv_scaled {d f : ℝ} (hd : 1 < d) (hf : 0 < f) :
    p d * (b d f * (d + c d (b d f))) * deriv (b d) f =
      c d (b d f) ^ 2 := by
  have hr := b_relation hd hf
  have he := differentiated_relation hd hf (b_hasDerivAt hd hf)
  unfold c at hr he ⊢
  linear_combination
    (d + (1 - d) * b d f) * he - (1 - d) * deriv (b d) f * hr

private lemma b_deriv_scaled' {d f : ℝ} (hd : 1 < d) (hf : 0 < f) :
    (d - 1) * (b d f * (d + c d (b d f))) * deriv (b d) f =
      2 * d * c d (b d f) ^ 2 := by
  rw [← p_scale hd]
  linear_combination 2 * d * (b_deriv_scaled hd hf)

private lemma b_hasDerivAt_p {d : ℝ} (hd : 1 < d) :
    HasDerivAt (b d) (1 / (p d * (d + 1))) (p d) := by
  have hp := p_pos hd
  have hd1 : 0 < d + 1 := by linarith
  have hs := b_deriv_scaled hd hp
  rw [b_at_p hd, c_one, one_mul, one_pow] at hs
  have he : deriv (b d) (p d) = 1 / (p d * (d + 1)) := by
    apply (eq_div_iff (mul_pos hp hd1).ne').2
    rw [mul_comm]
    exact hs
  rw [← he]
  exact b_hasDerivAt hd hp

private lemma L_hasDerivAt {d f v : ℝ} (hb : HasDerivAt (b d) v f) :
    HasDerivAt (L d) (-(2 * p d * b d f * (1 - p d * b d f)) * v) f := by
  unfold L
  convert (((hb.pow 2).const_mul (p d)).const_sub (1 / 3 : ℝ)).add
    ((hb.pow 3).const_mul (2 / 3 * (p d) ^ 2)) using 1
  norm_num
  ring

private lemma first_deriv {d f : ℝ} (hd : 1 < d) (hf : 0 < f) :
    deriv (L d) f = -(c d (b d f) ^ 2) / d := by
  have hd0 : 0 < d := by linarith
  rw [(L_hasDerivAt (b_hasDerivAt hd hf)).deriv]
  apply (eq_div_iff hd0.ne').2
  have hs := b_deriv_scaled hd hf
  unfold c at hs ⊢
  linear_combination
    p d * b d f ^ 2 * deriv (b d) f * (p_scale hd) - hs

private lemma second_deriv {d f : ℝ} (hd : 1 < d) (hf : 0 < f) :
    deriv (deriv (L d)) f =
      4 * c d (b d f) ^ 3 / (b d f * (d + c d (b d f))) := by
  have hd0 : 0 < d := by linarith
  have hb := b_hasDerivAt hd hf
  have hc := c_hasDerivAt hb
  have hh : HasDerivAt (fun t => -(c d (b d t) ^ 2) / d)
      (-(2 * c d (b d f) * ((1 - d) * deriv (b d) f)) / d) f := by
    convert (hc.pow 2).neg.div_const d using 1
    norm_num
  have he : deriv (L d) =ᶠ[𝓝 f] (fun t => -(c d (b d t) ^ 2) / d) := by
    filter_upwards [eventually_gt_nhds hf] with t ht
    exact first_deriv hd ht
  rw [(hh.congr_of_eventuallyEq he).deriv]
  apply (div_eq_div_iff hd0.ne' (denom_ne hd hf)).2
  linear_combination 2 * c d (b d f) * (b_deriv_scaled' hd hf)

private lemma third_deriv_at_p {d : ℝ} (hd : 1 < d) :
    deriv (deriv (deriv (L d))) (p d) =
      ((4 - 12 * d ^ 2) / (d + 1) ^ 2) / (p d * (d + 1)) := by
  have hp := p_pos hd
  have hd1 : 0 < d + 1 := by linarith
  have hb := b_hasDerivAt_p hd
  have hc := c_hasDerivAt hb
  have hnum := (hc.pow 3).const_mul (4 : ℝ)
  have hden := hb.mul (hc.const_add d)
  have hq := hnum.div hden (denom_ne hd hp)
  have he : deriv (deriv (L d)) =ᶠ[𝓝 (p d)]
      (fun t => 4 * c d (b d t) ^ 3 / (b d t * (d + c d (b d t)))) := by
    filter_upwards [eventually_gt_nhds hp] with t ht
    exact second_deriv hd ht
  rw [(hq.congr_of_eventuallyEq he).deriv]
  norm_num [b_at_p hd, c_one]
  field_simp
  ring

theorem transition {d : ℝ} (hd : 1 < d) :
    b d (p d) = 1 ∧ ContDiffAt ℝ 3 (L d) (p d) ∧
    deriv (L d) (p d) = -(1/d) ∧ deriv (deriv (L d)) (p d) = 4/(d+1) ∧
    deriv (deriv (deriv (L d))) (p d) =
      ((4-12*d^2)/(d+1)^2) / (p d*(d+1)) := by
  have hp := p_pos hd
  refine ⟨b_at_p hd, L_smooth hd hp, ?_, ?_, third_deriv_at_p hd⟩
  · rw [first_deriv hd hp, b_at_p hd, c_one]
    ring
  · rw [second_deriv hd hp, b_at_p hd, c_one]
    ring

end Melting.JetGlue
