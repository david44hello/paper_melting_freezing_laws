-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.TransitionJet

def p (d : ℝ) := (d-1)/(2*d)
def c (d z : ℝ) := d - (d-1)*z
def frac (d z : ℝ) := p d*z^2 / c d z
def low (d z : ℝ) := 1/3-p d*z^2+2/3*(p d)^2*z^3
def high (d f : ℝ) := 4*d/(3*(d+1)^2)*(1-f)^3
def slope (d z : ℝ) := -(c d z)^2/d
def bend (d z : ℝ) := 4*(c d z)^3/(z*(d+c d z))

private lemma replace_deriv {f : ℝ → ℝ} {x a b : ℝ}
    (h : HasDerivAt f a x) (e : a = b) : HasDerivAt f b x := by
  rw [← e]
  exact h

private lemma c_at_one (d : ℝ) : c d 1 = 1 := by
  unfold c
  ring

private lemma c_deriv (d z : ℝ) :
    HasDerivAt (c d) (-(d-1)) z := by
  have h := (hasDerivAt_const z d).sub ((hasDerivAt_id' z).const_mul (d-1))
  refine replace_deriv h ?_
  ring

private lemma frac_deriv {d z : ℝ} (hc : c d z ≠ 0) :
    deriv (frac d) z = p d*z*(d+c d z)/(c d z)^2 := by
  have h := (((hasDerivAt_id' z).pow 2).const_mul (p d)).div
    (c_deriv d z) hc
  apply HasDerivAt.deriv
  refine replace_deriv h ?_
  norm_num [c]
  ring

private lemma low_deriv {d z : ℝ} (hd : d ≠ 0) (hc : c d z ≠ 0) :
    HasDerivAt (low d) (slope d z * deriv (frac d) z) z := by
  rw [frac_deriv hc]
  have h₁ := ((hasDerivAt_id' z).pow 2).const_mul (p d)
  have h₂ := ((hasDerivAt_id' z).pow 3).const_mul
    ((2:ℝ)/3*(p d)^2)
  have h := ((hasDerivAt_const z ((1:ℝ)/3)).sub h₁).add h₂
  refine replace_deriv h ?_
  unfold c at hc
  norm_num [slope, p, c]
  field_simp
  ring

private lemma slope_deriv {d z : ℝ} (hd : d ≠ 0) (hz : z ≠ 0)
    (hc : c d z ≠ 0) (hdc : d + c d z ≠ 0) :
    HasDerivAt (slope d) (bend d z * deriv (frac d) z) z := by
  rw [frac_deriv hc]
  have h := ((c_deriv d z).pow 2).neg.div_const d
  refine replace_deriv h ?_
  norm_num [bend, p]
  field_simp
  ring

private lemma interior {d : ℝ} (hd : 1 < d) :
    ∀ z ∈ Ioc (0:ℝ) 1, 0 < deriv (frac d) z ∧
      HasDerivAt (low d) (slope d z * deriv (frac d) z) z ∧
      HasDerivAt (slope d) (bend d z * deriv (frac d) z) z := by
  intro z hz
  have hd0 : 0 < d := by linarith
  have hp : 0 < p d := by
    unfold p
    exact div_pos (sub_pos.mpr hd) (mul_pos (by norm_num) hd0)
  have hc : 0 < c d z := by
    unfold c
    linarith [mul_nonneg (sub_nonneg.mpr hd.le) (sub_nonneg.mpr hz.2)]
  have hdc : 0 < d + c d z := add_pos hd0 hc
  refine ⟨?_, low_deriv hd0.ne' hc.ne',
    slope_deriv hd0.ne' hz.1.ne' hc.ne' hdc.ne'⟩
  rw [frac_deriv hc.ne']
  exact div_pos (mul_pos (mul_pos hp hz.1) hdc) (pow_pos hc 2)

private lemma high_first (d : ℝ) :
    deriv (high d) = fun f => -3*(4*d/(3*(d+1)^2))*(1-f)^2 := by
  funext f
  have hf := (hasDerivAt_const f (1:ℝ)).sub (hasDerivAt_id' f)
  have h := (hf.pow 3).const_mul (4*d/(3*(d+1)^2))
  apply HasDerivAt.deriv
  refine replace_deriv h ?_
  norm_num
  ring

private lemma high_second (d : ℝ) :
    deriv (deriv (high d)) = fun f => 6*(4*d/(3*(d+1)^2))*(1-f) := by
  rw [high_first]
  funext f
  have hf := (hasDerivAt_const f (1:ℝ)).sub (hasDerivAt_id' f)
  have h := (hf.pow 2).const_mul (-3*(4*d/(3*(d+1)^2)))
  apply HasDerivAt.deriv
  refine replace_deriv h ?_
  norm_num
  ring

lemma high_third (d f : ℝ) :
    deriv (deriv (deriv (high d))) f = -6*(4*d/(3*(d+1)^2)) := by
  rw [high_second]
  have hf := (hasDerivAt_const f (1:ℝ)).sub (hasDerivAt_id' f)
  have h := hf.const_mul (6*(4*d/(3*(d+1)^2)))
  apply HasDerivAt.deriv
  refine replace_deriv h ?_
  norm_num

private lemma bend_deriv_at_one {d : ℝ} (hd : d + 1 ≠ 0) :
    deriv (bend d) 1 = (4-12*d^2)/(d+1)^2 := by
  have hn := ((c_deriv d 1).pow 3).const_mul (4:ℝ)
  have hg := (hasDerivAt_id' (1:ℝ)).mul
    ((hasDerivAt_const (1:ℝ) d).add (c_deriv d 1))
  have hden : (1:ℝ)*(d+c d 1) ≠ 0 := by
    simpa only [c_at_one, one_mul] using hd
  have h := hn.div hg hden
  apply HasDerivAt.deriv
  refine replace_deriv h ?_
  norm_num [c_at_one]
  ring

private lemma third_jump {d : ℝ} (hd : 1 < d) :
    deriv (deriv (deriv (high d))) (p d) - deriv (bend d) 1 / deriv (frac d) 1 =
      16*d^3/((d+1)^3*(d-1)) := by
  have hd0 : d ≠ 0 := by linarith
  have hp : d + 1 ≠ 0 := by linarith
  have hm : d - 1 ≠ 0 := by linarith
  have hc : c d 1 ≠ 0 := by
    rw [c_at_one]
    exact one_ne_zero
  rw [high_third, bend_deriv_at_one hp, frac_deriv hc, c_at_one]
  unfold p
  field_simp
  ring

theorem jets {d : ℝ} (hd : 1 < d) :
    (∀ z ∈ Ioc (0:ℝ) 1, 0 < deriv (frac d) z ∧
      HasDerivAt (low d) (slope d z * deriv (frac d) z) z ∧
      HasDerivAt (slope d) (bend d z * deriv (frac d) z) z) ∧
    frac d 1 = p d ∧ low d 1 = high d (p d) ∧
    slope d 1 = -(1/d) ∧ deriv (high d) (p d) = -(1/d) ∧
    bend d 1 = 4/(d+1) ∧ deriv (deriv (high d)) (p d) = 4/(d+1) ∧
    deriv (deriv (deriv (high d))) (p d) - deriv (bend d) 1 / deriv (frac d) 1 =
      16*d^3/((d+1)^3*(d-1)) := by
  have hd0 : d ≠ 0 := by linarith
  have hp : d + 1 ≠ 0 := by linarith
  refine ⟨interior hd, ?_, ?_, ?_, ?_, ?_, ?_, third_jump hd⟩
  · simp [frac, c_at_one]
  · unfold low high p
    field_simp
    ring
  · rw [slope, c_at_one]
    ring
  · rw [high_first]
    unfold p
    field_simp
    ring
  · simp [bend, c_at_one]
  · rw [high_second]
    unfold p
    field_simp
    ring

end Melting.TransitionJet
