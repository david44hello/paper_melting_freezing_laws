-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.BranchContinuous

def crit (r : ℝ) := (r-2)/(2*(r-1))
def z (r f : ℝ) := (r-1)*(Real.sqrt (f^2+2*f/(r-2))-f)
def J (r f : ℝ) := if r ≤ 2 ∨ f = 0 then (1-f)^3/3
  else if f < crit r then 1/3 - (r-1-1)/(2*(r-1))*z r f^2 + 2/3*((r-1-1)/(2*(r-1)))^2*z r f^3
  else 4*(r-1)/(3*r^2)*(1-f)^3

theorem continuous {r f : ℝ} (hr : 1 < r) (hf : 0 < f) : ContinuousAt (J r) f := by
  by_cases hr2 : r ≤ 2
  · have he : J r = fun x : ℝ => (1-x)^3/3 := by
      funext x
      simp [J, hr2]
    rw [he]
    fun_prop
  have h1 : 0 < r - 1 := sub_pos.mpr hr
  have h2 : 0 < r - 2 := sub_pos.mpr (lt_of_not_ge hr2)
  have hr0 : r ≠ 0 := by linarith
  have hz : z r (crit r) = 1 := by
    have hsq : (crit r)^2 + 2 * crit r / (r-2) =
        (crit r + 1/(r-1))^2 := by
      unfold crit
      field_simp [h1.ne', h2.ne']
      ring
    have hpos : 0 ≤ crit r + 1/(r-1) := by
      unfold crit
      positivity
    unfold z
    rw [hsq, Real.sqrt_sq hpos]
    field_simp [h1.ne']
    ring
  let A : ℝ → ℝ := fun x =>
    1/3 - (r-1-1)/(2*(r-1))*z r x^2 +
      2/3*((r-1-1)/(2*(r-1)))^2*z r x^3
  let B : ℝ → ℝ := fun x => 4*(r-1)/(3*r^2)*(1-x)^3
  have hab : A (crit r) = B (crit r) := by
    dsimp only [A, B]
    rw [hz]
    unfold crit
    field_simp [h1.ne', hr0]
    ring
  let G : ℝ → ℝ := fun x =>
    A (min x (crit r)) + B (max x (crit r)) - B (crit r)
  have hG : Continuous G := by
    unfold G A B z
    fun_prop
  have heq : G =ᶠ[𝓝 f] J r := by
    filter_upwards [Ioi_mem_nhds hf] with x hx
    have hx0 : x ≠ 0 := ne_of_gt (show 0 < x from hx)
    rw [J, ite_eq_right (show ¬ (r ≤ 2 ∨ x = 0) by simp [hr2, hx0])]
    change G x = if x < crit r then A x else B x
    unfold G
    by_cases h : x < crit r
    · rw [ite_eq_left h, min_eq_left h.le, max_eq_right h.le]
      ring
    · have h' : crit r ≤ x := le_of_not_gt h
      rw [ite_eq_right h, min_eq_right h', max_eq_left h', hab]
      ring
  exact (show ContinuousAt G f from hG.continuousAt).congr heq

end Melting.BranchContinuous
