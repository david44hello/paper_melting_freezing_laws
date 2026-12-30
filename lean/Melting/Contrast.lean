-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Contrast

private theorem linear_eq (f : ℝ) (hf : 0 < f) :
    linear f = opt f + f / 8 := by
  let F : ℝ → ℝ := fun t =>
    (2 * f * (1 - t)^3 / 3 - (1 - t)^2 / 2 -
      f^2 * (1 - t)^4 / 4) / (2 * f)
  have hF : ∀ x : ℝ,
      HasDerivAt F ((1-x)*(1-f*(1-x))^2/(2*f)) x := by
    intro x
    have h : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      have h' := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)
      rw [zero_sub] at h'
      exact h'
    have h₂ := (h.pow 2).div_const (2 : ℝ)
    have h₃ := ((h.pow 3).const_mul (2 * f)).div_const (3 : ℝ)
    have h₄ := ((h.pow 4).const_mul (f^2)).div_const (4 : ℝ)
    dsimp [F]
    convert ((h₃.sub h₂).sub h₄).div_const (2 * f) using 1
    ring
  unfold linear
  calc
    _ = F 1 - F 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · exact fun x _ => hF x
      · apply Continuous.intervalIntegrable
        simp only [div_eq_mul_inv]
        fun_prop
    _ = opt f + f / 8 := by
      dsimp [F, opt]
      field_simp
      ring

private theorem uniform_eq (f : ℝ) (hf : 0 < f) :
    uniform f = opt f + (1 - 2 * f)^2 / (12 * f) := by
  unfold uniform opt
  field_simp
  ring

private theorem savings_eq (f : ℝ) (hf : 0 < f) :
    1 - opt f / uniform f = 1 - (3 - 4 * f) / (4 * (1 - f)^2) := by
  unfold opt uniform
  by_cases h : 1 - f = 0
  · simp [h]
  · field_simp
    ring

theorem comparison :
    (∀ f ∈ Ioo (0:ℝ) (1/2), opt f < linear f ∧ opt f < uniform f ∧
      1-opt f/uniform f < 1/4) ∧
    Tendsto (fun f => 1-opt f/uniform f) (𝓝[>] (0:ℝ)) (𝓝 (1/4:ℝ)) := by
  constructor
  · intro f hf
    have hf0 : 0 < f := hf.1
    have hf1 : f < 1 / 2 := hf.2
    have h1 : 0 < 1 - f := by linarith
    have h2 : 0 < 1 - 2 * f := by linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [linear_eq f hf0]
      exact lt_add_of_pos_right _ (by positivity)
    · rw [uniform_eq f hf0]
      exact lt_add_of_pos_right _ (by positivity)
    · rw [savings_eq f hf0]
      have hd : 0 < 4 * (1 - f)^2 := by positivity
      have hp : 0 < f * (2 - 3 * f) :=
        mul_pos hf0 (by linarith)
      have hq : (3 : ℝ) / 4 < (3 - 4 * f) / (4 * (1 - f)^2) := by
        rw [lt_div_iff₀ hd]
        nlinarith [hp]
      linarith
  · let g : ℝ → ℝ := fun f => 1 - (3 - 4 * f) / (4 * (1 - f)^2)
    have hg : ContinuousAt g 0 := by
      unfold g
      fun_prop (disch := norm_num)
    have ht : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) :=
      hg.tendsto.mono_left nhdsWithin_le_nhds
    rw [show g 0 = 1 / 4 by norm_num [g]] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with f hf
    exact (savings_eq f (show 0 < f from hf)).symm

end Melting.Contrast
