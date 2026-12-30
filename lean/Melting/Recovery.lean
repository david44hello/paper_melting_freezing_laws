-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Recovery

theorem recovery {X : Type*} (cost volumeFrac : X → ℝ) (J C : ℝ → ℝ)
    {f : ℝ} (hf : 0 < f) (hf1 : f < 1) (hJ : ContinuousAt J f)
    (lower : ∀ x, volumeFrac x = f → J f ≤ cost x)
    (tile : ∀ b p : ℝ, 0 < b → b < 1 → 0 < p → p < 1 → ∀ n : ℕ, 0 < n →
      ∃ x, volumeFrac x = b*p ∧ cost x ≤ b*(J p + C p/(n:ℝ)^2) + (1-b)/3) :
    IsGLB (cost '' {x | volumeFrac x = f}) (J f) ∧
      ∃ x : ℕ → X, (∀ n, volumeFrac (x n) = f) ∧
        Tendsto (fun n => cost (x n)) atTop (𝓝 (J f)) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hnat
  have hconst (r : ℝ) :
      Tendsto (fun _ : ℕ => r) atTop (𝓝 r) :=
    tendsto_const_nhds
  have approx : ∀ a : ℝ, J f < a →
      ∃ x : X, volumeFrac x = f ∧ cost x < a := by
    intro a ha
    have hb : Tendsto (fun b : ℝ => b) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hbc (r : ℝ) :
        Tendsto (fun _ : ℝ => r) (𝓝[<] (1 : ℝ)) (𝓝 r) :=
      tendsto_const_nhds
    have hp : Tendsto (fun b : ℝ => f / b) (𝓝[<] (1 : ℝ)) (𝓝 f) := by
      have hdiv := (hbc f).div hb (by norm_num : (1 : ℝ) ≠ 0)
      rw [div_one] at hdiv
      exact hdiv
    have hmain :
        Tendsto (fun b : ℝ => b * J (f / b) + (1 - b) / 3)
          (𝓝[<] (1 : ℝ)) (𝓝 (J f)) := by
      simpa only [Function.comp_def, one_mul, sub_self, zero_div, add_zero] using
        (hb.mul (hJ.tendsto.comp hp)).add (((hbc 1).sub hb).div_const 3)
    have hbf : ∀ᶠ b in 𝓝[<] (1 : ℝ), f < b :=
      (tendsto_order.1 hb).1 f hf1
    have hbl : ∀ᶠ b in 𝓝[<] (1 : ℝ), b < 1 :=
      self_mem_nhdsWithin
    have hba : ∀ᶠ b in 𝓝[<] (1 : ℝ),
        b * J (f / b) + (1 - b) / 3 < a :=
      (tendsto_order.1 hmain).2 a ha
    obtain ⟨b, hfb, hb1, hlt⟩ := (hbf.and (hbl.and hba)).exists
    have hb0 : 0 < b := hf.trans hfb
    have hp0 : 0 < f / b := div_pos hf hb0
    have hp1 : f / b < 1 := (div_lt_one hb0).2 hfb
    have hcorr :
        Tendsto (fun n : ℕ => C (f / b) / (n : ℝ) ^ 2)
          atTop (𝓝 (0 : ℝ)) := by
      simpa [div_eq_mul_inv, inv_pow] using
        (hconst (C (f / b))).mul (hinv.pow 2)
    have htilelim :
        Tendsto
          (fun n : ℕ => b * (J (f / b) + C (f / b) / (n : ℝ) ^ 2) +
            (1 - b) / 3)
          atTop (𝓝 (b * J (f / b) + (1 - b) / 3)) := by
      simpa only [add_zero] using
        ((hconst b).mul ((hconst (J (f / b))).add hcorr)).add
          (hconst ((1 - b) / 3))
    have hnlt : ∀ᶠ n : ℕ in atTop,
        b * (J (f / b) + C (f / b) / (n : ℝ) ^ 2) + (1 - b) / 3 < a :=
      (tendsto_order.1 htilelim).2 a hlt
    obtain ⟨n, hn, hna⟩ :=
      ((eventually_gt_atTop (0 : ℕ)).and hnlt).exists
    obtain ⟨x, hx, hcost⟩ := tile b (f / b) hb0 hb1 hp0 hp1 n hn
    refine ⟨x, ?_, lt_of_le_of_lt hcost hna⟩
    rw [hx, mul_comm b, div_mul_cancel₀ _ hb0.ne']
  constructor
  · constructor
    · rintro _ ⟨x, hx, rfl⟩
      exact lower x hx
    · intro a ha
      apply le_of_not_gt
      intro h
      obtain ⟨x, hx, hxa⟩ := approx a h
      exact (not_le_of_gt hxa) (ha ⟨x, hx, rfl⟩)
  · have hseq : ∀ n : ℕ, ∃ x : X,
        volumeFrac x = f ∧ cost x < J f + ((↑(n + 1) : ℝ))⁻¹ := by
      intro n
      apply approx
      exact lt_add_of_pos_right _ (by positivity)
    choose x hx hcost using hseq
    refine ⟨x, hx, ?_⟩
    have hsucc : Tendsto (fun n : ℕ => n + 1) atTop atTop := by
      refine tendsto_atTop.2 fun k => ?_
      filter_upwards [eventually_ge_atTop k] with n hn
      exact hn.trans (Nat.le_succ n)
    have hupper :
        Tendsto (fun n : ℕ => J f + ((↑(n + 1) : ℝ))⁻¹)
          atTop (𝓝 (J f)) := by
      simpa only [Function.comp_def, add_zero] using
        (hconst (J f)).add (hinv.comp hsucc)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (hconst (J f)) hupper
      (fun n => lower (x n) (hx n)) (fun n => (hcost n).le)

end Melting.Recovery
