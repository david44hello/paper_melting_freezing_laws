-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.PatchSum

variable {X : Type*} [MeasurableSpace X] {n : ℕ} {μ : Measure X} {A : Set X}
theorem assemble {s : Fin n → Set X}
    (hA : MeasurableSet A) (hfin : μ A < ⊤)
    (hs : ∀ i, MeasurableSet (s i)) (hd : Pairwise (fun i j => Disjoint (s i) (s j)))
    (hi : ∀ i, s i ⊆ A) {b : ℝ} (hb : μ.real (⋃ i, s i) = b * μ.real A)
    (f : X → ℝ) (hf : IntegrableOn f A μ) (c k : ℝ)
    (hc : ∀ i, (∫ x in s i, f x ∂μ) ≤ μ.real (s i) * c)
    (hk : ∀ x ∈ A, x ∉ ⋃ i, s i → f x ≤ k) :
    (∫ x in A, f x ∂μ) ≤ μ.real A * (b*c+(1-b)*k) := by
  have hU : MeasurableSet (⋃ i, s i) := MeasurableSet.iUnion hs
  have hsub : (⋃ i, s i) ⊆ A := iUnion_subset hi
  have hsub' : A \ (⋃ i, s i) ⊆ A := fun _ hx => hx.1
  have hconst (a : ℝ) : IntegrableOn (fun _ : X => a) A μ := by
    exact integrableOn_const hfin.ne
  have hunion (g : X → ℝ) (hg : IntegrableOn g A μ) :
      (∫ x in ⋃ i, s i, g x ∂μ) = ∑ i, ∫ x in s i, g x ∂μ := by
    apply integral_iUnion_fintype <;> first
      | exact hs
      | exact hd
      | exact fun i => hg.mono_set (hi i)
  have hdiff (g : X → ℝ) (hg : IntegrableOn g A μ) :
      (∫ x in A \ (⋃ i, s i), g x ∂μ) =
        (∫ x in A, g x ∂μ) - (∫ x in ⋃ i, s i, g x ∂μ) := by
    apply setIntegral_sdiff <;> assumption
  have hpatch :
      (∫ x in ⋃ i, s i, f x ∂μ) ≤ (∫ _ in ⋃ i, s i, c ∂μ) := by
    rw [hunion f hf, hunion (fun _ => c) (hconst c)]
    apply Finset.sum_le_sum
    intro i _
    simpa only [setIntegral_const, smul_eq_mul] using hc i
  have hrest :
      (∫ x in A \ (⋃ i, s i), f x ∂μ) ≤
        (∫ _ in A \ (⋃ i, s i), k ∂μ) := by
    refine integral_mono_ae (hf.mono_set hsub') ((hconst k).mono_set hsub') ?_
    filter_upwards [ae_restrict_mem (hA.diff hU)] with x hx
    exact hk x hx.1 hx.2
  rw [hdiff f hf, hdiff (fun _ => k) (hconst k)] at hrest
  simp only [setIntegral_const, smul_eq_mul, hb] at hpatch hrest
  linarith only [hpatch, hrest]

theorem assemble_mass {s : Fin n → Set X}
    (hA : MeasurableSet A) (hfin : μ A < ⊤)
    (hs : ∀ i, MeasurableSet (s i)) (hd : Pairwise (fun i j => Disjoint (s i) (s j)))
    (hi : ∀ i, s i ⊆ A) {b : ℝ} (hb : μ.real (⋃ i, s i) = b * μ.real A)
    (f : X → ℝ) (hf : IntegrableOn f A μ) (c : ℝ)
    (hc : ∀ i, (∫ x in s i, f x ∂μ) = μ.real (s i) * c)
    (hk : ∀ x ∈ A, x ∉ ⋃ i, s i → f x = 0) :
    (∫ x in A, f x ∂μ) = μ.real A * (b*c) := by
  apply le_antisymm
  · simpa only [mul_zero, add_zero] using
      (assemble hA hfin hs hd hi hb f hf c 0
        (fun i => (hc i).le) (fun x hx h => (hk x hx h).le))
  · have hneg : ∀ i, (∫ x in s i, -f x ∂μ) ≤ μ.real (s i) * (-c) := by
      intro i
      simp only [integral_neg, hc i, mul_neg, le_refl]
    have h := assemble hA hfin hs hd hi hb (fun x => -f x) hf.neg (-c) 0 hneg
      (fun x hx hx' => by simp only [hk x hx hx', neg_zero, le_refl])
    simpa only [integral_neg, mul_zero, add_zero, mul_neg, neg_le_neg_iff] using h

end Melting.PatchSum
