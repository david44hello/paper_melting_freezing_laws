-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Patchwork

theorem glue {X : Type*} [MeasurableSpace X] {n : ℕ}
    (s : Fin n → Set X) (hs : ∀ i, MeasurableSet (s i)) (hd : Pairwise (fun i j => Disjoint (s i) (s j)))
    (v : Fin n → X → ℝ → ℝ) (hm : ∀ i, Measurable (Function.uncurry (v i)))
    (hb : ∀ i x z, v i x z = 0 ∨ v i x z = 1) :
    ∃ u : X → ℝ → ℝ, Measurable (Function.uncurry u) ∧ (∀ x z, u x z = 0 ∨ u x z = 1) ∧
      (∀ i, ∀ x ∈ s i, u x = v i x) ∧ (∀ x ∉ ⋃ i, s i, u x = fun _ => 0) := by
  classical
  let t : Fin n → Set (X × ℝ) := fun i => Prod.fst ⁻¹' s i
  let f : Fin n → X × ℝ → ℝ :=
    fun i => (t i).indicator (Function.uncurry (v i))
  let u : X → ℝ → ℝ := fun x z => ∑ i, f i (x, z)
  have hf : ∀ i, Measurable (f i) := by
    intro i
    exact (hm i).indicator ((hs i).preimage measurable_fst)
  have hsum : ∀ a : Finset (Fin n),
      Measurable (fun p : X × ℝ => ∑ i ∈ a, f i p) := by
    intro a
    induction a using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact measurable_const
    | @insert i a hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i).add ih
  have hon : ∀ i, ∀ x ∈ s i, u x = v i x := by
    intro i x hx
    funext z
    change (∑ j, f j (x, z)) = v i x z
    rw [Finset.sum_eq_single i]
    · simp [f, t, hx, Function.uncurry]
    · intro j _ hji
      have hj : x ∉ s j := fun h => Set.disjoint_left.mp (hd hji) h hx
      simp [f, t, hj]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hoff : ∀ x ∉ ⋃ i, s i, u x = fun _ => 0 := by
    intro x hx
    funext z
    change (∑ i, f i (x, z)) = 0
    apply Finset.sum_eq_zero
    intro i _
    have hi : x ∉ s i := fun h => hx (Set.mem_iUnion.mpr ⟨i, h⟩)
    simp [f, t, hi]
  refine ⟨u, ?_, ?_, hon, hoff⟩
  · exact hsum Finset.univ
  · intro x z
    by_cases hx : x ∈ ⋃ i, s i
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      rw [hon i x hi]
      exact hb i x z
    · exact Or.inl (congrFun (hoff x hx) z)

end Melting.Patchwork
