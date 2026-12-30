-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.WeakTrace

variable {V W : Type*}
def above (pairing : V → W → ℝ) (g x : V) : Prop :=
  ∀ w : W, pairing g w ≤ pairing x w

theorem trace {T : ℝ} (hT : 0 < T) (B : V → W → ℝ) (h : ℝ → V)
    (weak : ∀ w : W, ContinuousOn (fun t => B (h t) w) (Icc 0 T)) :
    (∀ g, IsClosed {t | t ∈ Icc 0 T ∧ above B g (h t)}) ∧
    (∀ a b, (∀ᵐ t : ℝ, t ∈ Ioo 0 T → above B a (h t) ∧ above B (h t) b) →
       ∀ t ∈ Icc 0 T, above B a (h t) ∧ above B (h t) b) ∧
    (∀ g, ¬ above B g (h 0) → (∃ t ∈ Icc 0 T, above B g (h t)) →
       ∃ m : ℝ, 0 < m ∧ IsLeast {t | t ∈ Icc 0 T ∧ above B g (h t)} m) := by
  have closedTests (c : W → Set ℝ) (hc : ∀ w, IsClosed (c w)) :
      IsClosed {t | t ∈ Icc 0 T ∧ ∀ w, B (h t) w ∈ c w} := by
    have hw (w : W) :
        IsClosed {t | t ∈ Icc 0 T ∧ B (h t) w ∈ c w} :=
      (weak w).preimage_isClosed_of_isClosed isClosed_Icc (hc w)
    have heq :
        {t | t ∈ Icc 0 T ∧ ∀ w, B (h t) w ∈ c w} =
          Icc 0 T ∩ ⋂ w : W, {t | t ∈ Icc 0 T ∧ B (h t) w ∈ c w} := by
      ext t
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
      exact ⟨fun ht => ⟨ht.1, fun w => ⟨ht.1, ht.2 w⟩⟩,
        fun ht => ⟨ht.1, fun w => (ht.2 w).2⟩⟩
    rw [heq]
    exact isClosed_Icc.inter (isClosed_iInter hw)
  have lower (g : V) :
      IsClosed {t | t ∈ Icc 0 T ∧ above B g (h t)} :=
    closedTests (fun w => Ici (B g w)) (fun _ => isClosed_Ici)
  have upper (g : V) :
      IsClosed {t | t ∈ Icc 0 T ∧ above B (h t) g} :=
    closedTests (fun w => Iic (B g w)) (fun _ => isClosed_Iic)
  refine ⟨lower, ?_, ?_⟩
  · intro a b hab t ht
    let s : Set ℝ :=
      {r | r ∈ Icc 0 T ∧ above B a (h r)} ∩
      {r | r ∈ Icc 0 T ∧ above B (h r) b}
    have hs : IsClosed s := (lower a).inter (upper b)
    have hsub : Ioo 0 T ⊆ s := by
      intro x hx
      by_contra hxs
      have hpos : 0 < volume (Ioo 0 T ∩ sᶜ) :=
        (isOpen_Ioo.inter hs.isOpen_compl).measure_pos volume ⟨x, hx, hxs⟩
      apply hpos.ne'
      refine measure_mono_null ?_ (ae_iff.mp hab)
      intro y hy
      change ¬ (y ∈ Ioo 0 T → above B a (h y) ∧ above B (h y) b)
      intro hgood
      have hy' : y ∈ Icc 0 T := ⟨hy.1.1.le, hy.1.2.le⟩
      exact hy.2 ⟨⟨hy', (hgood hy.1).1⟩, ⟨hy', (hgood hy.1).2⟩⟩
    have hcl : t ∈ closure (Ioo 0 T) := by
      rw [closure_Ioo hT.ne]
      exact ht
    have hmem : t ∈ s := closure_minimal hsub hs hcl
    exact ⟨hmem.1.2, hmem.2.2⟩
  · intro g hzero hex
    obtain ⟨t, ht, hgt⟩ := hex
    have hcompact :
        IsCompact {r | r ∈ Icc 0 T ∧ above B g (h r)} :=
      (isCompact_Icc : IsCompact (Icc 0 T)).of_isClosed_subset
        (lower g) (fun _ hr => hr.1)
    obtain ⟨m, hm⟩ := hcompact.exists_isLeast ⟨t, ht, hgt⟩
    refine ⟨m, lt_of_le_of_ne hm.1.1.1 ?_, hm⟩
    intro heq
    subst m
    exact hzero hm.1.2

end Melting.WeakTrace
