-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.StraightGrid

abbrev Plane := ℝ × ℝ
def tile (L B : ℝ) {n : ℕ} (i : Fin n) : Set Plane :=
  Ioo ((i.val:ℝ) * (L/n)) (((i.val:ℝ)+1)*(L/n)) ×ˢ Ioo 0 B

private theorem box_real {a b B : ℝ} (hab : a ≤ b) (hB : 0 ≤ B) :
    volume.real (Ioo a b ×ˢ Ioo 0 B) = (b - a) * B := by
  change (((volume : Measure ℝ).prod (volume : Measure ℝ))
    (Ioo a b ×ˢ Ioo 0 B)).toReal = _
  rw [Measure.prod_prod, ENNReal.toReal_mul]
  change volume.real (Ioo a b) * volume.real (Ioo 0 B) = _
  simp [Real.volume_real_Ioo, hab, hB]

theorem grid {L B : ℝ} (hL : 0 < L) (hB : 0 < B) {n : ℕ} (hn : 0 < n) :
    (∀ i : Fin n, tile L B i ⊆ Ioo 0 L ×ˢ Ioo 0 B) ∧
    Pairwise (fun i j : Fin n => Disjoint (tile L B i) (tile L B j)) ∧
    volume.real (⋃ i : Fin n, tile L B i) = volume.real (Ioo 0 L ×ˢ Ioo 0 B) := by
  let w : ℝ := L / n
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hw : 0 < w := div_pos hL hn'
  have hnw : (n : ℝ) * w = L := by
    dsimp [w]
    rw [mul_comm, div_mul_cancel₀ _ hn'.ne']
  have hbound (i : Fin n) : ((i.val : ℝ) + 1) * w ≤ L := by
    have hi : i.val + 1 ≤ n := Nat.succ_le_of_lt i.isLt
    calc
      _ ≤ (n : ℝ) * w :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hw.le
      _ = L := hnw
  have hsub : ∀ i : Fin n, tile L B i ⊆ Ioo 0 L ×ˢ Ioo 0 B := by
    intro i p hp
    change ((i.val : ℝ) * w < p.1 ∧ p.1 < ((i.val : ℝ) + 1) * w) ∧
      p.2 ∈ Ioo 0 B at hp
    have hleft : 0 ≤ (i.val : ℝ) * w :=
      mul_nonneg (Nat.cast_nonneg _) hw.le
    exact ⟨⟨lt_of_le_of_lt hleft hp.1.1,
      lt_of_lt_of_le hp.1.2 (hbound i)⟩, hp.2⟩
  have hord (i j : Fin n) (hij : i < j) :
      Disjoint (tile L B i) (tile L B j) := by
    have hij' : i.val + 1 ≤ j.val := Nat.succ_le_of_lt hij
    have hle : ((i.val : ℝ) + 1) * w ≤ (j.val : ℝ) * w :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hij') hw.le
    refine Set.disjoint_left.mpr ?_
    intro p hi hj
    exact (not_lt_of_ge hle) (lt_trans hj.1.1 hi.1.2)
  have hd : Pairwise (fun i j : Fin n =>
      Disjoint (tile L B i) (tile L B j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hord i j h
    · exact (hord j i h).symm
  have hm (i : Fin n) : MeasurableSet (tile L B i) := by
    unfold tile
    exact measurableSet_Ioo.prod measurableSet_Ioo
  have ha (i : Fin n) : volume.real (tile L B i) = w * B := by
    have hle : (i.val : ℝ) * w ≤ ((i.val : ℝ) + 1) * w :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hw.le
    change volume.real
      (Ioo ((i.val : ℝ) * w) (((i.val : ℝ) + 1) * w) ×ˢ Ioo 0 B) = _
    rw [box_real hle hB.le]
    ring
  have hf (i : Fin n) : volume (tile L B i) ≠ ⊤ := by
    intro hi
    have hpos : 0 < volume.real (tile L B i) := by
      rw [ha i]
      exact mul_pos hw hB
    change 0 < (volume (tile L B i)).toReal at hpos
    rw [hi, ENNReal.toReal_top] at hpos
    exact (lt_irrefl _) hpos
  refine ⟨hsub, hd, ?_⟩
  calc
    volume.real (⋃ i : Fin n, tile L B i)
        = ∑ i : Fin n, volume.real (tile L B i) := by
          apply measureReal_iUnion_fintype <;> assumption
    _ = (n : ℝ) * (w * B) := by
          simp only [ha, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
    _ = L * B := by rw [← mul_assoc, hnw]
    _ = volume.real (Ioo 0 L ×ˢ Ioo 0 B) := by
          rw [box_real hL.le hB.le, sub_zero]

end Melting.StraightGrid
