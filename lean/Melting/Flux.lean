-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Flux

def cond (d a x : ℝ) := if x < a then 1+d else 1
def lateral (d a g s v x : ℝ) :=
  if x < a then -(1+d)*x*s else -(x+d*a)*s - d*v*g - (x-a)
def bound (d S V G : ℝ) := (1+d)*S + d*V*G + 1

private theorem const_piece {f : ℝ → ℝ} {u w c : ℝ} (h : u ≤ w)
    (hf : ∀ᵐ x : ℝ ∂volume, x ∈ Ioc u w → f x = c) :
    IntervalIntegrable f volume u w ∧
    (∫ x in u..w, f x) = (w-u)*c := by
  have heq : f =ᵐ[volume.restrict (Ioc u w)] (fun _ => c) :=
    (ae_restrict_iff' measurableSet_Ioc).2 hf
  have hi : IntervalIntegrable (fun _ : ℝ => c) volume u w :=
    intervalIntegrable_const
  constructor
  · constructor
    · exact (integrable_congr heq).2 hi.1
    · simp [Ioc_eq_empty_of_le h]
  · rw [intervalIntegral.integral_of_le h, MeasureTheory.integral_congr_ae heq,
      ← intervalIntegral.integral_of_le h, intervalIntegral.integral_const,
      smul_eq_mul]

private theorem abs_sub_bound {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) :
    |x-y| ≤ X+Y := by
  rw [sub_eq_add_neg]
  exact (abs_add_le x (-y)).trans (add_le_add hx (by rwa [abs_neg]))

theorem plate {d a g s v S V G : ℝ} (hd : 0 < d) (ha : a ∈ Icc (0:ℝ) 1)
    (hs : |s| ≤ S) (hv : |v| ≤ V) (hg : |g| ≤ G)
    (he : (1+d*a)*s + d*v*g = a-1) :
    lateral d a g s v 1 = 0 ∧
    (∫ x in (0:ℝ)..1, cond d a x * g^2) = (1+d*a)*g^2 ∧
    ∀ x ∈ Icc (0:ℝ) 1, (lateral d a g s v x)^2 / cond d a x ≤ (bound d S V G)^2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [lateral, ite_eq_right (not_lt_of_ge ha.2)]
    calc
      _ = -((1+d*a)*s + d*v*g) - (1-a) := by ring
      _ = 0 := by rw [he]; ring
  · have hne : ∀ᵐ x : ℝ ∂volume, x ≠ a := by
      simp [ae_iff]
    obtain ⟨hl, hle⟩ := const_piece
      (f := fun x => cond d a x * g^2) (c := (1+d)*g^2) ha.1 (by
        filter_upwards [hne] with x hxa
        intro hx
        simp only [cond, ite_eq_left (lt_of_le_of_ne hx.2 hxa)])
    obtain ⟨hr, hre⟩ := const_piece
      (f := fun x => cond d a x * g^2) (c := g^2) ha.2 (by
        filter_upwards with x
        intro hx
        simp [cond, not_lt_of_ge hx.1.le])
    rw [← intervalIntegral.integral_add_adjacent_intervals hl hr, hle, hre]
    ring
  · intro x hx
    have hV : 0 ≤ V := (abs_nonneg v).trans hv
    have hG : 0 ≤ G := (abs_nonneg g).trans hg
    have hd1 : 0 ≤ 1+d := by positivity
    have hvg : 0 ≤ d*V*G := by positivity
    have hc : 1 ≤ cond d a x := by
      unfold cond
      split
      · linarith
      · exact le_rfl
    have hmul (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1+d) :
        |-t*s| ≤ (1+d)*S := by
      rw [abs_mul, abs_neg, abs_of_nonneg ht]
      exact mul_le_mul ht' hs (abs_nonneg s) hd1
    have hl : |lateral d a g s v x| ≤ bound d S V G := by
      unfold lateral bound
      split_ifs with hxa
      · have ht : (1+d)*x ≤ 1+d := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hx.2 hd1
        rw [neg_mul (1+d) x]
        exact (hmul _ (mul_nonneg hd1 hx.1) ht).trans (by linarith only [hvg])
      · have hda : d*a ≤ d := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left ha.2 hd.le
        have ht : x+d*a ≤ 1+d := add_le_add hx.2 hda
        have hfirst := hmul _ (add_nonneg hx.1 (mul_nonneg hd.le ha.1)) ht
        have hsecond : |d*v*g| ≤ d*V*G := by
          rw [abs_mul, abs_mul, abs_of_pos hd]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hv hd.le) hg
            (abs_nonneg g) (mul_nonneg hd.le hV)
        have hthird : |x-a| ≤ 1 := by
          rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hxa))]
          exact (sub_le_self x ha.1).trans hx.2
        exact abs_sub_bound (abs_sub_bound hfirst hsecond) hthird
    calc
      _ ≤ (lateral d a g s v x)^2 := div_le_self (sq_nonneg _) hc
      _ = |lateral d a g s v x|^2 := (sq_abs _).symm
      _ ≤ (bound d S V G)^2 := pow_le_pow_left₀ (abs_nonneg _) hl 2

end Melting.Flux
