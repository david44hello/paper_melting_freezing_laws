-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.RegularPiece

theorem regular {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1)
    (f : ℝ → ℝ) (a : ℝ) (hf : ContDiffOn ℝ 1 f (Icc 0 b)) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ᵐ z ∂(volume.restrict (Ioc (0:ℝ) 1)),
      DifferentiableAt ℝ (fun t => if t ≤ b then f t else a) z ∧
      |deriv (fun t => if t ≤ b then f t else a) z| ≤ V := by
  have hcd : ContDiffOn ℝ 0 (derivWithin f (Icc 0 b)) (Icc 0 b) :=
    hf.derivWithin (uniqueDiffOn_Icc hb) (by simp)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcd.continuousOn
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  rw [← Ioc_union_Ioc_eq_Ioc hb.le hb', ae_restrict_union_iff,
    ← restrict_Ioo_eq_restrict_Ioc]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have hI : Icc (0 : ℝ) b ∈ 𝓝 z := Icc_mem_nhds hz.1 hz.2
    have hz' : z ∈ Icc (0 : ℝ) b := mem_of_mem_nhds hI
    have hd : HasDerivAt f (derivWithin f (Icc 0 b) z) z :=
      (hf.differentiableOn (by simp) z hz').hasDerivWithinAt.hasDerivAt hI
    have heq : (fun t => if t ≤ b then f t else a) =ᶠ[𝓝 z] f := by
      filter_upwards [hI] with t ht
      exact ite_eq_left ht.2
    have hd' : HasDerivAt (fun t => if t ≤ b then f t else a)
        (derivWithin f (Icc 0 b) z) z :=
      hd.congr_of_eventuallyEq heq
    refine ⟨hd'.differentiableAt, ?_⟩
    rw [hd'.deriv]
    have hbound := hM z hz'
    rw [Real.norm_eq_abs] at hbound
    exact hbound.trans (le_max_left _ _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    have heq : (fun t => if t ≤ b then f t else a) =ᶠ[𝓝 z]
        (fun _ => a) := by
      filter_upwards [Ioi_mem_nhds hz.1] with t ht
      exact ite_eq_right (not_le_of_gt ht)
    have hd : HasDerivAt (fun t => if t ≤ b then f t else a) 0 z :=
      (hasDerivAt_const z a).congr_of_eventuallyEq heq
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv, abs_zero]
    exact le_max_right _ _

end Melting.RegularPiece
