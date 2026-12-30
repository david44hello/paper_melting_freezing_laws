-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions
public import Melting.TrialRegularity
public import Melting.TrialIntegrable

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Trial

/-! Example with r = 3, a quarter-width plate to height s and pure metal
above. Both the jump and a nonzero lateral correction occur when 0 < s < 1. -/

variable {s : ℝ}

private theorem piece_integral {f g j : ℝ → ℝ} {u v w : ℝ} (hu : u ≤ v) (hv : v ≤ w)
    (hg : Continuous g) (hj : Continuous j)
    (h₁ : ∀ t ∈ Ioo u v, f t = g t) (h₂ : ∀ t ∈ Ioo v w, f t = j t) :
    (∫ t in u..w, f t) = (∫ t in u..v, g t) + ∫ t in v..w, j t := by
  have use_ae {m n : ℝ} {r : ℝ → ℝ} (hm : m ≤ n) (he : ∀ t ∈ Ioo m n, f t = r t) :
      f =ᵐ[volume.restrict (uIoc m n)] r := by
    rw [uIoc_of_le hm, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (ae_restrict_mem measurableSet_Ioo).mono he
  have e₁ := use_ae hu h₁
  have e₂ := use_ae hv h₂
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((hg.intervalIntegrable _ _).congr_ae e₁.symm) ((hj.intervalIntegrable _ _).congr_ae e₂.symm),
    intervalIntegral.integral_congr_ae_restrict e₁, intervalIntegral.integral_congr_ae_restrict e₂]

theorem capped_tail_left (hs : s ≤ 1) {z : ℝ} (hz : z ≤ s) :
    tail (capped s) z = 3/4 * (s-z) := by
  rw [tail, piece_integral (g := fun _ ↦ 3/4) (j := fun _ ↦ 0) hz hs
    continuous_const continuous_const
    (fun t ht ↦ by norm_num [capped, ht.2])
    (fun t ht ↦ by simp [capped, ht.1.not_gt])]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem capped_tail_right {z : ℝ} (hz : s ≤ z) (hz' : z ≤ 1) :
    tail (capped s) z = 0 := by
  apply intervalIntegral.integral_zero_ae
  filter_upwards with t ht
  rw [uIoc_of_le hz'] at ht
  simp [capped, (hz.trans ht.1.le).not_gt]

theorem capped_profile (s : ℝ) : Profile 2 (capped s) 0 := by
  refine Profile.of_extension (b := fun _ ↦ 1/4) (by norm_num) ?_ ?_ ?_
    (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
    (fun _ _ ↦ by norm_num) ?_
  · exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const
  · intro z _
    unfold capped
    split <;> norm_num
  · filter_upwards [axis_point s] with z hne
    have hc : HasDerivAt (capped s) 0 z := by
      apply (hasDerivAt_const z (capped s z)).congr_of_eventuallyEq
      rcases hne.lt_or_gt with hl | hr
      · filter_upwards [gt_mem_nhds hl] with t ht
        simp [capped, hl, show t < s from ht]
      · filter_upwards [lt_mem_nhds hr] with t ht
        simp [capped, hr.not_gt, (show s < t from ht).not_gt]
    exact ⟨hc.differentiableAt, by simp [hc.deriv]⟩
  · intro z hz ht
    have hl : z < s := lt_of_not_ge fun he ↦ ht (capped_tail_right he hz.2)
    exact ite_eq_left hl

theorem capped_mass (hs : s ∈ Icc (0:ℝ) 1) :
    (∫ z in (0:ℝ)..1, capped s z) = 1 - 3*s/4 := by
  rw [piece_integral (g := fun _ ↦ 1/4) (j := fun _ ↦ 1) hs.1 hs.2
    continuous_const continuous_const
    (fun t ht ↦ by simp [capped, ht.2]) (fun t ht ↦ by simp [capped, ht.1.not_gt])]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem capped_slice_cost (hs : s ∈ Icc (0:ℝ) 1) : sliceCost 2 (capped s) = s^3/8 := by
  rw [sliceCost, piece_integral (g := fun t ↦ 3/8 * (s-t)^2) (j := fun _ ↦ 0) hs.1 hs.2
    (by fun_prop) continuous_const
    (fun t ht ↦ by rw [capped_tail_left hs.2 ht.2.le]; simp only [capped, ite_eq_left ht.2]; ring)
    (fun t ht ↦ by simp [capped_tail_right ht.1.le ht.2.le])]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t^2) s, integral_pow]
  norm_num

private theorem front_lateral {z : ℝ} (hz : z < s)
    (hv : deriv (capped s) z = 0) (hq : deriv (q 2 (capped s)) z = -1/2) :
    (∫ x, transverse 2 (capped s) (x,z)^2 /
      conductivity 2 (metal (capped s)) (x,z) ∂axis) = 5/128 := by
  have he : capped s z = 1/4 := by simp [capped, hz]
  rw [axis_integral, piece_integral (g := fun x ↦ 3/4 * x^2) (j := fun x ↦ 1/4 * (1-x)^2)
    (show (0:ℝ) ≤ 1/4 by norm_num) (by norm_num) (by fun_prop) (by fun_prop)]
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t^2) 1, integral_pow, integral_pow]
    norm_num
  · intro x hx
    simp only [transverse, Flux.lateral, conductivity_eq, Flux.cond, he, hv, hq, ite_eq_left hx.2]
    ring
  · intro x hx
    simp only [transverse, Flux.lateral, conductivity_eq, Flux.cond, he, hv, hq,
      ite_eq_right hx.1.not_gt]
    ring

theorem capped_lateral_cost (hs : s ∈ Icc (0:ℝ) 1) : lateralCost 2 (capped s) = 5*s/128 := by
  have h := capped_profile s
  rw [lateralCost, integral_prod_symm _ h.lateral_energy_int]
  refine Eq.trans (b := ∫ z, (if z < s then (5:ℝ)/128 else 0) ∂axis) ?_ ?_
  · apply integral_congr_ae
    filter_upwards [h.regular, h.balance_deriv] with z ha hb
    have hv : deriv (capped s) z = 0 := abs_nonpos_iff.mp ha.2
    by_cases hz : z < s
    · rw [ite_eq_left hz]
      have he : capped s z = 1/4 := by simp [capped, hz]
      rw [hv, he] at hb
      exact front_lateral hz hv (by linarith)
    · rw [ite_eq_right hz]
      have he : capped s z = 1 := by simp [capped, hz]
      rw [hv, he] at hb
      have hq : deriv (q 2 (capped s)) z = 0 := by linarith
      apply integral_eq_zero_of_ae
      filter_upwards [axis_interior] with x hx
      simp [transverse, Flux.lateral, he, hx.2, hq]
  · rw [axis_integral, piece_integral (g := fun _ ↦ 5/128) (j := fun _ ↦ 0) hs.1 hs.2
      continuous_const continuous_const
      (fun t ht ↦ by simp [ht.2]) (fun t ht ↦ by simp [ht.1.not_gt])]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring

end Melting.Trial
