-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.CollarDual

private theorem flux_integral :
    (∫ t in (0 : ℝ)..1, (1 - t)^2) = 1/3 := by
  have hc : Continuous (fun t : ℝ => (1 - t)^2) := by
    fun_prop
  have hd (x : ℝ) :
      HasDerivAt (fun t : ℝ => (t - 1)^3 / 3) ((1 - x)^2) x := by
    convert (((hasDerivAt_id' x).sub_const 1).pow 3).div_const 3 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x) (hc.intervalIntegrable 0 1)]
  norm_num

private theorem flux_ac :
    AbsolutelyContinuousOnInterval (fun t : ℝ => 1 - t) 0 1 := by
  have hl : LipschitzWith 1 (fun t : ℝ => 1 - t) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    rw [show (1 - x) - (1 - y) = y - x by ring, abs_sub_comm y x]
  exact hl.lipschitzOnWith.absolutelyContinuousOnInterval

private theorem ac_diff_ae (f : ℝ → ℝ)
    (ha : AbsolutelyContinuousOnInterval f 0 1) :
    ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), DifferentiableAt ℝ f t := by
  have hd : ∀ᵐ t ∂volume.restrict (uIcc (0 : ℝ) 1),
      DifferentiableAt ℝ f t := by
    have hm : MeasurableSet (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      exact measurableSet_Icc
    rw [ae_restrict_iff' hm]
    exact ha.ae_differentiableAt
  rw [uIcc_of_le zero_le_one] at hd
  exact hd.filter_mono
    (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))

private theorem ac_deriv_integrable (g : ℝ → ℝ)
    (hg : AbsolutelyContinuousOnInterval g 0 1) :
    IntervalIntegrable (deriv g) volume 0 1 := by
  exact hg.intervalIntegrable_deriv

private theorem flux_product_integral (f : ℝ → ℝ)
    (ha : AbsolutelyContinuousOnInterval f 0 1) (hf : f 0 = 0) :
    (∫ t in (0 : ℝ)..1, deriv (fun x => (1 - x) * f x) t) = 0 := by
  have hg : AbsolutelyContinuousOnInterval (fun x => (1 - x) * f x) 0 1 :=
    flux_ac.mul ha
  have hftc :
      (∫ t in (0 : ℝ)..1, deriv (fun x => (1 - x) * f x) t) =
        (1 - 1) * f 1 - (1 - 0) * f 0 := by
    exact hg.integral_deriv_eq_sub
  rw [hftc, hf]
  ring

private theorem flux_young (f : ℝ → ℝ) (t : ℝ)
    (ht : DifferentiableAt ℝ f t) :
    2 * f t - (deriv f t)^2 ≤
      (1 - t)^2 - 2 * deriv (fun x => (1 - x) * f x) t := by
  have hd : deriv (fun x => (1 - x) * f x) t =
      (0 - 1) * f t + (1 - t) * deriv f t := by
    exact (((hasDerivAt_const t (1 : ℝ)).sub
      (hasDerivAt_id' t)).mul ht.hasDerivAt).deriv
  rw [hd]
  nlinarith only [sq_nonneg ((1 - t) - deriv f t)]

theorem pure (f : ℝ → ℝ) (ha : AbsolutelyContinuousOnInterval f 0 1)
    (hf : f 0 = 0) (hi : IntervalIntegrable (fun t => (deriv f t)^2) volume 0 1) :
    2*(∫ t in (0:ℝ)..1, f t) - (∫ t in (0:ℝ)..1, (deriv f t)^2) ≤ 1/3 := by
  let g : ℝ → ℝ := fun x => (1 - x) * f x
  have hg : AbsolutelyContinuousOnInterval g 0 1 := flux_ac.mul ha
  have hgi : IntervalIntegrable (deriv g) volume 0 1 :=
    ac_deriv_integrable g hg
  have hfi : IntervalIntegrable f volume 0 1 :=
    ha.continuousOn.intervalIntegrable
  have hp : IntervalIntegrable (fun t : ℝ => (1 - t)^2) volume 0 1 := by
    have hc : Continuous (fun t : ℝ => (1 - t)^2) := by fun_prop
    exact hc.intervalIntegrable 0 1
  have hz : (∫ t in (0 : ℝ)..1, deriv g t) = 0 :=
    flux_product_integral f ha hf
  calc
    2 * (∫ t in (0 : ℝ)..1, f t) -
        (∫ t in (0 : ℝ)..1, (deriv f t)^2) =
        ∫ t in (0 : ℝ)..1, (2 * f t - (deriv f t)^2) := by
      rw [intervalIntegral.integral_sub (hfi.const_mul 2) hi,
        intervalIntegral.integral_const_mul]
    _ ≤ ∫ t in (0 : ℝ)..1, ((1 - t)^2 - 2 * deriv g t) := by
      rw [intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one]
      refine MeasureTheory.integral_mono_ae
        (((hfi.const_mul 2).sub hi).1)
        ((hp.sub (hgi.const_mul 2)).1) ?_
      filter_upwards [ac_diff_ae f ha] with t ht
      exact flux_young f t ht
    _ = 1/3 := by
      rw [intervalIntegral.integral_sub hp (hgi.const_mul 2),
        intervalIntegral.integral_const_mul, hz, flux_integral]
      ring

end Melting.CollarDual
