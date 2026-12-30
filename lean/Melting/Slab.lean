-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Slab

def trial (d : ℝ) (a g : ℝ → ℝ) :=
  (∫ t in (0:ℝ)..1, 2*(1-a t)*primitive g t) -
    ∫ t in (0:ℝ)..1, (1+d*a t)*g t^2
def slope (d : ℝ) (a y : ℝ → ℝ) (t : ℝ) := y t / (1+d*a t)

private lemma ae_ne_one : ∀ᵐ t : ℝ, t ≠ 1 :=
  volume.ae_ne 1

private lemma primitive_ac (g : ℝ → ℝ)
    (hg : IntervalIntegrable g volume 0 1) :
    AbsolutelyContinuousOnInterval (primitive g) 0 1 :=
  hg.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc

private lemma primitive_deriv (g : ℝ → ℝ)
    (hg : IntervalIntegrable g volume 0 1) :
    ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 → HasDerivAt (primitive g) (g t) t := by
  filter_upwards [hg.ae_hasDerivAt_integral] with t ht ht'
  exact ht (Icc_subset_uIcc (Ioo_subset_Icc_self ht')) 0 left_mem_uIcc

private lemma primitive_pairing (a y g : ℝ → ℝ)
    (ha : IntervalIntegrable a volume 0 1)
    (hy : AbsolutelyContinuousOnInterval y 0 1) (h1 : y 1 = 0)
    (he : ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 → 0 ≤ a t ∧ HasDerivAt y (a t-1) t)
    (hg : IntervalIntegrable g volume 0 1) :
    (∫ t in (0:ℝ)..1, 2*(1-a t)*primitive g t) =
      2 * ∫ t in (0:ℝ)..1, g t * y t := by
  have hv := primitive_ac g hg
  have hv' := primitive_deriv g hg
  have hyv : AbsolutelyContinuousOnInterval
      (fun t => y t * primitive g t) 0 1 :=
    hy.mul hv
  have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 :=
    intervalIntegrable_const
  have hf : IntervalIntegrable (fun t => (1-a t)*primitive g t) volume 0 1 :=
    (hc.sub ha).mul_continuousOn hv.continuousOn
  have hk : IntervalIntegrable (fun t => g t * y t) volume 0 1 :=
    hg.mul_continuousOn hy.continuousOn
  have hdiff :
      (∫ t in (0:ℝ)..1, g t * y t - (1-a t)*primitive g t) = 0 := by
    calc
      _ = ∫ t in (0:ℝ)..1, deriv (fun s => y s * primitive g s) t := by
        apply intervalIntegral.integral_congr_ae
        rw [uIoc_of_le (zero_le_one : (0:ℝ) ≤ 1)]
        filter_upwards [he, hv', ae_ne_one] with t ht hvt hne hm
        have hm' : t ∈ Ioo (0:ℝ) 1 :=
          ⟨hm.1, lt_of_le_of_ne hm.2 hne⟩
        have hp : HasDerivAt (fun s => y s * primitive g s)
            ((a t-1)*primitive g t + y t*g t) t :=
          (ht hm').2.mul (hvt hm')
        rw [hp.deriv]
        ring
      _ = y 1 * primitive g 1 - y 0 * primitive g 0 :=
        hyv.integral_deriv_eq_sub
      _ = 0 := by simp [h1, primitive]
  rw [intervalIntegral.integral_sub hk hf] at hdiff
  have hpair :
      (∫ t in (0:ℝ)..1, (1-a t)*primitive g t) =
        ∫ t in (0:ℝ)..1, g t * y t :=
    (sub_eq_zero.mp hdiff).symm
  simp_rw [mul_assoc (2 : ℝ)]
  rw [intervalIntegral.integral_const_mul, hpair]

private lemma slope_integrable {d : ℝ} (hd : 0 < d) (a y : ℝ → ℝ)
    (ha : IntervalIntegrable a volume 0 1)
    (hy : AbsolutelyContinuousOnInterval y 0 1)
    (he : ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 → 0 ≤ a t ∧ HasDerivAt y (a t-1) t) :
    IntervalIntegrable (slope d a y) volume 0 1 := by
  have hyi : IntervalIntegrable y volume 0 1 :=
    hy.continuousOn.intervalIntegrable
  have hma : AEMeasurable a (volume.restrict (Ioc (0:ℝ) 1)) :=
    ha.1.aestronglyMeasurable.aemeasurable
  have hmy : AEMeasurable y (volume.restrict (Ioc (0:ℝ) 1)) :=
    hyi.1.aestronglyMeasurable.aemeasurable
  have hmd : AEMeasurable (fun t => 1+d*a t)
      (volume.restrict (Ioc (0:ℝ) 1)) :=
    aemeasurable_const.add (aemeasurable_const.mul hma)
  have hmg : AEStronglyMeasurable (slope d a y)
      (volume.restrict (Ioc (0:ℝ) 1)) :=
    (hmy.div hmd).aestronglyMeasurable
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le
    (zero_le_one : (0:ℝ) ≤ 1)]
  refine Integrable.mono hyi.1 hmg ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [he, ae_ne_one] with t ht hne hm
  have hat : 0 ≤ a t := (ht ⟨hm.1, lt_of_le_of_ne hm.2 hne⟩).1
  have hden : 1 ≤ 1+d*a t :=
    le_add_of_nonneg_right (mul_nonneg hd.le hat)
  have hpos : 0 < 1+d*a t := lt_of_lt_of_le zero_lt_one hden
  simp only [slope, Real.norm_eq_abs, abs_div, abs_of_pos hpos]
  exact div_le_self (abs_nonneg _) hden

private lemma slope_penalty (d : ℝ) (a y : ℝ → ℝ) :
    (fun t => (1+d*a t)*slope d a y t^2) =
      (fun t => y t^2 / (1+d*a t)) := by
  funext t
  by_cases hz : 1+d*a t = 0
  · simp [slope, hz]
  · unfold slope
    field_simp

private lemma slope_pairing (d : ℝ) (a y : ℝ → ℝ) :
    (fun t => slope d a y t * y t) =
      (fun t => y t^2 / (1+d*a t)) := by
  funext t
  unfold slope
  ring

theorem restricted_test {d : ℝ} (hd : 0 < d) (a y : ℝ → ℝ)
    (ha : IntervalIntegrable a volume 0 1)
    (hy : AbsolutelyContinuousOnInterval y 0 1) (h1 : y 1 = 0)
    (he : ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 → 0 ≤ a t ∧ HasDerivAt y (a t-1) t)
    (hi : IntervalIntegrable (fun t => y t ^ 2 / (1+d*a t)) volume 0 1) :
    IntervalIntegrable (slope d a y) volume 0 1 ∧
    IntervalIntegrable (fun t => (1+d*a t)*slope d a y t^2) volume 0 1 ∧
    trial d a (slope d a y) = ∫ t in (0:ℝ)..1, y t^2 / (1+d*a t) := by
  have hg := slope_integrable hd a y ha hy he
  refine ⟨hg, ?_, ?_⟩
  · rw [slope_penalty]
    exact hi
  · have hp := primitive_pairing a y (slope d a y) ha hy h1 he hg
    rw [slope_pairing] at hp
    unfold trial
    rw [hp, slope_penalty]
    ring

end Melting.Slab
