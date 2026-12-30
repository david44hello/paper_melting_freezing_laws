-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.VolumeCost

private lemma flow_eq_primitive (u : ℝ → ℝ) :
    flow u = fun t => ∫ z in (1 : ℝ)..t, u z - 1 := by
  funext t
  unfold flow
  rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
  simp only [neg_sub]

private lemma flow_ac {u : ℝ → ℝ}
    (hu : IntervalIntegrable u volume 0 1) :
    AbsolutelyContinuousOnInterval (flow u) 0 1 := by
  have hi : IntervalIntegrable (fun z => u z - 1) volume 0 1 :=
    hu.sub intervalIntegrable_const
  rw [flow_eq_primitive]
  exact hi.absolutelyContinuousOnInterval_intervalIntegral right_mem_uIcc

private lemma flow_deriv {u : ℝ → ℝ}
    (hu : IntervalIntegrable u volume 0 1) :
    ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) 1 → HasDerivAt (flow u) (u t - 1) t := by
  have hi : IntervalIntegrable (fun z => u z - 1) volume 0 1 :=
    hu.sub intervalIntegrable_const
  rw [flow_eq_primitive]
  filter_upwards [hi.ae_hasDerivAt_integral] with t ht ht01
  exact ht (Icc_subset_uIcc (Ioo_subset_Icc_self ht01)) 1 right_mem_uIcc

private lemma density_integrable {d : ℝ} {u : ℝ → ℝ} (hd : 0 < d)
    (hu : IntervalIntegrable u volume 0 1)
    (hb : ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) 1 → u t ∈ Icc (0 : ℝ) 1)
    (hac : AbsolutelyContinuousOnInterval (flow u) 0 1) :
    IntervalIntegrable (density d u) volume 0 1 := by
  have hc : ContinuousOn (flow u) (Icc (0 : ℝ) 1) :=
    hac.continuousOn.mono Icc_subset_uIcc
  have hui : Integrable u (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hu
  have hsq : Integrable (fun t => flow u t ^ 2)
      (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (hc.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hden : AEMeasurable (fun t => 1 + d * u t)
      (volume.restrict (Ioc (0 : ℝ) 1)) :=
    aemeasurable_const.add (aemeasurable_const.mul hui.aemeasurable)
  have hmeas : AEMeasurable (density d u)
      (volume.restrict (Ioc (0 : ℝ) 1)) := by
    unfold density
    exact hsq.aemeasurable.div hden
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine Integrable.mono' hsq hmeas.aestronglyMeasurable ?_
  rw [← restrict_Ioo_eq_restrict_Ioc, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hb] with t ht hmem
  have hu0 : 0 ≤ u t := (ht hmem).1
  have hge : 1 ≤ 1 + d * u t :=
    le_add_of_nonneg_right (mul_nonneg hd.le hu0)
  change ‖flow u t ^ 2 / (1 + d * u t)‖ ≤ flow u t ^ 2
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (zero_le_one.trans hge))]
  exact div_le_self (sq_nonneg _) hge

theorem flow_facts {d f : ℝ} {u : ℝ → ℝ} (hd : 0 < d)
    (hu : IntervalIntegrable u volume 0 1)
    (hb : ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 → u t ∈ Icc (0:ℝ) 1)
    (hm : (∫ t in (0:ℝ)..1, u t) = f) :
    AbsolutelyContinuousOnInterval (flow u) 0 1 ∧
    flow u 0 = 1 - f ∧ flow u 1 = 0 ∧
    (∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 → HasDerivAt (flow u) (u t - 1) t) ∧
    IntervalIntegrable (density d u) volume 0 1 := by
  have hac := flow_ac hu
  refine ⟨hac, ?_, ?_, flow_deriv hu, density_integrable hd hu hb hac⟩
  · unfold flow
    rw [intervalIntegral.integral_sub intervalIntegrable_const hu, hm,
      intervalIntegral.integral_const]
    simp
  · simp [flow]

end Melting.VolumeCost
