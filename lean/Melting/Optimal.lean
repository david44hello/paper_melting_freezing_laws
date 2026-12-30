-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions
public import Melting.Certificate

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Slice
open VolumeCost

theorem admissible_of_flow {a x : ℝ → ℝ} {f : ℝ}
    (ha : AbsolutelyContinuousOnInterval x 0 1) (h0 : x 0 = 1-f) (h1 : x 1 = 0)
    (he : ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 → a t ∈ Icc (0:ℝ) 1 ∧ HasDerivAt x (a t-1) t) :
    Admissible f a ∧ EqOn (flow a) x (Icc 0 1) := by
  have heq : ∀ᵐ t : ℝ, t ∈ uIoc (0:ℝ) 1 → deriv x t + 1 = a t := by
    rw [uIoc_of_le zero_le_one]
    filter_upwards [he, (show ∀ᵐ t : ℝ, t ≠ 1 by simp [ae_iff, measure_singleton])] with t ht hn ht'
    rw [(ht ⟨ht'.1,lt_of_le_of_ne ht'.2 hn⟩).2.deriv, sub_add_cancel]
  have hi : IntervalIntegrable a volume 0 1 := by
    apply (ha.intervalIntegrable_deriv.add (intervalIntegrable_const (c := (1:ℝ)))).congr_ae
    exact (ae_restrict_iff' measurableSet_uIoc).mpr heq
  refine ⟨⟨hi, ?_, ?_⟩, ?_⟩
  · filter_upwards [he] with t ht ht' using (ht ht').1
  · rw [← intervalIntegral.integral_congr_ae heq,
      intervalIntegral.integral_add ha.intervalIntegrable_deriv intervalIntegrable_const,
      ha.integral_deriv_eq_sub, h1, h0, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  · intro t ht
    have hs : uIcc t 1 ⊆ uIcc (0:ℝ) 1 := by
      rw [uIcc_of_le ht.2,uIcc_of_le zero_le_one]
      exact Icc_subset_Icc ht.1 le_rfl
    have hc : (∫ z in t..1, 1-a z) = ∫ z in t..1, -deriv x z := by
      apply intervalIntegral.integral_congr_ae
      rw [uIoc_of_le ht.2]
      filter_upwards [heq] with z hz hz'
      rw [← hz (by rw [uIoc_of_le zero_le_one]; exact ⟨lt_of_le_of_lt ht.1 hz'.1,hz'.2⟩)]
      ring
    rw [flow,hc,intervalIntegral.integral_neg, (ha.mono hs).integral_deriv_eq_sub,h1]
    ring

theorem optimal {d f value : ℝ} {a x q P W : ℝ → ℝ}
    (hd : 0 < d) (h : Calibration d q P W)
    (ha : AbsolutelyContinuousOnInterval x 0 1) (h0 : x 0 = 1-f) (h1 : x 1 = 0)
    (hv : W 1 - W 0 - P 0 * (1-f) = value)
    (he : ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 →
      a t ∈ Icc (0:ℝ) 1 ∧ HasDerivAt x (a t-1) t ∧
      x t = q t * (1+d*a t) ∧ (P t+d*q t^2)*a t = 0) :
    Optimum d f value a := by
  obtain ⟨had,hx⟩ := admissible_of_flow (a := a) ha h0 h1 (by
    filter_upwards [he] with t ht ht' using ⟨(ht ht').1, (ht ht').2.1⟩)
  subst value
  refine ⟨had,(calibration_bound hd h had).2.mpr ?_, ?_⟩
  · filter_upwards [he] with t ht ht'
    rw [hx (Ioo_subset_Icc_self ht')]
    exact (ht ht').2.2
  intro u hu
  obtain ⟨hl,heq⟩ := calibration_bound hd h hu
  refine ⟨hl, fun eq => ?_⟩
  obtain ⟨hu',hu0,hu1,hdu,_⟩ := flow_facts hd hu.1 hu.2.1 hu.2.2
  refine Uniqueness.unique_profile hd (q := q) hu' ha (hu0.trans h0.symm) (hu1.trans h1.symm) ?_
  filter_upwards [hdu,he,h.field,heq.mp eq] with t hd' he' h' hu' ht
  exact ⟨hd' ht, (he' ht).2.1, (h' ht).2.2.1, (hu' ht).1, (he' ht).2.2.1⟩

theorem join_left {b t v : ℝ} {l r : ℝ → ℝ} (ht : t < b) (h : HasDerivAt l v t) :
    HasDerivAt (join b l r) v t := by
  apply h.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds ht] with z hz using ite_eq_left (le_of_lt hz)

theorem join_right {b t v : ℝ} {l r : ℝ → ℝ} (ht : b < t) (h : HasDerivAt r v t) :
    HasDerivAt (join b l r) v t := by
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with z hz using ite_eq_right (not_le.mpr hz)

theorem split_at {p : ℝ → Prop} (b : ℝ)
    (hl : ∀ t ∈ Ioo (0:ℝ) b, p t) (hr : ∀ t ∈ Ioo b 1, p t) :
    ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 → p t := by
  filter_upwards [show ∀ᵐ t : ℝ, t ≠ b by simp [ae_iff, measure_singleton]] with t ht h
  rcases lt_or_gt_of_ne ht with htb|htb
  · exact hl t ⟨h.1,htb⟩
  · exact hr t ⟨htb,h.2⟩

end Melting.Slice
