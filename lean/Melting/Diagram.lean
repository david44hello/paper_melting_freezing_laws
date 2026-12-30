-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions
public import Melting.TaperMinimum

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Slice
open VolumeCost

open Profiles

theorem high_minimum {r f : ℝ} (hr : 2 < r) (hc : critical r ≤ f) (hf : f < 1) :
    Optimum (r-1) f (4*(r-1)/(3*r^2)*(1-f)^3) (layer (cap r f) (critical r)) := by
  obtain ⟨hb,hb',_,hm,_⟩ := high_fraction hr hc hf
  have hd : 0 < r-1 := by linarith
  have ha : 0 < critical r := div_pos (by linarith) (by positivity)
  have hr0 : 0 < r := by linarith
  have he : 1-critical r = 1/(r-1)*(1+(r-1)*critical r) := by
    unfold critical
    field_simp
    ring
  have h1 : (r-1)*(1/(r-1)) = 1 := by field_simp
  have h := layer_min hb hb' hd ⟨ha.le,hc.trans hf.le⟩ (by positivity) h1.le he (by rw [h1];ring)
  rw [show 1-(1-critical r)*cap r f = f by linarith only [hm],
    show (1-critical r)*(1/(r-1))*cap r f^3/3 = 4*(r-1)/(3*r^2)*(1-f)^3 by
      unfold critical cap
      field_simp
      ring] at h
  exact h

theorem monotone_cost {d e f : ℝ} {u : ℝ → ℝ} (hd : 0 < d) (hde : d ≤ e)
    (hu : Admissible f u) : J e u ≤ J d u := by
  obtain ⟨hi,hb,hm⟩ := hu
  have hdi := (flow_facts hd hi hb hm).2.2.2.2
  have hei := (flow_facts (hd.trans_le hde) hi hb hm).2.2.2.2
  unfold J
  rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
  apply integral_mono_ae hei.left hdi.left
  change ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), density e u t ≤ density d u t
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hb, (show ∀ᵐ t : ℝ, t ≠ 1 by simp [ae_iff, measure_singleton])] with t ht hn h
  have ht0 := (ht ⟨h.1,lt_of_le_of_ne h.2 hn⟩).1
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (add_le_add_right (mul_le_mul_of_nonneg_right hde ht0) _)

theorem zero_fraction {d : ℝ} (_hd : 0 < d) :
    Optimum d 0 (1/3) (layer 1 0) := by
  have hz : ∀ u, Admissible 0 u → ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 → u t = 0 := by
    intro u hu
    have hp : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] u := by
      change ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), 0 ≤ u t
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hu.2.1, (show ∀ᵐ t : ℝ, t ≠ 1 by simp [ae_iff, measure_singleton])] with t ht hn h
      exact (ht ⟨h.1,lt_of_le_of_ne h.2 hn⟩).1
    have he := hu.2.2
    rw [intervalIntegral.integral_of_le zero_le_one] at he
    have he' := (integral_eq_zero_iff_of_nonneg_ae hp hu.1.left).mp he
    rw [Filter.EventuallyEq,ae_restrict_iff' measurableSet_Ioc] at he'
    filter_upwards [he'] with t ht h using ht (Ioo_subset_Ioc_self h)
  have h1 : Optimum 1 0 (1/3) (layer 1 0) := by
    simpa using layer_min (b := 1) (a := 0) (m := 1) (d := 1)
      (by norm_num) le_rfl zero_lt_one (by simp) zero_lt_one (by norm_num)
      (by norm_num) (by norm_num)
  have hJ : ∀ u, Admissible 0 u → J d u = J 1 u := by
    intro u hu
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le zero_le_one]
    filter_upwards [hz u hu, (show ∀ᵐ t : ℝ, t ≠ 1 by simp [ae_iff, measure_singleton])] with t ht hn h
    simp [density,ht ⟨h.1,lt_of_le_of_ne h.2 hn⟩]
  refine ⟨h1.1, (hJ _ h1.1).trans h1.2.1, fun u hu => ?_⟩
  rw [hJ u hu]
  exact h1.2.2 u hu

/-- Exact phase diagram for all slice profiles. Here r is the conductivity ratio. -/
theorem diagram {r f : ℝ} (hr : 1 < r) (hf : 0 ≤ f) (hf' : f < 1) :
    Optimum (r-1) f (value r f) (profile r f) := by
  have hd := sub_pos.mpr hr
  rcases hf.eq_or_lt with h|h
  · subst f
    simpa [value,profile] using zero_fraction hd
  by_cases hr' : r ≤ 2
  · have hopt := layer_min (b := 1-f) (a := 0) (m := 1) (sub_pos.mpr hf')
      (by linarith) hd (by simp) zero_lt_one (by linarith) (by ring) (by ring)
    simpa [value,profile,hr'] using hopt
  simp only [value,profile,hr',h.ne',or_self,ite_false]
  split
  · rename_i hc
    obtain ⟨hb,hb',_,hvol,_⟩ := low_fraction (lt_of_not_ge hr') h hc
    apply taper_min hb hb' (by linarith)
    unfold critical at hvol
    rw [show r-1-1 = r-2 by ring,
      show cut r f + (r-1)*(1-cut r f) = (r-1)-(r-2)*cut r f by ring]
    exact hvol
  · rename_i hc
    exact high_minimum (by linarith) (le_of_not_gt hc) hf'

theorem threshold {r f : ℝ} (hr : 1 < r) (hf : 0 < f) (hf' : f < 1) :
    value r f < (1-f)^3/3 ↔ 2 < r := by
  constructor
  · contrapose!
    intro h
    simp [value,h]
  intro h
  rcases le_or_gt (critical r) f with hc|hc
  · simpa [value,not_le.mpr h,hf.ne',not_lt.mpr hc] using
      (high_fraction h hc hf').2.2.2.2
  let s := 1 + 1/(1-f)
  have hpos := sub_pos.mpr hf'
  have hs : 2 < s := by
    dsimp [s]
    have h' : 1 < 1/(1-f) := (lt_div_iff₀ hpos).mpr (by linarith)
    linarith
  have hsf : critical s ≤ f := by
    have he : critical s = f/2 := by
      unfold critical s
      rw [show 1 + 1/(1-f) - 1 = 1/(1-f) by ring]
      field_simp
      ring
    linarith
  have hsr : s ≤ r := by
    have hd := sub_pos.mpr hr
    have h' := (lt_div_iff₀ (by positivity : 0 < 2 * (r-1))).mp hc
    have : 1/(1-f) ≤ r-1 := (div_le_iff₀ hpos).mpr (by nlinarith)
    exact show 1 + 1/(1-f) ≤ r by linarith
  obtain ⟨ha,hv,_⟩ := high_minimum hs hsf hf'
  calc
    _ ≤ J (r-1) _ := ((diagram hr hf.le hf').2.2 _ ha).1
    _ ≤ J (s-1) _ := monotone_cost (by linarith) (by linarith) ha
    _ = _ := hv
    _ < _ := (high_fraction hs hsf hf').2.2.2.2

end Melting.Slice
