-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions
public import Melting.Diagram

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Slice
open VolumeCost

open Profiles

/-- On the mixed region the vertical derivative is affine, including at the critical volume. -/
theorem mixed {r f : ℝ} {u : ℝ → ℝ} (hr : 2 < r) (hf : 0 < f) (hf' : f < 1)
    (hu : Admissible f u) (he : J (r-1) u = value r f) :
    ∃ b c : ℝ, 0 < b ∧ b ≤ 1 ∧ b ≤ c ∧
      ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) b → flow u t / (1 + (r-1)*u t) = (c-t)/(r-1) := by
  have hd : 0 < r-1 := by linarith
  have hap := (((diagram (by linarith : 1 < r) hf.le hf').2.2 u hu).2 he)
  obtain ⟨hx,h0,_,hder,_⟩ := flow_facts hd hu.1 hu.2.1 hu.2.2
  suffices aux : ∃ b c : ℝ, 0 < b ∧ b ≤ 1 ∧ b ≤ c ∧
      ∃ X : ℝ → ℝ, ContDiffOn ℝ 1 X (Icc 0 b) ∧ X 0 = 1-f ∧
        ∀ t ∈ Ioo (0:ℝ) b, HasDerivAt X (profile r f t - 1) t ∧
          X t = (c-t)/(r-1) * (1 + (r-1)*profile r f t) by
    obtain ⟨b,c,hb,hb1,hc,X,hX,hX0,hdX⟩ := aux
    have hxa : AbsolutelyContinuousOnInterval (fun t => flow u t - X t) 0 b := by
      have hx' : AbsolutelyContinuousOnInterval (flow u) 0 b := by
        apply hx.mono
        rw [uIcc_of_le hb.le, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc le_rfl hb1
      rw [← uIcc_of_le hb.le] at hX
      exact hx'.sub hX.absolutelyContinuousOnInterval
    have hdif : ∀ᵐ t : ℝ, t ∈ uIcc (0:ℝ) b →
        HasDerivAt (fun z => flow u z - X z) 0 t := by
      rw [uIcc_of_le hb.le]
      filter_upwards [hap,hder, (show ∀ᵐ t : ℝ, t ≠ 0 by simp [ae_iff, measure_singleton]),
        (show ∀ᵐ t : ℝ, t ≠ b by simp [ae_iff, measure_singleton])] with t ha h ht0 htb ht
      have hm : t ∈ Ioo (0:ℝ) b :=
        ⟨lt_of_le_of_ne ht.1 ht0.symm,lt_of_le_of_ne ht.2 htb⟩
      have hs : t ∈ Ioo (0:ℝ) 1 := ⟨hm.1,hm.2.trans_le hb1⟩
      have hdiff := (h hs).sub (hdX t hm).1
      rw [ha hs,sub_self] at hdiff
      exact hdiff
    obtain ⟨C,hC⟩ := hxa.const_of_ae_hasDerivAt_zero hdif
    rw [uIcc_of_le hb.le] at hC
    have hC0 := hC 0 ⟨le_rfl,hb.le⟩
    rw [h0,hX0,sub_self] at hC0
    refine ⟨b,c,hb,hb1,hc,?_⟩
    filter_upwards [hap,hu.2.1] with t ha ht ht'
    have hs : t ∈ Ioo (0:ℝ) 1 := ⟨ht'.1,ht'.2.trans_le hb1⟩
    have hn := (ht hs).1
    apply (div_eq_iff (by positivity : 1 + (r-1)*u t ≠ 0)).mpr
    have heq : flow u t = X t := sub_eq_zero.mp ((hC t (Ioo_subset_Icc_self ht')).trans hC0.symm)
    rw [heq,ha hs]
    exact (hdX t ht').2
  simp only [profile,not_le.mpr hr,hf.ne',or_self,ite_false]
  by_cases h : f < critical r
  · obtain ⟨hb,hb',_,hvol,_⟩ := low_fraction hr hf h
    let b := cut r f
    obtain ⟨hc,hx0,_,ht⟩ := Taper.taper (by linarith : 1 < r-1) hb hb'
    refine ⟨b,b+(r-1)*(1-b),hb,hb'.le,le_add_of_nonneg_right
      (mul_nonneg hd.le (sub_nonneg.mpr hb'.le)),Taper.tailMass (r-1) b,hc,?_,?_⟩
    · unfold critical at hvol
      change Taper.tailMass (r-1) (cut r f) 0 = _
      rw [hx0,show r-1-1 = r-2 by ring,
        show cut r f+(r-1)*(1-cut r f) = r-1-(r-2)*cut r f by ring,← hvol]
    · intro t htb
      rw [ite_eq_left h,show tapered (r-1) (cut r f) t = Taper.metal (r-1) b t by
        exact ite_eq_left htb.2.le]
      exact ⟨(ht t htb).2,rfl⟩
  · obtain ⟨hb,hb',_,hm,_⟩ := high_fraction hr (le_of_not_gt h) hf'
    let b := cap r f
    refine ⟨b,b,hb,hb',le_rfl,line (1-critical r) b,by unfold line; fun_prop,?_,?_⟩
    · dsimp [line,b]
      linarith only [hm]
    · intro t ht
      rw [ite_eq_right h,show layer (cap r f) (critical r) t = critical r by
        exact ite_eq_left ht.2.le]
      unfold line
      constructor
      · convert ((hasDerivAt_id' t).const_sub b).const_mul (1-critical r) using 1
        ring
      · unfold critical
        field_simp
        ring

theorem universal_floor {r f : ℝ} {a : ℝ → ℝ} (hr : 2 < r) (hf : 0 < f)
    (hc : f < critical r) (ha : Admissible f a) :
    r/(r-1)^2 * ((3-4*eff r f)/(12*eff r f)) ≤ J (r-1) a := by
  let c := 1/(2*eff r f)
  have hr0 : 0 < r := by linarith
  have hd : 0 < r-1 := by linarith
  have he : 0 < eff r f := by unfold eff; positivity
  have hc' : 1 < c := by
    apply (lt_div_iff₀ (by positivity : 0 < 2*eff r f)).mpr
    have hf' := (lt_div_iff₀ (by positivity : 0 < 2*(r-1))).mp hc
    unfold eff
    field_simp
    nlinarith
  have cal : Calibration (r-1) (line (1/(r-1)) c)
      (price (1/(r-1)) c 0) (work (1/(r-1)) c 0) := by
    constructor
    · apply ContDiffOn.absolutelyContinuousOnInterval
      unfold price
      fun_prop
    · apply ContDiffOn.absolutelyContinuousOnInterval
      unfold work
      fun_prop
    filter_upwards with t ht
    refine ⟨price_deriv ..,work_deriv ..,
      mul_nonneg (by positivity) (sub_nonneg.mpr (ht.2.trans hc').le),?_⟩
    apply le_of_eq
    unfold price line
    field_simp
    ring
  apply le_trans _ (calibration_bound hd cal ha).1
  apply le_of_eq
  dsimp [work,price,c,eff]
  field_simp
  ring

end Melting.Slice
