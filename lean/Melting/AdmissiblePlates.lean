-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Diagram
public import Melting.RegularPiece
public import Melting.TrialDefs

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Slice
open VolumeCost

open Profiles

theorem layer_profile {d f a b : ℝ} (hd : 0 < d) (hb : 0 < b) (hb' : b ≤ 1)
    (ha : a ∈ Icc (0:ℝ) 1) (hu : Admissible f (layer b a)) :
    ∃ V, 0 ≤ V ∧ Trial.Profile d (layer b a) V := by
  obtain ⟨V,hV,hreg⟩ := RegularPiece.regular hb hb' (fun _ => a) 1 contDiffOn_const
  refine ⟨V,hV,hd,?_,?_,hreg,?_⟩
  · unfold layer join
    exact Measurable.ite measurableSet_Iic measurable_const measurable_const
  · intro z _
    unfold layer join
    split
    · exact ha
    · exact ⟨zero_le_one,le_rfl⟩
  have hac := (flow_facts hd hu.1 hu.2.1 hu.2.2).1
  apply (hac.const_mul (1/(1+d*a))).congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  change 1/(1+d*a)*flow (layer b a) t = flow (layer b a) t / (1+d*layer b a t)
  by_cases htb : t ≤ b
  · rw [show layer b a t = a from ite_eq_left htb]
    ring
  · have hz : flow (layer b a) t = 0 := by
      calc
        _ = ∫ _z in t..1, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le ht.2]
          intro z hz
          have hn : ¬ z ≤ b := fun h => htb (hz.1.trans h)
          simp [layer,join,hn]
        _ = 0 := by simp
    simp [hz]

theorem taper_profile {d f b : ℝ} (hd : 1 < d) (hb : 0 < b) (hb' : b < 1)
    (hu : Admissible f (tapered d b)) :
    ∃ V, 0 ≤ V ∧ Trial.Profile d (tapered d b) V := by
  have hd0 : 0 < d := by linarith
  have hs : 0 < d*(1-b) := mul_pos hd0 (sub_pos.mpr hb')
  have hden : ∀ z ∈ Icc (0:ℝ) b, b + d*(1-b)-z ≠ 0 := by
    intro z hz
    linarith [hz.2]
  have hdiff : ContDiffOn ℝ 1 (Taper.metal d b) (Icc 0 b) := by
    unfold Taper.metal
    fun_prop (disch := first | exact hd0.ne' | exact hden | positivity | solve_by_elim)
  have hem : ∀ z ∈ Icc (0:ℝ) b, Taper.metal d b z ∈ Icc (0:ℝ) 1 := by
    have hcl := hdiff.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_Icc (a := (0:ℝ)) (b := 1))
    have hsub : Ioo (0:ℝ) b ⊆ Icc 0 b ∩ (Taper.metal d b) ⁻¹' Icc 0 1 := by
      intro z hz
      exact ⟨Ioo_subset_Icc_self hz, Ioo_subset_Icc_self
        (((Taper.taper hd hb hb').2.2.2 z hz).1)⟩
    have h := closure_minimal hsub hcl
    rw [closure_Ioo hb.ne] at h
    exact fun _ hz => (h hz).2
  obtain ⟨V,hV,hreg⟩ := RegularPiece.regular hb hb'.le (Taper.metal d b) 0 hdiff
  refine ⟨V,hV,hd0,?_,?_,hreg,?_⟩
  · unfold tapered join Taper.metal
    apply Measurable.ite measurableSet_Iic _ measurable_const
    fun_prop
  · intro z hz
    unfold tapered join
    split
    next h => exact hem z ⟨hz.1,h⟩
    next => exact ⟨le_rfl,zero_le_one⟩
  have hpos : ∀ z ∈ Icc (0:ℝ) b, 1+d*Taper.metal d b z ≠ 0 := by
    intro z hz
    have h := (hem z hz).1
    positivity
  have hinv : AbsolutelyContinuousOnInterval
      (join b (fun z => 1/(1+d*Taper.metal d b z)) (fun _ => 1)) 0 1 := by
    apply AreaPrimitive.join_ac hb.le hb'.le _ contDiffOn_const
    · simp [Taper.metal,hs.ne']
    · exact contDiffOn_const.div
        (contDiffOn_const.add (contDiffOn_const.mul hdiff)) hpos
  have hac := (flow_facts hd0 hu.1 hu.2.1 hu.2.2).1
  apply (hac.fun_mul hinv).congr
  intro t _
  change flow (tapered d b) t * join _ _ _ t =
    flow (tapered d b) t / (1+d*tapered d b t)
  by_cases ht : t ≤ b <;> simp [tapered, join, ht, div_eq_mul_inv]

theorem optimal_plate {r f : ℝ} (hr : 1 < r) (hf : 0 ≤ f) (hf' : f < 1) :
    ∃ V, 0 ≤ V ∧ Trial.Profile (r-1) (profile r f) V := by
  have had := (diagram hr hf hf').1
  unfold profile at had ⊢
  split at had
  next h =>
    rw [ite_eq_left h]
    exact layer_profile (sub_pos.mpr hr) (sub_pos.mpr hf') (by linarith) ⟨le_rfl,zero_le_one⟩ had
  next h =>
    rw [ite_eq_right h]
    have hr' : 2 < r := lt_of_not_ge fun hr2 => h (Or.inl hr2)
    have hf0 : 0 < f := lt_of_le_of_ne hf (fun he => h (Or.inr he.symm))
    split at had
    next hc =>
      rw [ite_eq_left hc]
      obtain ⟨hl,hrb,_⟩ := low_fraction hr' hf0 hc
      exact taper_profile (by linarith) hl hrb had
    next hc =>
      rw [ite_eq_right hc]
      obtain ⟨hl,hrb,_⟩ := high_fraction hr' (le_of_not_gt hc) hf'
      have hcrit : 0 < critical r := div_pos (by linarith) (by linarith)
      exact layer_profile (by linarith) hl hrb ⟨hcrit.le,(le_of_not_gt hc).trans hf'.le⟩ had

end Melting.Slice
