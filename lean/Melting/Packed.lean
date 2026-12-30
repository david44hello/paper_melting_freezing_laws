-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions
public import Melting.Architecture

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Slice
open VolumeCost

open FlowMean
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X]

variable {μ : Measure X} [IsProbabilityMeasure μ] {d f r : ℝ}
    {D : Design X → ℝ}

theorem flat_slice (μ : Measure X) [IsProbabilityMeasure μ] (f : ℝ) :
    slices μ (packed X f) = layer (1-f) 0 := by
  funext t
  simp [slices,slice,packed]

theorem flat_value (hd : 0 < d) (hf : 0 ≤ f) (hf' : f < 1)
    (hD : Realized μ d D) :
    fractionOf μ (packed X f) = f ∧ D (packed X f) = (1-f)^3/3 := by
  have hz : Optimum 1 f ((1-f)^3/3) (layer (1-f) 0) := by
    simpa [value,profile,show (2:ℝ)-1 = 1 by norm_num] using
      (diagram (by norm_num : (1:ℝ)<2) hf hf')
  have hfrac := (design_admissible μ (packed X f)).2.2
  rw [flat_slice] at hfrac
  refine ⟨hfrac.symm.trans hz.1.2.2,?_⟩
  obtain ⟨V,ng,ip,U,⟨A⟩,hU⟩ := hD (packed X f)
  obtain ⟨hg,hcost⟩ := floor_identity hd A
  have he : U = A.lift (slopeOf μ d (packed X f)) := by
    apply ext_inner_right ℝ
    intro ψ
    rw [A.weak,A.vertical _ hg]
    have hc : column (packed X f) = verticalFlux d (packed X f) (slopeOf μ d (packed X f)) := by
      funext s t
      unfold verticalFlux slopeOf Slab.slope column
      rw [flat_slice]
      have ht : 0 ≤ layer (1-f) 0 t := by unfold layer join; split <;> norm_num
      exact (mul_div_cancel₀ _ (by positivity : 1 + d*layer (1-f) 0 t ≠ 0)).symm
    rw [hc]
  have hs : ‖U - A.lift (slopeOf μ d (packed X f))‖ = 0 := norm_eq_zero.mpr (sub_eq_zero.mpr he)
  rw [hU,hcost,hs,flat_slice,zero_pow (by decide : 2 ≠ 0),add_zero,← hz.2.1]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  by_cases h : t ≤ 1-f
  · simp [density,show layer (1-f) 0 t = 0 from ite_eq_left h]
  have h0 : flow (layer (1-f) 0) t = 0 := by
    calc
      _ = ∫ _z in t..1, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le ht.2]
        intro z hz
        simp [layer,join,show ¬z ≤ 1-f from fun hs => h (hz.1.trans hs)]
      _ = 0 := by simp
  simp [density,h0]

theorem binary_lower (hr : 1 < r) (hf : 0 ≤ f) (hf' : f < 1)
    (hD : Realized μ (r-1) D) (u : Design X) (hu : fractionOf μ u = f) :
    value r f ≤ D u := by
  obtain ⟨V,ng,ip,U,⟨A⟩,hU⟩ := hD u
  rw [hU]
  have had : Admissible f (slices μ u) := hu ▸ design_admissible μ u
  exact (((diagram hr hf hf').2.2 _ had).1).trans (slice_bound (sub_pos.mpr hr) A)

theorem binary_strict (hr : 2 < r) (hf : 0 < f) (hf' : f < 1)
    (hD : Realized μ (r-1) D) (u : Design X) (hu : fractionOf μ u = f) :
    value r f < D u := by
  obtain ⟨V,ng,ip,U,⟨A⟩,hU⟩ := hD u
  rw [hU]
  exact strict_binary hr hf hf' hu A

end Melting.Slice
