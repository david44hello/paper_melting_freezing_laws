-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.FlowMean

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
private theorem integrable_binary {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsFiniteMeasure ν] {f : α → ℝ}
    (hf : Measurable f) (hb : ∀ a, f a = 0 ∨ f a = 1) :
    Integrable f ν := by
  refine (integrable_const (μ := ν) (1 : ℝ)).mono hf.aestronglyMeasurable ?_
  filter_upwards with a
  rcases hb a with ha | ha <;> simp [ha]

theorem slice_admissible (u : X → ℝ → ℝ) (hm : Measurable (Function.uncurry u))
    (hb : ∀ x t, u x t = 0 ∨ u x t = 1) :
    IntervalIntegrable (slice μ u) volume 0 1 ∧
    (∀ t, slice μ u t ∈ Icc (0:ℝ) 1) ∧
    (∫ t in (0:ℝ)..1, slice μ u t) = fraction μ u ∧
    ∀ x, IntervalIntegrable (u x) volume 0 1 := by
  let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    simp [ν, Real.volume_Ioc]
  have hprod : Integrable (Function.uncurry u) (μ.prod ν) :=
    integrable_binary (μ.prod ν) hm (fun p => hb p.1 p.2)
  have hcol (t : ℝ) : Integrable (fun x => u x t) μ := by
    refine integrable_binary μ ?_ (fun x => hb x t)
    have h : Measurable (fun x : X => (x, t)) := by fun_prop
    exact hm.comp h
  have hs : Integrable (slice μ u) ν := hprod.integral_prod_right
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact hs
  · intro t
    unfold slice
    constructor
    · apply integral_nonneg
      intro x
      rcases hb x t with h | h <;> simp [h]
    · calc
        (∫ x, u x t ∂μ) ≤ ∫ _x : X, (1 : ℝ) ∂μ := by
          apply integral_mono (hcol t) (integrable_const (1 : ℝ))
          intro x
          rcases hb x t with h | h <;> simp [h]
        _ = 1 := by simp
  · rw [intervalIntegral.integral_of_le zero_le_one]
    exact (integral_prod_symm (Function.uncurry u) hprod).symm
  · intro x
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have h : Measurable (fun t : ℝ => (x, t)) := by fun_prop
    have hx : Measurable (u x) := hm.comp h
    exact integrable_binary ν hx (hb x)

end Melting.FlowMean
