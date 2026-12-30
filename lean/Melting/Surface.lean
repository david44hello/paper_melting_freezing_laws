-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Surface

def mass (u : Plane → ℝ → ℝ) (s : Plane) := ∫ z, u s z ∂(volume.restrict (Ioc (0:ℝ) 1))
theorem normalize {A : Set Plane} (ha : IsOpen A) (hb : Bornology.IsBounded A) (hn : A.Nonempty) :
    IsProbabilityMeasure (area A) ∧
    ∀ u : Plane → ℝ → ℝ, Measurable (Function.uncurry u) → (∀ x z, u x z = 0 ∨ u x z = 1) →
      IntegrableOn (mass u) A ∧
      (∫ p, u p.1 p.2 ∂((area A).prod (volume.restrict (Ioc (0:ℝ) 1)))) =
        (∫ s in A, mass u s) / volume.real A := by
  have hpos : volume A ≠ 0 := (ha.measure_pos volume hn).ne'
  have hfin : volume A < ⊤ := by
    calc
      volume A ≤ volume (closure A) := measure_mono subset_closure
      _ < ⊤ := hb.isCompact_closure.measure_lt_top
  have hprob : IsProbabilityMeasure (area A) := by
    constructor
    simp only [area, smul_apply, Measure.restrict_apply_univ,
      smul_eq_mul, ENNReal.inv_mul_cancel hpos hfin.ne]
  refine ⟨hprob, ?_⟩
  intro u hu hu01
  let _ : IsProbabilityMeasure (area A) := hprob
  let _ : IsFiniteMeasure (volume.restrict A) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact hfin
  let _ : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := by
    constructor
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hi (μ : Measure Plane) [IsFiniteMeasure μ] :
      Integrable (Function.uncurry u)
        (μ.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    refine (integrable_const
      (μ := μ.prod (volume.restrict (Ioc (0 : ℝ) 1))) (1 : ℝ)).mono'
      hu.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun p => ?_
    change ‖u p.1 p.2‖ ≤ (1 : ℝ)
    rcases hu01 p.1 p.2 with h | h <;> simp [h]
  constructor
  · exact (hi (volume.restrict A)).integral_prod_left
  · calc
      _ = ∫ s, mass u s ∂(area A) :=
        integral_prod (Function.uncurry u) (hi (area A))
      _ = (∫ s in A, mass u s) / volume.real A := by
        rw [area, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
          div_eq_mul_inv]
        exact mul_comm _ _

end Melting.Surface
