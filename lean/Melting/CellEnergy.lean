-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Trial
public import Melting.AdmissiblePlates
public import Melting.CellDual
public import Melting.CollarDual

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Slice
open VolumeCost

open Trial

def cellFunctional (d ℓ : ℝ) (u ψ : Trial.Field) :=
  2 * (∫ p, (1-u p) * ψ p ∂Trial.square) -
    ∫ p, conductivity d u p * ((X ψ p / ℓ)^2 + (Z ψ p)^2) ∂Trial.square

def collarFunctional (f : ℝ → ℝ) :=
  2*(∫ z in (0:ℝ)..1, f z) - ∫ z in (0:ℝ)..1, (deriv f z)^2

theorem cell_upper {d V ℓ : ℝ} {a : ℝ → ℝ} (h : Trial.Profile d a V) (hw : 0 < ℓ)
    (ψ : Trial.Field) (hc : ContDiff ℝ 2 ψ) (h0 : ∀ x ∈ Icc (0:ℝ) 1, ψ (x,0) = 0) :
    cellFunctional d ℓ (metal a) ψ ≤ J d a + errorBound d V * ℓ^2 := by
  let x := fun p => X ψ p / ℓ
  have cx : Continuous x :=
    ((hc.continuous_fderiv (by decide)).clm_apply continuous_const).div_const _
  have cz : Continuous (Z ψ) :=
    (hc.continuous_fderiv (by decide)).clm_apply continuous_const
  have hJ := h.transverse_L2.const_mul ℓ
  have hj : Integrable (horizontal ℓ d a) Trial.square := hJ.integrable (by norm_num)
  have hk := h.vertical_L2.integrable (by norm_num : (1:ENNReal) ≤ 2)
  have hi := (int_mul_test hj cx).add (int_mul_test hk cz)
  have hκ : Integrable (conductivity d (metal a)) Trial.square := by
    apply Integrable.of_bound h.conductivity_meas.aestronglyMeasurable (1+d)
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (h.elliptic p).1)]
    exact (h.elliptic p).2
  have he := int_mul_test hκ ((cx.pow 2).add (cz.pow 2))
  have ha := h.admissible hw
  have hall : Integrable (fun p => ((horizontal ℓ d a p)^2 + (vertical d a p)^2) /
      conductivity d (metal a) p) Trial.square := by
    refine ((h.lateral_energy_int.const_mul (ℓ^2)).add h.vertical_energy_int).congr ?_
    filter_upwards with p
    simp only [horizontal,Pi.add_apply,mul_pow]
    ring
  have hwk : (∫ p, horizontal ℓ d a p * x p + vertical d a p * Z ψ p ∂Trial.square) =
      ∫ p, (1-metal a p) * ψ p ∂Trial.square := by
    rw [← ha.2.2 ψ hc h0]
    apply integral_congr_ae
    filter_upwards with p
    unfold x
    ring
  refine le_trans ?_ (h.energy_le ℓ)
  exact CellDual.young_integral Trial.square (conductivity d (metal a)) (horizontal ℓ d a)
    (vertical d a) x (Z ψ) _ (Eventually.of_forall fun p => zero_lt_one.trans_le
    (h.elliptic p).1) hwk hi he hall

theorem pitch {r f : ℝ} (hr : 1 < r) (hf : 0 ≤ f) (hf' : f < 1)
    (D : ℝ → ℝ → Trial.Field → ℝ) (ht : Trial.Thomson D) :
    ∃ C : ℝ, 0 ≤ C ∧ Trial.Binary (metal (profile r f)) ∧
      (∫ p, metal (profile r f) p ∂Trial.square) = f ∧
      ∀ w : ℝ, 0 < w → D (w/2) (r-1) (metal (profile r f)) ≤ value r f + C*w^2 := by
  obtain ⟨V,_,h⟩ := optimal_plate hr hf hf'
  obtain ⟨ha,hv,_⟩ := diagram hr hf hf'
  refine ⟨errorBound (r-1) V/4, by unfold errorBound; positivity,
    h.binary,h.mass.trans ha.2.2,fun w hw => ?_⟩
  rw [← hv]
  exact h.pitch_recovery ht hw

end Melting.Slice
