-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions
public import Melting.TrialWeak
public import Melting.TrialCap

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Trial

variable {d V ℓ : ℝ} {a : ℝ → ℝ} {D : ℝ → ℝ → Field → ℝ}

theorem Profile.vertical_slice (h : Profile d a V) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    (∫ x, vertical d a (x,z) ∂axis) = tail a z := by
  refine (axis_ftc (stream_ac_x d a z) ?_).trans ?_
  · exact (stream_deriv_x d a z).mono fun _ hx ↦ hx.1
  · simp [(h.stream_ends hz).1, (h.stream_ends hz).2.1]

theorem Profile.metal_slice (h : Profile d a V) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    (∫ x, metal a (x,z) ∂axis) = a z := by
  have hi : AbsolutelyContinuousOnInterval (fun x : ℝ ↦ x) 0 1 :=
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
  refine (axis_ftc (hi.sub (pcm_ac_x a z)) ?_).trans ?_
  · filter_upwards [stream_deriv_x d a z] with x hx
    simpa only [sub_sub_cancel] using (hasDerivAt_id' x).sub hx.2
  · simp [(h.stream_ends hz).2.2.1, (h.stream_ends hz).2.2.2]

theorem Profile.mass (h : Profile d a V) :
    (∫ p, metal a p ∂square) = ∫ z in (0:ℝ)..1, a z := by
  have hi : Integrable (metal a) square := by
    refine Integrable.of_bound h.binary.1.aestronglyMeasurable 1 ?_
    filter_upwards with p
    rcases h.binary.2 p with hp | hp <;> simp [hp]
  rw [integral_prod_symm _ hi, ← axis_integral]
  exact integral_congr_ae (axis_mem.mono fun _ hz ↦ h.metal_slice hz)

theorem Profile.vertical_energy (h : Profile d a V) :
    (∫ p, vertical d a p ^ 2 / conductivity d (metal a) p ∂square) = sliceCost d a := by
  rw [integral_prod_symm _ h.vertical_energy_int, sliceCost, ← axis_integral]
  apply integral_congr_ae
  filter_upwards [axis_mem, h.slices] with z hz hs
  rw [axis_integral]
  refine Eq.trans (b := ∫ x in (0:ℝ)..1, conductivity d (metal a) (x,z) * q d a z ^ 2) ?_ ?_
  · apply intervalIntegral.integral_congr
    intro x _
    have hk := zero_lt_one.trans_le (h.elliptic (x,z)).1
    simp only [vertical, mul_pow]
    field_simp
  · rw [hs.2.1, ← h.balance hz, mul_pow]
    have hk := zero_lt_one.trans_le (h.denom hz)
    field_simp

theorem Profile.lateral_energy (h : Profile d a V) :
    lateralCost d a ∈ Icc 0 (errorBound d V) := by
  constructor
  · exact integral_nonneg fun p ↦ div_nonneg (sq_nonneg _) (zero_le_one.trans (h.elliptic p).1)
  · refine (integral_mono_ae h.lateral_energy_int (integrable_const _) h.transverse_bound).trans ?_
    rw [integral_prod _ (integrable_const _), axis_integral]
    simp [intervalIntegral.integral_const]

theorem Profile.energy_integrable (h : Profile d a V) (ℓ : ℝ) :
    Integrable (fun p ↦ (horizontal ℓ d a p ^ 2 + vertical d a p ^ 2) /
      conductivity d (metal a) p) square := by
  apply (h.vertical_energy_int.add (h.lateral_energy_int.const_mul (ℓ ^ 2))).congr
  filter_upwards with p
  simp only [Pi.add_apply, horizontal, mul_pow, add_div]
  ring

/-- Exact split, with a single nonnegative correction independent of the pitch. -/
theorem Profile.energy_eq (h : Profile d a V) (ℓ : ℝ) :
    energy d (metal a) (horizontal ℓ d a) (vertical d a) =
      sliceCost d a + ℓ ^ 2 * lateralCost d a := by
  rw [← h.vertical_energy, lateralCost, ← integral_const_mul,
    ← integral_add h.vertical_energy_int (h.lateral_energy_int.const_mul (ℓ ^ 2))]
  apply integral_congr_ae
  filter_upwards with p
  simp only [horizontal, mul_pow, add_div]
  ring

theorem Profile.energy_le (h : Profile d a V) (ℓ : ℝ) :
    energy d (metal a) (horizontal ℓ d a) (vertical d a) ≤
      sliceCost d a + errorBound d V * ℓ ^ 2 := by
  rw [h.energy_eq, mul_comm (errorBound d V)]
  exact add_le_add_right (mul_le_mul_of_nonneg_left h.lateral_energy.2 (sq_nonneg ℓ)) _

theorem Profile.energy_tendsto (h : Profile d a V) :
    Tendsto (fun ℓ ↦ energy d (metal a) (horizontal ℓ d a) (vertical d a))
      (𝓝 0) (𝓝 (sliceCost d a)) := by
  simp_rw [h.energy_eq]
  have hc : Continuous (fun ℓ : ℝ ↦ sliceCost d a + ℓ ^ 2 * lateralCost d a) := by fun_prop
  simpa using hc.tendsto 0

/-- A single half-cell certificate before applying the outside principle. -/
theorem Profile.trial (h : Profile d a V) (hw : 0 < ℓ) :
    Binary (metal a) ∧ (∫ p, metal a p ∂square) = (∫ z in (0:ℝ)..1, a z) ∧
    Admissible ℓ (metal a) (horizontal ℓ d a) (vertical d a) ∧
    energy d (metal a) (horizontal ℓ d a) (vertical d a) =
      sliceCost d a + ℓ ^ 2 * lateralCost d a ∧
    lateralCost d a ∈ Icc 0 (errorBound d V) :=
  ⟨h.binary, h.mass, h.admissible hw, h.energy_eq ℓ, h.lateral_energy⟩

theorem Profile.quadratic_recovery (h : Profile d a V) (ht : Thomson D) (hw : 0 < ℓ) :
    D ℓ d (metal a) ≤ sliceCost d a + errorBound d V * ℓ ^ 2 :=
  (ht _ _ _ _ _ hw h.pos h.binary (h.admissible hw)).trans (h.energy_le ℓ)

/-- The full pitch is twice the half width. -/
theorem Profile.pitch_recovery (h : Profile d a V) (ht : Thomson D) {w : ℝ} (hw : 0 < w) :
    D (w/2) d (metal a) ≤ sliceCost d a + (errorBound d V / 4) * w ^ 2 := by
  refine (h.quadratic_recovery ht (half_pos hw)).trans ?_
  exact le_of_eq (by ring)

/-- An explicit capped trial with strictly positive quadratic coefficient
for s > 0. This includes the complete area and energy integrals. -/
theorem capped_trial {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hw : 0 < ℓ) :
    Binary (metal (capped s)) ∧
    (∫ p, metal (capped s) p ∂square) = 1 - 3*s/4 ∧
    Admissible ℓ (metal (capped s)) (horizontal ℓ 2 (capped s)) (vertical 2 (capped s)) ∧
    energy 2 (metal (capped s)) (horizontal ℓ 2 (capped s)) (vertical 2 (capped s)) =
      s^3 / 8 + (5*s/128) * ℓ^2 := by
  have h := capped_profile s
  refine ⟨h.binary, h.mass.trans (capped_mass hs), h.admissible hw, ?_⟩
  rw [h.energy_eq, capped_slice_cost hs, capped_lateral_cost hs, mul_comm (ℓ^2)]

theorem capped_recovery {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : Thomson D) (hw : 0 < ℓ) :
    D ℓ 2 (metal (capped s)) ≤ s^3 / 8 + (5*s/128) * ℓ^2 := by
  obtain ⟨hb, _, ha, he⟩ := capped_trial hs hw
  exact (ht _ _ _ _ _ hw (by norm_num) hb ha).trans_eq he

end Melting.Trial
