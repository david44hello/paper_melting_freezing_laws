-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions
public import Melting.TrialBase

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Trial

variable {d V ℓ : ℝ} {a : ℝ → ℝ}

theorem Profile.conductivity_meas (h : Profile d a V) :
    Measurable (conductivity d (metal a)) :=
  measurable_const.add (measurable_const.mul h.binary.1)

theorem Profile.transverse_meas (h : Profile d a V) :
    Measurable (transverse d a) := by
  have ha := h.meas
  have hq := h.q_meas
  have hv := measurable_deriv a
  have hs := measurable_deriv (q d a)
  unfold transverse Flux.lateral
  apply Measurable.ite (measurableSet_lt measurable_fst (ha.comp measurable_snd)) <;> fun_prop

theorem Profile.transverse_bound (h : Profile d a V) :
    ∀ᵐ p ∂square, transverse d a p ^ 2 / conductivity d (metal a) p ≤ errorBound d V := by
  filter_upwards [square_fst axis_mem, square_snd h.slices] with p hx hs
  exact hs.2.2 _ hx

theorem Profile.transverse_L2 (h : Profile d a V) : MemLp (transverse d a) 2 square := by
  rw [memLp_two_iff_integrable_sq h.transverse_meas.aestronglyMeasurable]
  refine Integrable.of_bound (h.transverse_meas.pow_const 2).aestronglyMeasurable
    (errorBound d V * (1+d)) ?_
  filter_upwards [h.transverse_bound] with p hp
  have hk := h.elliptic p
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact ((div_le_iff₀ (zero_lt_one.trans_le hk.1)).mp hp).trans
    (mul_le_mul_of_nonneg_left hk.2 (sq_nonneg _))

theorem Profile.vertical_L2 (h : Profile d a V) : MemLp (vertical d a) 2 square := by
  have hm : Measurable (vertical d a) := h.conductivity_meas.mul (h.q_meas.comp measurable_snd)
  refine MemLp.of_bound hm.aestronglyMeasurable (1+d) ?_
  filter_upwards [square_snd axis_mem] with p hz
  have hk := h.elliptic p
  have hq := h.q_range hz
  have hk0 := zero_le_one.trans hk.1
  rw [Real.norm_eq_abs, vertical, abs_of_nonneg (mul_nonneg hk0 hq.1)]
  exact (mul_le_of_le_one_right hk0 hq.2).trans hk.2

theorem Profile.source_L2 (h : Profile d a V) : MemLp (fun p ↦ 1 - metal a p) 2 square := by
  refine MemLp.of_bound (measurable_const.sub h.binary.1).aestronglyMeasurable 1 ?_
  filter_upwards with p
  rcases h.binary.2 p with hp | hp <;> simp [hp]

theorem Profile.stream_int (h : Profile d a V) : Integrable (stream d a) square := by
  have hm : Measurable (stream d a) := (h.q_meas.comp measurable_snd).mul
    (measurable_fst.add (measurable_const.mul (measurable_fst.min (h.meas.comp measurable_snd))))
  refine Integrable.of_bound hm.aestronglyMeasurable (1+d) ?_
  filter_upwards [square_fst axis_mem, square_snd axis_mem] with p hx hz
  have hq := h.q_range hz
  have h0 := add_nonneg hx.1 (mul_nonneg h.pos.le (le_min hx.1 (h.range _ hz).1))
  rw [Real.norm_eq_abs, stream, abs_of_nonneg (mul_nonneg hq.1 h0)]
  exact (mul_le_of_le_one_left h0 hq.2).trans (add_le_add hx.2
    (mul_le_of_le_one_right h.pos.le ((min_le_left _ _).trans hx.2)))

theorem Profile.pcm_int (h : Profile d a V) : Integrable (pcm a) square := by
  have hm : Measurable (pcm a) :=
    measurable_fst.sub (measurable_fst.min (h.meas.comp measurable_snd))
  refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards [square_fst axis_mem, square_snd axis_mem] with p hx hz
  rw [Real.norm_eq_abs, pcm, abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
  exact (sub_le_self _ (le_min hx.1 (h.range _ hz).1)).trans hx.2

theorem int_mul_test {f ψ : Field} (hf : Integrable f square) (hc : Continuous ψ) :
    Integrable (fun p ↦ f p * ψ p) square := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)) hc.continuousOn
  apply hf.mul_bdd (c := C) hc.aestronglyMeasurable
  filter_upwards [square_fst axis_mem, square_snd axis_mem] with p hx hz
  exact hC p ⟨hx,hz⟩

theorem Profile.vertical_energy_int (h : Profile d a V) :
    Integrable (fun p ↦ vertical d a p ^ 2 / conductivity d (metal a) p) square := by
  have hv := h.vertical_L2
  have hvmeas : Measurable (vertical d a) := h.conductivity_meas.mul (h.q_meas.comp measurable_snd)
  have hm := hv.aestronglyMeasurable
  refine ((memLp_two_iff_integrable_sq hm).mp hv).mono'
    ((hvmeas.pow_const 2).div h.conductivity_meas).aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (zero_le_one.trans (h.elliptic p).1))]
  exact div_le_self (sq_nonneg _) (h.elliptic p).1

theorem Profile.lateral_energy_int (h : Profile d a V) :
    Integrable (fun p ↦ transverse d a p ^ 2 / conductivity d (metal a) p) square := by
  refine Integrable.of_bound ((h.transverse_meas.pow_const 2).div
    h.conductivity_meas).aestronglyMeasurable (errorBound d V) ?_
  filter_upwards [h.transverse_bound] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (zero_le_one.trans (h.elliptic p).1))]
  exact hp

end Melting.Trial
