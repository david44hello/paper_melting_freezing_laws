-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions
public import Melting.TrialIntegrable

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Trial

variable {d V ℓ : ℝ} {a : ℝ → ℝ} {ψ : Field}

private theorem chain_x (h : ContDiff ℝ 1 ψ) (x z : ℝ) :
    HasDerivAt (fun t ↦ ψ (t,z)) (X ψ (x,z)) x :=
  ((h.differentiable one_ne_zero (x,z)).hasFDerivAt).comp_hasDerivAt_of_eq x
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x z)) rfl

private theorem chain_z (h : ContDiff ℝ 1 ψ) (x z : ℝ) :
    HasDerivAt (fun t ↦ ψ (x,t)) (Z ψ (x,z)) z :=
  ((h.differentiable one_ne_zero (x,z)).hasFDerivAt).comp_hasDerivAt_of_eq z
    ((hasDerivAt_const z x).prodMk (hasDerivAt_id' z)) rfl

private theorem test_x_ac (h : ContDiff ℝ 1 ψ) (z : ℝ) :
    AbsolutelyContinuousOnInterval (fun x ↦ ψ (x,z)) 0 1 := by
  have hc : ContDiff ℝ 1 (fun x ↦ ψ (x,z)) := h.comp (contDiff_id.prodMk contDiff_const)
  exact hc.contDiffOn.absolutelyContinuousOnInterval

private theorem test_z_ac (h : ContDiff ℝ 1 ψ) (x : ℝ) :
    AbsolutelyContinuousOnInterval (fun z ↦ ψ (x,z)) 0 1 := by
  have hc : ContDiff ℝ 1 (fun z ↦ ψ (x,z)) := h.comp (contDiff_const.prodMk contDiff_id)
  exact hc.contDiffOn.absolutelyContinuousOnInterval

private theorem diff_X (h : ContDiff ℝ 2 ψ) : ContDiff ℝ 1 (X ψ) :=
  (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private theorem diff_Z (h : ContDiff ℝ 2 ψ) : ContDiff ℝ 1 (Z ψ) :=
  (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private theorem chain_zx (h : ContDiff ℝ 2 ψ) (x z : ℝ) :
    HasDerivAt (fun t ↦ X ψ (x,t)) (X (Z ψ) (x,z)) z := by
  have hd : ContDiff ℝ 1 (fderiv ℝ ψ) := h.fderiv_right (by norm_num)
  have ht := (hd.differentiable one_ne_zero (x,z)).hasFDerivAt
  have hu := (ht.comp_hasDerivAt_of_eq x
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x z)) rfl).clm_apply
      (hasDerivAt_const x ((0,1) : ℝ × ℝ))
  have hv := (ht.comp_hasDerivAt_of_eq z
    ((hasDerivAt_const z x).prodMk (hasDerivAt_id' z)) rfl).clm_apply
      (hasDerivAt_const z ((1,0) : ℝ × ℝ))
  rw [((chain_x (diff_Z h) x z).unique hu)]
  have he := (h.contDiffAt (x := (x,z))).isSymmSndFDerivAt (by simp) (1,0) (0,1)
  simpa only [X, Function.comp_apply, map_zero, add_zero, he] using hv

private theorem cross_continuous (h : ContDiff ℝ 2 ψ) : Continuous (X (Z ψ)) :=
  ((diff_Z h).continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem bottom_x (h : ContDiff ℝ 2 ψ) (h0 : ∀ x ∈ Icc (0:ℝ) 1, ψ (x,0) = 0)
    {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : X ψ (x,0) = 0 := by
  apply (chain_x (h.of_le (by norm_num)) x 0).unique
  apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
  exact h0 t (Ioo_subset_Icc_self ht)

/-- Fundamental theorem for a chosen a.e. representative of the derivative. -/
theorem axis_ftc {f g : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 1)
    (hg : ∀ᵐ x ∂axis, HasDerivAt f (g x) x) :
    (∫ x, g x ∂axis) = f 1 - f 0 := by
  rw [← hf.integral_deriv_eq_sub, ← axis_integral]
  exact integral_congr_ae (hg.mono fun _ h ↦ h.deriv.symm)

/-- Integrate the x derivative of F ψ_z - P ψ. The sole surviving edge
is the derivative of M ψ along the right-hand boundary. -/
private theorem ibp_x (h : Profile d a V) (hc : ContDiff ℝ 2 ψ)
    (h0 : ∀ x ∈ Icc (0:ℝ) 1, ψ (x,0) = 0) :
    (∫ p, vertical d a p * Z ψ p ∂square) + (∫ p, stream d a p * X (Z ψ) p ∂square) -
      ((∫ p, (1 - metal a p) * ψ p ∂square) + (∫ p, pcm a p * X ψ p ∂square)) = 0 := by
  have hc' : ContDiff ℝ 1 ψ := hc.of_le (by norm_num)
  have hv := int_mul_test (h.vertical_L2.integrable (by norm_num)) (diff_Z hc).continuous
  have hf := int_mul_test h.stream_int (cross_continuous hc)
  have hs := int_mul_test (h.source_L2.integrable (by norm_num)) hc.continuous
  have hp := int_mul_test h.pcm_int (diff_X hc).continuous
  rw [← integral_add' hv hf, ← integral_add' hs hp, ← integral_sub' (hv.add hf) (hs.add hp),
    integral_prod_symm _ ((hv.add hf).sub (hs.add hp))]
  have hr : (∫ z, ((a z - 1) * ψ (1,z) + tail a z * Z ψ (1,z)) ∂axis) = 0 := by
    have hrac := h.tail_ac.fun_mul (test_z_ac hc' 1)
    refine (axis_ftc hrac ?_).trans ?_
    · filter_upwards [h.tail_deriv] with z hz
      exact hz.mul (chain_z hc' 1 z)
    · simp [tail, h0 1 (by simp)]
  rw [← hr]
  apply integral_congr_ae
  filter_upwards [axis_mem] with z hz
  simp only [Pi.sub_apply, Pi.add_apply]
  have hac := ((stream_ac_x d a z).fun_mul (test_x_ac (diff_Z hc) z)).sub
    ((pcm_ac_x a z).fun_mul (test_x_ac hc' z))
  refine (axis_ftc hac ?_).trans ?_
  · filter_upwards [stream_deriv_x d a z] with x hx
    exact (hx.1.mul (chain_x (diff_Z hc) x z)).sub (hx.2.mul (chain_x hc' x z))
  · obtain ⟨h1,h2,h3,h4⟩ := h.stream_ends hz
    simp only [Pi.sub_apply, h1, h2, h3, h4]
    ring

/-- Integrate the z derivative of F ψ_x. The top stream vanishes and
the tangential derivative of the test vanishes at the driven face. -/
private theorem ibp_z (h : Profile d a V) (hc : ContDiff ℝ 2 ψ)
    (h0 : ∀ x ∈ Icc (0:ℝ) 1, ψ (x,0) = 0) :
    (∫ p, stream d a p * X (Z ψ) p ∂square) -
      ((∫ p, transverse d a p * X ψ p ∂square) + (∫ p, pcm a p * X ψ p ∂square)) = 0 := by
  have hf := int_mul_test h.stream_int (cross_continuous hc)
  have hl := int_mul_test (h.transverse_L2.integrable (by norm_num)) (diff_X hc).continuous
  have hp := int_mul_test h.pcm_int (diff_X hc).continuous
  rw [← integral_add' hl hp, ← integral_sub' hf (hl.add hp), integral_prod _ (hf.sub (hl.add hp))]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [axis_interior, h.stream_deriv_z] with x hx hd
  simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
  have hac := (h.stream_ac_z x).fun_mul (test_z_ac (diff_X hc) x)
  refine (axis_ftc hac ?_).trans ?_
  · filter_upwards [hd] with z hz
    convert hz.mul (chain_zx hc x z) using 1
    ring
  · simp [(top_flux d a x).1, bottom_x hc h0 hx]

theorem Profile.weak (h : Profile d a V) (hc : ContDiff ℝ 2 ψ)
    (h0 : ∀ x ∈ Icc (0:ℝ) 1, ψ (x,0) = 0) :
    (∫ p, transverse d a p * X ψ p + vertical d a p * Z ψ p ∂square) =
      ∫ p, (1 - metal a p) * ψ p ∂square := by
  have hl := int_mul_test (h.transverse_L2.integrable (by norm_num)) (diff_X hc).continuous
  have hv := int_mul_test (h.vertical_L2.integrable (by norm_num)) (diff_Z hc).continuous
  rw [integral_add hl hv]
  linarith only [ibp_x h hc h0, ibp_z h hc h0]

theorem Profile.admissible (h : Profile d a V) (hw : 0 < ℓ) :
    Admissible ℓ (metal a) (horizontal ℓ d a) (vertical d a) := by
  refine ⟨h.transverse_L2.const_mul ℓ, h.vertical_L2, ?_⟩
  intro ψ hc h0
  simp only [horizontal, mul_div_cancel_left₀ _ hw.ne']
  exact h.weak hc h0

end Melting.Trial
