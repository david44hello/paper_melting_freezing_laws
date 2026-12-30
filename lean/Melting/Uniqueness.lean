-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Uniqueness

private lemma ae_ne_point (c : ℝ) : ∀ᵐ t : ℝ, t ≠ c :=
  volume.ae_ne c

private lemma square_vanishes {F : ℝ → ℝ}
    (hF : AbsolutelyContinuousOnInterval F 0 1)
    (h0 : F 0 = 0) (h1 : F 1 = 0)
    (hpos : ∀ t, 0 ≤ F t)
    (hD : ∀ᵐ t : ℝ, t ∈ Icc (0 : ℝ) 1 →
      HasDerivAt F (deriv F t) t ∧ 0 ≤ deriv F t)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : F t = 0 := by
  have hFt := hF.mono (uIcc_subset_uIcc_left (Icc_subset_uIcc (Ioo_subset_Icc_self ht)))
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] deriv F := by
    filter_upwards [ae_restrict_of_ae hD, ae_restrict_mem measurableSet_Ioc] with s hs hmem
    exact (hs (Ioc_subset_Icc_self hmem)).2
  have hint := intervalIntegral.integral_mono_interval le_rfl ht.1.le ht.2.le
    hnonneg hF.intervalIntegrable_deriv
  rw [hFt.integral_deriv_eq_sub, hF.integral_deriv_eq_sub, h0, h1, sub_zero, sub_zero] at hint
  exact le_antisymm hint (hpos t)

theorem unique_profile {d : ℝ} (hd : 0 < d) {x y a b q : ℝ → ℝ}
    (hx : AbsolutelyContinuousOnInterval x 0 1)
    (hy : AbsolutelyContinuousOnInterval y 0 1)
    (h0 : x 0 = y 0) (h1 : x 1 = y 1)
    (he : ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 →
      HasDerivAt x (a t - 1) t ∧ HasDerivAt y (b t - 1) t ∧ 0 ≤ q t ∧
      x t = q t * (1 + d * a t) ∧ y t = q t * (1 + d * b t)) :
    ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 → a t = b t := by
  let f : ℝ → ℝ := fun t => x t - y t
  let F : ℝ → ℝ := fun t => f t * f t
  have hf : AbsolutelyContinuousOnInterval f 0 1 := hx.sub hy
  have hF : AbsolutelyContinuousOnInterval F 0 1 := hf.fun_mul hf
  have hF0 : F 0 = 0 := by simp [F, f, h0]
  have hF1 : F 1 = 0 := by simp [F, f, h1]
  have hpos : ∀ t, 0 ≤ F t := fun t => mul_self_nonneg (f t)
  have hD : ∀ᵐ t : ℝ, t ∈ Icc (0 : ℝ) 1 →
      HasDerivAt F (deriv F t) t ∧ 0 ≤ deriv F t := by
    filter_upwards [he, ae_ne_point 0, ae_ne_point 1]
      with t het ht0 ht1 hmem
    have ht : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hmem.1 ht0.symm, lt_of_le_of_ne hmem.2 ht1⟩
    obtain ⟨hxt, hyt, hqt, hxe, hye⟩ := het ht
    have hft : HasDerivAt f (a t - b t) t := by
      have hs : HasDerivAt f ((a t - 1) - (b t - 1)) t := hxt.sub hyt
      rw [show (a t - 1) - (b t - 1) = a t - b t by ring] at hs
      exact hs
    have hFt : HasDerivAt F
        ((a t - b t) * f t + f t * (a t - b t)) t := hft.mul hft
    rw [hFt.deriv]
    refine ⟨hFt, ?_⟩
    have hval : f t = q t * d * (a t - b t) := by
      change x t - y t = _
      rw [hxe, hye]
      ring
    rw [hval]
    have hn := mul_nonneg (mul_nonneg hqt hd.le) (sq_nonneg (a t - b t))
    nlinarith only [hn]
  have hxy : ∀ t ∈ Ioo (0 : ℝ) 1, x t = y t := by
    intro t ht
    have hz := square_vanishes hF hF0 hF1 hpos hD ht
    change f t * f t = 0 at hz
    have hfz : f t = 0 := (mul_eq_zero.mp hz).elim id id
    exact sub_eq_zero.mp hfz
  filter_upwards [he] with t het ht
  obtain ⟨hxt, hyt, _⟩ := het ht
  have hnear : x =ᶠ[𝓝 t] y := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact hxy s hs
  have hyt' : HasDerivAt y (a t - 1) t :=
    hxt.congr_of_eventuallyEq hnear.symm
  linarith [hyt'.unique hyt]

end Melting.Uniqueness
