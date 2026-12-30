-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions
public import Melting.VolumeCost
public import Melting.Uniqueness
public import Melting.AreaPrimitive
public import Melting.Taper
public import Melting.Profiles

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Slice
open VolumeCost

/-- The multiplier and two primitives used to integrate the pointwise square. -/
structure Calibration (d : ℝ) (q P W : ℝ → ℝ) : Prop where
  price : AbsolutelyContinuousOnInterval P 0 1
  work : AbsolutelyContinuousOnInterval W 0 1
  field : ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 →
    HasDerivAt P (2*q t) t ∧ HasDerivAt W (P t - q t ^ 2) t ∧
    0 ≤ q t ∧ P t + d * q t ^ 2 ≤ 0

theorem square (d u x q P : ℝ) (hd : 0 < d) (hu : 0 ≤ u)
    (hp : P + d*q^2 ≤ 0) :
    2*q*x + P*(u-1) + (P-q^2) ≤ x^2/(1+d*u) ∧
    (2*q*x + P*(u-1) + (P-q^2) = x^2/(1+d*u) ↔
      x = q*(1+d*u) ∧ (P + d*q^2)*u = 0) := by
  have h : 0 < 1+d*u := by positivity
  have he : x^2 - (2*q*x + P*(u-1) + (P-q^2))*(1+d*u) =
      (x-q*(1+d*u))^2 - (P+d*q^2)*u*(1+d*u) := by ring
  have hneg := mul_nonpos_of_nonpos_of_nonneg hp hu
  have hneg' := mul_nonpos_of_nonpos_of_nonneg hneg h.le
  rw [le_div_iff₀ h, eq_div_iff h.ne']
  constructor
  · linarith only [he, hneg', sq_nonneg (x-q*(1+d*u))]
  constructor
  · intro h0
    have h1 : (x-q*(1+d*u))^2 = 0 := by
      linarith only [he, hneg', h0, sq_nonneg (x-q*(1+d*u))]
    have h2 : (P+d*q^2)*u*(1+d*u) = 0 := by linarith only [he,h1,h0]
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h1), (mul_eq_zero.mp h2).resolve_right h.ne'⟩
  · rintro ⟨h1,h2⟩
    rw [h2, zero_mul, ← h1, sub_self] at he
    linarith only [he]

theorem calibration_bound {d f : ℝ} {q P W u : ℝ → ℝ}
    (hd : 0 < d) (h : Calibration d q P W) (hu : Admissible f u) :
    W 1 - W 0 - P 0 * (1-f) ≤ J d u ∧
    (J d u = W 1 - W 0 - P 0 * (1-f) ↔
      ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 →
        flow u t = q t * (1+d*u t) ∧ (P t+d*q t^2)*u t = 0) := by
  obtain ⟨hu1,hu2,hu3⟩ := hu
  obtain ⟨hx,h0,h1,hx',hi⟩ := flow_facts hd hu1 hu2 hu3
  let F := fun t => P t * flow u t + W t
  have hac : AbsolutelyContinuousOnInterval F 0 1 := (h.price.fun_mul hx).add h.work
  have hF : (∫ t in (0:ℝ)..1, deriv F t) = W 1 - W 0 - P 0 * (1-f) := by
    rw [hac.integral_deriv_eq_sub]
    dsimp [F]
    rw [h0,h1]
    ring
  have hcomp : ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 →
      deriv F t ≤ density d u t ∧
      (deriv F t = density d u t ↔
        flow u t = q t * (1+d*u t) ∧ (P t+d*q t^2)*u t = 0) := by
    filter_upwards [hx',h.field,hu2] with t ht hp hb ht'
    obtain ⟨hp',hw',_,hs⟩ := hp ht'
    have he := ((hp'.mul (ht ht')).add hw').deriv
    change deriv F t = _ at he
    rw [he]
    exact square d (u t) (flow u t) (q t) (P t) hd (hb ht').1 hs
  have hle : deriv F ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] density d u := by
    change ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), deriv F t ≤ density d u t
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hcomp, (show ∀ᵐ t : ℝ, t ≠ 1 by simp [ae_iff, measure_singleton])] with t ht hn ht'
    exact (ht ⟨ht'.1,lt_of_le_of_ne ht'.2 hn⟩).1
  rw [← hF, J, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  constructor
  · exact integral_mono_ae hac.intervalIntegrable_deriv.left hi.left hle
  rw [eq_comm, integral_eq_iff_of_ae_le hac.intervalIntegrable_deriv.left hi.left hle,
    Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
  constructor
  · intro he
    filter_upwards [hcomp,he] with t ht ht' ht''
    exact (ht ht'').2.mp (ht' (Ioo_subset_Ioc_self ht''))
  · intro he
    filter_upwards [hcomp, he, (show ∀ᵐ t : ℝ, t ≠ 1 by simp [ae_iff, measure_singleton])] with t ht he' hn ht'
    have ho : t ∈ Ioo (0:ℝ) 1 := ⟨ht'.1,lt_of_le_of_ne ht'.2 hn⟩
    exact (ht ho).2.mpr (he' ho)

end Melting.Slice
