-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions

@[expose] public section

/-!
# Full traversal in the reduced one-dimensional Stefan problem

Here `m` denotes the volumetric latent heat ρ L, `k` conductivity, `H` slab
thickness and `τ` the charging time. All integrals are Lebesgue integrals.
We use the one-dimensional AC representative description of H¹. No bound
on wall temperature or sign condition on the velocity is imposed in the
sharp-front minimization.

The main results are `sharp_43`, `unique_minimizer`, `optimal_wall_law` and
`savings_ratio`. For the distributional formulation see `admissible_iff_weak`.
The entropy comparison at the end has separate hypotheses.
-/

namespace Melting.Sharp

open Set MeasureTheory Filter
open scoped Interval Topology ContDiff

noncomputable section

/-! ## Definitions -/

/-- The distributional definition of H¹ on (0,b). The weak derivative
is tested only against smooth functions supported inside the open interval. -/
def WeakH1On (b : ℝ) (f : ℝ → ℝ) : Prop :=
  MemLp f 2 (volume.restrict (Ioo 0 b)) ∧
  ∃ u : ℝ → ℝ, MemLp u 2 (volume.restrict (Ioo 0 b)) ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 b →
      (∫ t in (0 : ℝ)..b, φ t * u t) = -(∫ t in (0 : ℝ)..b, deriv φ t * f t)

def transformed (s : ℝ → ℝ) (t : ℝ) : ℝ := (2 / 3) * threeHalves s t

def superheat (m k : ℝ) (s : ℝ → ℝ) (t : ℝ) : ℝ := m / k * deriv s t * s t

def flux (m : ℝ) (s : ℝ → ℝ) (t : ℝ) : ℝ := m * deriv s t

def slabTest (H z : ℝ) : ℝ := H * z - z ^ 2 / 2

/-- Entropy Lagrangian without its fixed m²/k factor, where a = m/k. -/
def entropyDensity (Tm a x v : ℝ) : ℝ := x * v ^ 2 / (Tm * (Tm + a * v * x))

def entropyProduction (Tm m k τ : ℝ) (s : ℝ → ℝ) : ℝ :=
  m ^ 2 / k * (∫ t in (0 : ℝ)..τ, entropyDensity Tm (m / k) (s t) (deriv s t))

/-! ## The AC change of variable -/

variable {m k H τ p t : ℝ} {s : ℝ → ℝ}

theorem h1On_iff_memLp {f : ℝ → ℝ} (hτ : 0 < τ) :
    H1On τ f ↔ AbsolutelyContinuousOnInterval f 0 τ ∧
      MemLp f 2 (volume.restrict (Ioo 0 τ)) ∧
      MemLp (deriv f) 2 (volume.restrict (Ioo 0 τ)) := by
  have h {u : ℝ → ℝ} (hu : IntervalIntegrable u volume 0 τ)
      (hu₂ : IntervalIntegrable (fun t => u t ^ 2) volume 0 τ) :
      MemLp u 2 (volume.restrict (Ioo 0 τ)) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hτ.le] at hu hu₂
    exact (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mpr hu₂
  constructor
  · rintro ⟨hac, hi⟩
    exact ⟨hac, h hac.continuousOn.intervalIntegrable (hac.continuousOn.pow 2).intervalIntegrable,
      h hac.intervalIntegrable_deriv hi⟩
  · rintro ⟨hac, _, hd⟩
    exact ⟨hac, (intervalIntegrable_iff_integrableOn_Ioo_of_le hτ.le).mpr hd.integrable_sq⟩

/-- In the given range, absolute continuity of the transformed front
already follows from absolute continuity of the original trajectory. -/
theorem threeHalves_ac (hτ : 0 < τ) (hs : AbsolutelyContinuousOnInterval s 0 τ)
    (hr : MapsTo s (Icc 0 τ) (Icc 0 H)) : AbsolutelyContinuousOnInterval (threeHalves s) 0 τ := by
  have hc : ContDiffOn ℝ 1 (fun x : ℝ => x ^ (3 / 2 : ℝ)) (Icc 0 H) :=
    (Real.contDiff_rpow_const_of_le (n := 1) (by norm_num : ((1 : ℕ) : ℝ) ≤ 3 / 2)).contDiffOn
  obtain ⟨_, hL⟩ := hc.exists_lipschitzOnWith (by norm_num) (convex_Icc _ _) isCompact_Icc
  rw [← uIcc_of_le hτ.le] at hr
  exact hL.comp_absolutelyContinuousOnInterval hr hs

theorem admissible_iff (hτ : 0 < τ) :
    Admissible H τ s ↔ AbsolutelyContinuousOnInterval s 0 τ ∧
      MapsTo s (Icc 0 τ) (Icc 0 H) ∧ s 0 = 0 ∧ s τ = H ∧
      MemLp (deriv (threeHalves s)) 2 (volume.restrict (Ioo 0 τ)) := by
  constructor
  · intro hs
    exact ⟨hs.ac, hs.range, hs.start, hs.finish, ((h1On_iff_memLp hτ).mp hs.regular).2.2⟩
  · rintro ⟨ha, hr, h₀, he, hd⟩
    exact ⟨ha, hr, h₀, he, threeHalves_ac hτ ha hr,
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hτ.le).mpr hd.integrable_sq⟩

theorem ac_weak_identity {f φ : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 τ)
    (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ Ioo 0 τ) :
    (∫ t in (0 : ℝ)..τ, φ t * deriv f t) = -(∫ t in (0 : ℝ)..τ, deriv φ t * f t) := by
  have hφ' : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have ha : AbsolutelyContinuousOnInterval φ 0 τ := hφ'.contDiffOn.absolutelyContinuousOnInterval
  have h₀ : φ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h => (lt_irrefl _) (hsupp h).1
  have hτ : φ τ = 0 := image_eq_zero_of_notMem_tsupport fun h => (lt_irrefl _) (hsupp h).2
  rw [ha.integral_mul_deriv_eq_deriv_mul hf, h₀, hτ]
  ring

/-- Uniqueness of the distributional derivative identifies the two descriptions
on AC representatives. This implication does not require a weak chain rule. -/
theorem h1On_iff_weak {f : ℝ → ℝ} (hτ : 0 < τ) (hf : AbsolutelyContinuousOnInterval f 0 τ) :
    H1On τ f ↔ WeakH1On τ f := by
  rw [h1On_iff_memLp hτ]
  constructor
  · rintro ⟨_, hL, hd⟩
    exact ⟨hL, deriv f, hd, fun _ hφ _ hsupp => ac_weak_identity hf hφ hsupp⟩
  rintro ⟨hL, u, hu, hw⟩
  have hui : IntegrableOn u (Ioo 0 τ) volume := hu.integrable (by norm_num)
  have hdi : IntegrableOn (deriv f) (Ioo 0 τ) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hτ.le).mp hf.intervalIntegrable_deriv
  have hd : deriv f =ᵐ[volume.restrict (Ioo 0 τ)] u := by
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    suffices ∀ᵐ x : ℝ, x ∈ Ioo 0 τ → (deriv f - u) x = 0 by
      simpa only [Pi.sub_apply, sub_eq_zero] using this
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hdi.sub hui).locallyIntegrableOn
    intro φ hφ hc hsupp
    have hsu : Function.support (fun x => φ x • (deriv f - u) x) ⊆ Ioc 0 τ := by
      intro x hx
      apply Ioo_subset_Ioc_self
      apply hsupp
      by_contra hn
      exact hx (by simp [image_eq_zero_of_notMem_tsupport hn])
    have hi : IntervalIntegrable u volume 0 τ :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hτ.le).mpr hui
    rw [← intervalIntegral.integral_eq_integral_of_support_subset hsu]
    simp only [smul_eq_mul, Pi.sub_apply, mul_sub]
    rw [intervalIntegral.integral_sub
      (hf.intervalIntegrable_deriv.continuousOn_mul hφ.continuous.continuousOn)
      (hi.continuousOn_mul hφ.continuous.continuousOn), hw φ hφ hc hsupp,
      ac_weak_identity hf hφ hsupp, sub_self]
  exact ⟨hf, hL, hu.ae_eq hd.symm⟩

/-- Exact weak admissible class in the paper. -/
theorem admissible_iff_weak (hτ : 0 < τ) :
    Admissible H τ s ↔ AbsolutelyContinuousOnInterval s 0 τ ∧
      MapsTo s (Icc 0 τ) (Icc 0 H) ∧ s 0 = 0 ∧ s τ = H ∧ WeakH1On τ (threeHalves s) := by
  constructor
  · intro hs
    exact ⟨hs.ac, hs.range, hs.start, hs.finish, (h1On_iff_weak hτ hs.regular.1).mp hs.regular⟩
  · rintro ⟨ha, hr, h₀, he, hw⟩
    exact ⟨ha, hr, h₀, he, (h1On_iff_weak hτ (threeHalves_ac hτ ha hr)).mpr hw⟩

theorem threeHalves_hasDerivAt (hd : DifferentiableAt ℝ s t) :
    HasDerivAt (threeHalves s) (deriv s t * (3 / 2) * (s t) ^ (1 / 2 : ℝ)) t := by
  have h := hd.hasDerivAt.rpow_const (p := (3 / 2 : ℝ)) (Or.inr (by norm_num))
  rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at h
  exact h

theorem transformed_hasDerivAt (hd : DifferentiableAt ℝ s t) :
    HasDerivAt (transformed s) ((s t) ^ (1 / 2 : ℝ) * deriv s t) t := by
  convert! (threeHalves_hasDerivAt hd).const_mul (2 / 3 : ℝ) using 1
  ring

theorem transformed_deriv_sq (hd : DifferentiableAt ℝ s t) (hs : 0 ≤ s t) :
    deriv (transformed s) t ^ 2 = s t * (deriv s t) ^ 2 := by
  rw [(transformed_hasDerivAt hd).deriv, mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hs]

theorem transformed_h1 (hs : Admissible H τ s) : H1On τ (transformed s) := by
  refine ⟨hs.regular.1.const_mul _, (hs.regular.2.const_mul ((2 / 3 : ℝ) ^ 2)).congr_ae ?_⟩
  apply (ae_restrict_iff' measurableSet_uIoc).mpr
  filter_upwards [hs.regular.1.ae_differentiableAt] with x hx hx'
  have hd := ((hx (uIoc_subset_uIcc hx')).hasDerivAt.const_mul (2 / 3 : ℝ)).deriv
  unfold transformed
  rw [hd, mul_pow]

theorem weighted_eq_sq_ae (hτ : 0 < τ) (hs : Admissible H τ s) :
    (fun t => s t * (deriv s t) ^ 2) =ᵐ[volume.restrict (Ι 0 τ)]
      (fun t => deriv (transformed s) t ^ 2) := by
  apply (ae_restrict_iff' measurableSet_uIoc).mpr
  filter_upwards [hs.ac.ae_differentiableAt] with x hx hx'
  have hx'' := uIoc_subset_uIcc hx'
  apply (transformed_deriv_sq (hx hx'') _).symm
  rw [uIcc_of_le hτ.le] at hx''
  exact (hs.range hx'').1

theorem action_integrable (hτ : 0 < τ) (hs : Admissible H τ s) :
    IntervalIntegrable (fun t => s t * (deriv s t) ^ 2) volume 0 τ :=
  (transformed_h1 hs).2.congr_ae (weighted_eq_sq_ae hτ hs).symm

theorem action_eq_integral (hτ : 0 < τ) (hs : Admissible H τ s) :
    action τ s = ∫ t in (0 : ℝ)..τ, deriv (transformed s) t ^ 2 :=
  intervalIntegral.integral_congr_ae_restrict (weighted_eq_sq_ae hτ hs)

/-! ## Square completion, with equality on the entire closed interval -/

theorem square_completion {b c : ℝ} {f w : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 b)
    (hf₂ : IntervalIntegrable (fun x => f x ^ 2) volume 0 b)
    (hw : ContinuousOn w (uIcc 0 b)) :
    IntervalIntegrable (fun x => (f x - c * w x) ^ 2) volume 0 b ∧
    (∫ x in (0 : ℝ)..b, (f x - c * w x) ^ 2) =
      (∫ x in (0 : ℝ)..b, f x ^ 2) - 2 * c * (∫ x in (0 : ℝ)..b, w x * f x) +
        c ^ 2 * (∫ x in (0 : ℝ)..b, w x ^ 2) := by
  have hcross := (hf.continuousOn_mul hw).const_mul (2 * c)
  have hlast : IntervalIntegrable (fun x => c ^ 2 * w x ^ 2) volume 0 b :=
    ((hw.pow 2).intervalIntegrable (μ := volume)).const_mul (c ^ 2)
  have heq : (fun x => (f x - c * w x) ^ 2) =
      fun x => f x ^ 2 - 2 * c * (w x * f x) + c ^ 2 * w x ^ 2 := by
    funext x
    ring
  rw [heq]
  refine ⟨(hf₂.sub hcross).add hlast, ?_⟩
  rw [intervalIntegral.integral_add (hf₂.sub hcross) hlast,
    intervalIntegral.integral_sub hf₂ hcross, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

theorem ac_affine_of_deriv_ae {f : ℝ → ℝ} {c : ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 τ)
    (hd : deriv f =ᵐ[volume.restrict (Ioc 0 τ)] fun _ => c) (ht : t ∈ Icc 0 τ) :
    f t - f 0 = t * c := by
  have hsub : uIcc 0 t ⊆ uIcc 0 τ := by
    rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]
    exact Icc_subset_Icc le_rfl ht.2
  rw [← (hf.mono hsub).integral_deriv_eq_sub]
  have hd' : deriv f =ᵐ[volume.restrict (Ι 0 t)] fun _ => c := by
    rw [uIoc_of_le ht.1]
    exact ae_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl ht.2) le_rfl) hd
  rw [intervalIntegral.integral_congr_ae_restrict hd', intervalIntegral.integral_const,
    sub_zero, smul_eq_mul]

theorem h1_energy_gap {f : ℝ → ℝ} (hτ : 0 < τ) (hf : H1On τ f) (hf₀ : f 0 = 0) :
    IntervalIntegrable (fun t => (deriv f t - f τ / τ) ^ 2) volume 0 τ ∧
    (∫ t in (0 : ℝ)..τ, (deriv f t - f τ / τ) ^ 2) =
      (∫ t in (0 : ℝ)..τ, deriv f t ^ 2) - f τ ^ 2 / τ := by
  have h := square_completion (c := f τ / τ) (w := fun _ => 1)
    hf.1.intervalIntegrable_deriv hf.2 continuousOn_const
  simp only [mul_one, one_mul, one_pow, hf.1.integral_deriv_eq_sub, hf₀, sub_zero,
    intervalIntegral.integral_const, smul_eq_mul] at h
  refine ⟨h.1, h.2.trans ?_⟩
  field_simp
  ring

theorem h1_minimum {f : ℝ → ℝ} (hτ : 0 < τ) (hf : H1On τ f) (hf₀ : f 0 = 0) :
    f τ ^ 2 / τ ≤ (∫ t in (0 : ℝ)..τ, deriv f t ^ 2) ∧
    ((∫ t in (0 : ℝ)..τ, deriv f t ^ 2) = f τ ^ 2 / τ ↔
      deriv f =ᵐ[volume.restrict (Ioc 0 τ)] fun _ => f τ / τ) := by
  obtain ⟨hi, he⟩ := h1_energy_gap hτ hf hf₀
  constructor
  · rw [← sub_nonneg, ← he]
    exact intervalIntegral.integral_nonneg_of_forall hτ.le (fun _ => sq_nonneg _)
  · have hn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioc 0 τ)]
        (fun t => (deriv f t - f τ / τ) ^ 2) := Eventually.of_forall fun _ => sq_nonneg _
    rw [← sub_eq_zero, ← he,
      intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hτ.le hn hi]
    constructor
    · intro h
      filter_upwards [h] with t ht
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ht)
    · intro h
      filter_upwards [h] with t ht
      simp [ht]

theorem transformed_zero (hs : Admissible H τ s) : transformed s 0 = 0 := by
  simp [transformed, threeHalves, hs.start, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]

theorem transformed_end_sq (hH : 0 < H) (hs : Admissible H τ s) :
    transformed s τ ^ 2 = 4 / 9 * H ^ 3 := by
  unfold transformed threeHalves
  rw [hs.finish, mul_pow, ← Real.rpow_mul_natCast hH.le]
  norm_num [show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]

theorem action_lower_bound (hH : 0 < H) (hτ : 0 < τ) (hs : Admissible H τ s) :
    4 / 9 * H ^ 3 / τ ≤ action τ s := by
  rw [action_eq_integral hτ hs, ← transformed_end_sq hH hs]
  exact (h1_minimum hτ (transformed_h1 hs) (transformed_zero hs)).1

theorem action_eq_iff_deriv (hH : 0 < H) (hτ : 0 < τ) (hs : Admissible H τ s) :
    action τ s = 4 / 9 * H ^ 3 / τ ↔
      deriv (transformed s) =ᵐ[volume.restrict (Ioc 0 τ)]
        fun _ => (2 / 3) * H ^ (3 / 2 : ℝ) / τ := by
  rw [action_eq_integral hτ hs, ← transformed_end_sq hH hs,
    (h1_minimum hτ (transformed_h1 hs) (transformed_zero hs)).2]
  simp [transformed, threeHalves, hs.finish]

theorem action_eq_imp_optimal (hH : 0 < H) (hτ : 0 < τ) (hs : Admissible H τ s)
    (he : action τ s = 4 / 9 * H ^ 3 / τ) : EqOn s (optimalFront H τ) (Icc 0 τ) := by
  intro x hx
  have h := ac_affine_of_deriv_ae (transformed_h1 hs).1
    ((action_eq_iff_deriv hH hτ hs).mp he) hx
  rw [transformed_zero hs, sub_zero] at h
  have hx' := div_nonneg hx.1 hτ.le
  unfold optimalFront powerFront
  apply (Real.rpow_left_inj (hs.range hx).1 (by positivity) (by norm_num : (3 / 2 : ℝ) ≠ 0)).mp
  rw [Real.mul_rpow hH.le (Real.rpow_nonneg hx' _), ← Real.rpow_mul hx',
    show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, Real.rpow_one]
  unfold transformed threeHalves at h
  linear_combination (3 / 2) * h

/-! ## Power-law trajectories, including the singular endpoint -/

theorem powerFront_ac (hτ : 0 < τ) (hp : 0 < p) :
    AbsolutelyContinuousOnInterval (powerFront H τ p) 0 τ := by
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := τ)
    (r := p - 1) (by linarith)
  have ha := hi.absolutelyContinuousOnInterval_intervalIntegral
    (c := 0) (by simp [hτ.le])
  refine (ha.const_mul (H * p / τ ^ p)).congr ?_
  intro x hx
  rw [uIcc_of_le hτ.le] at hx
  simp only [powerFront, integral_rpow (Or.inl (by linarith : -1 < p - 1)), sub_add_cancel,
    Real.zero_rpow hp.ne', sub_zero, Real.div_rpow hx.1 hτ.le]
  field_simp

theorem powerFront_hasDerivAt (H p : ℝ) (hτ : 0 < τ) (ht : 0 < t) :
    HasDerivAt (powerFront H τ p) (H * p / τ * (t / τ) ^ (p - 1)) t := by
  have hd := (((hasDerivAt_id' t).div_const τ).rpow_const (p := p)
    (Or.inl (div_pos ht hτ).ne')).const_mul H
  convert! hd using 1
  ring

theorem powerFront_range (hH : 0 < H) (hτ : 0 < τ) (hp : 0 < p) :
    MapsTo (powerFront H τ p) (Icc 0 τ) (Icc 0 H) := by
  intro x hx
  have h := div_nonneg hx.1 hτ.le
  exact ⟨mul_nonneg hH.le (Real.rpow_nonneg h p),
    mul_le_of_le_one_right hH.le (Real.rpow_le_one h ((div_le_one hτ).mpr hx.2) hp.le)⟩

theorem powerFront_weight (H p : ℝ) (hτ : 0 < τ) (ht : 0 < t) :
    powerFront H τ p t * deriv (powerFront H τ p) t ^ 2 =
      H ^ 3 * p ^ 2 / τ ^ 2 * (t / τ) ^ (3 * p - 2) := by
  have h := div_pos ht hτ
  rw [(powerFront_hasDerivAt H p hτ ht).deriv, powerFront, mul_pow,
    ← Real.rpow_mul_natCast h.le, show 3 * p - 2 = p + (p - 1) * (2 : ℕ) by push_cast; ring,
    Real.rpow_add h]
  ring

theorem powerFront_integrable (H : ℝ) (hτ : 0 < τ) (hp : 1 / 3 < p) :
    IntervalIntegrable
      (fun t => powerFront H τ p t * deriv (powerFront H τ p) t ^ 2) volume 0 τ := by
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := τ)
    (r := 3 * p - 2) (by linarith)
  refine ((hi.div_const (τ ^ (3 * p - 2))).const_mul (H ^ 3 * p ^ 2 / τ ^ 2)).congr ?_
  intro x hx
  rw [uIoc_of_le hτ.le] at hx
  dsimp only
  rw [powerFront_weight H p hτ hx.1, Real.div_rpow hx.1.le hτ.le]

theorem powerFront_admissible (hH : 0 < H) (hτ : 0 < τ) (hp : 1 / 3 < p) :
    Admissible H τ (powerFront H τ p) := by
  have hp' : 0 < p := by linarith
  refine ⟨powerFront_ac hτ hp', powerFront_range hH hτ hp', ?_, ?_, ?_, ?_⟩
  · simp [powerFront, Real.zero_rpow hp'.ne']
  · simp [powerFront, div_self hτ.ne']
  · refine (powerFront_ac (H := H ^ (3 / 2 : ℝ)) hτ
      (show 0 < p * (3 / 2) by positivity)).congr ?_
    intro x hx
    rw [uIcc_of_le hτ.le] at hx
    have h := div_nonneg hx.1 hτ.le
    simp only [powerFront, threeHalves, Real.mul_rpow hH.le (Real.rpow_nonneg h p),
      Real.rpow_mul h]
  · refine ((powerFront_integrable H hτ hp).const_mul ((3 / 2 : ℝ) ^ 2)).congr ?_
    intro x hx
    rw [uIoc_of_le hτ.le] at hx
    have hd := (powerFront_hasDerivAt H p hτ hx.1).differentiableAt
    have hn := (powerFront_range hH hτ hp' (Ioc_subset_Icc_self hx)).1
    dsimp only
    rw [(threeHalves_hasDerivAt hd).deriv, mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hn]
    ring

theorem powerFront_action (H : ℝ) (hτ : 0 < τ) (hp : 1 / 3 < p) :
    action τ (powerFront H τ p) = H ^ 3 * p ^ 2 / (τ * (3 * p - 1)) := by
  have hp' : -1 < 3 * p - 2 := by linarith
  have h : 3 * p - 2 + 1 ≠ 0 := by linarith
  calc
    _ = ∫ t in (0 : ℝ)..τ, H ^ 3 * p ^ 2 / τ ^ 2 * (t / τ) ^ (3 * p - 2) :=
      intervalIntegral.integral_congr_Ioo_of_le hτ.le fun _ hx => powerFront_weight H p hτ hx.1
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_div (fun x : ℝ => x ^ (3 * p - 2)) hτ.ne',
        div_self hτ.ne', zero_div, integral_rpow (Or.inl hp'), Real.zero_rpow h,
        Real.one_rpow, smul_eq_mul, show 3 * p - 2 + 1 = 3 * p - 1 by ring]
      field_simp
      ring

theorem optimalFront_admissible (hH : 0 < H) (hτ : 0 < τ) :
    Admissible H τ (optimalFront H τ) :=
  powerFront_admissible hH hτ (by norm_num : (1 / 3 : ℝ) < 2 / 3)

theorem optimalFront_action (H : ℝ) (hτ : 0 < τ) :
    action τ (optimalFront H τ) = 4 / 9 * H ^ 3 / τ := by
  rw [optimalFront, powerFront_action H hτ (by norm_num : (1 / 3 : ℝ) < 2 / 3)]
  ring

theorem action_congr {r : ℝ → ℝ} (hτ : 0 < τ) (he : EqOn s r (Icc 0 τ)) :
    action τ s = action τ r := by
  apply intervalIntegral.integral_congr_Ioo_of_le hτ.le
  intro x hx
  have h : s =ᶠ[𝓝 x] r := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
    exact he hy
  dsimp only
  rw [he (Ioo_subset_Icc_self hx), h.deriv_eq]

theorem action_eq_iff_optimal (hH : 0 < H) (hτ : 0 < τ) (hs : Admissible H τ s) :
    action τ s = 4 / 9 * H ^ 3 / τ ↔ EqOn s (optimalFront H τ) (Icc 0 τ) :=
  ⟨action_eq_imp_optimal hH hτ hs, fun he =>
    (action_congr hτ he).trans (optimalFront_action H hτ)⟩

/-! ## The mixed-boundary dual norm, evaluated directly as a supremum -/

theorem slab_moment (H : ℝ) :
    (∫ z in (0 : ℝ)..H, (H - z) ^ 2) = H ^ 3 / 3 := by
  rw [intervalIntegral.integral_comp_sub_left (fun z : ℝ => z ^ 2),
    sub_self, sub_zero, integral_pow]
  norm_num

theorem slab_pairing {v : ℝ → ℝ} (hv : AbsolutelyContinuousOnInterval v 0 H)
    (h₀ : v 0 = 0) :
    (∫ z in (0 : ℝ)..H, (H - z) * deriv v z) = ∫ z in (0 : ℝ)..H, v z := by
  have hw : AbsolutelyContinuousOnInterval (fun z => H - z) 0 H :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have hd : deriv (fun z => H - z) = fun _ => -1 := by
    funext x
    exact ((hasDerivAt_id' x).const_sub H).deriv
  rw [hw.integral_mul_deriv_eq_deriv_mul hv, hd, intervalIntegral.integral_const_mul, h₀]
  ring

theorem slab_cauchy_schwarz (hH : 0 < H) {v : ℝ → ℝ} (hv : H1On H v)
    (h₀ : v 0 = 0) :
    (∫ z in (0 : ℝ)..H, v z) ^ 2 ≤ H ^ 3 / 3 * ∫ z in (0 : ℝ)..H, deriv v z ^ 2 := by
  let c := (∫ z in (0 : ℝ)..H, v z) / (H ^ 3 / 3)
  have h := (square_completion (c := c) (w := fun z => H - z)
    hv.1.intervalIntegrable_deriv hv.2 (by fun_prop)).2
  rw [slab_pairing hv.1 h₀, slab_moment] at h
  have hn : 0 ≤ ∫ z in (0 : ℝ)..H, (deriv v z - c * (H - z)) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hH.le fun _ => sq_nonneg _
  rw [h] at hn
  unfold c at hn
  field_simp at hn ⊢
  linarith only [hn]

theorem slabTest_deriv (H : ℝ) : deriv (slabTest H) = fun z => H - z := by
  funext z
  have hd := ((hasDerivAt_id' z).const_mul H).sub (((hasDerivAt_id' z).pow 2).div_const 2)
  convert! hd.deriv using 1
  push_cast
  ring

theorem slabTest_h1 (H : ℝ) : H1On H (slabTest H) := by
  constructor
  · apply ContDiffOn.absolutelyContinuousOnInterval
    unfold slabTest
    fun_prop
  · rw [slabTest_deriv]
    exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem slabTest_pairing (H : ℝ) : (∫ z in (0 : ℝ)..H, slabTest H z) = H ^ 3 / 3 := by
  rw [← slab_pairing (slabTest_h1 H).1 (by simp [slabTest]), slabTest_deriv]
  simpa only [sq] using slab_moment H

theorem testNorm_sq (hk : 0 < k) (hH : 0 < H) (v : ℝ → ℝ) :
    testNorm k H v ^ 2 = k * ∫ z in (0 : ℝ)..H, (deriv v z) ^ 2 :=
  Real.sq_sqrt (mul_nonneg hk.le
    (intervalIntegral.integral_nonneg_of_forall hH.le fun _ => sq_nonneg _))

theorem slabTest_norm (k H : ℝ) :
    testNorm k H (slabTest H) = Real.sqrt (k * (H ^ 3 / 3)) := by
  rw [testNorm, slabTest_deriv, slab_moment]

theorem dualNorm_attained (hm : 0 < m) (hk : 0 < k) (hH : 0 < H) :
    dualNorm m k H = m * (H ^ 3 / 3) / testNorm k H (slabTest H) := by
  have ht : 0 < testNorm k H (slabTest H) := by
    rw [slabTest_norm]
    positivity
  apply IsLUB.sSup_eq
  apply IsGreatest.isLUB
  constructor
  · refine ⟨slabTest H, slabTest_h1 H, by simp [slabTest], ht, ?_⟩
    rw [intervalIntegral.integral_const_mul, slabTest_pairing]
  · rintro x ⟨v, hv, hv₀, hp, rfl⟩
    rw [intervalIntegral.integral_const_mul, div_le_div_iff₀ hp ht,
      mul_assoc, mul_assoc, mul_le_mul_iff_right₀ hm]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, testNorm_sq hk hH, slabTest_deriv, slab_moment, testNorm_sq hk hH]
    have h := mul_le_mul_of_nonneg_right (slab_cauchy_schwarz hH hv hv₀)
      (show 0 ≤ k * (H ^ 3 / 3) by positivity)
    linarith only [h]

theorem dualNorm_sq (hm : 0 < m) (hk : 0 < k) (hH : 0 < H) :
    dualNorm m k H ^ 2 = 1 / 3 * m ^ 2 * H ^ 3 / k := by
  rw [dualNorm_attained hm hk hH, div_pow, testNorm_sq hk hH, slabTest_deriv, slab_moment]
  field_simp

/-! ## Temperature, flux and the actual space-time integral -/

private theorem temperature_eq (T m k : ℝ) (s : ℝ → ℝ) (t z : ℝ) :
    temperature T m k s t z = T + m / k * deriv s t * max (s t - z) 0 := by
  by_cases h : s t ≤ z
  · simp [temperature,h]
  · simp [temperature,h,max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]

theorem spatial_deriv_melt (Tm m k : ℝ) {z : ℝ} (hz : z < s t) :
    deriv (temperature Tm m k s t) z = -(m / k * deriv s t) := by
  have he : temperature Tm m k s t =ᶠ[𝓝 z]
      fun y => Tm + m / k * deriv s t * (s t - y) := by
    filter_upwards [gt_mem_nhds hz] with y hy
    simp only [temperature_eq, max_eq_left (sub_nonneg.mpr (le_of_lt hy))]
  have hd := (((hasDerivAt_id' z).const_sub (s t)).const_mul
    (m / k * deriv s t)).const_add Tm
  rw [he.deriv_eq, hd.deriv]
  ring

theorem spatial_deriv_solid (Tm m k : ℝ) {z : ℝ} (hz : s t < z) :
    deriv (temperature Tm m k s t) z = 0 := by
  have he : temperature Tm m k s t =ᶠ[𝓝 z] fun _ => Tm := by
    filter_upwards [lt_mem_nhds hz] with y hy
    simp [temperature_eq, max_eq_right (sub_nonpos.mpr (le_of_lt hy))]
  rw [he.deriv_eq, deriv_const]

theorem temperature_wall (Tm m k : ℝ) (hn : 0 ≤ s t) :
    temperature Tm m k s t 0 - Tm = superheat m k s t := by
  simp [temperature_eq, superheat, max_eq_left hn]

theorem flux_wall (Tm m : ℝ) (hk : 0 < k) (hn : 0 < s t) :
    -k * deriv (temperature Tm m k s t) 0 = flux m s t := by
  rw [spatial_deriv_melt Tm m k hn, flux]
  field_simp

theorem integral_of_constant_interior {f : ℝ → ℝ} {a b d : ℝ}
    (hab : a ≤ b) (hf : ∀ z ∈ Ioo a b, f z = d) :
    IntervalIntegrable f volume a b ∧ (∫ z in a..b, f z) = (b - a) * d := by
  have he : EqOn f (fun _ => d) (uIoo a b) := by
    rw [uIoo_of_le hab]
    exact hf
  refine ⟨intervalIntegrable_const.congr_uIoo he.symm, ?_⟩
  rw [intervalIntegral.integral_congr_uIoo he, intervalIntegral.integral_const, smul_eq_mul]

/-- The kink at the interface does not affect the spatial integral.
This also covers the degenerate melt and solid layers. -/
theorem spatial_slice (Tm m : ℝ) (hk : 0 < k) (hst : s t ∈ Icc 0 H) :
    IntervalIntegrable (fun z => k * deriv (temperature Tm m k s t) z ^ 2) volume 0 H ∧
    (∫ z in (0 : ℝ)..H, k * deriv (temperature Tm m k s t) z ^ 2) =
      m ^ 2 / k * (s t * deriv s t ^ 2) := by
  let f := fun z => k * deriv (temperature Tm m k s t) z ^ 2
  have hl := integral_of_constant_interior (f := f) (d := k * (-(m / k * deriv s t)) ^ 2)
    hst.1 (fun _ hz => by simp [f, spatial_deriv_melt Tm m k hz.2])
  have hr := integral_of_constant_interior (f := f) (d := 0)
    hst.2 (fun _ hz => by simp [f, spatial_deriv_solid Tm m k hz.1])
  refine ⟨hl.1.trans hr.1, ?_⟩
  change (∫ z in (0 : ℝ)..H, f z) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hl.1 hr.1, hl.2, hr.2]
  field_simp
  ring

/-- The spatial profile has an H¹ representative even when the interface is
inside the slab. Thus the ordinary a.e. spatial derivative is also weak. -/
theorem temperature_h1 (Tm m : ℝ) (hk : 0 < k) (hst : s t ∈ Icc 0 H) :
    H1On H (temperature Tm m k s t) := by
  have h₁ : AbsolutelyContinuousOnInterval (fun z => s t - z) 0 H :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have h₂ : AbsolutelyContinuousOnInterval (fun _ => Tm) 0 H :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have hp : AbsolutelyContinuousOnInterval (fun z => max (s t - z) 0) 0 H :=
    (LipschitzWith.id.max (LipschitzWith.const (0 : ℝ))).comp_absolutelyContinuousOnInterval h₁
  refine ⟨?_, ((spatial_slice Tm m hk hst).1.div_const k).congr ?_⟩
  · apply (h₂.add (hp.const_mul (m/k * deriv s t))).congr
    exact fun z _ => (temperature_eq Tm m k s t z).symm
  intro z _
  exact mul_div_cancel_left₀ _ hk.ne'

theorem spatial_integrable (Tm m : ℝ) (hk : 0 < k) (hτ : 0 < τ) (hs : Admissible H τ s) :
    IntervalIntegrable
      (fun t => ∫ z in (0 : ℝ)..H, k * deriv (temperature Tm m k s t) z ^ 2) volume 0 τ := by
  refine ((action_integrable hτ hs).const_mul (m ^ 2 / k)).congr ?_
  intro x hx
  rw [uIoc_of_le hτ.le] at hx
  exact (spatial_slice Tm m hk (hs.range (Ioc_subset_Icc_self hx))).2.symm

theorem spatialDissipation_eq (Tm m : ℝ) (hk : 0 < k) (hτ : 0 < τ) (hs : Admissible H τ s) :
    spatialDissipation Tm m k H τ s = dissipation m k τ s := by
  rw [spatialDissipation, dissipation, action, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hτ.le]
  exact fun _ hx => (spatial_slice Tm m hk (hs.range hx)).2

/-! ## The sharp separation and uniqueness -/

theorem dissipation_lower_bound (m : ℝ) (hk : 0 < k) (hH : 0 < H) (hτ : 0 < τ)
    (hs : Admissible H τ s) :
    4 / 9 * (m ^ 2 * H ^ 3) / (k * τ) ≤ dissipation m k τ s := by
  calc
    _ = m ^ 2 / k * (4 / 9 * H ^ 3 / τ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (action_lower_bound hH hτ hs) (by positivity)

theorem dissipation_eq_iff (hm : 0 < m) (hk : 0 < k) (hH : 0 < H) (hτ : 0 < τ)
    (hs : Admissible H τ s) :
    dissipation m k τ s = 4 / 9 * (m ^ 2 * H ^ 3) / (k * τ) ↔
    EqOn s (optimalFront H τ) (Icc 0 τ) := by
  rw [dissipation, ← action_eq_iff_optimal hH hτ hs,
    show 4 / 9 * (m ^ 2 * H ^ 3) / (k * τ) = m ^ 2 / k * (4 / 9 * H ^ 3 / τ) by ring]
  exact mul_right_inj' (by positivity)

theorem optimal_dissipation (m k H : ℝ) (hτ : 0 < τ) :
    dissipation m k τ (optimalFront H τ) = 4 / 9 * (m ^ 2 * H ^ 3) / (k * τ) := by
  rw [dissipation, optimalFront_action H hτ]
  ring

/-- The minimizer is unique as a function on the closed stroke interval.
The arbitrary extensions of trajectories to the real line are irrelevant. -/
theorem unique_minimizer (hm : 0 < m) (hk : 0 < k) (hH : 0 < H) (hτ : 0 < τ) :
    Admissible H τ (optimalFront H τ) ∧
    ∀ r, Admissible H τ r →
      (dissipation m k τ (optimalFront H τ) ≤ dissipation m k τ r ∧
       (dissipation m k τ r = dissipation m k τ (optimalFront H τ) ↔
         EqOn r (optimalFront H τ) (Icc 0 τ))) := by
  refine ⟨optimalFront_admissible hH hτ, fun r hr => ?_⟩
  rw [optimal_dissipation m k H hτ]
  exact ⟨dissipation_lower_bound m hk hH hτ hr, dissipation_eq_iff hm hk hH hτ hr⟩

/-- Theorem 4, part 3, second bullet, equation (sharp_43) including its
equality case, with the actual wall-anchored H⁻¹ norm. -/
theorem sharp_43 (Tm : ℝ) (hm : 0 < m) (hk : 0 < k) (hH : 0 < H) (hτ : 0 < τ)
    (hs : Admissible H τ s) :
    spatialDissipation Tm m k H τ s = m ^ 2 / k * (∫ t in (0 : ℝ)..τ, s t * deriv s t ^ 2) ∧
    4 / 9 * (m ^ 2 * H ^ 3) / (k * τ) ≤ spatialDissipation Tm m k H τ s ∧
    4 / 9 * (m ^ 2 * H ^ 3) / (k * τ) = 4 / 3 * (dualNorm m k H ^ 2 / τ) ∧
    (spatialDissipation Tm m k H τ s = 4 / 3 * (dualNorm m k H ^ 2 / τ) ↔
      ∀ t ∈ Icc 0 τ, s t = H * (t / τ) ^ (2 / 3 : ℝ)) := by
  have he : 4 / 9 * (m ^ 2 * H ^ 3) / (k * τ) = 4 / 3 * (dualNorm m k H ^ 2 / τ) := by
    rw [dualNorm_sq hm hk hH]
    ring
  rw [spatialDissipation_eq Tm m hk hτ hs, ← he]
  exact ⟨rfl, dissipation_lower_bound m hk hH hτ hs, rfl,
    dissipation_eq_iff hm hk hH hτ hs⟩

/-! ## Wall laws -/

theorem powerFront_superheat (m k H p : ℝ) (hτ : 0 < τ) (ht : 0 < t) :
    superheat m k (powerFront H τ p) t =
      p * (m * H ^ 2) / (k * τ) * (t / τ) ^ (2 * p - 1) := by
  rw [superheat, (powerFront_hasDerivAt H p hτ ht).deriv, powerFront,
    show 2 * p - 1 = (p - 1) + p by ring, Real.rpow_add (div_pos ht hτ)]
  ring

theorem powerFront_flux (Tm m H p : ℝ) (hk : 0 < k) (hH : 0 < H) (hτ : 0 < τ)
    (ht : 0 < t) :
    -k * deriv (temperature Tm m k (powerFront H τ p) t) 0 =
      m * H * p / τ * (t / τ) ^ (p - 1) := by
  have hs : 0 < powerFront H τ p t := by unfold powerFront; positivity
  rw [flux_wall Tm m hk hs, flux, (powerFront_hasDerivAt H p hτ ht).deriv]
  ring

theorem optimal_superheat (m k H : ℝ) (hτ : 0 < τ) (ht : 0 ≤ t) :
    superheat m k (optimalFront H τ) t =
      2 / 3 * (m * H ^ 2) / (k * τ) * (t / τ) ^ (1 / 3 : ℝ) := by
  rcases ht.eq_or_lt with h | h
  · subst t
    simp [superheat, optimalFront, powerFront, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)]
  · rw [optimalFront, powerFront_superheat m k H _ hτ h]
    norm_num

/-- The optimal wall temperature has the prescribed cube-root ramp, including
its continuous initial value, and the peak superheat is bounded uniformly. -/
theorem optimal_wall_law (Tm : ℝ) (hm : 0 < m) (hk : 0 < k) (hH : 0 < H)
    (hτ : 0 < τ) (ht : t ∈ Icc 0 τ) :
    temperature Tm m k (optimalFront H τ) t 0 - Tm =
      2 / 3 * (m * H ^ 2) / (k * τ) * (t / τ) ^ (1 / 3 : ℝ) ∧
    temperature Tm m k (optimalFront H τ) t 0 - Tm ∈
      Icc 0 (2 / 3 * (m * H ^ 2) / (k * τ)) := by
  rw [temperature_wall Tm m k ((optimalFront_admissible hH hτ).range ht).1,
    optimal_superheat m k H hτ ht.1]
  have h := div_nonneg ht.1 hτ.le
  exact ⟨rfl, by positivity, mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one h ((div_le_one hτ).mpr ht.2) (by norm_num))⟩

theorem constant_wall_law (Tm m k : ℝ) (hH : 0 < H) (hτ : 0 < τ) (ht : 0 < t) :
    temperature Tm m k (powerFront H τ (1 / 2)) t 0 - Tm =
      m * H ^ 2 / (2 * k * τ) := by
  have hn : 0 ≤ powerFront H τ (1 / 2) t := by unfold powerFront; positivity
  rw [temperature_wall Tm m k hn, powerFront_superheat m k H _ hτ ht,
    show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, Real.rpow_zero]
  ring

theorem constant_flux_law (Tm m : ℝ) (hk : 0 < k) (hH : 0 < H) (hτ : 0 < τ)
    (ht : 0 < t) :
    powerFront H τ 1 t = H * t / τ ∧
    -k * deriv (temperature Tm m k (powerFront H τ 1) t) 0 = m * H / τ := by
  rw [powerFront_flux Tm m H 1 hk hH hτ ht]
  simp [powerFront, mul_div_assoc]

/-- Both comparison strokes are admissible despite the infinite initial speed
of the square-root trajectory. Their dissipation is 9/8 of the minimum. -/
theorem constant_strokes (m k : ℝ) (hH : 0 < H) (hτ : 0 < τ) :
    Admissible H τ (powerFront H τ (1 / 2)) ∧ Admissible H τ (powerFront H τ 1) ∧
    dissipation m k τ (powerFront H τ (1 / 2)) = 1 / 2 * (m ^ 2 * H ^ 3) / (k * τ) ∧
    dissipation m k τ (powerFront H τ 1) = 1 / 2 * (m ^ 2 * H ^ 3) / (k * τ) ∧
    1 / 2 * (m ^ 2 * H ^ 3) / (k * τ) = 9 / 8 * dissipation m k τ (optimalFront H τ) := by
  have h₁ : (1 / 3 : ℝ) < 1 / 2 := by norm_num
  have h₂ : (1 / 3 : ℝ) < 1 := by norm_num
  refine ⟨powerFront_admissible hH hτ h₁, powerFront_admissible hH hτ h₂, ?_, ?_, ?_⟩
  · rw [dissipation, powerFront_action H hτ h₁]
    ring
  · rw [dissipation, powerFront_action H hτ h₂]
    ring
  · rw [optimal_dissipation m k H hτ]
    ring

theorem savings_ratio (hm : 0 < m) (hk : 0 < k) (hH : 0 < H) (hτ : 0 < τ) :
    dissipation m k τ (optimalFront H τ) / dissipation m k τ (powerFront H τ (1 / 2)) =
      8 / 9 ∧
    dissipation m k τ (optimalFront H τ) / dissipation m k τ (powerFront H τ 1) =
      8 / 9 := by
  obtain ⟨_, _, hc, hf, _⟩ := constant_strokes m k hH hτ
  rw [hc, hf, optimal_dissipation m k H hτ, and_self]
  field_simp
  norm_num

/-- The example in the paper has finite energy and genuinely unbounded wall
superheat. The divergence is a right-hand limit, independent of the value at zero. -/
theorem singular_example (Tm : ℝ) (hm : 0 < m) (hk : 0 < k) (hH : 0 < H) (hτ : 0 < τ) :
    Admissible H τ (powerFront H τ (2 / 5)) ∧
    dissipation m k τ (powerFront H τ (2 / 5)) = 4 / 5 * (m ^ 2 * H ^ 3) / (k * τ) ∧
    Tendsto (fun t => temperature Tm m k (powerFront H τ (2 / 5)) t 0 - Tm)
      (𝓝[>] 0) atTop := by
  have hp : (1 / 3 : ℝ) < 2 / 5 := by norm_num
  refine ⟨powerFront_admissible hH hτ hp, ?_, ?_⟩
  · rw [dissipation, powerFront_action H hτ hp]
    ring
  · let q : ℝ := 2 * (2 / 5) - 1
    have hq : q < 0 := by unfold q; norm_num
    have hc : 0 < 2 / 5 * (m * H ^ 2) / (k * τ) / τ ^ q := by positivity
    apply (Tendsto.const_mul_atTop hc (tendsto_rpow_neg_nhdsGT_zero hq)).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    have hs : 0 ≤ powerFront H τ (2 / 5) x := by unfold powerFront; positivity
    rw [temperature_wall Tm m k hs, powerFront_superheat m k H _ hτ hx',
      Real.div_rpow hx'.le hτ.le]
    unfold q
    ring

/-! ## Characterization by the control, up to a.e. equality -/

/-- At an interior time with zero front position the front has a local
minimum. This handles such times without dividing by the front position. -/
theorem wall_flux_interior (Tm m : ℝ) (hk : 0 < k) (hs : Admissible H τ s)
    (ht : t ∈ Ioo 0 τ) :
    -k * deriv (temperature Tm m k s t) 0 = m * deriv s t := by
  rcases (hs.range (Ioo_subset_Icc_self ht)).1.eq_or_lt with h | h
  · have hmin : IsLocalMin s t := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with x hx
      exact h ▸ (hs.range hx).1
    have he : temperature Tm m k s t = fun _ => Tm := by
      funext z
      simp [temperature_eq, hmin.deriv_eq_zero]
    rw [he, deriv_const, hmin.deriv_eq_zero, mul_zero, mul_zero]
  · exact flux_wall Tm m hk h

theorem constant_flux_unique (Tm : ℝ) {q : ℝ} (hm : 0 < m) (hk : 0 < k) (hτ : 0 < τ)
    (hs : Admissible H τ s)
    (hc : ∀ᵐ t ∂volume.restrict (Ioo 0 τ), -k * deriv (temperature Tm m k s t) 0 = q) :
    q = m * H / τ ∧ EqOn s (powerFront H τ 1) (Icc 0 τ) ∧
    dissipation m k τ s = 1 / 2 * (m ^ 2 * H ^ 3) / (k * τ) := by
  have hd : deriv s =ᵐ[volume.restrict (Ioc 0 τ)] fun _ => q / m := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [hc, ae_restrict_mem measurableSet_Ioo] with x hx hx'
    rw [wall_flux_interior Tm m hk hs hx'] at hx
    exact (eq_div_iff hm.ne').mpr ((mul_comm _ _).trans hx)
  have hh := ac_affine_of_deriv_ae hs.ac hd (right_mem_Icc.mpr hτ.le)
  rw [hs.finish, hs.start, sub_zero] at hh
  have hq : q = m * H / τ := by
    rw [hh]
    field_simp
  have he : EqOn s (powerFront H τ 1) (Icc 0 τ) := by
    intro x hx
    have h := ac_affine_of_deriv_ae hs.ac hd hx
    rw [hs.start, sub_zero, hq] at h
    rw [h, powerFront, Real.rpow_one]
    field_simp
  refine ⟨hq, he, ?_⟩
  rw [dissipation, action_congr hτ he, powerFront_action H hτ (by norm_num : (1 / 3 : ℝ) < 1)]
  ring

theorem constant_wall_unique (Tm : ℝ) {θ : ℝ} (hm : 0 < m) (hk : 0 < k) (hH : 0 < H)
    (hτ : 0 < τ) (hs : Admissible H τ s)
    (hc : ∀ᵐ t ∂volume.restrict (Ioo 0 τ), temperature Tm m k s t 0 - Tm = θ) :
    θ = m * H ^ 2 / (2 * k * τ) ∧ EqOn s (powerFront H τ (1 / 2)) (Icc 0 τ) ∧
    dissipation m k τ s = 1 / 2 * (m ^ 2 * H ^ 3) / (k * τ) := by
  have hd : deriv (s * s) =ᵐ[volume.restrict (Ioc 0 τ)] fun _ => 2 * k * θ / m := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [hs.ac.ae_differentiableAt, (ae_restrict_iff' measurableSet_Ioo).mp hc]
      with x hx hw hx'
    have hdx := hx (by rw [uIcc_of_le hτ.le]; exact Ioo_subset_Icc_self hx')
    have he := hw hx'
    rw [temperature_wall Tm m k (hs.range (Ioo_subset_Icc_self hx')).1, superheat] at he
    rw [deriv_mul hdx hdx, ← he]
    field_simp
    ring
  have hh := ac_affine_of_deriv_ae (hs.ac.mul hs.ac) hd (right_mem_Icc.mpr hτ.le)
  simp only [Pi.mul_apply, hs.finish, hs.start, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
    sub_zero, ← sq] at hh
  have hθ : θ = m * H ^ 2 / (2 * k * τ) := by
    rw [hh]
    field_simp
  have he : EqOn s (powerFront H τ (1 / 2)) (Icc 0 τ) := by
    intro x hx
    have h := ac_affine_of_deriv_ae (hs.ac.mul hs.ac) hd hx
    simp only [Pi.mul_apply, hs.start, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      sub_zero, ← sq, hθ] at h
    have hn := (powerFront_range hH hτ (by norm_num : (0 : ℝ) < 1 / 2) hx).1
    apply (sq_eq_sq₀ (hs.range hx).1 hn).mp
    rw [h, powerFront, mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt (div_nonneg hx.1 hτ.le)]
    field_simp
  refine ⟨hθ, he, ?_⟩
  rw [dissipation, action_congr hτ he,
    powerFront_action H hτ (by norm_num : (1 / 3 : ℝ) < 1 / 2)]
  ring

/-! ## Small relative superheat

This section concerns the separate comparison with the entropy functional.
The main minimization above uses no temperature restriction. -/

theorem entropy_rate {Tm : ℝ} (hTm : 0 < Tm) (hk : 0 < k) (hn : 0 ≤ s t)
    (hw : 0 < temperature Tm m k s t 0) :
    flux m s t * (1 / Tm - 1 / temperature Tm m k s t 0) =
      m ^ 2 / k * entropyDensity Tm (m / k) (s t) (deriv s t) := by
  have he := sub_eq_iff_eq_add.mp (temperature_wall Tm m k hn)
  rw [add_comm] at he
  rw [he] at hw ⊢
  unfold superheat at hw
  unfold superheat flux entropyDensity
  generalize heq : Tm + m / k * deriv s t * s t = Tw at hw ⊢
  field_simp
  rw [← heq]
  field_simp
  ring

/-- The Beltrami expression for the exact entropy Lagrangian after removing
the fixed factor m²/k. Its denominator is the square of the wall temperature. -/
theorem entropy_beltrami {Tm a x v : ℝ} (hTm : 0 < Tm) (hw : 0 < Tm + a * v * x) :
    v * deriv (entropyDensity Tm a x) v - entropyDensity Tm a x v =
      x * v ^ 2 / (Tm + a * v * x) ^ 2 := by
  have hnum := ((hasDerivAt_id' v).pow 2).const_mul x
  have hden := ((((hasDerivAt_id' v).const_mul a).mul_const x).const_add Tm).const_mul Tm
  have he := (hnum.fun_div hden (mul_pos hTm hw).ne').deriv
  unfold entropyDensity
  simp only [Pi.pow_apply] at he
  rw [he]
  norm_num
  field_simp
  ring

/-- The autonomous first integral on a classical Euler–Lagrange trajectory.
No endpoint differentiability is used. -/
theorem beltrami_of_euler_lagrange {L : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    (hs : ∀ t ∈ Ioo 0 τ, HasDerivAt s (v t) t)
    (hv : ∀ t ∈ Ioo 0 τ, DifferentiableAt ℝ v t)
    (hL : ∀ t ∈ Ioo 0 τ, DifferentiableAt ℝ (Function.uncurry L) (s t, v t))
    (hel : ∀ t ∈ Ioo 0 τ, HasDerivAt (fun u => deriv (L (s u)) (v u))
      (deriv (fun x => L x (v t)) (s t)) t) :
    ∃ c : ℝ, ∀ t ∈ Ioo 0 τ, v t * deriv (L (s t)) (v t) - L (s t) (v t) = c := by
  let B := fun u => v u * deriv (L (s u)) (v u) - L (s u) (v u)
  have hd (u) (hu : u ∈ Ioo 0 τ) : HasDerivAt B 0 u := by
    let D := fderiv ℝ (Function.uncurry L) (s u, v u)
    have hD : HasFDerivAt (Function.uncurry L) D (s u, v u) := (hL u hu).hasFDerivAt
    have dx : deriv (fun x => L x (v u)) (s u) = D (1, 0) :=
      (hD.comp_hasDerivAt_of_eq (s u)
        ((hasDerivAt_id' (s u)).prodMk (hasDerivAt_const _ (v u))) rfl).deriv
    have dv : deriv (L (s u)) (v u) = D (0, 1) :=
      (hD.comp_hasDerivAt_of_eq (v u)
        ((hasDerivAt_const _ (s u)).prodMk (hasDerivAt_id' (v u))) rfl).deriv
    have hv' := (hv u hu).hasDerivAt
    have dc := hD.comp_hasDerivAt_of_eq u ((hs u hu).prodMk hv') rfl
    have he : (v u, deriv v u) = v u • ((1, 0) : ℝ × ℝ) + deriv v u • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    convert! (hv'.mul (hel u hu)).sub dc using 1
    rw [dx, dv, he, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  exact isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
    (fun _ hu => (hd _ hu).deriv)

/-- The entropy first integral in the historical comparison, conditional only
on the classical Euler–Lagrange equation and interior regularity/positivity. -/
theorem entropy_first_integral {Tm a : ℝ} {v : ℝ → ℝ} (hTm : 0 < Tm)
    (hw : ∀ t ∈ Ioo 0 τ, 0 < Tm + a * v t * s t)
    (hs : ∀ t ∈ Ioo 0 τ, HasDerivAt s (v t) t)
    (hv : ∀ t ∈ Ioo 0 τ, DifferentiableAt ℝ v t)
    (hel : ∀ t ∈ Ioo 0 τ, HasDerivAt (fun u => deriv (entropyDensity Tm a (s u)) (v u))
      (deriv (fun x => entropyDensity Tm a x (v t)) (s t)) t) :
    ∃ c : ℝ, ∀ t ∈ Ioo 0 τ, s t * v t ^ 2 / (Tm + a * v t * s t) ^ 2 = c := by
  have hL (u) (hu : u ∈ Ioo 0 τ) :
      DifferentiableAt ℝ (Function.uncurry (entropyDensity Tm a)) (s u, v u) := by
    unfold Function.uncurry entropyDensity
    fun_prop (disch := exact (mul_pos hTm (hw u hu)).ne')
  obtain ⟨c, hc⟩ := beltrami_of_euler_lagrange hs hv hL hel
  exact ⟨c, fun u hu => (entropy_beltrami hTm (hw u hu)).symm.trans (hc u hu)⟩

/-- Quantitative leading-order agreement for any uniformly small nonnegative
superheat. Only the present comparison imposes the extra wall bound. -/
theorem small_superheat_comparison {Tm ε : ℝ} (hTm : 0 < Tm) (hk : 0 < k)
    (hτ : 0 < τ) (hs : Admissible H τ s)
    (hw : ∀ t ∈ Icc 0 τ, superheat m k s t ∈ Icc 0 (ε * Tm)) :
    IntervalIntegrable (fun t => entropyDensity Tm (m / k) (s t) (deriv s t)) volume 0 τ ∧
    Tm ^ 2 * entropyProduction Tm m k τ s ≤ dissipation m k τ s ∧
    dissipation m k τ s ≤ (1 + ε) * (Tm ^ 2 * entropyProduction Tm m k τ s) := by
  let E := fun t => entropyDensity Tm (m / k) (s t) (deriv s t)
  let W := fun t => s t * deriv s t ^ 2
  have hi : IntervalIntegrable W volume 0 τ := action_integrable hτ hs
  have hp (x) (hx : x ∈ Icc 0 τ) :
      0 ≤ E x ∧ Tm ^ 2 * E x ≤ W x ∧ W x ≤ (1 + ε) * Tm ^ 2 * E x := by
    have hW : 0 ≤ W x := mul_nonneg (hs.range hx).1 (sq_nonneg _)
    have hd := mul_pos hTm (add_pos_of_pos_of_nonneg hTm (hw x hx).1)
    have he : E x * (Tm * (Tm + superheat m k s x)) = W x :=
      div_mul_cancel₀ _ hd.ne'
    have hE : 0 ≤ E x := div_nonneg hW hd.le
    refine ⟨hE, ?_, ?_⟩
    · rw [← he, mul_comm (E x)]
      exact mul_le_mul_of_nonneg_right (by nlinarith [(hw x hx).1]) hE
    · rw [← he, mul_comm (E x)]
      have h := mul_le_mul_of_nonneg_left (hw x hx).2 hTm.le
      exact mul_le_mul_of_nonneg_right (by linarith only [h]) hE
  have hm : AEStronglyMeasurable E (volume.restrict (Ι 0 τ)) := by
    have hw' := hi.aestronglyMeasurable_restrict_uIoc.aemeasurable
    have hd := hs.ac.intervalIntegrable_deriv.aestronglyMeasurable_restrict_uIoc.aemeasurable
    have hv := (hs.ac.continuousOn.intervalIntegrable (μ := volume))
      |>.aestronglyMeasurable_restrict_uIoc.aemeasurable
    exact (hw'.div (aemeasurable_const.mul
      (aemeasurable_const.add ((aemeasurable_const.mul hd).mul hv)))).aestronglyMeasurable
  have hE : IntervalIntegrable E volume 0 τ := by
    refine (hi.div_const (Tm ^ 2)).mono_fun' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
    rw [uIoc_of_le hτ.le] at hx
    have h := hp x (Ioc_subset_Icc_self hx)
    rw [Real.norm_eq_abs, abs_of_nonneg h.1, le_div_iff₀ (by positivity), mul_comm]
    exact h.2.1
  refine ⟨hE, ?_, ?_⟩
  · have h := intervalIntegral.integral_mono_on hτ.le (hE.const_mul (Tm ^ 2)) hi
      (fun x hx => (hp x hx).2.1)
    rw [intervalIntegral.integral_const_mul] at h
    change Tm ^ 2 * (m ^ 2 / k * ∫ t in (0 : ℝ)..τ, E t) ≤ m ^ 2 / k * ∫ t in (0 : ℝ)..τ, W t
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  · have h := intervalIntegral.integral_mono_on hτ.le hi (hE.const_mul ((1 + ε) * Tm ^ 2))
      (fun x hx => (hp x hx).2.2)
    rw [intervalIntegral.integral_const_mul] at h
    change m ^ 2 / k * (∫ t in (0 : ℝ)..τ, W t) ≤
      (1 + ε) * (Tm ^ 2 * (m ^ 2 / k * ∫ t in (0 : ℝ)..τ, E t))
    rw [← mul_assoc (1 + ε), mul_left_comm ((1 + ε) * Tm ^ 2)]
    exact mul_le_mul_of_nonneg_left h (by positivity)

/-- The quadratic optimum is within a factor 1 + ε of the entropy cost of
every comparison stroke with relative wall superheat in [0, ε]. -/
theorem optimal_near_entropy {Tm ε : ℝ} (hTm : 0 < Tm) (hm : 0 < m) (hk : 0 < k)
    (hH : 0 < H) (hτ : 0 < τ) (hs : Admissible H τ s)
    (hw : ∀ t ∈ Icc 0 τ, superheat m k s t ∈ Icc 0 (ε * Tm)) :
    entropyProduction Tm m k τ (optimalFront H τ) ≤
      (1 + ε) * entropyProduction Tm m k τ s := by
  have ho := optimalFront_admissible hH hτ
  have hwo : ∀ x ∈ Icc 0 τ, superheat m k (optimalFront H τ) x ∈
      Icc 0 (2 / 3 * (m * H ^ 2) / (k * τ) / Tm * Tm) := by
    intro x hx
    rw [div_mul_cancel₀ _ hTm.ne', ← temperature_wall Tm m k (ho.range hx).1]
    exact (optimal_wall_law Tm hm hk hH hτ hx).2
  apply le_of_mul_le_mul_left _ (pow_pos hTm 2)
  rw [mul_left_comm (Tm ^ 2) (1 + ε)]
  exact (small_superheat_comparison hTm hk hτ ho hwo).2.1.trans
    (((unique_minimizer hm hk hH hτ).2 s hs).1.trans
      (small_superheat_comparison hTm hk hτ hs hw).2.2)

end

end Melting.Sharp
