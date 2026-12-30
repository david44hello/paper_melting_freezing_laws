-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions
public import Melting.PeriodicIBP

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ContDiff
namespace Melting.Periodic

/-! Sharpness on any fixed cell. Use the stream function
t² A(z) sin(k(x + z) + b), with t k = 1 and k Lx an integer multiple of 2π.
The smooth cutoff A is supported in the middle half of the slab.
Adding the squared energies for phases 0 and π/2 eliminates the oscillations. -/

def cutoff : ContDiffBump (1/2 : ℝ) :=
  ⟨1/8, 1/4, by norm_num, by norm_num⟩

def profile (H z : ℝ) : ℝ := cutoff (z / H)

def window (H : ℝ) (p : Point) : ℝ := profile H (p 2)

def slope (H : ℝ) (p : Point) : ℝ := deriv (profile H) (p 2)

def curv (H : ℝ) (p : Point) : ℝ := deriv (deriv (profile H)) (p 2)

def phase (k b : ℝ) (p : Point) : ℝ := k * (p 0 + p 2) + b

def rollX (H t k b : ℝ) (p : Point) : ℝ :=
  t^2 * slope H p * sin (phase k b p) + t * window H p * cos (phase k b p)

def rollZ (H t k b : ℝ) (p : Point) : ℝ :=
  (-t) * window H p * cos (phase k b p)

def roll (H t k b : ℝ) : Fin 3 → Point → ℝ :=
  ![rollX H t k b, fun _ => 0, rollZ H t k b]

/-- Squared gradient at a point, with the same ordering as `gradientNorm`. -/
def density (v : Fin 3 → Point → ℝ) (p : Point) : ℝ :=
  D 0 (v 0) p ^ 2 + D 1 (v 0) p ^ 2 + D 2 (v 0) p ^ 2 +
  D 0 (v 1) p ^ 2 + D 1 (v 1) p ^ 2 + D 2 (v 1) p ^ 2 +
  D 0 (v 2) p ^ 2 + D 1 (v 2) p ^ 2 + D 2 (v 2) p ^ 2

def vertPair (H t : ℝ) (p : Point) : ℝ :=
  window H p ^ 2 + (t * slope H p)^2

def totalPair (H t : ℝ) (p : Point) : ℝ :=
  2 * vertPair H t p + window H p ^ 2 +
    (t^2 * curv H p - window H p)^2 + (2 * t * slope H p)^2

variable {L : Point} {H t k b : ℝ}

theorem profile_reg (H : ℝ) : ContDiff ℝ ∞ (profile H) :=
  cutoff.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun z : ℝ => z / H))

theorem deriv_reg {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  ContDiff.deriv' (by simpa using hf)

theorem window_reg (H : ℝ) : ContDiff ℝ ∞ (window H) :=
  (profile_reg H).comp (by fun_prop : ContDiff ℝ ∞ (fun p : Point => p 2))

theorem slope_reg (H : ℝ) : ContDiff ℝ ∞ (slope H) :=
  (deriv_reg (profile_reg H)).comp (by fun_prop : ContDiff ℝ ∞ (fun p : Point => p 2))

theorem curv_reg (H : ℝ) : ContDiff ℝ ∞ (curv H) :=
  (deriv_reg (deriv_reg (profile_reg H))).comp
    (by fun_prop : ContDiff ℝ ∞ (fun p : Point => p 2))

/-- Both velocity components vanish off a fixed compact vertical interval.
There is no horizontal cutoff on the torus. -/
theorem roll_support (H t k b : ℝ) (i : Fin 3) (p : Point)
    (hp : p 2 / H ∉ Icc (1/4 : ℝ) (3/4)) : roll H t k b i p = 0 := by
  have hd : cutoff.rOut < dist (p 2 / H) (1/2) := by
    rw [Real.dist_eq]
    change 1/4 < |p 2 / H - 1/2|
    by_contra! h
    exact hp ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩
  have he : profile H =ᶠ[𝓝 (p 2)] (fun _ => 0) := by
    have hc : Continuous fun z : ℝ => dist (z / H) (1/2) := by fun_prop
    filter_upwards [(hc.tendsto _).eventually (lt_mem_nhds hd)] with z hz
    exact cutoff.zero_of_le_dist (le_of_lt hz)
  have hw : window H p = 0 := he.eq_of_nhds
  have hs : slope H p = 0 := by simpa [slope] using he.deriv_eq
  fin_cases i <;> simp [roll, rollX, rollZ, hw, hs]

theorem smooth_roll (t b : ℝ) {n : ℕ} (hk : k * L 0 = n * (2 * π)) (i : Fin 3) :
    Smooth L (roll (L 2) t k b i) := by
  constructor
  · have ha := window_reg (L 2)
    have hb := slope_reg (L 2)
    fin_cases i <;> simp [roll]
    · unfold rollX phase
      fun_prop
    · exact contDiff_const
    · unfold rollZ phase
      fun_prop
  · intro j hj p
    fin_cases j
    · have he : phase k b (p + Pi.single 0 (L 0)) = phase k b p + n * (2 * π) := by
        simp [phase, Pi.single_eq_of_ne, ← hk]
        ring
      fin_cases i <;>
        simp [roll, rollX, rollZ, slope, window, he, sin_add_nat_mul_two_pi,
          cos_add_nat_mul_two_pi, Pi.single_eq_of_ne]
    · fin_cases i <;> simp [roll, rollX, rollZ, slope, window, phase, Pi.single_eq_of_ne]
    · exact (hj rfl).elim
  · intro p hp
    apply roll_support
    by_cases h : L 2 = 0
    · norm_num [h]
    rcases hp with hp | hp <;> norm_num [hp, h]

theorem fderiv_coord (p : Point) (i : Fin 3) :
    fderiv ℝ (fun q : Point => q i) p = ContinuousLinearMap.proj i :=
  (hasFDerivAt_apply i p).fderiv

theorem D_height {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : Point) (i : Fin 3) :
    D i (fun q => f (q 2)) p = deriv f (p 2) * (Pi.single i 1 : Point) 2 := by
  have h := (hf.differentiable (by simp) (p 2)).hasDerivAt.comp_hasFDerivAt p
    (hasFDerivAt_apply 2 p (𝕜 := ℝ))
  change fderiv ℝ (f ∘ fun q : Point => q 2) p (Pi.single i 1) = _
  rw [h.fderiv]
  simp

theorem D_window (H : ℝ) (p : Point) (i : Fin 3) :
    D i (window H) p = slope H p * (Pi.single i (1 : ℝ) : Point) 2 :=
  D_height (profile_reg H) p i

theorem D_slope (H : ℝ) (p : Point) (i : Fin 3) :
    D i (slope H) p = curv H p * (Pi.single i (1 : ℝ) : Point) 2 :=
  D_height (deriv_reg (profile_reg H)) p i

theorem D_phase (k b : ℝ) (p : Point) (i : Fin 3) :
    D i (phase k b) p = k * ((Pi.single i 1 : Point) 0 + (Pi.single i 1 : Point) 2) := by
  unfold D phase
  simp (disch := fun_prop) only [fderiv_fun_mul, fderiv_fun_add, fderiv_coord]
  simp [mul_add]

theorem D_rollX (ht : t * k = 1) (H b : ℝ) (p : Point) (i : Fin 3) :
    D i (rollX H t k b) p =
      (t^2 * curv H p * sin (phase k b p) + t * slope H p * cos (phase k b p)) *
        (Pi.single i 1 : Point) 2 +
      (t * slope H p * cos (phase k b p) - window H p * sin (phase k b p)) *
        ((Pi.single i 1 : Point) 0 + (Pi.single i 1 : Point) 2) := by
  have hw := D_window H p i
  have hs := D_slope H p i
  have hp := D_phase k b p i
  unfold D at hw hs hp ⊢
  unfold rollX
  have dw : DifferentiableAt ℝ (window H) p := (window_reg H).differentiable (by simp) p
  have ds : DifferentiableAt ℝ (slope H) p := (slope_reg H).differentiable (by simp) p
  have dp : DifferentiableAt ℝ (phase k b) p := by unfold phase; fun_prop
  simp (disch := fun_prop) only [fderiv_fun_mul, fderiv_fun_add, fderiv_cos, fderiv_sin]
  simp [hw, hs, hp]
  linear_combination (t * slope H p * cos (phase k b p) - window H p * sin (phase k b p)) *
    ((Pi.single i 1 : Point) 0 + (Pi.single i 1 : Point) 2) * ht

theorem D_rollZ (ht : t * k = 1) (H b : ℝ) (p : Point) (i : Fin 3) :
    D i (rollZ H t k b) p =
      -(t * slope H p * cos (phase k b p)) * (Pi.single i 1 : Point) 2 +
      window H p * sin (phase k b p) *
        ((Pi.single i 1 : Point) 0 + (Pi.single i 1 : Point) 2) := by
  have hw := D_window H p i
  have hp := D_phase k b p i
  unfold D at hw hp ⊢
  unfold rollZ
  have dw : DifferentiableAt ℝ (window H) p := (window_reg H).differentiable (by simp) p
  have dp : DifferentiableAt ℝ (phase k b) p := by unfold phase; fun_prop
  simp (disch := fun_prop) only [fderiv_fun_mul, fderiv_cos]
  simp [hw, hp]
  linear_combination window H p * sin (phase k b p) *
    ((Pi.single i 1 : Point) 0 + (Pi.single i 1 : Point) 2) * ht

theorem D_zero (i : Fin 3) (p : Point) : D i (fun _ => 0) p = 0 := by
  simp [D]

theorem roll_div_free (ht : t * k = 1) (H b : ℝ) (p : Point) :
    D 0 (roll H t k b 0) p + D 1 (roll H t k b 1) p + D 2 (roll H t k b 2) p = 0 := by
  simp [roll, D_rollX ht, D_rollZ ht, D_zero, Pi.single_eq_of_ne]

theorem roll_density (ht : t * k = 1) (H b : ℝ) (p : Point) :
    density (roll H t k b) p =
      2 * (D 2 (roll H t k b 2) p)^2 +
      (window H p * sin (phase k b p))^2 +
      ((t^2 * curv H p - window H p) * sin (phase k b p) +
        2 * t * slope H p * cos (phase k b p))^2 := by
  simp [density, roll, D_rollX ht, D_rollZ ht, D_zero, Pi.single_eq_of_ne]
  ring

theorem pair_vertical (ht : t * k = 1) (H : ℝ) (p : Point) :
    D 2 (roll H t k 0 2) p ^ 2 + D 2 (roll H t k (π / 2) 2) p ^ 2 =
      vertPair H t p := by
  simp [vertPair, roll, D_rollZ ht, Pi.single_eq_of_ne, phase, sin_add_pi_div_two,
    cos_add_pi_div_two]
  linear_combination (window H p ^ 2 + (t * slope H p)^2) *
    sin_sq_add_cos_sq (k * (p 0 + p 2))

theorem pair_total (ht : t * k = 1) (H : ℝ) (p : Point) :
    density (roll H t k 0) p + density (roll H t k (π / 2)) p = totalPair H t p := by
  rw [roll_density ht, roll_density ht, totalPair, ← pair_vertical ht]
  simp only [phase, add_zero, sin_add_pi_div_two, cos_add_pi_div_two]
  linear_combination (window H p ^ 2 + (t^2 * curv H p - window H p)^2 +
    (2 * t * slope H p)^2) * sin_sq_add_cos_sq (k * (p 0 + p 2))

end Melting.Periodic
