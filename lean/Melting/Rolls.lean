-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions

@[expose] public section

/-! Sharpness in Lemma 3.1. We use Cartesian components of vector fields and the
Frobenius norm of their gradients. A cutoff is defined on all of Euclidean space
with compact support contained in the given open set.

`average_one` integrates a bounded primitive in one coordinate. Applying it
in x and then z gives the quarter factor in `average_pattern`.
`DD_stream` separates the leading oscillation from derivatives of the cutoff.
Their contribution to each squared norm is at most linear in frequency.
`exists_sharp_rolls` and `sharpness` state the conclusions in L²(Ω). -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace Melting.Rolls

def S (k : ℝ) (i : Fin 3) : Scalar := fun p => Real.sin (k * p i)
def C (k : ℝ) (i : Fin 3) : Scalar := fun p => Real.cos (k * p i)

def wave (b : Bool) (k : ℝ) (i : Fin 3) : Scalar := if b then C k i else S k i

def pattern (b : Bool) (k : ℝ) : Scalar := wave b k 0 * wave b k 2

/-- The exact streamfunction of the paper (frequency zero gives the zero field). -/
def stream (η : Scalar) (k : ℝ) : Scalar := fun p => k⁻¹ * (η * pattern false k) p

/-- Components in x, y, z order. -/
def roll (η : Scalar) (k : ℝ) : Field :=
  ![D 2 (stream η k), 0, -D 0 (stream η k)]

def slope (k : ℝ) (j : Fin 3) : Scalar :=
  if j = 0 then C k 0 * S k 2 else if j = 2 then S k 0 * C k 2 else 0

def curvature (k : ℝ) (i j : Fin 3) : Scalar :=
  if i = 1 ∨ j = 1 then 0 else if i = j then -pattern false k else pattern true k

abbrev L2Matrix (Ω : Set X) :=
  PiLp 2 (fun _ : Fin 3 => PiLp 2 (fun _ : Fin 3 => Lp ℝ 2 (volume.restrict Ω)))

/-- The derivative, indexed first by velocity component and then by coordinate,
as a 3 by 3 matrix of equivalence classes in L²(Ω). -/
def gradL2 {Ω : Set X} {u : Field} (hu : Solenoidal Ω u) : L2Matrix Ω :=
  WithLp.toLp 2 fun j => WithLp.toLp 2 fun i =>
    have hc : Smooth (D i (u j)) :=
      ((hu.1 j).1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hs : HasCompactSupport (D i (u j)) := (hu.1 j).2.1.fderiv_apply ℝ (axis i)
    have h : MemLp (D i (u j)) 2 (volume.restrict Ω) :=
      hc.continuous.memLp_of_hasCompactSupport hs
    h.toLp (D i (u j))

/-- A signed primitive for twice the centered squared sine or cosine. -/
def primitive (b : Bool) (k : ℝ) (i : Fin 3) : Scalar :=
  if b then S k i * C k i else -(S k i * C k i)

/-- The constants here only involve the fixed cutoff. -/
def variation (η : Scalar) (i : Fin 3) : ℝ := ∫ p, |D i (η * η) p|

def averagingCost (η : Scalar) : ℝ := variation η 0 / 2 + variation η 2 / 4

/-- The four nonzero leading terms all have the same mean square. -/
def leading (Ω : Set X) (η : Scalar) (i j : Fin 3) : ℝ :=
  if i = 1 ∨ j = 1 then 0 else sqL2 Ω η / 4

/-- A common majorant of the lower-order terms for all frequencies at least one. -/
def remainderBound (η : Scalar) (i j : Fin 3) : Scalar :=
  |D i η| + |D j η| + |D i (D j η)|

def cutoffCost (η : Scalar) (i j : Fin 3) : ℝ :=
  ∫ p, remainderBound η i j p * (2 * |η p| + remainderBound η i j p)

def entryCost (η : Scalar) (i j : Fin 3) : ℝ :=
  cutoffCost η i j + averagingCost η

def totalCost (η : Scalar) : ℝ :=
  (∑ i, entryCost η i 2) + ∑ i, entryCost η i 0

/-! ### Partial derivatives and admissibility -/

variable {Ω : Set X} {η f g : Scalar} {k : ℝ}

theorem smooth_D (hf : Smooth f) (i : Fin 3) : Smooth (D i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem test_D (hf : Test Ω f) (i : Fin 3) : Test Ω (D i f) :=
  ⟨smooth_D hf.1 i, hf.2.1.fderiv_apply ℝ (axis i),
    (tsupport_fderiv_apply_subset ℝ (axis i)).trans hf.2.2⟩

theorem test_memLp (hf : Test Ω f) : MemLp f 2 (volume.restrict Ω) :=
  hf.1.continuous.memLp_of_hasCompactSupport hf.2.1

theorem D_mul (i : Fin 3) (hf : Smooth f) (hg : Smooth g) :
    D i (f * g) = f * D i g + g * D i f := by
  ext p
  unfold D
  rw [fderiv_mul (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]
  simp

theorem D_add (i : Fin 3) (hf : Smooth f) (hg : Smooth g) :
    D i (f + g) = D i f + D i g := by
  ext p
  unfold D
  rw [fderiv_add (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]
  simp

theorem D_const_mul (i : Fin 3) (a : ℝ) (hf : Smooth f) :
    D i (fun p => a * f p) = fun p => a * D i f p := by
  ext p
  unfold D
  rw [fderiv_const_mul (hf.differentiable (by simp) p)]
  simp

theorem D_neg (i : Fin 3) (f : Scalar) : D i (-f) = -D i f := by
  ext p
  simp [D, fderiv_neg]

theorem D_zero (i : Fin 3) : D i 0 = 0 := by
  ext p
  simp [D]

theorem D_comm (hf : Smooth f) (i j : Fin 3) : D i (D j f) = D j (D i f) := by
  have h := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  ext p
  unfold D
  rw [fderiv_clm_apply (h p) (differentiableAt_const _),
      fderiv_clm_apply (h p) (differentiableAt_const _)]
  simpa using (hf.contDiffAt (x := p)).isSymmSndFDerivAt (by simp) (axis i) (axis j)

theorem smooth_angle (k : ℝ) (j : Fin 3) : Smooth (fun p => k * p j) :=
  contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff

theorem smooth_S (k : ℝ) (j : Fin 3) : Smooth (S k j) := (smooth_angle k j).sin

theorem smooth_C (k : ℝ) (j : Fin 3) : Smooth (C k j) := (smooth_angle k j).cos

theorem smooth_wave (b : Bool) (k : ℝ) (j : Fin 3) : Smooth (wave b k j) := by
  cases b
  · exact smooth_S k j
  · exact smooth_C k j

theorem smooth_pattern (b : Bool) (k : ℝ) : Smooth (pattern b k) :=
  (smooth_wave b k 0).mul (smooth_wave b k 2)

theorem test_stream (hη : Test Ω η) (k : ℝ) : Test Ω (stream η k) := by
  change Test Ω ((fun _ => k⁻¹) * (η * pattern false k))
  exact ⟨contDiff_const.mul (hη.1.mul (smooth_pattern false k)), hη.2.1.mul_right.mul_left,
    tsupport_mul_subset_right.trans (tsupport_mul_subset_left.trans hη.2.2)⟩

theorem solenoidal_roll (hη : Test Ω η) (k : ℝ) : Solenoidal Ω (roll η k) := by
  have h := test_stream hη k
  constructor
  · intro j
    fin_cases j
    · exact test_D h 2
    · change Test Ω 0
      exact ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
    · have ht := test_D h 0
      exact ⟨ht.1.neg, ht.2.1.neg,
        (tsupport_comp_subset (g := fun r : ℝ => -r) neg_zero _).trans ht.2.2⟩
  · intro p
    simp [Fin.sum_univ_succ, roll, D_zero, D_neg, D_comm h.1 0 2]

/-! ### The differentiated oscillations -/

theorem D_angle (k : ℝ) (i j : Fin 3) (p : X) :
    D i (fun q => k * q j) p = if i = j then k else 0 := by
  let L : X →L[ℝ] ℝ := EuclideanSpace.proj j
  change fderiv ℝ (fun q => k * L q) p (axis i) = _
  rw [fderiv_const_mul L.differentiableAt, L.hasFDerivAt.fderiv]
  by_cases hij : i = j <;> simp [axis, L, hij, Ne.symm]

theorem D_S (k : ℝ) (i j : Fin 3) (p : X) :
    D i (S k j) p = C k j p * (if i = j then k else 0) := by
  unfold D S
  rw [fderiv_sin ((smooth_angle k j).differentiable (by simp) p), ← D_angle k i j p]
  rfl

theorem D_C (k : ℝ) (i j : Fin 3) (p : X) :
    D i (C k j) p = -S k j p * (if i = j then k else 0) := by
  unfold D C
  rw [fderiv_cos ((smooth_angle k j).differentiable (by simp) p), ← D_angle k i j p]
  rfl

theorem smooth_slope (k : ℝ) (j : Fin 3) : Smooth (slope k j) := by
  unfold slope
  split_ifs
  · exact (smooth_C k 0).mul (smooth_S k 2)
  · exact (smooth_S k 0).mul (smooth_C k 2)
  · exact contDiff_const

theorem smooth_curvature (k : ℝ) (i j : Fin 3) : Smooth (curvature k i j) := by
  unfold curvature
  split_ifs
  · exact contDiff_const
  · exact (smooth_pattern false k).neg
  · exact smooth_pattern true k

theorem D_pattern (k : ℝ) (i : Fin 3) (p : X) :
    D i (pattern false k) p = k * slope k i p := by
  change D i (S k 0 * S k 2) p = _
  rw [D_mul i (smooth_S k 0) (smooth_S k 2)]
  fin_cases i <;> simp [slope, D_S] <;> ring

theorem D_slope (k : ℝ) (i j : Fin 3) (p : X) :
    D i (slope k j) p = k * curvature k i j p := by
  fin_cases j
  · change D i (C k 0 * S k 2) p = _
    rw [D_mul i (smooth_C k 0) (smooth_S k 2)]
    fin_cases i <;> simp [curvature, pattern, wave, D_S, D_C] <;> ring
  · simp [slope, D_zero, curvature]
  · change D i (S k 0 * C k 2) p = _
    rw [D_mul i (smooth_S k 0) (smooth_C k 2)]
    fin_cases i <;> simp [curvature, pattern, wave, D_S, D_C] <;> ring

theorem D_stream (hη : Smooth η) (hk : k ≠ 0) (j : Fin 3) :
    D j (stream η k) =
      η * slope k j + (fun p => k⁻¹ * (D j η * pattern false k) p) := by
  unfold stream
  rw [D_const_mul (f := η * pattern false k) j k⁻¹ (hη.mul (smooth_pattern false k)),
    D_mul j hη (smooth_pattern false k)]
  ext p
  simp only [Pi.mul_apply, Pi.add_apply, D_pattern]
  field_simp

theorem DD_stream (hη : Smooth η) (hk : k ≠ 0) (i j : Fin 3) (p : X) :
    D i (D j (stream η k)) p =
      k * (η p * curvature k i j p) +
      (D i η p * slope k j p + D j η p * slope k i p +
       k⁻¹ * (D i (D j η) p * pattern false k p)) := by
  have ha : Smooth (η * slope k j) := hη.mul (smooth_slope k j)
  have hb : Smooth (D j η * pattern false k) := (smooth_D hη j).mul (smooth_pattern false k)
  have hc : Smooth (fun p => k⁻¹ * (D j η * pattern false k) p) := contDiff_const.mul hb
  rw [D_stream hη hk j, D_add i ha hc,
    D_mul i hη (smooth_slope k j),
    D_const_mul i k⁻¹ hb,
    D_mul i (smooth_D hη j) (smooth_pattern false k)]
  simp only [Pi.mul_apply, Pi.add_apply, D_pattern, D_slope]
  field_simp
  ring

/-! ### Quantitative averaging by integration by parts -/

theorem abs_mul_unit {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem abs_S (k : ℝ) (i : Fin 3) (p : X) : |S k i p| ≤ 1 := Real.abs_sin_le_one _

theorem abs_C (k : ℝ) (i : Fin 3) (p : X) : |C k i p| ≤ 1 := Real.abs_cos_le_one _

theorem abs_wave (b : Bool) (k : ℝ) (i : Fin 3) (p : X) : |wave b k i p| ≤ 1 := by
  cases b
  · exact abs_S k i p
  · exact abs_C k i p

theorem abs_pattern (b : Bool) (k : ℝ) (p : X) : |pattern b k p| ≤ 1 :=
  abs_mul_unit (abs_wave b k 0 p) (abs_wave b k 2 p)

theorem abs_slope (k : ℝ) (i : Fin 3) (p : X) : |slope k i p| ≤ 1 := by
  unfold slope
  split_ifs
  · exact abs_mul_unit (abs_C k 0 p) (abs_S k 2 p)
  · exact abs_mul_unit (abs_S k 0 p) (abs_C k 2 p)
  · simp

theorem abs_curvature (k : ℝ) (i j : Fin 3) (p : X) : |curvature k i j p| ≤ 1 := by
  unfold curvature
  split_ifs
  · simp
  · simpa using abs_pattern false k p
  · exact abs_pattern true k p

theorem test_sqL2 (hf : Test Ω f) : sqL2 Ω f = ∫ p, (f p)^2 := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro p hp
  rw [image_eq_zero_of_notMem_tsupport (show p ∉ tsupport f from mt (@hf.2.2 p) hp)]
  norm_num

theorem test_integrable_sq (hf : Test Ω f) : Integrable (fun p => (f p)^2) := by
  simp_rw [sq]
  exact (hf.1.continuous.mul hf.1.continuous).integrable_of_hasCompactSupport
    hf.2.1.mul_right

theorem test_mul (hf : Test Ω f) (hg : Smooth g) : Test Ω (f * g) :=
  ⟨hf.1.mul hg, hf.2.1.mul_right, tsupport_mul_subset_left.trans hf.2.2⟩

theorem test_ibp (hf : Test Ω f) (hg : Smooth g) (i : Fin 3) :
    (∫ p, f p * D i g p) = - ∫ p, D i f p * g p := by
  have hd := test_D hf i
  exact
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := f) (g := g) (v := axis i)
      ((hd.1.continuous.mul hg.continuous).integrable_of_hasCompactSupport hd.2.1.mul_right)
      ((hf.1.continuous.mul (smooth_D hg i).continuous).integrable_of_hasCompactSupport
        hf.2.1.mul_right)
      ((hf.1.continuous.mul hg.continuous).integrable_of_hasCompactSupport hf.2.1.mul_right)
      (fun p _ => hf.1.differentiable (by simp) p) (fun p _ => hg.differentiable (by simp) p)

/-- The classical partial derivatives of test functions also represent their
weak derivatives on the open set, with no regularity requirement on its boundary. -/
theorem test_weak_partial (hf : Test Ω f) (hg : Smooth g) (i : Fin 3) :
    (∫ p in Ω, f p * D i g p) = - ∫ p in Ω, D i f p * g p := by
  have h (u v : Scalar) (hu : Test Ω u) :
      (∫ p in Ω, u p * v p) = ∫ p, u p * v p := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    rw [image_eq_zero_of_notMem_tsupport (show p ∉ tsupport u from mt (@hu.2.2 p) hp), zero_mul]
  rw [h f _ hf, h _ g (test_D hf i)]
  exact test_ibp hf hg i

theorem ibp_bound (hf : Test Ω f) (hg : Smooth g) (h : ∀ p, |g p| ≤ 1) (i : Fin 3) :
    |∫ p, f p * D i g p| ≤ ∫ p, |D i f p| := by
  have hd := test_D hf i
  rw [test_ibp hf hg i, abs_neg, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le
    (hd.1.continuous.abs.integrable_of_hasCompactSupport hd.2.1.abs)
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (h p)

theorem smooth_primitive (b : Bool) (k : ℝ) (i : Fin 3) : Smooth (primitive b k i) := by
  have h := (smooth_S k i).mul (smooth_C k i)
  cases b
  · exact h.neg
  · exact h

theorem abs_primitive (b : Bool) (k : ℝ) (i : Fin 3) (p : X) :
    |primitive b k i p| ≤ 1 := by
  have h := abs_mul_unit (abs_S k i p) (abs_C k i p)
  cases b <;> simpa [primitive] using h

theorem D_primitive (b : Bool) (k : ℝ) (i : Fin 3) (p : X) :
    D i (primitive b k i) p = k * (2 * wave b k i p ^ 2 - 1) := by
  have trig : S k i p ^ 2 + C k i p ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  cases b <;> simp [primitive, wave, D_neg, D_mul i (smooth_S k i) (smooth_C k i), D_S, D_C]
  · linear_combination -k * trig
  · linear_combination -k * trig

theorem average_one (hη : Test Ω η) (b : Bool) (k : ℝ) (i : Fin 3)
    (hg : Smooth g) (hg1 : ∀ p, |g p| ≤ 1) (hg0 : D i g = 0) :
    |k * (2 * sqL2 Ω (η * (wave b k i * g)) - sqL2 Ω (η * g))| ≤ variation η i := by
  have hs : Smooth (wave b k i * g) := (smooth_wave b k i).mul hg
  have ht := test_mul hη hs
  have hu := test_mul hη hg
  let P := primitive b k i
  have hp : Smooth P := smooth_primitive b k i
  have hgg : Smooth (g * g) := hg.mul hg
  have hbound : ∀ p, |(P * (g * g)) p| ≤ 1 := fun p =>
    abs_mul_unit (abs_primitive b k i p) (abs_mul_unit (hg1 p) (hg1 p))
  have h := ibp_bound (test_mul hη hη.1) (g := P * (g * g)) (hp.mul hgg) hbound i
  rw [test_sqL2 ht, test_sqL2 hu, ← integral_const_mul,
    ← integral_sub ((test_integrable_sq ht).const_mul _) (test_integrable_sq hu),
    ← integral_const_mul]
  refine le_trans (le_of_eq (congrArg abs ?_)) h
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  rw [D_mul i hp hgg, D_mul i hg hg, hg0]
  simp only [P, Pi.mul_apply, Pi.add_apply, Pi.zero_apply, D_primitive]
  ring

theorem D_orthogonal (b : Bool) (k : ℝ) : D 0 (wave b k 2) = 0 := by
  ext p
  cases b <;> simp [wave, D_S, D_C]

theorem average_pattern (hη : Test Ω η) (b : Bool) (k : ℝ) :
    |k * (sqL2 Ω (η * pattern b k) - sqL2 Ω η / 4)| ≤ averagingCost η := by
  have hx := average_one hη b k 0 (smooth_wave b k 2) (abs_wave b k 2) (D_orthogonal b k)
  have hz := average_one hη b k 2 (g := 1) contDiff_const (by simp)
    (by ext p; simp [D])
  rw [mul_one, mul_one] at hz
  unfold pattern averagingCost
  rw [abs_le] at hx hz ⊢
  constructor <;> linarith

theorem averagingCost_nonneg (η : Scalar) : 0 ≤ averagingCost η := by
  have hv (i : Fin 3) : 0 ≤ variation η i := integral_nonneg fun _ => abs_nonneg _
  exact add_nonneg (div_nonneg (hv 0) (by norm_num)) (div_nonneg (hv 2) (by norm_num))

theorem average_curvature (hη : Test Ω η) (k : ℝ) (i j : Fin 3) :
    |k * (sqL2 Ω (η * curvature k i j) - leading Ω η i j)| ≤ averagingCost η := by
  unfold curvature leading
  split_ifs
  · simpa [sqL2] using averagingCost_nonneg η
  · simpa [sqL2] using average_pattern hη false k
  · exact average_pattern hη true k

/-! ### Control of the differentiated cutoff -/

theorem remainder_integrable (hη : Test Ω η) (i j : Fin 3) :
    Integrable (fun p => remainderBound η i j p * (2 * |η p| + remainderBound η i j p)) := by
  have hi := test_D hη i
  have hj := test_D hη j
  have hij := test_D hj i
  have hc : Continuous (remainderBound η i j) :=
    (hi.1.continuous.abs.add hj.1.continuous.abs).add hij.1.continuous.abs
  have hs : HasCompactSupport (remainderBound η i j) :=
    (hi.2.1.abs.add hj.2.1.abs).add hij.2.1.abs
  exact (hc.mul ((continuous_const.mul hη.1.continuous.abs).add hc)).integrable_of_hasCompactSupport
    hs.mul_right

theorem entryCost_nonneg (η : Scalar) (i j : Fin 3) : 0 ≤ entryCost η i j := by
  apply add_nonneg _ (averagingCost_nonneg η)
  apply integral_nonneg
  intro p
  simp [remainderBound]
  positivity

theorem remainder_le (hη : Smooth η) (hk : 1 ≤ k) (i j : Fin 3) (p : X) :
    |D i (D j (stream η k)) p - k * (η p * curvature k i j p)| ≤ remainderBound η i j p := by
  have hk' : 0 < k := by linarith
  rw [DD_stream hη hk'.ne', add_sub_cancel_left]
  have hm {a b : ℝ} (hb : |b| ≤ 1) : |a * b| ≤ |a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hb
  have hi : |k⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr hk')]
    exact inv_le_one_of_one_le₀ hk
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (hm (abs_slope k j p)) (hm (abs_slope k i p)))) ?_)
  rw [mul_comm k⁻¹]
  exact (hm hi).trans (hm (abs_pattern false k p))

theorem square_error {a b m r : ℝ} (hk : 1 ≤ k) (ha : |a - k * b| ≤ m) (hb : |b| ≤ r) :
    |a^2 - k^2 * b^2| ≤ k * (m * (2 * r + m)) := by
  have hm := (abs_nonneg _).trans ha
  have hk' : 0 ≤ k := by linarith
  have h : |a + k * b| ≤ k * (2 * r + m) := by
    rw [show a + k * b = a - k * b + (2*k)*b by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*k)]
    linarith [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*k),
      mul_le_mul_of_nonneg_right hk hm]
  rw [show a^2 - k^2 * b^2 = (a - k*b) * (a + k*b) by ring, abs_mul]
  exact (mul_le_mul ha h (abs_nonneg _) hm).trans_eq (by ring)

theorem cutoff_error (hη : Test Ω η) (hk : 1 ≤ k) (i j : Fin 3) :
    |sqL2 Ω (D i (D j (stream η k))) - k^2 * sqL2 Ω (η * curvature k i j)| ≤
      k * cutoffCost η i j := by
  have ht := test_D (test_D (test_stream hη k) j) i
  have hu := test_mul hη (smooth_curvature k i j)
  unfold cutoffCost
  rw [test_sqL2 ht, test_sqL2 hu, ← integral_const_mul,
    ← integral_sub (test_integrable_sq ht) ((test_integrable_sq hu).const_mul _),
    ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((remainder_integrable hη i j).const_mul k)
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  apply square_error hk (remainder_le hη.1 hk i j p)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_curvature k i j p)

theorem entry_error (hη : Test Ω η) (hk : 1 ≤ k) (i j : Fin 3) :
    |sqL2 Ω (D i (D j (stream η k))) - k^2 * leading Ω η i j| ≤ k * entryCost η i j := by
  have h' := cutoff_error hη hk i j
  rw [abs_le] at h' ⊢
  have h₁ := mul_le_mul_of_nonneg_left
    (abs_le.mp (average_curvature hη k i j)).1 (by linarith : 0 ≤ k)
  have h₂ := mul_le_mul_of_nonneg_left
    (abs_le.mp (average_curvature hη k i j)).2 (by linarith : 0 ≤ k)
  unfold entryCost
  constructor <;> linarith

/-! ### Summing the nine entries and controlling the quotient -/

theorem sqL2_neg (Ω : Set X) (f : Scalar) : sqL2 Ω (-f) = sqL2 Ω f := by
  simp [sqL2]

theorem sqL2_zero (Ω : Set X) : sqL2 Ω 0 = 0 := by
  simp [sqL2]

theorem sqL2_pos (hη : Test Ω η) (hn : η ≠ 0) : 0 < sqL2 Ω η := by
  rw [test_sqL2 hη]
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hn
  exact integral_pos_of_integrable_nonneg_ne_zero (hη.1.continuous.pow 2)
    (test_integrable_sq hη) (fun _ => sq_nonneg _) (x := p) (pow_ne_zero 2 hp)

theorem vertical_error (hη : Test Ω η) (hk : 1 ≤ k) :
    |vertical Ω (roll η k) - k^2 * (sqL2 Ω η / 4)| ≤ k * entryCost η 2 0 := by
  simpa [vertical, roll, D_neg, sqL2_neg, leading] using entry_error hη hk 2 0

theorem energy_error (hη : Test Ω η) (hk : 1 ≤ k) :
    |energy Ω (roll η k) - k^2 * sqL2 Ω η| ≤ k * totalCost η := by
  have h00 := entry_error hη hk 0 0
  have h10 := entry_error hη hk 1 0
  have h20 := entry_error hη hk 2 0
  have h02 := entry_error hη hk 0 2
  have h12 := entry_error hη hk 1 2
  have h22 := entry_error hη hk 2 2
  simp [leading, abs_le] at h00 h10 h20 h02 h12 h22
  simp [energy, roll, Fin.sum_univ_succ, D_neg, D_zero, sqL2_neg, sqL2_zero, totalCost, abs_le]
  constructor <;> linarith

theorem energy_lower (hη : Test Ω η) (hn : η ≠ 0) :
    ∀ᶠ k : ℝ in atTop, k^2 * (sqL2 Ω η / 2) ≤ energy Ω (roll η k) := by
  have hpos := sqL2_pos hη hn
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (2 * totalCost η / sqL2 Ω η)] with k hk h
  have hm := mul_le_mul_of_nonneg_left ((div_le_iff₀ hpos).mp h) (by linarith : 0 ≤ k)
  have he := (abs_le.mp (energy_error hη hk)).1
  linarith

theorem energy_eventually_pos (hη : Test Ω η) (hn : η ≠ 0) :
    ∀ᶠ k : ℝ in atTop, 0 < energy Ω (roll η k) := by
  have hpos := sqL2_pos hη hn
  filter_upwards [eventually_gt_atTop (0 : ℝ), energy_lower hη hn] with k hk h
  exact lt_of_lt_of_le (by positivity) h

open Asymptotics

/-- Quantitative sharpness for any nonzero smooth cutoff from Lemma 3.1. -/
theorem roll_ratio_rate (hη : Test Ω η) (hn : η ≠ 0) :
    (fun k : ℝ => vertical Ω (roll η k) / energy Ω (roll η k) - 1/4)
      =O[atTop] (fun k => k⁻¹) := by
  have hpos := sqL2_pos hη hn
  let B := entryCost η 2 0 + totalCost η / 4
  refine IsBigO.of_bound (B / (sqL2 Ω η / 2)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ), energy_lower hη hn] with k hk hl
  have hk' : 0 < k := by linarith
  have hd : 0 < k^2 * (sqL2 Ω η / 2) := by positivity
  have he := hd.trans_le hl
  have h : |vertical Ω (roll η k) - energy Ω (roll η k) / 4| ≤ k * B := by
    have hv := abs_le.mp (vertical_error hη hk)
    have hg := abs_le.mp (energy_error hη hk)
    unfold B
    rw [abs_le]
    constructor <;> linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk')]
  calc
    _ = |vertical Ω (roll η k) - energy Ω (roll η k) / 4| / energy Ω (roll η k) := by
      rw [← abs_of_pos he, ← abs_div]
      congr 1
      rw [abs_of_pos he]
      field_simp
    _ ≤ k * B / (k^2 * (sqL2 Ω η / 2)) := by
      exact (div_le_div_of_nonneg_right h he.le).trans
        (div_le_div_of_nonneg_left ((abs_nonneg _).trans h) hd hl)
    _ = _ := by field_simp

theorem roll_ratio_limit (hη : Test Ω η) (hn : η ≠ 0) :
    Tendsto (fun k : ℝ => vertical Ω (roll η k) / energy Ω (roll η k)) atTop
      (𝓝 (1/4 : ℝ)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  exact (roll_ratio_rate hη hn).trans_tendsto tendsto_inv_atTop_zero

theorem roll_norm_limit (hη : Test Ω η) (hn : η ≠ 0) :
    Tendsto (fun k : ℝ => Real.sqrt (vertical Ω (roll η k)) /
      Real.sqrt (energy Ω (roll η k))) atTop (𝓝 (1/2 : ℝ)) := by
  have h := (Real.continuous_sqrt.tendsto _).comp (roll_ratio_limit hη hn)
  have hpos (k : ℝ) : 0 ≤ vertical Ω (roll η k) := integral_nonneg fun _ => sq_nonneg _
  have hs : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  simpa only [Function.comp_def, Real.sqrt_div (hpos _), hs] using h

theorem exists_cutoff (ho : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ η : Scalar, Test Ω η ∧ η ≠ 0 := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨η, hs, hc, hd, _, he⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (ho.mem_nhds hp)
  refine ⟨η, ⟨hd, hc, hs⟩, fun h => ?_⟩
  simp [h] at he

/-! ### The same quantities as norms in mathlib's Hilbert spaces -/

theorem test_L2_norm (hf : Test Ω f) : ‖(test_memLp hf).toLp f‖^2 = sqL2 Ω f := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(test_memLp hf).coeFn_toLp] with p hp
  rw [hp, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

variable {u : Field}

theorem gradL2_ae (hu : Solenoidal Ω u) (j i : Fin 3) :
    gradL2 hu j i =ᵐ[volume.restrict Ω] D i (u j) :=
  (test_memLp (test_D (hu.1 j) i)).coeFn_toLp

theorem gradL2_weak_partial (hu : Solenoidal Ω u) (hg : Smooth g) (j i : Fin 3) :
    (∫ p in Ω, u j p * D i g p) = - ∫ p in Ω, gradL2 hu j i p * g p := by
  rw [test_weak_partial (hu.1 j) hg i]
  congr 1
  apply integral_congr_ae
  filter_upwards [gradL2_ae hu j i] with p hp
  rw [hp]

theorem gradL2_trace (hu : Solenoidal Ω u) :
    ∀ᵐ p ∂volume.restrict Ω, ∑ i, gradL2 hu i i p = 0 := by
  filter_upwards [ae_all_iff.2 (fun i => gradL2_ae hu i i)] with p hp
  simpa only [hp] using hu.2 p

theorem gradL2_vertical (hu : Solenoidal Ω u) :
    ‖gradL2 hu 2 2‖^2 = vertical Ω u :=
  test_L2_norm (test_D (hu.1 2) 2)

theorem gradL2_energy (hu : Solenoidal Ω u) :
    ‖gradL2 hu‖^2 = energy Ω u := by
  rw [PiLp.norm_sq_eq_of_L2]
  unfold energy
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ => test_L2_norm (test_D (hu.1 j) i)

theorem gradL2_roll_limit (hη : Test Ω η) (hn : η ≠ 0) :
    Tendsto (fun k : ℝ => ‖gradL2 (solenoidal_roll hη k) 2 2‖ /
      ‖gradL2 (solenoidal_roll hη k)‖) atTop (𝓝 (1/2 : ℝ)) := by
  have h := roll_norm_limit hη hn
  simpa only [← gradL2_vertical (solenoidal_roll hη _), ← gradL2_energy (solenoidal_roll hη _),
    Real.sqrt_sq (norm_nonneg _)] using h

theorem gradL2_roll_rate (hη : Test Ω η) (hn : η ≠ 0) :
    (fun k : ℝ => ‖gradL2 (solenoidal_roll hη k) 2 2‖^2 /
      ‖gradL2 (solenoidal_roll hη k)‖^2 - 1/4) =O[atTop] (fun k => k⁻¹) := by
  simp only [gradL2_vertical, gradL2_energy]
  exact roll_ratio_rate hη hn

theorem gradL2_roll_sq_limit (hη : Test Ω η) (hn : η ≠ 0) :
    Tendsto (fun k : ℝ => ‖gradL2 (solenoidal_roll hη k) 2 2‖^2 /
      ‖gradL2 (solenoidal_roll hη k)‖^2) atTop (𝓝 (1/4 : ℝ)) := by
  simp only [gradL2_vertical, gradL2_energy]
  exact roll_ratio_limit hη hn

theorem gradL2_roll_pos (hη : Test Ω η) (hn : η ≠ 0) :
    ∀ᶠ k : ℝ in atTop, 0 < ‖gradL2 (solenoidal_roll hη k)‖ := by
  filter_upwards [energy_eventually_pos hη hn] with k hk
  rw [← gradL2_energy (solenoidal_roll hη k)] at hk
  exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [← h] at hk; norm_num at hk)

/-- Lemma 3.1, sharpness. One fixed nonzero cutoff works for the whole family,
and the denominator is positive at all sufficiently high frequencies. -/
theorem exists_sharp_rolls (ho : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ η : Scalar, Test Ω η ∧ η ≠ 0 ∧
      ∃ hu : ∀ k, Solenoidal Ω (roll η k),
        (∀ᶠ k : ℝ in atTop, 0 < ‖gradL2 (hu k)‖) ∧
        ((fun k : ℝ => ‖gradL2 (hu k) 2 2‖^2 / ‖gradL2 (hu k)‖^2 - 1/4)
          =O[atTop] (fun k => k⁻¹)) ∧
        Tendsto (fun k : ℝ => ‖gradL2 (hu k) 2 2‖^2 / ‖gradL2 (hu k)‖^2) atTop (𝓝 (1/4 : ℝ)) ∧
        Tendsto (fun k : ℝ => ‖gradL2 (hu k) 2 2‖ / ‖gradL2 (hu k)‖) atTop (𝓝 (1/2 : ℝ)) := by
  obtain ⟨η, hη, hn⟩ := exists_cutoff ho hne
  exact ⟨η, hη, hn, solenoidal_roll hη, gradL2_roll_pos hη hn,
    gradL2_roll_rate hη hn, gradL2_roll_sq_limit hη hn, gradL2_roll_limit hη hn⟩

/-- Every smaller constant is violated by an actual smooth solenoidal test field. -/
theorem exists_counterexample (ho : IsOpen Ω) (hne : Ω.Nonempty)
    {c : ℝ} (hc : c < 1/2) :
    ∃ u : Field, ∃ hu : Solenoidal Ω u, 0 < ‖gradL2 hu‖ ∧
      c * ‖gradL2 hu‖ < ‖gradL2 hu 2 2‖ := by
  obtain ⟨η, _, _, hu, hpos, _, _, ht⟩ := exists_sharp_rolls ho hne
  obtain ⟨k, hp, h⟩ := (hpos.and (ht.eventually (lt_mem_nhds hc))).exists
  exact ⟨roll η k, hu k, hp, (lt_div_iff₀ hp).mp h⟩

/-- Any constant in the vertical-gradient inequality even just on test fields
in a given nonempty open set must be at least one half. -/
theorem sharpness (ho : IsOpen Ω) (hne : Ω.Nonempty) {c : ℝ}
    (h : ∀ u : Field, ∀ hu : Solenoidal Ω u, ‖gradL2 hu 2 2‖ ≤ c * ‖gradL2 hu‖) :
    1/2 ≤ c := by
  by_contra! hc
  obtain ⟨u, hu, _, hlt⟩ := exists_counterexample ho hne hc
  exact hlt.not_ge (h u hu)

/-- Integral formulation, without choosing representatives of L² classes. -/
theorem sharpness_integral (ho : IsOpen Ω) (hne : Ω.Nonempty) {c : ℝ}
    (h : ∀ u : Field, Solenoidal Ω u →
      Real.sqrt (vertical Ω u) ≤ c * Real.sqrt (energy Ω u)) : 1/2 ≤ c := by
  apply sharpness ho hne
  intro u hu
  simpa only [← gradL2_vertical hu, ← gradL2_energy hu, Real.sqrt_sq (norm_nonneg _)]
    using h u hu

example : ∃ u : Field, ∃ hu : Solenoidal (Metric.ball (0 : X) 1) u,
    0 < ‖gradL2 hu‖ ∧ (49/100 : ℝ) * ‖gradL2 hu‖ < ‖gradL2 hu 2 2‖ :=
  exists_counterexample Metric.isOpen_ball
    ⟨0, Metric.mem_ball_self (by norm_num)⟩ (by norm_num)

end Melting.Rolls
