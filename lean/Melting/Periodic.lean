-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions
public import Melting.PeriodicIBP
public import Melting.PeriodicRolls

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff
namespace Melting.Periodic

variable {L : Point}

theorem realize {v : Fin 3 → Point → ℝ} (hv : ∀ i, Smooth L (v i)) :
    ∃ (u : Fin 3 → Space L) (G : Fin 3 → Fin 3 → Space L),
      (∀ i, Classical L (u i) (G i)) ∧
      (∀ i, ⇑(u i) =ᵐ[cell L] v i) ∧ ∀ i j, ⇑(G i j) =ᵐ[cell L] D j (v i) := by
  choose u hu using fun i => exists_space (hv i).regular.continuous L
  choose G hG using fun i j => exists_space (reg_D (hv i).regular j).continuous L
  exact ⟨u, G, fun i => ⟨v i, hv i, hu i, hG i⟩, hu, hG⟩

theorem norm_sq_eq_integral {f : Point → ℝ} {v : Space L} (hv : ⇑v =ᵐ[cell L] f) :
    ‖v‖ ^ 2 = ∫ p, f p ^ 2 ∂cell L := by
  simpa only [pow_two, real_inner_self_eq_norm_mul_norm] using inner_eq_integral hv hv

theorem density_continuous {v : Fin 3 → Point → ℝ} (hv : ∀ i, Smooth L (v i)) :
    Continuous (density v) := by
  have hd (i j) := (reg_D (hv i).regular j).continuous
  unfold density
  fun_prop

theorem gradientNorm_sq {v : Fin 3 → Point → ℝ} (hv : ∀ i, Smooth L (v i))
    {G : Fin 3 → Fin 3 → Space L} (hG : ∀ i j, ⇑(G i j) =ᵐ[cell L] D j (v i)) :
    gradientNorm G ^ 2 = ∫ p, density v p ∂cell L := by
  have hd (i j) := (reg_D (hv i).regular j).continuous
  rw [gradientNorm, Real.sq_sqrt (by positivity)]
  simp only [fun i j => norm_sq_eq_integral (hG i j), density]
  simp (disch := apply integrable_cell; fun_prop) only [integral_add]

theorem grad_nonneg {G : Fin 3 → Fin 3 → Space L} : 0 ≤ gradientNorm G :=
  Real.sqrt_nonneg _

theorem div_ae {v : Fin 3 → Point → ℝ}
    (hdiv : ∀ p, D 0 (v 0) p + D 1 (v 1) p + D 2 (v 2) p = 0)
    {G : Fin 3 → Fin 3 → Space L} (hG : ∀ i j, ⇑(G i j) =ᵐ[cell L] D j (v i)) :
    ∀ᵐ p ∂cell L, G 0 0 p + G 1 1 p + G 2 2 p = 0 := by
  filter_upwards [hG 0 0, hG 1 1, hG 2 2] with p h0 h1 h2
  rw [h0, h1, h2, hdiv]

theorem pair_integrals {k t : ℝ} {n : ℕ} (ht : t * k = 1)
    (hk : k * L 0 = n * (2 * π)) :
    (∫ p, vertPair (L 2) t p ∂cell L) =
      (∫ p, D 2 (roll (L 2) t k 0 2) p ^ 2 ∂cell L) +
      (∫ p, D 2 (roll (L 2) t k (π / 2) 2) p ^ 2 ∂cell L) ∧
    (∫ p, totalPair (L 2) t p ∂cell L) =
      (∫ p, density (roll (L 2) t k 0) p ∂cell L) +
      (∫ p, density (roll (L 2) t k (π / 2)) p ∂cell L) := by
  have hv (b : ℝ) : Integrable (fun p => D 2 (roll (L 2) t k b 2) p ^ 2) (cell L) :=
    integrable_cell ((reg_D (smooth_roll t b hk 2).regular 2).continuous.pow 2)
  have hd (b : ℝ) := integrable_cell (L := L) (density_continuous (smooth_roll t b hk))
  constructor
  · rw [← integral_add (hv _) (hv _)]
    exact integral_congr_ae (.of_forall fun p => (pair_vertical ht _ p).symm)
  · rw [← integral_add (hd _) (hd _)]
    exact integral_congr_ae (.of_forall fun p => (pair_total ht _ p).symm)

theorem window_mass_pos (hL : ∀ i, 0 < L i) :
    0 < ∫ p, window (L 2) p ^ 2 ∂cell L := by
  have hi : Integrable (fun p => window (L 2) p ^ 2) (cell L) :=
    integrable_cell ((window_reg _).continuous.pow 2)
  apply (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun p => sq_nonneg _) hi).2
  have hm : 0 < volume (Set.pi univ fun i => Ioo (L i / 4) (3 * L i / 4)) := by
    rw [Real.volume_pi_Ioo]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
      (ENNReal.ofReal_pos.mpr (by linarith [hL i])).ne')
  refine hm.trans_le (measure_mono ?_)
  intro p hp
  have hz := hp 2 (mem_univ _)
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · change (cutoff (p 2 / L 2)) ^ 2 ≠ 0
    apply pow_ne_zero
    apply ne_of_gt
    apply cutoff.pos_of_mem_ball
    rw [Metric.mem_ball, Real.dist_eq]
    change |p 2 / L 2 - 1/2| < 1/4
    have ha : 1/4 < p 2 / L 2 := (lt_div_iff₀ (hL 2)).2 (by linarith [hz.1])
    have hb : p 2 / L 2 < 3/4 := (div_lt_iff₀ (hL 2)).2 (by linarith [hz.2])
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · change 0 ≤ p i
    linarith [(hp i (mem_univ _)).1, hL i]
  · linarith [(hp i (mem_univ _)).2, hL i]

theorem exists_frequency (hL : ∀ i, 0 < L i) {c : ℝ} (hc : 4 * c^2 < 1) :
    ∃ (t k : ℝ) (n : ℕ), t * k = 1 ∧ k * L 0 = n * (2 * π) ∧
      c^2 * (∫ p, totalPair (L 2) t p ∂cell L) < ∫ p, vertPair (L 2) t p ∂cell L := by
  have ha := (window_reg (L 2)).continuous
  have hb := (slope_reg (L 2)).continuous
  have he := (curv_reg (L 2)).continuous
  have hd : Continuous fun t => ∫ p, totalPair (L 2) t p ∂cell L := by
    apply continuous_parametric_integral_of_continuous (f := totalPair (L 2)) _ isCompact_Icc
    unfold Function.uncurry totalPair vertPair
    fun_prop
  have hv : Continuous fun t => ∫ p, vertPair (L 2) t p ∂cell L := by
    apply continuous_parametric_integral_of_continuous (f := vertPair (L 2)) _ isCompact_Icc
    unfold Function.uncurry vertPair
    fun_prop
  have hzero : c^2 * (∫ p, totalPair (L 2) 0 p ∂cell L) <
      ∫ p, vertPair (L 2) 0 p ∂cell L := by
    have he (p) : totalPair (L 2) 0 p = 4 * window (L 2) p ^ 2 := by
      unfold totalPair vertPair
      ring
    simp_rw [he]
    rw [integral_const_mul, ← mul_assoc, mul_comm (c^2)]
    simpa [vertPair] using mul_lt_mul_of_pos_right hc (window_mass_pos hL)
  let k : ℕ → ℝ := fun n => n * (2 * π / L 0)
  have hx := hL 0
  have hk : Tendsto k atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have ht : Tendsto (fun n => (k n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hk
  have he := ((hd.tendsto 0 |>.comp ht).const_mul (c^2)).eventually_lt
    ((hv.tendsto 0).comp ht) hzero
  obtain ⟨n, hn, hp⟩ := (he.and (hk.eventually (eventually_gt_atTop 0))).exists
  refine ⟨(k n)⁻¹, k n, n, inv_mul_cancel₀ hp.ne', ?_, hn⟩
  unfold k
  rw [mul_assoc, div_mul_cancel₀ _ hx.ne']

/-- The two phase shifts cannot both satisfy the squared estimate for a
constant whose square is strictly less than one quarter. -/
theorem exists_roll (hL : ∀ i, 0 < L i) {c : ℝ} (hc : 4 * c^2 < 1) :
    ∃ (v : Fin 3 → Point → ℝ), (∀ i, Smooth L (v i)) ∧
      (∀ p, D 0 (v 0) p + D 1 (v 1) p + D 2 (v 2) p = 0) ∧
      (∀ i (p : Point), p 2 / L 2 ∉ Icc (1/4 : ℝ) (3/4) → v i p = 0) ∧
      c^2 * (∫ p, density v p ∂cell L) < ∫ p, D 2 (v 2) p ^ 2 ∂cell L := by
  obtain ⟨t,k,n,ht,hk,h⟩ := exists_frequency hL hc
  obtain ⟨hv, hd⟩ := pair_integrals ht hk
  rw [hv, hd, mul_add] at h
  by_cases h₀ : c^2 * (∫ p, density (roll (L 2) t k 0) p ∂cell L) <
      ∫ p, D 2 (roll (L 2) t k 0 2) p ^ 2 ∂cell L
  · exact ⟨_, smooth_roll t 0 hk, roll_div_free ht _ _, roll_support _ _ _ _, h₀⟩
  · exact ⟨_, smooth_roll t (π / 2) hk, roll_div_free ht _ _, roll_support _ _ _ _,
      lt_of_not_ge fun h₁ => h.not_ge (add_le_add (le_of_not_gt h₀) h₁)⟩

/-- Direct integral version for classical velocity components on the cover. -/
theorem vertical_gradient_smooth (hL : ∀ i, 0 < L i)
    {v : Fin 3 → Point → ℝ} (hv : ∀ i, Smooth L (v i))
    (hdiv : ∀ p, D 0 (v 0) p + D 1 (v 1) p + D 2 (v 2) p = 0) :
    Real.sqrt (∫ p, D 2 (v 2) p ^ 2 ∂cell L) ≤
      1/2 * Real.sqrt (∫ p, density v p ∂cell L) := by
  obtain ⟨u,G,hu,_,hG⟩ := realize hv
  rw [← norm_sq_eq_integral (hG 2 2), ← gradientNorm_sq hv hG,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq grad_nonneg]
  exact vertical_gradient hL (fun i => (hu i).h1) (div_ae hdiv hG)

/-- Sharpness on *each* periodic cell, already for smooth fields. The
vertical derivative has positive L² norm for the exhibited counterexample. -/
theorem vertical_gradient_sharp (hL : ∀ i, 0 < L i) {c : ℝ} (hc : c < 1/2) :
    ∃ (u : Fin 3 → Space L) (G : Fin 3 → Fin 3 → Space L),
      (∀ i, Classical L (u i) (G i)) ∧
      (∀ᵐ p ∂cell L, G 0 0 p + G 1 1 p + G 2 2 p = 0) ∧
      (∀ i, ∀ᵐ p ∂cell L, p 2 / L 2 ∉ Icc (1/4 : ℝ) (3/4) → u i p = 0) ∧
      0 < ‖G 2 2‖ ∧ c * gradientNorm G < ‖G 2 2‖ := by
  have h₀ : 0 ≤ max c 0 := le_max_right _ _
  have h₁ : max c 0 < 1/2 := max_lt hc (by norm_num)
  have h₂ : 4 * (max c 0)^2 < 1 := by
    nlinarith [mul_pos (sub_pos.mpr h₁) (show 0 < 1/2 + max c 0 by positivity)]
  obtain ⟨v,hv,hdiv,hs,h⟩ := exists_roll hL h₂
  obtain ⟨u,G,hu,he,hG⟩ := realize hv
  have hs' (i) : ∀ᵐ p ∂cell L, p 2 / L 2 ∉ Icc (1/4 : ℝ) (3/4) → u i p = 0 := by
    filter_upwards [he i] with p hp
    rw [hp]
    exact hs i p
  rw [← norm_sq_eq_integral (hG 2 2), ← gradientNorm_sq hv hG, ← mul_pow] at h
  have hlt := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h
  exact ⟨u,G,hu,div_ae hdiv hG, hs', (mul_nonneg h₀ grad_nonneg).trans_lt hlt,
    (mul_le_mul_of_nonneg_right (le_max_left _ _) grad_nonneg).trans_lt hlt⟩

/-- Sequence version of sharpness, in the squared norms of the paper. -/
theorem sharp_sequence (hL : ∀ i, 0 < L i) :
    ∃ (u : ℕ → Fin 3 → Space L) (G : ℕ → Fin 3 → Fin 3 → Space L),
      (∀ n, (∀ i, Classical L (u n i) (G n i)) ∧
        (∀ᵐ p ∂cell L, G n 0 0 p + G n 1 1 p + G n 2 2 p = 0) ∧
        (∀ i, ∀ᵐ p ∂cell L, p 2 / L 2 ∉ Icc (1/4 : ℝ) (3/4) → u n i p = 0) ∧
        0 < ‖G n 2 2‖ ∧ 0 < gradientNorm (G n)) ∧
      Tendsto (fun n => ‖G n 2 2‖ ^ 2 / gradientNorm (G n) ^ 2) atTop (𝓝 (1/4)) := by
  let c (n : ℕ) : ℝ := 1/2 - 1 / ((n : ℝ) + 1)
  have hc (n) : c n < 1/2 := sub_lt_self _ (by positivity)
  choose u G hu hd hs hz hlt using fun n => vertical_gradient_sharp hL (hc n)
  have hub (n) := vertical_gradient hL (fun i => (hu n i).h1) (hd n)
  have hpos (n) : 0 < gradientNorm (G n) := by linarith only [hz n, hub n]
  refine ⟨u,G,fun n => ⟨hu n, hd n, hs n, hz n, hpos n⟩, ?_⟩
  have hlim : Tendsto c atTop (𝓝 (1/2)) := by
    simpa [c] using (tendsto_const_nhds (x := (1/2 : ℝ))).sub
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hr : Tendsto (fun n => ‖G n 2 2‖ / gradientNorm (G n)) atTop (𝓝 (1/2)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds
      (fun n => ((lt_div_iff₀ (hpos n)).mpr (hlt n)).le)
      (fun n => (div_le_iff₀ (hpos n)).mpr (hub n))
  simpa only [div_pow, show (1:ℝ)^2 = 1 by norm_num, show (2:ℝ)^2 = 4 by norm_num]
    using hr.pow 2

/-- Optimal constant in the graph closure on a fixed cell. -/
theorem best_constant (hL : ∀ i, 0 < L i) :
    IsLeast {c : ℝ | ∀ (u : Fin 3 → Space L) (G : Fin 3 → Fin 3 → Space L),
      (∀ i, H1 L (u i) (G i)) →
      (∀ᵐ p ∂cell L, G 0 0 p + G 1 1 p + G 2 2 p = 0) →
      ‖G 2 2‖ ≤ c * gradientNorm G} (1/2) := by
  refine ⟨fun _ _ => vertical_gradient hL, ?_⟩
  intro c hc
  by_contra! hlt
  obtain ⟨u,G,hu,hd,_,_,h⟩ := vertical_gradient_sharp hL hlt
  exact h.not_ge (hc u G (fun i => (hu i).h1) hd)

/-- A specific periodic roll. Its vertical speed at the side is nonzero,
and the vertical derivative is nonzero at an interior point. -/
theorem example_roll :
    let L : Point := ![2 * π, 1, 1]
    let v := roll 1 1 1 (-1/2)
    (∀ i, Smooth L (v i)) ∧
    (∀ p, D 0 (v 0) p + D 1 (v 1) p + D 2 (v 2) p = 0) ∧
    v 2 ![0, 1/2, 1/2] = -1 ∧
    D 2 (v 2) ![π/2, 1/2, 1/2] = 1 ∧
    Real.sqrt (∫ p, D 2 (v 2) p ^ 2 ∂cell L) ≤
      1/2 * Real.sqrt (∫ p, density v p ∂cell L) := by
  intro L v
  have hL : ∀ i, 0 < L i := by
    intro i
    fin_cases i <;> simp [L, Real.pi_pos]
  have ht : (1 : ℝ) * 1 = 1 := one_mul _
  have hv : ∀ i, Smooth L (v i) :=
    smooth_roll 1 (-1/2) (k := 1) (n := 1) (L := L) (by simp [L])
  have hd := roll_div_free ht 1 (-1/2)
  have hcut : cutoff (1/2) = 1 := cutoff.eventuallyEq_one.eq_of_nhds
  refine ⟨hv,hd,?_,?_,vertical_gradient_smooth hL hv hd⟩
  · norm_num [v, roll, rollZ, window, phase, profile, hcut]
  · have he : phase 1 (-1/2) ![π/2, 1/2, 1/2] = π/2 := by
      simp [phase]
      ring
    change D 2 (rollZ 1 1 1 (-1/2)) _ = _
    rw [D_rollZ ht, he]
    norm_num [window, profile, hcut]

end Melting.Periodic
