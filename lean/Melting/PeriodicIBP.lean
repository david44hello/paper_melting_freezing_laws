-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Melting.Gradient

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace Melting.Periodic

/-! The periodic rectangular cell. Coordinates 0, 1, 2 are x, y, z.
The closed representative of the cell and its open interior carry the same measure. -/

/-- The Frobenius L² norm, with component index first and derivative index second. -/
def gradientNorm {L : Point} (G : Fin 3 → Fin 3 → Space L) : ℝ :=
  Real.sqrt (‖G 0 0‖^2 + ‖G 0 1‖^2 + ‖G 0 2‖^2 +
    ‖G 1 0‖^2 + ‖G 1 1‖^2 + ‖G 1 2‖^2 +
    ‖G 2 0‖^2 + ‖G 2 1‖^2 + ‖G 2 2‖^2)

variable {L : Point} {f g : Point → ℝ}

theorem cell_eq_open (L : Point) :
    cell L = volume.restrict (Set.pi univ fun i => Ioo 0 (L i)) := by
  apply Measure.restrict_congr_set
  rw [volume_pi]
  exact Measure.univ_pi_Ioo_ae_eq_Icc.symm

theorem reg_D (hf : ContDiff ℝ ∞ f) (i : Fin 3) : ContDiff ℝ ∞ (D i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem commute_D (hf : ContDiff ℝ ∞ f) (i j : Fin 3) : D i (D j f) = D j (D i f) := by
  have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  funext p
  unfold D
  rw [fderiv_clm_apply (hd p) (differentiableAt_const _),
      fderiv_clm_apply (hd p) (differentiableAt_const _)]
  simpa using (hf.contDiffAt (x := p)).isSymmSndFDerivAt (by simp)
    |>.eq (Pi.single i 1) (Pi.single j 1)

theorem periodic_D {a : Point} (hf : Function.Periodic f a) (i : Fin 3) :
    Function.Periodic (D i f) a := by
  intro p
  unfold D
  rw [← fderiv_comp_add_right, show (fun q => f (q + a)) = f from funext hf]

theorem face_shift (L : Point) (i : Fin 3) (q : Fin 2 → ℝ) :
    (i.insertNth (L i) q : Point) = i.insertNth (0 : ℝ) q + Pi.single i (L i) := by
  funext k
  rcases eq_or_ne k i with rfl | h
  · simp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
    simp [Pi.single_eq_of_ne]

/-- Integrate one coordinate derivative by using a flux with only one nonzero
component in the box divergence theorem. Only matching face values are needed. -/
theorem integral_D_zero (hL : ∀ i, 0 < L i) (i : Fin 3) (hf : ContDiff ℝ ∞ f)
    (faces : ∀ q : Fin 2 → ℝ, f (i.insertNth (L i) q) = f (i.insertNth (0 : ℝ) q)) :
    (∫ p, D i f p ∂cell L) = 0 := by
  let v : Fin 3 → Point → ℝ := fun j => if j = i then f else 0
  have hv (j) : ContDiff ℝ ∞ (v j) := by
    by_cases h : j = i
    · simpa [v, h] using hf
    · simp [v, h]
      exact contDiff_const
  have sum (p : Point) : (∑ j, fderiv ℝ (v j) p (Pi.single j 1)) = D i f p := by
    rw [Finset.sum_eq_single i]
    · simp [v, D]
    · intro j _ h
      simp [v, h]
    · simp
  have hi : IntegrableOn (D i f) (Icc 0 L) :=
    (reg_D hf i).continuous.continuousOn.integrableOn_compact isCompact_Icc
  have ht := integral_divergence_of_hasFDerivAt_off_countable' (n := 2) 0 L
    (fun j => (hL j).le) v (fun j => fderiv ℝ (v j)) ∅ countable_empty
    (fun j => (hv j).continuous.continuousOn)
    (fun p _ j => ((hv j).differentiable (by simp) p).hasFDerivAt) (by simpa only [sum])
  simp_rw [sum] at ht
  refine ht.trans (Finset.sum_eq_zero fun j _ => ?_)
  by_cases h : j = i
  · subst j
    simp [v, faces]
  · simp [v, h]

theorem product_faces (hf : Smooth L f) (i : Fin 3)
    (hg : i ≠ 2 → ∀ q : Fin 2 → ℝ, g (i.insertNth (L i) q) = g (i.insertNth (0 : ℝ) q))
    (q : Fin 2 → ℝ) :
    (f * g) (i.insertNth (L i) q) = (f * g) (i.insertNth (0 : ℝ) q) := by
  by_cases h : i = 2
  · subst i
    rw [Pi.mul_apply, Pi.mul_apply, hf.wall _ (Or.inr (by simp)),
      hf.wall _ (Or.inl (by simp)), zero_mul, zero_mul]
  · rw [Pi.mul_apply, Pi.mul_apply, hg h q, face_shift, hf.per i h _]

theorem integrable_cell (hf : Continuous f) : Integrable f (cell L) :=
  hf.continuousOn.integrableOn_compact isCompact_Icc

theorem ibp_test (hL : ∀ i, 0 < L i) (hf : Smooth L f) (hg : ContDiff ℝ ∞ g) (i : Fin 3)
    (hm : i ≠ 2 → ∀ q : Fin 2 → ℝ, g (i.insertNth (L i) q) = g (i.insertNth (0 : ℝ) q)) :
    (∫ p, D i f p * g p ∂cell L) = -(∫ p, f p * D i g p ∂cell L) := by
  have h := integral_D_zero (f := f * g) hL i (hf.regular.mul hg) (product_faces hf i hm)
  have hprod : D i (f * g) = fun p => f p * D i g p + D i f p * g p := by
    funext p
    rw [D, fderiv_mul (hf.regular.differentiable (by simp) p) (hg.differentiable (by simp) p)]
    simp [D, mul_comm]
  rw [hprod, integral_add (μ := cell L) (f := fun p => f p * D i g p)
    (g := fun p => D i f p * g p)
    (integrable_cell (hf.regular.continuous.mul (reg_D hg i).continuous))
    (integrable_cell ((reg_D hf.regular i).continuous.mul hg.continuous))] at h
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h)

theorem ibp (hL : ∀ i, 0 < L i) (hf : Smooth L f) (hg : Smooth L g) (i j : Fin 3) :
    (∫ p, D i f p * D j g p ∂cell L) = -(∫ p, f p * D i (D j g) p ∂cell L) := by
  apply ibp_test hL hf (reg_D hg.regular j) i
  intro h q
  rw [face_shift, periodic_D (hg.per i h) j _]

theorem mixed_integral (hL : ∀ i, 0 < L i) (hf : Smooth L f) (hg : Smooth L g)
    (i j : Fin 3) :
    (∫ p, D i f p * D j g p ∂cell L) = (∫ p, D j f p * D i g p ∂cell L) := by
  rw [ibp hL hf hg, ibp hL hf hg, commute_D hg.regular i j]

theorem inner_eq_integral {u v : Space L} (hu : ⇑u =ᵐ[cell L] f) (hv : ⇑v =ᵐ[cell L] g) :
    ⟪u,v⟫ = ∫ p, f p * g p ∂cell L := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu,hv] with p hp hq
  simp [hp, hq, mul_comm]

theorem exists_space {f : Point → ℝ} (hf : Continuous f) (L : Point) :
    ∃ v : Space L, ⇑v =ᵐ[cell L] f := by
  have h : MemLp f 2 (cell L) :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 (integrable_cell (hf.pow 2))
  exact ⟨h.toLp f, h.coeFn_toLp⟩

/-- A test may have arbitrary values on the walls. Passage to the limit
uses strong convergence of the functions as well as their derivatives. -/
theorem H1.test {u : Space L} {a : Fin 3 → Space L} (hu : H1 L u a)
    (hL : ∀ i, 0 < L i) (hg : ContDiff ℝ ∞ g) (i : Fin 3)
    (hm : i ≠ 2 → ∀ q : Fin 2 → ℝ, g (i.insertNth (L i) q) = g (i.insertNth (0 : ℝ) q)) :
    (∫ p, a i p * g p ∂cell L) = -(∫ p, u p * D i g p ∂cell L) := by
  obtain ⟨v,d,hv,hvu,hda⟩ := hu
  obtain ⟨w,hw⟩ := exists_space hg.continuous L
  obtain ⟨e,he⟩ := exists_space (reg_D hg i).continuous L
  rw [← inner_eq_integral (u := a i) EventuallyEq.rfl hw,
    ← inner_eq_integral (u := u) EventuallyEq.rfl he]
  refine tendsto_nhds_unique_of_eventuallyEq
    ((hda i).inner (𝕜 := ℝ) (tendsto_const_nhds (x := w)))
    (hvu.inner (𝕜 := ℝ) (tendsto_const_nhds (x := e))).neg (.of_forall fun n => ?_)
  obtain ⟨f,hf,h₀,h₁⟩ := hv n
  change ⟪d n i,w⟫ = -⟪v n,e⟫
  rw [inner_eq_integral (h₁ i) hw, inner_eq_integral h₀ he, ibp_test hL hf hg i hm]

/-- The gradient in the graph closure really is a distributional gradient
on the open cell. Compact support in the interior suffices for this support condition. -/
theorem H1.weak_derivative {u : Space L} {a : Fin 3 → Space L} (hu : H1 L u a)
    (hL : ∀ i, 0 < L i) (hg : ContDiff ℝ ∞ g)
    (hs : Function.support g ⊆ Set.pi univ fun i => Ioo 0 (L i)) (i : Fin 3) :
    (∫ p, a i p * g p ∂cell L) = -(∫ p, u p * D i g p ∂cell L) := by
  apply hu.test hL hg i
  intro _ q
  have hi : g (i.insertNth (L i) q) = 0 := by
    by_contra h
    simpa using (hs h i (mem_univ i)).2
  have lo : g (i.insertNth (0 : ℝ) q) = 0 := by
    by_contra h
    simpa using (hs h i (mem_univ i)).1
  exact hi.trans lo.symm

theorem Classical.mixed {u v : Space L} {a b : Fin 3 → Space L} (hu : Classical L u a)
    (hv : Classical L v b) (hL : ∀ i, 0 < L i) (i j : Fin 3) :
    ⟪a i, b j⟫ = ⟪a j, b i⟫ := by
  obtain ⟨f, hf, _, ha⟩ := hu
  obtain ⟨g, hg, _, hb⟩ := hv
  rw [inner_eq_integral (ha i) (hb j), inner_eq_integral (ha j) (hb i)]
  exact mixed_integral hL hf hg i j

theorem Classical.h1 {u : Space L} {a : Fin 3 → Space L} (hu : Classical L u a) :
    H1 L u a :=
  ⟨fun _ => u, fun _ => a, fun _ => hu, tendsto_const_nhds, fun _ => tendsto_const_nhds⟩

theorem H1.mixed {u v : Space L} {a b : Fin 3 → Space L} (hu : H1 L u a)
    (hv : H1 L v b) (hL : ∀ i, 0 < L i) (i j : Fin 3) :
    ⟪a i, b j⟫ = ⟪a j, b i⟫ := by
  obtain ⟨_, _, hf, _, ha⟩ := hu
  obtain ⟨_, _, hg, _, hb⟩ := hv
  exact tendsto_nhds_unique_of_eventuallyEq ((ha i).inner (𝕜 := ℝ) (hb j))
    ((ha j).inner (𝕜 := ℝ) (hb i)) (.of_forall fun n => (hf n).mixed (hg n) hL i j)

variable {u : Fin 3 → Space L} {G : Fin 3 → Fin 3 → Space L}

/-- Both identities in the proof of Lemma 3.1, before imposing incompressibility. -/
theorem mixed_ibp (hL : ∀ i, 0 < L i) (hu : ∀ i, H1 L (u i) (G i)) :
    ⟪G 0 0, G 1 1⟫ = ⟪G 0 1, G 1 0⟫ ∧
    ⟪G 2 2, G 0 0 + G 1 1⟫ = ⟪G 2 0, G 0 2⟫ + ⟪G 2 1, G 1 2⟫ := by
  refine ⟨(hu 0).mixed (hu 1) hL 0 1, ?_⟩
  rw [inner_add_right, (hu 2).mixed (hu 0) hL 2 0, (hu 2).mixed (hu 1) hL 2 1]

/-- Lemma 3.1 for periodic sides and no-slip top and bottom. -/
theorem vertical_gradient (hL : ∀ i, 0 < L i) (hu : ∀ i, H1 L (u i) (G i))
    (hdiv : ∀ᵐ p ∂cell L, G 0 0 p + G 1 1 p + G 2 2 p = 0) :
    ‖G 2 2‖ ≤ 1/2 * gradientNorm G := by
  have h : G 0 0 + G 1 1 + G 2 2 = 0 := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (G 0 0 + G 1 1) (G 2 2), Lp.coeFn_add (G 0 0) (G 1 1),
      (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := cell L)), hdiv] with p hp hq hr hs
    simpa only [hp, hr, Pi.add_apply, hq, Pi.zero_apply] using hs
  obtain ⟨hh, hv⟩ := mixed_ibp hL hu
  exact Melting.Gradient.vertical_gradient (G 0 0) (G 0 1) (G 0 2)
    (G 1 0) (G 1 1) (G 1 2) (G 2 0) (G 2 1) (G 2 2) h hh hv

end Melting.Periodic
