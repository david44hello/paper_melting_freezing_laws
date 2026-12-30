-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions
public import Melting.Gradient

@[expose] public section
noncomputable section

/-!
# Lemma 3.1, vertical gradient estimate

The domain is any open subset of Euclidean three-space. We use the graph closure
definition of H¹₀, component by component. Test functions live on the ambient
space with compact support inside the domain. All L² limits and norms use
Lebesgue measure restricted to the domain. The first index of a Jacobian is
the component of the field, the second the coordinate of differentiation.
-/

open MeasureTheory Filter Topology TopologicalSpace
open scoped Distributions RealInnerProductSpace ContDiff

namespace Melting.GradientIBP

variable {Ω : Opens R3}

/-- Membership in H¹₀(Ω) with the gradient left unspecified. -/
def MemH10 (u : L2On Ω) : Prop := ∃ du, HasH10Gradient u du

/-- Distributional derivative, tested against all smooth functions compactly
supported in Ω. The derivative of the test function is classical. -/
def IsWeakPartial (u : L2On Ω) (i : Fin 3) (v : L2On Ω) : Prop :=
  ∀ φ : 𝓓(Ω, ℝ), (∫ x in (Ω : Set R3), φ x * v x) =
    -∫ x in (Ω : Set R3), fderiv ℝ φ x (axis i) * u x

/-- L² norm of the full gradient, using the Frobenius norm on matrices. -/
def gradientNorm (G : Fin 3 → Fin 3 → L2On Ω) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ‖G i j‖ ^ 2)

section Smooth

theorem pd_apply (i : Fin 3) (f : 𝓓(Ω, ℝ)) (x : R3) :
    pd i f x = fderiv ℝ f x (axis i) := by
  rw [pd, TestFunction.lineDerivCLM_eq_fderivCLM,
    TestFunction.fderivCLM_apply_of_le _ (by simp)]

/-- Commutation of mixed partials, from symmetry of the second Fréchet derivative. -/
theorem pd_comm (i j : Fin 3) (f : 𝓓(Ω, ℝ)) : pd i (pd j f) = pd j (pd i f) := by
  ext x
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (f.contDiff.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have h (k : Fin 3) : ⇑(pd k f) = fun y ↦ fderiv ℝ f y (axis k) :=
    funext (pd_apply k f)
  rw [pd_apply, pd_apply, h, h, fderiv_clm_apply hd (by fun_prop),
    fderiv_clm_apply hd (by fun_prop)]
  simp only [fderiv_fun_const, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact f.contDiff.contDiffAt.isSymmSndFDerivAt (by simp) (axis i) (axis j)

theorem coe_toL2 (f : 𝓓(Ω, ℝ)) :
    ⇑(toL2 f) =ᵐ[volume.restrict (Ω : Set R3)] f :=
  MemLp.coeFn_toLp _

theorem inner_eq_integral (u v : L2On Ω) :
    ⟪u, v⟫ = ∫ x in (Ω : Set R3), u x * v x := by
  simp only [L2.inner_def, Real.inner_apply]

/-- The unrestricted integral is valid because the test function vanishes off Ω. -/
theorem inner_toL2 (f g : 𝓓(Ω, ℝ)) :
    ⟪toL2 f, toL2 g⟫ = ∫ x, f x * g x := by
  rw [inner_eq_integral]
  calc
    _ = ∫ x in (Ω : Set R3), f x * g x := by
      apply integral_congr_ae
      filter_upwards [coe_toL2 f, coe_toL2 g] with x hf hg
      rw [hf, hg]
    _ = _ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hz : f x = 0 := f.zero_on_compl hx
      rw [hz, zero_mul]

theorem integrable_mul_test (f g : 𝓓(Ω, ℝ)) :
    Integrable (fun x ↦ f x * g x) volume :=
  (f.continuous.mul g.continuous).integrable_of_hasCompactSupport
    f.hasCompactSupport.mul_right

/-- Integration by parts on the ambient space, expressed in L²(Ω). -/
theorem test_ibp (i : Fin 3) (f g : 𝓓(Ω, ℝ)) :
    ⟪toL2 f, toL2 (pd i g)⟫ = -⟪toL2 (pd i f), toL2 g⟫ := by
  rw [inner_toL2, inner_toL2]
  simp only [pd_apply]
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · simpa only [pd_apply] using integrable_mul_test (pd i f) g
  · simpa only [pd_apply] using integrable_mul_test f (pd i g)
  · exact integrable_mul_test f g
  · exact fun x _ ↦ f.contDiff.differentiable (by simp) x
  · exact fun x _ ↦ g.contDiff.differentiable (by simp) x

/-- Move the derivative off g, commute partials on f, then move one back. -/
theorem test_mixed_ibp (i j : Fin 3) (f g : 𝓓(Ω, ℝ)) :
    ⟪toL2 (pd i f), toL2 (pd j g)⟫ = ⟪toL2 (pd j f), toL2 (pd i g)⟫ := by
  rw [test_ibp, pd_comm j i, ← test_ibp]

end Smooth

section Sobolev

variable {u v : L2On Ω} {du dv : Fin 3 → L2On Ω}

theorem test_hasH10Gradient (f : 𝓓(Ω, ℝ)) :
    HasH10Gradient (toL2 f) (fun i ↦ toL2 (pd i f)) :=
  ⟨fun _ ↦ f, tendsto_const_nhds, fun _ ↦ tendsto_const_nhds⟩

theorem inner_toL2_left (φ : 𝓓(Ω, ℝ)) (w : L2On Ω) :
    ⟪toL2 φ, w⟫ = ∫ x in (Ω : Set R3), φ x * w x := by
  rw [inner_eq_integral]
  apply integral_congr_ae
  filter_upwards [coe_toL2 φ] with x hx
  rw [hx]

/-- The graph closure really supplies the weak derivatives of u. -/
theorem HasH10Gradient.weak_partial (hu : HasH10Gradient u du) (i : Fin 3) :
    IsWeakPartial u i (du i) := by
  obtain ⟨f, hf, hdf⟩ := hu
  intro φ
  have h : ⟪toL2 φ, du i⟫ = -⟪toL2 (pd i φ), u⟫ := by
    refine tendsto_nhds_unique_of_eventuallyEq
      (tendsto_const_nhds.inner (𝕜 := ℝ) (hdf i))
      (tendsto_const_nhds.inner (𝕜 := ℝ) hf).neg ?_
    exact Eventually.of_forall fun n ↦ test_ibp i φ (f n)
  simpa only [inner_toL2_left, pd_apply] using h

/-- Uniqueness of the weak derivative as an L² class. -/
theorem IsWeakPartial.unique {i : Fin 3} {w : L2On Ω}
    (hv : IsWeakPartial u i v) (hw : IsWeakPartial u i w) : v = w := by
  let μ := volume.restrict (Ω : Set R3)
  have hloc : LocallyIntegrableOn (⇑v - ⇑w) (Ω : Set R3) μ :=
    (((Lp.memLp v).locallyIntegrable (by norm_num)).sub
      ((Lp.memLp w).locallyIntegrable (by norm_num))).locallyIntegrableOn _
  have hzero : ∀ᵐ x ∂μ, x ∈ Ω → (⇑v - ⇑w) x = 0 := by
    refine Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
    intro g hg hgc hgs
    let φ : 𝓓(Ω, ℝ) := ⟨g, hg, hgc, hgs⟩
    have hg2 : MemLp g 2 μ := hg.continuous.memLp_of_hasCompactSupport hgc
    simp only [smul_eq_mul, Pi.sub_apply, mul_sub]
    have hmul (z : L2On Ω) : Integrable (fun x ↦ g x * z x) μ :=
      hg2.integrable_mul (Lp.memLp z)
    rw [integral_sub (hmul v) (hmul w), sub_eq_zero]
    exact (hv φ).trans (hw φ).symm
  apply Lp.ext
  filter_upwards [hzero, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hΩ
  exact sub_eq_zero.mp (hx hΩ)

theorem HasH10Gradient.unique (hu : HasH10Gradient u du) (hv : HasH10Gradient u dv) :
    du = dv :=
  funext fun i ↦ (hu.weak_partial i).unique (hv.weak_partial i)

/-- Pass the two integrations by parts to the strong L² derivative limits.
The two approximating sequences can be chosen independently. -/
theorem HasH10Gradient.mixed_ibp (hu : HasH10Gradient u du)
    (hv : HasH10Gradient v dv) (i j : Fin 3) :
    ⟪du i, dv j⟫ = ⟪du j, dv i⟫ := by
  obtain ⟨f, _, hf⟩ := hu
  obtain ⟨g, _, hg⟩ := hv
  exact tendsto_nhds_unique_of_eventuallyEq
    ((hf i).inner (𝕜 := ℝ) (hg j)) ((hf j).inner (𝕜 := ℝ) (hg i))
    (Eventually.of_forall fun n ↦ test_mixed_ibp i j (f n) (g n))

end Sobolev

section Field

variable {u : Fin 3 → L2On Ω} {G : Fin 3 → Fin 3 → L2On Ω}

/-- One can supply H¹₀ membership and independently identified distributional
partials. Uniqueness identifies them with the limits of the classical partials. -/
theorem hasH10Jacobian_iff :
    HasH10Jacobian u G ↔
      (∀ i, MemH10 (u i)) ∧ (∀ i j, IsWeakPartial (u i) j (G i j)) := by
  constructor
  · exact fun h ↦ ⟨fun i ↦ ⟨G i, h i⟩, fun i j ↦ (h i).weak_partial j⟩
  · rintro ⟨hu, hG⟩ i
    obtain ⟨du, hd⟩ := hu i
    have he : du = G i := funext fun j ↦ (hd.weak_partial j).unique (hG i j)
    exact he ▸ hd

/-- The two identities of Lemma 3.1, before any use of incompressibility. -/
theorem HasH10Jacobian.mixed_ibp (hu : HasH10Jacobian u G) :
    ⟪G 0 0, G 1 1⟫ = ⟪G 0 1, G 1 0⟫ ∧
    ⟪G 2 2, G 0 0 + G 1 1⟫ = ⟪G 2 0, G 0 2⟫ + ⟪G 2 1, G 1 2⟫ := by
  refine ⟨(hu 0).mixed_ibp (hu 1) 0 1, ?_⟩
  rw [inner_add_right, (hu 2).mixed_ibp (hu 0) 2 0, (hu 2).mixed_ibp (hu 1) 2 1]

/-- Equivalent formulation with the two integrals in the manuscript. -/
theorem HasH10Jacobian.integral_ibp (hu : HasH10Jacobian u G) :
    (∫ x in (Ω : Set R3), G 0 0 x * G 1 1 x) =
      (∫ x in (Ω : Set R3), G 0 1 x * G 1 0 x) ∧
    (∫ x in (Ω : Set R3), G 2 2 x * (G 0 0 x + G 1 1 x)) =
      ∫ x in (Ω : Set R3), G 2 0 x * G 0 2 x + G 2 1 x * G 1 2 x := by
  have hmul (v w : L2On Ω) :
      Integrable (fun x ↦ v x * w x) (volume.restrict (Ω : Set R3)) :=
    (Lp.memLp v).integrable_mul (Lp.memLp w)
  obtain ⟨hh, hv⟩ := hu.mixed_ibp
  simp only [inner_eq_integral] at hh hv
  refine ⟨hh, ?_⟩
  rw [integral_add (hmul (G 2 0) (G 0 2)) (hmul (G 2 1) (G 1 2)), ← hv]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add (G 0 0) (G 1 1)] with x hx
  rw [hx, Pi.add_apply]

theorem norm_sq_eq_integral (v : L2On Ω) :
    ‖v‖ ^ 2 = ∫ x in (Ω : Set R3), v x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral]
  simp only [sq]

/-- The sum of squared component norms computes the integral of the pointwise
squared Frobenius norm, including on unbounded domains. -/
theorem gradientNorm_eq_integral (G : Fin 3 → Fin 3 → L2On Ω) :
    gradientNorm G = Real.sqrt (∫ x in (Ω : Set R3), ∑ i, ∑ j, G i j x ^ 2) := by
  have hs (i j : Fin 3) :
      Integrable (fun x ↦ G i j x ^ 2) (volume.restrict (Ω : Set R3)) := by
    simp only [sq]
    exact (Lp.memLp (G i j)).integrable_mul (Lp.memLp (G i j))
  unfold gradientNorm
  simp only [norm_sq_eq_integral]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hs i j))]
  simp_rw [integral_finsetSum _ (fun j _ ↦ hs _ j)]

/-- The a.e. divergence constraint is an equality of Hilbert space elements. -/
theorem divergence_eq_zero
    (hdiv : ∀ᵐ x ∂volume.restrict (Ω : Set R3), G 0 0 x + G 1 1 x + G 2 2 x = 0) :
    G 0 0 + G 1 1 + G 2 2 = 0 := by
  apply Lp.ext
  refine (Lp.coeFn_add _ _).trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
  filter_upwards [Lp.coeFn_add (G 0 0) (G 1 1), hdiv] with x hx hd
  simpa only [Pi.add_apply, Pi.zero_apply, hx] using hd

/-- Lemma 3.1, in the L² space of the domain. -/
theorem vertical_gradient (hu : HasH10Jacobian u G)
    (hdiv : ∀ᵐ x ∂volume.restrict (Ω : Set R3), G 0 0 x + G 1 1 x + G 2 2 x = 0) :
    ‖G 2 2‖ ≤ 1 / 2 * gradientNorm G := by
  obtain ⟨hh, hv⟩ := hu.mixed_ibp
  simpa only [gradientNorm, Fin.sum_univ_three, add_assoc] using
    Melting.Gradient.vertical_gradient (G 0 0) (G 0 1) (G 0 2) (G 1 0) (G 1 1) (G 1 2)
      (G 2 0) (G 2 1) (G 2 2) (divergence_eq_zero hdiv) hh hv

/-- Lemma 3.1 for separately supplied H¹₀ membership and weak derivatives. -/
theorem vertical_gradient_of_weak_partials (hu : ∀ i, MemH10 (u i))
    (hG : ∀ i j, IsWeakPartial (u i) j (G i j))
    (hdiv : ∀ᵐ x ∂volume.restrict (Ω : Set R3), G 0 0 x + G 1 1 x + G 2 2 x = 0) :
    ‖G 2 2‖ ≤ 1 / 2 * gradientNorm G :=
  vertical_gradient (hasH10Jacobian_iff.mpr ⟨hu, hG⟩) hdiv

/-- Lemma 3.1 with both sides written as square roots of Lebesgue integrals. -/
theorem vertical_gradient_integral (hu : HasH10Jacobian u G)
    (hdiv : ∀ᵐ x ∂volume.restrict (Ω : Set R3), G 0 0 x + G 1 1 x + G 2 2 x = 0) :
    Real.sqrt (∫ x in (Ω : Set R3), G 2 2 x ^ 2) ≤
      1 / 2 * Real.sqrt (∫ x in (Ω : Set R3), ∑ i, ∑ j, G i j x ^ 2) := by
  rw [← norm_sq_eq_integral, Real.sqrt_sq (norm_nonneg _), ← gradientNorm_eq_integral]
  exact vertical_gradient hu hdiv

end Field

section Example

/-- On any nonempty open set, cut off the polynomial xz near an interior point.
Its mixed xz derivative there is 1, giving a nonzero L² class. -/
theorem exists_test_mixed_nonzero (hΩ : (Ω : Set R3).Nonempty) :
    ∃ ψ : 𝓓(Ω, ℝ), toL2 (pd 2 (pd 0 ψ)) ≠ 0 := by
  obtain ⟨p, hp⟩ := hΩ
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds hp)
  let χ : ContDiffBump p := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let X : R3 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let Z : R3 →L[ℝ] ℝ := EuclideanSpace.proj 2
  have hs : tsupport χ ⊆ (Ω : Set R3) := by
    rw [χ.tsupport_eq]
    exact hsub
  let ψ : 𝓓(Ω, ℝ) := ⟨fun x ↦ χ x * (X x * Z x),
    χ.contDiff.mul (X.contDiff.mul Z.contDiff),
    χ.hasCompactSupport.mul_right, tsupport_mul_subset_left.trans hs⟩
  have he : ⇑ψ =ᶠ[𝓝 p] fun x ↦ X x * Z x := by
    filter_upwards [χ.eventuallyEq_one] with x hx
    change χ x * (X x * Z x) = _
    rw [hx, Pi.one_apply, one_mul]
  have hfirst : ⇑(pd 0 ψ) =ᶠ[𝓝 p] Z := by
    filter_upwards [he.fderiv (𝕜 := ℝ)] with x hx
    rw [pd_apply, hx, fderiv_fun_mul X.differentiableAt Z.differentiableAt,
      X.fderiv, Z.fderiv]
    simp [X, Z, axis, EuclideanSpace.single]
  have hsecond : pd 2 (pd 0 ψ) p = 1 := by
    rw [pd_apply, hfirst.fderiv_eq, Z.fderiv]
    simp [Z, axis, EuclideanSpace.single]
  refine ⟨ψ, fun hzero ↦ ?_⟩
  have ha := coe_toL2 (pd 2 (pd 0 ψ))
  rw [hzero] at ha
  have heq := ha.symm.trans (Lp.coeFn_zero _ _ _)
  have hvanish : pd 2 (pd 0 ψ) p = 0 := Measure.eqOn_open_of_ae_eq heq Ω.isOpen
    (pd 2 (pd 0 ψ)).continuous.continuousOn continuous_zero.continuousOn hp
  exact one_ne_zero (hsecond.symm.trans hvanish)

/-- The curl of (0, ψ, ψ) gives a compactly supported divergence-free field.
Its vertical derivative norm is strictly positive for the above choice of ψ. -/
theorem exists_nontrivial_example (hΩ : (Ω : Set R3).Nonempty) :
    ∃ (u : Fin 3 → L2On Ω) (G : Fin 3 → Fin 3 → L2On Ω), HasH10Jacobian u G ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set R3), G 0 0 x + G 1 1 x + G 2 2 x = 0) ∧
      0 < ‖G 2 2‖ ∧ ‖G 2 2‖ ≤ 1 / 2 * gradientNorm G := by
  obtain ⟨ψ, hψ⟩ := exists_test_mixed_nonzero hΩ
  let f : Fin 3 → 𝓓(Ω, ℝ) := ![pd 1 ψ - pd 2 ψ, -pd 0 ψ, pd 0 ψ]
  let u := fun i ↦ toL2 (f i)
  let G := fun i j ↦ toL2 (pd j (f i))
  have hu : HasH10Jacobian u G := fun i ↦ test_hasH10Gradient (f i)
  have hcurl : pd 0 (f 0) + pd 1 (f 1) + pd 2 (f 2) = 0 := by
    change pd 0 (pd 1 ψ - pd 2 ψ) + pd 1 (-pd 0 ψ) + pd 2 (pd 0 ψ) = 0
    rw [map_sub, map_neg, pd_comm 0 1, pd_comm 0 2]
    abel
  have hdiv : ∀ᵐ x ∂volume.restrict (Ω : Set R3), G 0 0 x + G 1 1 x + G 2 2 x = 0 := by
    filter_upwards [coe_toL2 (pd 0 (f 0)), coe_toL2 (pd 1 (f 1)), coe_toL2 (pd 2 (f 2))]
      with x hx hy hz
    unfold G
    rw [hx, hy, hz]
    exact DFunLike.congr_fun hcurl x
  exact ⟨u, G, hu, hdiv, norm_pos_iff.mpr hψ, vertical_gradient hu hdiv⟩

end Example

end Melting.GradientIBP
