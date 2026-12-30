-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions
public import Melting.Headline
public import Melting.Normalize

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Dimensional
open Slice Normalize

/-! Theorem 2, parts 2 and 3. Write Ω for the horizontal section in coordinates
(X/H,Y/H), and t = Z/H. The pulled-back indicator is u.metal (x,y) t. A physical
test v still has its dimensional values at (Hx,Hy,Ht). The conductivity is kp
in the PCM and r * kp in the metal, and m is the volumetric latent heat ρL.

We work with the supremum on ambient C² tests vanishing on the heated face.
Identification with the usual mixed-boundary H¹ problem on a Lipschitz slab
by the dimensional change of coordinates and Sobolev density is external. -/

variable {Ω : Set Plane} {m H kp r f : ℝ} {u : Body} {ψ : TestField}

theorem factor_pos (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hn : Ω.Nonempty)
    (hm : 0 < m) (hH : 0 < H) (hk : 0 < kp) : 0 < factor Ω m H kp := by
  have hv := volume_pos ho hb hn
  unfold factor area
  positivity

theorem fraction_eq (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hn : Ω.Nonempty)
    (hH : 0 < H) (u : Body) : fraction Ω H u = fractionOf (Surface.area Ω) u := by
  have hv := volume_pos ho hb hn
  unfold fraction area
  rw [area_scale ho hb hn]
  change H^3 * (volume.real Ω * fractionOf (Surface.area Ω) u) /
    (H^2 * volume.real Ω * H) = _
  field_simp

theorem sliceFraction_eq (hH : 0 < H) (Ω : Set Plane) (u : Body) (t : ℝ) :
    sliceFraction Ω H u (H*t) = slices (Surface.area Ω) u t := by
  unfold sliceFraction area slices FlowMean.slice Surface.area
  rw [mul_div_cancel_left₀ _ hH.ne', mul_div_mul_left _ _ (pow_ne_zero 2 hH.ne'),
    integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rfl

theorem WallTest.smul (h : WallTest Ω ψ) (c : ℝ) : WallTest Ω (c • ψ) := by
  refine ⟨h.1.const_smul c, fun s hs => ?_⟩
  change c • ψ s.2 (s.1,0) = 0
  rw [h.2 s hs, smul_zero]

/-- Scalar multiplication reaches every physical test. Boundedness supplies all
the auxiliary integrability clauses required by the sliced formulation. -/
def testEquiv (hb : Bornology.IsBounded Ω) (d : ℝ) (u : Body) {c : ℝ} (hc : c ≠ 0) :
    Tests Ω d u ≃ {v // WallTest Ω v} where
  toFun ψ := ⟨c • ψ.val, WallTest.smul ⟨ψ.property.smooth, ψ.property.bottom⟩ c⟩
  invFun v := by
    have h := v.property.smul c⁻¹
    exact ⟨c⁻¹ • v.val, test_of_contDiff hb h.1 h.2 d u⟩
  left_inv ψ := Subtype.ext (inv_smul_smul₀ hc ψ.val)
  right_inv v := Subtype.ext (smul_inv_smul₀ hc v.val)

theorem WallTest.exists_scaled {v : TestField} (hv : WallTest Ω v)
    (hb : Bornology.IsBounded Ω) (d : ℝ) (u : Body) {c : ℝ} (hc : c ≠ 0) :
    ∃ ψ, Slice.Test Ω d u ψ ∧ c • ψ = v := by
  obtain ⟨ψ,h⟩ := (testEquiv hb d u hc).surjective ⟨v,hv⟩
  exact ⟨ψ.val, ψ.property, congrArg Subtype.val h⟩

/-- The test amplitude m H² / kp gives the same multiplier on the source
and on all three squared derivatives, before dividing by the base area. -/
theorem density_smul (hH : 0 < H) (hk : 0 < kp)
    (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) (m r : ℝ) (u : Body) (p : Plane × ℝ) :
    density m H kp r u ((m * H^2 / kp) • ψ) p =
      (m^2 * H^5 / kp) * (2 * load u ψ p - xz (r-1) u ψ p - yy (r-1) u ψ p) := by
  let c := m * H^2 / kp
  obtain ⟨hxy,hz⟩ := Concrete.partials_smul hψ c p
  have hx : dx (c • ψ) p = c * dx ψ p :=
    congrArg (fun w : Concrete.Horizontal => w.ofLp.1) hxy
  have hy : dy (c • ψ) p = c * dy ψ p :=
    congrArg (fun w : Concrete.Horizontal => w.ofLp.2) hxy
  have hv : field (c • ψ) p = c * field ψ p := rfl
  unfold density load xz yy
  dsimp only
  rw [hx, hy, hz, hv, smul_eq_mul]
  unfold c
  field_simp
  ring

/-- Every physical test in the supremum has an integrable density. -/
theorem density_integrable (hb : Bornology.IsBounded Ω) (hm : 0 < m) (hH : 0 < H)
    (hk : 0 < kp) (r : ℝ) (u : Body) {v : TestField} (hv : WallTest Ω v) :
    Integrable (density m H kp r u v) ((volume.restrict Ω).prod Elliptic.height) := by
  obtain ⟨ψ,hψ,rfl⟩ := hv.exists_scaled hb (r-1) u (show m * H^2 / kp ≠ 0 by positivity)
  have hs : ContDiff ℝ 1 (Function.uncurry ψ) := hψ.smooth.of_le (by norm_num)
  obtain ⟨hl,hxz,hy⟩ := terms_integrable hb hs (r-1) u
  rw [funext (density_smul hH hk hs m r u)]
  exact (((hl.const_mul 2).sub' hxz).sub' hy).const_mul _

/-- Fubini and the separated y-energy in the original supremum. -/
theorem product_gain (hb : Bornology.IsBounded Ω) {d : ℝ} (hψ : Slice.Test Ω d u ψ) :
    (∫ p, 2 * load u ψ p - xz d u ψ p - yy d u ψ p
      ∂(volume.restrict Ω).prod Elliptic.height) =
    (∫ s in Ω, Box.gain d u.metal ψ s) - (∫ s in Ω, yEnergy d u ψ s) := by
  obtain ⟨hl,hxz,hy⟩ := terms_integrable hb (hψ.smooth.of_le (by norm_num)) d u
  rw [integral_sub ((hl.const_mul 2).sub' hxz) hy, integral_sub (hl.const_mul 2) hxz,
    integral_const_mul, integral_prod _ hl, integral_prod _ hxz, integral_prod _ hy]
  unfold Box.gain
  erw [integral_sub (hl.integral_prod_left.const_mul 2) hxz.integral_prod_left,
    integral_const_mul]
  rfl

theorem functional_smul (hb : Bornology.IsBounded Ω) (hH : 0 < H) (hk : 0 < kp)
    (m : ℝ) (hψ : Slice.Test Ω (r-1) u ψ) :
    functional Ω m H kp r u ((m * H^2 / kp) • ψ) =
      (m^2 * H^5 / kp) *
        ((∫ s in Ω, Box.gain (r-1) u.metal ψ s) - (∫ s in Ω, yEnergy (r-1) u ψ s)) := by
  unfold functional
  simp_rw [density_smul hH hk (hψ.smooth.of_le (by norm_num))]
  rw [integral_const_mul, product_gain hb hψ]

/-- Equality of the two attainable sets after scaling. No maximizer is assumed. -/
theorem gains_eq (hb : Bornology.IsBounded Ω) (hm : 0 < m) (hH : 0 < H)
    (hk : 0 < kp) (r : ℝ) (u : Body) :
    gains Ω m H kp r u = (fun x => (m^2 * H^5 / kp) * x) ''
      {L | ∃ ψ, Slice.Test Ω (r-1) u ψ ∧
        L = (∫ s in Ω, Box.gain (r-1) u.metal ψ s) - (∫ s in Ω, yEnergy (r-1) u ψ s)} := by
  ext L
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨ψ,hψ,rfl⟩ := hv.exists_scaled hb (r-1) u (show m * H^2 / kp ≠ 0 by positivity)
    exact ⟨_, ⟨ψ,hψ,rfl⟩, (functional_smul hb hH hk m hψ).symm⟩
  · rintro ⟨_,⟨ψ,hψ,rfl⟩,rfl⟩
    exact ⟨_, WallTest.smul ⟨hψ.smooth,hψ.bottom⟩ (m * H^2 / kp),
      (functional_smul hb hH hk m hψ).symm⟩

theorem isLUB_gains (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hn : Ω.Nonempty)
    (hm : 0 < m) (hH : 0 < H) (hk : 0 < kp) (hr : 1 < r) (u : Body) :
    IsLUB (gains Ω m H kp r u) (factor Ω m H kp * Slice.resistance Ω (r-1) u) := by
  have h : factor Ω m H kp = m^2 * H^5 / kp * volume.real Ω := by
    unfold factor area
    ring
  rw [gains_eq hb hm hH hk, h, mul_assoc]
  exact ((Slice.represents ho hb hn (sub_pos.mpr hr)).2 u).mul_left (by positivity)

/-- The physical supremum is m² A H³ / kp times the normalized resistance. -/
theorem resistance_eq (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hn : Ω.Nonempty)
    (hm : 0 < m) (hH : 0 < H) (hk : 0 < kp) (hr : 1 < r) (u : Body) :
    resistance Ω m H kp r u = factor Ω m H kp * Slice.resistance Ω (r-1) u :=
  (isLUB_gains ho hb hn hm hH hk hr u).sSup_eq

/-- Theorem 2, part 2, with the dimensional area fraction evaluated at Ht. -/
theorem exact_floor (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hn : Ω.Nonempty)
    (hm : 0 < m) (hH : 0 < H) (hk : 0 < kp) (hr : 1 < r) (u : Body) :
    factor Ω m H kp * J (r-1) (fun t => sliceFraction Ω H u (H*t)) ≤
      resistance Ω m H kp r u := by
  rw [resistance_eq ho hb hn hm hH hk hr, funext (sliceFraction_eq hH Ω u)]
  exact mul_le_mul_of_nonneg_left (Slice.exact_floor ho hb hn hr u)
    (factor_pos ho hb hn hm hH hk).le

/-- Theorem 2, part 3. The dimensional infimum, recovery, optimal packed layer
through r = 2, and strict non-attainment and improvement above that threshold. -/
theorem exact_design (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hn : Ω.Nonempty)
    (hm : 0 < m) (hH : 0 < H) (hk : 0 < kp) (hr : 1 < r) (hf : 0 < f) (hf' : f < 1) :
    let D := resistance Ω m H kp r
    let K := factor Ω m H kp
    IsGLB (D '' {u | fraction Ω H u = f}) (K * value r f) ∧
    Optimum (r-1) f (value r f) (profile r f) ∧
    (∃ u : ℕ → Body, (∀ n, fraction Ω H (u n) = f) ∧
      Tendsto (fun n => D (u n)) atTop (𝓝 (K * value r f))) ∧
    fraction Ω H (packed Plane f) = f ∧ D (packed Plane f) = K * ((1-f)^3/3) ∧
    (D (packed Plane f) = K * value r f ↔ r ≤ 2) ∧
    (2 < r → ∀ u, fraction Ω H u = f → K * value r f < D u) ∧
    ((∃ u, fraction Ω H u = f ∧ D u < D (packed Plane f)) ↔ 2 < r) := by
  obtain ⟨hg,hopt,⟨w,hw,ht⟩,hp,hval,hcrit,hstrict,hbetter⟩ :=
    Slice.exact_design ho hb hn hr hf hf'
  have hK := factor_pos ho hb hn hm hH hk
  have hD : resistance Ω m H kp r =
      (fun x => factor Ω m H kp * x) ∘ Slice.resistance Ω (r-1) :=
    funext (resistance_eq ho hb hn hm hH hk hr)
  dsimp only
  rw [funext (fraction_eq ho hb hn hH), hD, Set.image_comp]
  simp only [Function.comp_apply, mul_right_inj' hK.ne', mul_lt_mul_iff_right₀ hK]
  exact ⟨hg.mul_left hK.le, hopt, ⟨w,hw,tendsto_const_nhds.mul ht⟩,
    hp,hval,hcrit,hstrict,hbetter⟩

/-- The normalized infimum in the paper, with the supremum in physical units. -/
theorem normalized_infimum (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hn : Ω.Nonempty)
    (hm : 0 < m) (hH : 0 < H) (hk : 0 < kp) (hr : 1 < r) (hf : 0 < f) (hf' : f < 1) :
    sInf ((fun u => resistance Ω m H kp r u / (m^2 * area Ω H * H^3 / kp)) ''
      {u | fraction Ω H u = f}) = value r f := by
  have he : (fun u => resistance Ω m H kp r u / factor Ω m H kp) =
      Slice.resistance Ω (r-1) := by
    funext u
    rw [resistance_eq ho hb hn hm hH hk hr,
      mul_div_cancel_left₀ _ (factor_pos ho hb hn hm hH hk).ne']
  unfold factor at he
  rw [he, funext (fraction_eq ho hb hn hH)]
  exact (Slice.exact_design ho hb hn hr hf hf').1.sInf_eq

/-- Some measurable binary body attains the physical infimum exactly when r ≤ 2. -/
theorem attainment_iff (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hn : Ω.Nonempty)
    (hm : 0 < m) (hH : 0 < H) (hk : 0 < kp) (hr : 1 < r) (hf : 0 < f) (hf' : f < 1) :
    let costs := resistance Ω m H kp r '' {u | fraction Ω H u = f}
    sInf costs ∈ costs ↔ r ≤ 2 := by
  obtain ⟨hg,_,_,hp,_,hcrit,hstrict,_⟩ := exact_design ho hb hn hm hH hk hr hf hf'
  dsimp only
  rw [hg.sInf_eq]
  constructor
  · rintro ⟨u,hu,he⟩
    exact le_of_not_gt fun h => (hstrict h u hu).ne he.symm
  · exact fun h => ⟨packed Plane f,hp,hcrit.mpr h⟩

end Melting.Dimensional
