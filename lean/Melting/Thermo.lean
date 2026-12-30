-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions

@[expose] public section

/-!
# Cyclic thermal storage

The independent variable is physical time. We take a cycle on (a,c], with switch b.
Thus a = t₁, b = t₂, c = t₁ + τc. Only endpoint periodicity is needed on this cut.
V is the real wall-anchored Sobolev space in its conductivity inner product.
Its strong dual carries the corresponding H⁻¹ norm.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped InnerProductSpace Topology

namespace Melting.Thermo

/-! ## Definitions -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

def errorSq (p : Path V) (a b t : ℝ) : ℝ :=
  ‖p.u t + (b - a)⁻¹ • potential (swing p a b)‖ ^ 2

variable {X G : Type*} [MeasurableSpace X] [NormedAddCommGroup G] [InnerProductSpace ℝ G]

variable {μ : Measure X}

/-- The enthalpy representative is required only on the image of the path.
Repeated dual states therefore use the same spatial representative. -/
def Constitutive (S : Space V μ G) (p : Path V) (wall : ℝ → ℝ)
    (represent : StrongDual ℝ V → X → ℝ) (Θ : X → ℝ → ℝ) (a c : ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioc a c), ∀ᵐ x ∂μ,
    (physical S p wall).T t x = Θ x (represent (p.h t) x)


/-! ### Boundary accounting -/

/-! ### Regular phasewise calculus -/

variable {Y : Type*} [MeasurableSpace Y]

/-- Scalar tests in the physical variables. The energy form identifies the
lifted PDE with its Hilbert-space form outside any time exceptional sets. -/
def SpatialPDE (S : Space V μ G) (p : Path V) (wall : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ v : V, ∀ᵐ t ∂volume.restrict (Ioc a b), deriv (fun s => p.h s v) t =
    -(∫ x, ⟪S.grad v x, S.K x ((physical S p wall).gradT t x)⟫_ℝ ∂μ)

/-! ### Two-node example data -/

namespace TwoNode

/-- The false node is anchored at the wall. The true node exchanges heat
through a unit conductance. This finite example illustrates the abstract
energy space, without asserting existence of a continuum Stefan solution. -/
def liftNode : ℝ →ₗ[ℝ] (Bool → ℝ) where
  toFun v x := if x then v else 0
  map_add' u v := by ext x; cases x <;> simp
  map_smul' r u := by ext x; cases x <;> simp

def body : Space ℝ (Measure.count : Measure Bool) ℝ where
  value := liftNode
  grad := liftNode
  K _ := LinearMap.id
  positive := by
    filter_upwards with x v
    simp [sq_nonneg]
  inner u v := by simp [integral_count, liftNode]
  const_grad v k hk := by
    rw [Measure.ae_count_iff] at hk ⊢
    intro x
    rw [hk x, ← hk false]
    rfl

def load : StrongDual ℝ ℝ := (InnerProductSpace.toDual ℝ ℝ) 6

def path : Path ℝ := relaxed 0 2 5 0 load

def q (t : ℝ) : ℝ := if t ≤ 2 then 3 else -2

def account : Boundary where
  ambient := 2
  wall t := if t ≤ 2 then 12 else 4
  energy t := ∫ s in (0 : ℝ)..t, q s
  heat := q

def field : Medium Bool ℝ := physical body path account.wall

end TwoNode

/-! ## Proofs -/

variable {a b c : ℝ} {p : Path V}

theorem potential_test (d : StrongDual ℝ V) (v : V) : ⟪potential d, v⟫_ℝ = d v :=
  InnerProductSpace.toDual_symm_apply

theorem potential_norm (d : StrongDual ℝ V) : ‖potential d‖ = ‖d‖ :=
  (InnerProductSpace.toDual ℝ V).symm.norm_map d

theorem potential_self (d : StrongDual ℝ V) : d (potential d) = ‖d‖ ^ 2 := by
  rw [← potential_test, real_inner_self_eq_norm_sq, potential_norm]

theorem time_split {f : ℝ → ℝ} (hab : a < b) (hbc : b < c)
    (hf : IntegrableOn f (Ioc a b)) (hg : IntegrableOn f (Ioc b c)) :
    ∫ t in Ioc a c, f t = (∫ t in Ioc a b, f t) + ∫ t in Ioc b c, f t := by
  rw [← Ioc_union_Ioc_eq_Ioc hab.le hbc.le]
  exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hf hg

section
omit [CompleteSpace V]

/-- Integrate the weak equation up to *any* canonical instant. -/
theorem Conducts.test (hp : Conducts p a b) {s : ℝ} (hs : s ∈ Icc a b) (v : V) :
    (swing p a s) v = -(∫ t in Ioc a s, ⟪p.u t, v⟫_ℝ) := by
  have hsub : uIcc a s ⊆ uIcc a b := by
    rw [uIcc_of_le hs.1, uIcc_of_le (hs.1.trans hs.2)]
    exact Icc_subset_Icc_right hs.2
  have ht := ((hp.ac v).mono hsub).integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hs.1] at ht
  change p.h s v - p.h a v = _
  rw [← ht, ← integral_neg]
  exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Ioc_right hs.2) (hp.pde v))

theorem Conducts.phi_integrable (hp : Conducts p a b) :
    IntegrableOn (fun t => ‖p.u t‖ ^ 2) (Ioc a b) := by
  exact MemLp.integrable_norm_pow (p := 2) (by simpa using hp.L2) (by norm_num)

theorem Conducts.inner_integrable (hp : Conducts p a b) (v : V) :
    IntegrableOn (fun t => ⟪p.u t, v⟫_ℝ) (Ioc a b) :=
  (hp.L2.integrable (by norm_num)).inner_const v

theorem Cycle.phi_split (hc : Cycle p a b c) :
    phi p a c = phi p a b + phi p b c :=
  time_split hc.ab hc.bc hc.charge.phi_integrable hc.discharge.phi_integrable

theorem Cycle.return_swing (hc : Cycle p a b c) :
    swing p b c = -swing p a b := by
  simp [swing, hc.close]

end

theorem errorSq_expand (p : Path V) (a b t : ℝ) :
    errorSq p a b t = ‖p.u t‖ ^ 2 +
      (2 * (b - a)⁻¹) * ⟪p.u t, potential (swing p a b)⟫_ℝ +
      (b - a)⁻¹ ^ 2 * ‖swing p a b‖ ^ 2 := by
  rw [errorSq, norm_add_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, potential_norm]
  ring

/-- Exact remainder in the half-cycle bound, including a vanishing swing. -/
theorem Conducts.remainder (hp : Conducts p a b) (hab : a < b) :
    IntegrableOn (errorSq p a b) (Ioc a b) ∧
    (∫ t in Ioc a b, errorSq p a b t) =
      phi p a b - (1 / (b - a)) * ‖swing p a b‖ ^ 2 := by
  have hi := hp.phi_integrable
  have hj := (hp.inner_integrable (potential (swing p a b))).const_mul (2 * (b - a)⁻¹)
  have hk : IntegrableOn (fun _ : ℝ => (b - a)⁻¹ ^ 2 * ‖swing p a b‖ ^ 2) (Ioc a b) :=
    integrable_const _
  have ht := hp.test (right_mem_Icc.mpr hab.le) (potential (swing p a b))
  rw [potential_self] at ht
  have ht' := congrArg Neg.neg ht
  rw [neg_neg] at ht'
  constructor
  · exact ((hi.add hj).add hk).congr (Eventually.of_forall fun t => (errorSq_expand p a b t).symm)
  · simp_rw [errorSq_expand]
    rw [integral_add (hi.fun_add hj) hk, integral_add hi hj, integral_const_mul, ← ht',
      setIntegral_const, Real.volume_real_Ioc_of_le hab.le, smul_eq_mul, phi]
    have : 0 < b - a := sub_pos.mpr hab
    field_simp
    ring

theorem Conducts.floor (hp : Conducts p a b) (hab : a < b) :
    (1 / (b - a)) * ‖swing p a b‖ ^ 2 ≤ phi p a b := by
  rw [← sub_nonneg, ← (hp.remainder hab).2]
  exact integral_nonneg fun _ => sq_nonneg _

/-- Equality forces the full lifted temperature profile, with a common null set. -/
theorem Conducts.eq_iff (hp : Conducts p a b) (hab : a < b) :
    phi p a b = (1 / (b - a)) * ‖swing p a b‖ ^ 2 ↔
      ∀ᵐ t ∂volume.restrict (Ioc a b), p.u t = -((b - a)⁻¹ • potential (swing p a b)) := by
  obtain ⟨hi, he⟩ := hp.remainder hab
  rw [← sub_eq_zero, ← he, integral_eq_zero_iff_of_nonneg_ae (f := errorSq p a b)
    (Eventually.of_forall fun _ => sq_nonneg _) hi]
  simp only [EventuallyEq, Pi.zero_apply, errorSq, sq_eq_zero_iff, norm_eq_zero, add_eq_zero_iff_eq_neg]

/-- Equality fixes even exceptional-time enthalpy values by the canonical trace. -/
theorem Conducts.affine (hp : Conducts p a b) (hab : a < b)
    (he : phi p a b = (1 / (b - a)) * ‖swing p a b‖ ^ 2)
    {s : ℝ} (hs : s ∈ Icc a b) :
    p.h s = p.h a + ((s - a) / (b - a)) • swing p a b := by
  have hu := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hs.2 : Ioc a s ⊆ Ioc a b)
    ((hp.eq_iff hab).mp he)
  ext v
  have ht := hp.test hs v
  have hi : (∫ t in Ioc a s, ⟪p.u t, v⟫_ℝ) =
      ∫ _t in Ioc a s, -((b - a)⁻¹ * swing p a b v) := by
    apply integral_congr_ae
    filter_upwards [hu] with t hut
    rw [hut, inner_neg_left, real_inner_smul_left, potential_test]
  rw [hi, setIntegral_const, Real.volume_real_Ioc_of_le hs.1, smul_eq_mul] at ht
  change p.h s v - p.h a v = _ at ht
  change p.h s v = p.h a v + (s - a) / (b - a) * swing p a b v
  rw [div_eq_mul_inv]
  linarith only [ht]


/-- The AM–GM gap keeps track of the equality case. -/
theorem time_gap {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1 / x + 1 / y - 4 / (x + y) = (x - y) ^ 2 / (x * y * (x + y)) := by
  have hs := add_pos hx hy
  field_simp
  ring

theorem time_floor {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    4 / (x + y) ≤ 1 / x + 1 / y := by
  rw [← sub_nonneg, time_gap hx hy]
  positivity

theorem time_eq_iff {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (1 / x + 1 / y) * z = 4 / (x + y) * z ↔ x = y ∧ x = (x + y) / 2 := by
  rw [mul_left_inj' hz.ne', ← sub_eq_zero, time_gap hx hy, div_eq_zero_iff,
    or_iff_left (by positivity), sq_eq_zero_iff, sub_eq_zero]
  constructor
  · intro h
    exact ⟨h, by linarith⟩
  · exact And.left

/-- Both inequalities of (cyc_phi), in the norm of the actual dual. -/
theorem cyclic_phi (hc : Cycle p a b c) :
    (1 / (b - a) + 1 / (c - b)) * ‖swing p a b‖ ^ 2 ≤ phi p a c ∧
    4 / (c - a) * ‖swing p a b‖ ^ 2 ≤
      (1 / (b - a) + 1 / (c - b)) * ‖swing p a b‖ ^ 2 := by
  constructor
  · rw [hc.phi_split, add_mul]
    have hr := hc.discharge.floor hc.bc
    rw [hc.return_swing, norm_neg] at hr
    exact add_le_add (hc.charge.floor hc.ab) hr
  · have ht := time_floor (sub_pos.mpr hc.ab) (sub_pos.mpr hc.bc)
    rw [show b - a + (c - b) = c - a by ring] at ht
    exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)

omit [CompleteSpace V] in
theorem cyclic_equal_times (hc : Cycle p a b c) (hd : swing p a b ≠ 0) :
    (1 / (b - a) + 1 / (c - b)) * ‖swing p a b‖ ^ 2 =
      4 / (c - a) * ‖swing p a b‖ ^ 2 ↔
      b - a = c - b ∧ b - a = (c - a) / 2 := by
  have ht := time_eq_iff (sub_pos.mpr hc.ab) (sub_pos.mpr hc.bc)
    (sq_pos_of_pos (norm_pos_iff.mpr hd))
  rwa [show b - a + (c - b) = c - a by ring] at ht

theorem Cycle.eq_iff (hc : Cycle p a b c) :
    phi p a c = (1 / (b - a) + 1 / (c - b)) * ‖swing p a b‖ ^ 2 ↔
    phi p a b = 1 / (b - a) * ‖swing p a b‖ ^ 2 ∧
    phi p b c = 1 / (c - b) * ‖swing p b c‖ ^ 2 := by
  have hl := hc.charge.floor hc.ab
  have hr := hc.discharge.floor hc.bc
  rw [hc.return_swing, norm_neg] at hr
  rw [hc.phi_split, add_mul, hc.return_swing, norm_neg]
  constructor
  · intro he
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    rw [h₁, h₂]

theorem cyclic_profiles (hc : Cycle p a b c) :
    phi p a c = (1 / (b - a) + 1 / (c - b)) * ‖swing p a b‖ ^ 2 ↔
    (∀ᵐ t ∂volume.restrict (Ioc a b),
      p.u t = -((b - a)⁻¹ • potential (swing p a b))) ∧
    (∀ᵐ t ∂volume.restrict (Ioc b c),
      p.u t = (c - b)⁻¹ • potential (swing p a b)) := by
  rw [hc.eq_iff, hc.charge.eq_iff hc.ab, hc.discharge.eq_iff hc.bc, hc.return_swing]
  simp only [potential, map_neg, smul_neg, neg_neg]


/-! ## Kinematic recovery -/

/-- A constant lifted temperature and an affine enthalpy solve the tested
differential equation on a branch. Derivatives at the corner are immaterial. -/
theorem conducts_linear (hab : a < b) (base d : StrongDual ℝ V) (r s : ℝ)
    (hh : ∀ t ∈ Icc a b, p.h t = base + (r * t + s) • d)
    (hu : ∀ t ∈ Ioc a b, p.u t = -(r • potential d)) :
    Conducts p a b := by
  have hv (v : V) (t : ℝ) (ht : t ∈ Icc a b) :
      p.h t v = base v + (r * t + s) * d v := by
    rw [hh t ht]
    rfl
  constructor
  · refine MemLp.ae_eq ?_ (memLp_const (-(r • potential d)))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (hu t ht).symm
  · intro v
    have hC : ContDiffOn ℝ 1 (fun t => base v + (r * t + s) * d v) (uIcc a b) := by
      fun_prop
    apply hC.absolutelyContinuousOnInterval.congr
    rw [uIcc_of_le hab.le]
    exact fun t ht => (hv v t ht).symm
  · intro v
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hne : (fun x => p.h x v) =ᶠ[𝓝 t] (fun x => base v + (r * x + s) * d v) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
      exact hv v x (Ioo_subset_Icc_self hx)
    rw [hne.deriv_eq, hu t (Ioo_subset_Ioc_self ht), inner_neg_left, real_inner_smul_left,
      potential_test, neg_neg]
    simp

theorem relaxed_cycle (hab : a < b) (hbc : b < c) (base d : StrongDual ℝ V) :
    Cycle (relaxed a b c base d) a b c := by
  refine ⟨hab, hbc, ?_, ?_, ?_⟩
  · apply conducts_linear hab base d (b - a)⁻¹ (-a / (b - a))
    · intro t ht
      simp only [relaxed, sawtooth, ite_eq_left ht.2]
      rw [show (t - a) / (b - a) = (b - a)⁻¹ * t + -a / (b - a) by ring]
    · intro t ht
      simp [relaxed, ht.2]
  · apply conducts_linear hbc base d (-(c - b)⁻¹) (c / (c - b))
    · intro t ht
      have hf : sawtooth a b c t = (c - t) / (c - b) := by
        rcases ht.1.eq_or_lt with he | hl
        · subst t
          simp [sawtooth, (sub_pos.mpr hab).ne', (sub_pos.mpr hbc).ne']
        · simp [sawtooth, not_le.mpr hl]
      simp only [relaxed, hf]
      rw [show (c - t) / (c - b) = -(c - b)⁻¹ * t + c / (c - b) by ring]
    · intro t ht
      simp [relaxed, not_le.mpr ht.1]
  · simp [relaxed, sawtooth, not_le.mpr hbc, hab.le]

theorem relaxed_swing (hab : a < b) (base d : StrongDual ℝ V) :
    swing (relaxed a b c base d) a b = d := by
  simp [swing, relaxed, sawtooth, hab.le, (sub_pos.mpr hab).ne']

/-- Attainment for every prescribed dual swing, with the two slopes and the
extra equal-duration criterion. No thermodynamic inequalities are imposed. -/
theorem cyclic_saturation (hab : a < b) (hbc : b < c) (base d : StrongDual ℝ V) :
    let q := relaxed a b c base d
    Cycle q a b c ∧ swing q a b = d ∧
    phi q a c = (1 / (b - a) + 1 / (c - b)) * ‖d‖ ^ 2 ∧
    (d ≠ 0 → (phi q a c = 4 / (c - a) * ‖d‖ ^ 2 ↔
      b - a = c - b ∧ b - a = (c - a) / 2)) := by
  let q := relaxed a b c base d
  have hc := relaxed_cycle hab hbc base d
  have hs := relaxed_swing (c := c) hab base d
  have he : phi q a c = (1 / (b - a) + 1 / (c - b)) * ‖d‖ ^ 2 := by
    have hp := cyclic_profiles hc
    rw [hs] at hp
    apply hp.mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simp [relaxed, ht.2]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simp [relaxed, not_le.mpr ht.1]
  refine ⟨hc, hs, he, ?_⟩
  intro hd
  have ht := cyclic_equal_times hc (by rw [hs]; exact hd)
  rw [hs] at ht
  rw [he]
  exact ht


/-! ## Matching the enthalpy on opposite strokes -/

/-- The affine changes of variables preserve null sets in both directions.
This supplies a simultaneous good pair, even for unrelated exceptional sets. -/
theorem matching_times (hab : a < b) (hbc : b < c) {P Q : ℝ → Prop}
    (hp : ∀ᵐ t ∂volume.restrict (Ioc a b), P t)
    (hq : ∀ᵐ t ∂volume.restrict (Ioc b c), Q t) :
    ∃ t ∈ Ioc a b, ∃ s ∈ Ioc b c,
      P t ∧ Q s ∧ (t - a) / (b - a) = 1 - (s - b) / (c - b) := by
  have left : QuasiMeasurePreserving (fun x : ℝ => a + (b - a) * x) volume volume :=
    (quasiMeasurePreserving_add_left volume a).comp
      (Measure.quasiMeasurePreserving_smul volume (sub_pos.mpr hab).ne')
  have right : QuasiMeasurePreserving (fun x : ℝ => c + (b - c) * x) volume volume :=
    (quasiMeasurePreserving_add_left volume c).comp
      (Measure.quasiMeasurePreserving_smul volume (sub_ne_zero.mpr hbc.ne))
  have hl := left.ae ((ae_restrict_iff' measurableSet_Ioc).mp hp)
  have hr := right.ae ((ae_restrict_iff' measurableSet_Ioc).mp hq)
  let μ : Measure ℝ := volume.restrict (Ioo 0 1)
  have hn : (ae μ).NeBot := ae_neBot.mpr (by
    simp [μ, Measure.restrict_eq_zero, Real.volume_Ioo])
  obtain ⟨x, hx, h₁, h₂⟩ := ((ae_restrict_mem (μ := volume)
    (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))).and
    ((ae_restrict_of_ae hl).and (ae_restrict_of_ae hr))).exists
  have hx₀ := hx.1
  have hx₁ := hx.2
  have ht : a + (b - a) * x ∈ Ioc a b := by constructor <;> nlinarith
  have hs : c + (b - c) * x ∈ Ioc b c := by constructor <;> nlinarith
  refine ⟨_, ht, _, hs, h₁ ht, h₂ hs, ?_⟩
  have h : 0 < b - a := sub_pos.mpr hab
  have k : 0 < c - b := sub_pos.mpr hbc
  field_simp
  ring

/-- Equality produces a return to the same dual enthalpy, with the two
different forced temperatures, at instants satisfying any a.e. law. -/
theorem Cycle.repeated_state (hc : Cycle p a b c)
    (he : phi p a c = (1 / (b - a) + 1 / (c - b)) * ‖swing p a b‖ ^ 2)
    {P : ℝ → Prop} (hp : ∀ᵐ t ∂volume.restrict (Ioc a c), P t) :
    ∃ t ∈ Ioc a b, ∃ s ∈ Ioc b c, P t ∧ P s ∧ p.h t = p.h s ∧
      p.u t = -((b - a)⁻¹ • potential (swing p a b)) ∧
      p.u s = (c - b)⁻¹ • potential (swing p a b) := by
  obtain ⟨hl, hr⟩ := (cyclic_profiles hc).mp he
  obtain ⟨h₁, h₂⟩ := hc.eq_iff.mp he
  obtain ⟨t, ht, s, hs, ⟨hu, hpt⟩, ⟨hv, hps⟩, hf⟩ :=
    matching_times hc.ab hc.bc
      (hl.and (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hc.bc.le) hp))
      (hr.and (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left hc.ab.le) hp))
  refine ⟨t, ht, s, hs, hpt, hps, ?_, hu, hv⟩
  rw [hc.charge.affine hc.ab h₁ (Ioc_subset_Icc_self ht),
    hc.discharge.affine hc.bc h₂ (Ioc_subset_Icc_self hs), hf, hc.return_swing]
  ext v
  simp [swing]
  ring

/-- More generally any single-valued state-to-lift relation precludes
saturation. The pointwise constitutive condition is handled below. -/
theorem cyclic_strict_of_state (hc : Cycle p a b c) (hd : swing p a b ≠ 0)
    {P : ℝ → Prop} (hp : ∀ᵐ t ∂volume.restrict (Ioc a c), P t)
    (law : ∀ t s, P t → P s → p.h t = p.h s → p.u t = p.u s) :
    (1 / (b - a) + 1 / (c - b)) * ‖swing p a b‖ ^ 2 < phi p a c := by
  refine lt_of_le_of_ne (cyclic_phi hc).1 ?_
  intro he
  obtain ⟨t, _, s, _, hpt, hps, hh, ht, hs⟩ := hc.repeated_state he.symm hp
  have hu := law t s hpt hps hh
  rw [ht, hs] at hu
  have hz : ((b - a)⁻¹ + (c - b)⁻¹) • potential (swing p a b) = 0 := by
    rw [add_smul, ← hu, add_neg_cancel]
  have hpos := add_pos (inv_pos.mpr (sub_pos.mpr hc.ab)) (inv_pos.mpr (sub_pos.mpr hc.bc))
  have hψ := (smul_eq_zero.mp hz).resolve_left hpos.ne'
  exact hd (norm_eq_zero.mp (by rw [← potential_norm, hψ, norm_zero]))


/-! ## Spatial integrals and the constitutive obstruction -/

variable {S : Space V μ G} {wall : ℝ → ℝ} {F : Medium X G} {m M U W : ℝ}

section
omit [CompleteSpace V]

theorem power_nonneg (hK : PositiveK μ F.K) (t : ℝ) :
    ∀ᵐ x ∂μ, 0 ≤ power F t x := by
  filter_upwards [hK] with x hx
  exact hx _

theorem entropyDensity_nonneg (hK : PositiveK μ F.K) (t : ℝ) :
    ∀ᵐ x ∂μ, 0 ≤ entropyDensity F t x := by
  filter_upwards [power_nonneg hK t] with x hx
  exact div_nonneg hx (sq_nonneg _)

theorem entropyRate_nonneg (hK : PositiveK μ F.K) (t : ℝ) :
    0 ≤ entropyRate μ F t :=
  integral_nonneg_of_ae (entropyDensity_nonneg hK t)

theorem sigma_nonneg (hK : PositiveK μ F.K) : 0 ≤ sigma μ F a c :=
  integral_nonneg (entropyRate_nonneg hK)

theorem spatial_energy (S : Space V μ G) (p : Path V) (wall : ℝ → ℝ) (t : ℝ) :
    (∫ x, power (physical S p wall) t x ∂μ) = ‖p.u t‖ ^ 2 :=
  (S.inner (p.u t) (p.u t)).trans (real_inner_self_eq_norm_sq _)

theorem dissipation_eq_phi (S : Space V μ G) (p : Path V) (wall : ℝ → ℝ) :
    dissipation μ (physical S p wall) a c = phi p a c := by
  simp only [dissipation, spatial_energy, phi]

theorem spatial_integrable (S : Space V μ G) (p : Path V) (wall : ℝ → ℝ) (t : ℝ) :
    Integrable (power (physical S p wall) t) μ := by
  by_cases h : p.u t = 0
  · have hz : power (physical S p wall) t = 0 := by
      funext x
      simp [power, physical, h]
    rw [hz]
    exact integrable_zero _ _ _
  · apply Integrable.of_integral_ne_zero
    rw [spatial_energy]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr h)

/-- Equality of temperatures allows distinct wall offsets. The difference
of their lifts is spatially constant and hence has zero energy. -/
theorem Space.same_lift (S : Space V μ G) {u v : V} {r s : ℝ}
    (h : ∀ᵐ x ∂μ, r + S.value u x = s + S.value v x) : u = v := by
  have hg := S.const_grad (u - v) (s - r) (by
    filter_upwards [h] with x hx
    rw [map_sub, Pi.sub_apply]
    linarith)
  have he := S.inner (u - v) (u - v)
  rw [real_inner_self_eq_norm_sq, integral_congr_ae (g := fun _ => (0 : ℝ)) (by
    filter_upwards [hg] with x hx
    simp [hx]), integral_zero] at he
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he.symm))

theorem Constitutive.same_lift {represent : StrongDual ℝ V → X → ℝ} {Θ : X → ℝ → ℝ}
    (S : Space V μ G) (p : Path V) (wall : ℝ → ℝ) {t s : ℝ}
    (ht : ∀ᵐ x ∂μ, (physical S p wall).T t x = Θ x (represent (p.h t) x))
    (hs : ∀ᵐ x ∂μ, (physical S p wall).T s x = Θ x (represent (p.h s) x))
    (hh : p.h t = p.h s) : p.u t = p.u s := by
  apply S.same_lift (r := wall t) (s := wall s)
  filter_upwards [ht, hs] with x hx hy
  rw [hh] at hx
  exact hx.trans hy.symm

end

/-- (cyc_phi) in the spatial integral notation of the paper. -/
theorem cyclic_dissipation (S : Space V μ G) (wall : ℝ → ℝ) (hc : Cycle p a b c) :
    (1 / (b - a) + 1 / (c - b)) * ‖swing p a b‖ ^ 2 ≤
      dissipation μ (physical S p wall) a c ∧
    4 / (c - a) * ‖swing p a b‖ ^ 2 ≤
      (1 / (b - a) + 1 / (c - b)) * ‖swing p a b‖ ^ 2 := by
  rw [dissipation_eq_phi]
  exact cyclic_phi hc

/-- Strictness for every fixed, single-valued, spatially varying temperature
law. No monotonicity, injectivity of Θ, or regularity of its inverse is used. -/
theorem cyclic_obstruction {represent : StrongDual ℝ V → X → ℝ} {Θ : X → ℝ → ℝ}
    (hc : Cycle p a b c) (hd : swing p a b ≠ 0)
    (law : Constitutive S p wall represent Θ a c) :
    (1 / (b - a) + 1 / (c - b)) * ‖swing p a b‖ ^ 2 <
      dissipation μ (physical S p wall) a c ∧
    4 / (c - a) * ‖swing p a b‖ ^ 2 < dissipation μ (physical S p wall) a c := by
  rw [dissipation_eq_phi]
  have h := cyclic_strict_of_state hc hd law
    (fun _ _ => Constitutive.same_lift S p wall)
  exact ⟨h, lt_of_le_of_lt (cyclic_phi hc).2 h⟩

/-- The relaxed profiles attain the physical quadratic integral as well. -/
theorem cyclic_saturation_spatial (S : Space V μ G) (wall : ℝ → ℝ) (hab : a < b)
    (hbc : b < c) (base d : StrongDual ℝ V) :
    let q := relaxed a b c base d
    Cycle q a b c ∧ swing q a b = d ∧
    dissipation μ (physical S q wall) a c = (1 / (b - a) + 1 / (c - b)) * ‖d‖ ^ 2 ∧
    (d ≠ 0 → (dissipation μ (physical S q wall) a c = 4 / (c - a) * ‖d‖ ^ 2 ↔
      b - a = c - b ∧ b - a = (c - a) / 2)) := by
  simp only [dissipation_eq_phi]
  exact cyclic_saturation hab hbc base d


/-! ## Entropy-production bounds -/

theorem density_bounds {t : ℝ} (hK : PositiveK μ F.K) (hm : 0 < m)
    (ht : ∀ᵐ x ∂μ, m ≤ F.T t x ∧ F.T t x ≤ M) :
    ∀ᵐ x ∂μ, power F t x / M ^ 2 ≤ entropyDensity F t x ∧
      entropyDensity F t x ≤ power F t x / m ^ 2 := by
  filter_upwards [power_nonneg hK t, ht] with x hd hx
  have hT := hm.trans_le hx.1
  exact ⟨div_le_div_of_nonneg_left hd (sq_pos_of_pos hT) (pow_le_pow_left₀ hT.le hx.2 _),
    div_le_div_of_nonneg_left hd (sq_pos_of_pos hm) (pow_le_pow_left₀ hm.le hx.1 _)⟩

/-- Compare the local entropy production to the unweighted power on both
sides, so integrability is established before using monotonicity. -/
theorem rate_bounds {t : ℝ} (hK : PositiveK μ F.K) (hm : 0 < m)
    (ht : ∀ᵐ x ∂μ, m ≤ F.T t x ∧ F.T t x ≤ M)
    (hi : Integrable (power F t) μ) (hmeas : AEStronglyMeasurable (entropyDensity F t) μ) :
    (∫ x, power F t x ∂μ) / M ^ 2 ≤ entropyRate μ F t ∧
    entropyRate μ F t ≤ (∫ x, power F t x ∂μ) / m ^ 2 := by
  have h := density_bounds hK hm ht
  have he : Integrable (entropyDensity F t) μ := by
    apply (hi.div_const (m ^ 2)).mono' hmeas
    filter_upwards [h, entropyDensity_nonneg hK t] with x hx hn
    rw [Real.norm_of_nonneg hn]
    exact hx.2
  rw [← integral_div, ← integral_div, entropyRate]
  exact ⟨integral_mono_ae (hi.div_const _) he (h.mono fun _ hx => hx.1),
    integral_mono_ae he (hi.div_const _) (h.mono fun _ hx => hx.2)⟩

omit [CompleteSpace V] in
theorem Conducts.sigma_bound (hp : Conducts p a b)
    (hB : Bounds μ (physical S p wall) a b M) :
    IntegrableOn (entropyRate μ (physical S p wall)) (Ioc a b) ∧
    phi p a b / M ^ 2 ≤ sigma μ (physical S p wall) a b := by
  obtain ⟨m, hm, hT⟩ := hB.range
  have hr : ∀ᵐ t ∂volume.restrict (Ioc a b),
      ‖p.u t‖ ^ 2 / M ^ 2 ≤ entropyRate μ (physical S p wall) t ∧
      entropyRate μ (physical S p wall) t ≤ ‖p.u t‖ ^ 2 / m ^ 2 := by
    filter_upwards [hT, hB.density_meas] with t ht hs
    have hr := rate_bounds S.positive hm ht (spatial_integrable S p wall t) hs
    rwa [spatial_energy] at hr
  have hi : IntegrableOn (entropyRate μ (physical S p wall)) (Ioc a b) := by
    apply (hp.phi_integrable.div_const (m ^ 2)).mono' hB.rate_meas
    filter_upwards [hr] with t ht
    rw [Real.norm_of_nonneg (entropyRate_nonneg (F := physical S p wall) S.positive t)]
    exact ht.2
  refine ⟨hi, ?_⟩
  rw [phi, ← integral_div, sigma]
  exact integral_mono_ae (hp.phi_integrable.div_const _) hi (hr.mono fun _ h => h.1)

theorem Conducts.sigma_floor (hp : Conducts p a b) (hab : a < b)
    (hB : Bounds μ (physical S p wall) a b M) :
    1 / ((b - a) * M ^ 2) * ‖swing p a b‖ ^ 2 ≤ sigma μ (physical S p wall) a b := by
  apply le_trans _ (hp.sigma_bound hB).2
  rw [show 1 / ((b - a) * M ^ 2) * ‖swing p a b‖ ^ 2 =
      1 / (b - a) * ‖swing p a b‖ ^ 2 / M ^ 2 by rw [div_mul_eq_div_div]; ring]
  exact div_le_div_of_nonneg_right (hp.floor hab) (sq_nonneg _)

theorem weighted_time_floor {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : 0 < U) (hw : 0 < W) (hU : U ≤ M) (hW : W ≤ M) :
    4 / ((x + y) * M ^ 2) ≤ 1 / (x * U ^ 2) + 1 / (y * W ^ 2) := by
  calc
    _ = (4 / (x + y)) / M ^ 2 := div_mul_eq_div_div _ _ _
    _ ≤ (1 / x + 1 / y) / M ^ 2 :=
      div_le_div_of_nonneg_right (time_floor hx hy) (sq_nonneg _)
    _ = 1 / (x * M ^ 2) + 1 / (y * M ^ 2) := by ring
    _ ≤ _ := add_le_add
      (div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le hU _) hx.le))
      (div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le hW _) hy.le))

/-- Both bounds of (cyc_sigma). No boundary heat or entropy balance is used. -/
theorem cyclic_sigma (hc : Cycle p a b c)
    (h₁ : Bounds μ (physical S p wall) a b U) (h₂ : Bounds μ (physical S p wall) b c W)
    (hU : U ≤ M) (hW : W ≤ M) :
    (1 / ((b - a) * U ^ 2) + 1 / ((c - b) * W ^ 2)) * ‖swing p a b‖ ^ 2 ≤
      sigma μ (physical S p wall) a c ∧
    4 / ((c - a) * M ^ 2) * ‖swing p a b‖ ^ 2 ≤
      (1 / ((b - a) * U ^ 2) + 1 / ((c - b) * W ^ 2)) * ‖swing p a b‖ ^ 2 := by
  constructor
  · have hr := hc.discharge.sigma_floor hc.bc h₂
    rw [hc.return_swing, norm_neg] at hr
    rw [add_mul, sigma, time_split hc.ab hc.bc (hc.charge.sigma_bound h₁).1
      (hc.discharge.sigma_bound h₂).1]
    exact add_le_add (hc.charge.sigma_floor hc.ab h₁) hr
  · have ht := weighted_time_floor (sub_pos.mpr hc.ab) (sub_pos.mpr hc.bc)
      h₁.upper_pos h₂.upper_pos hU hW
    rw [show b - a + (c - b) = c - a by ring] at ht
    exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)


/-! ## Boundary exergy and weak Clausius balance -/

variable {A : Boundary}

theorem periodic_integral {f : ℝ → ℝ} (hac : a < c)
    (hf : AbsolutelyContinuousOnInterval f a c) (hclose : f c = f a) :
    ∫ t in Ioc a c, deriv f t = 0 := by
  rw [← intervalIntegral.integral_of_le hac.le, hf.integral_deriv_eq_sub, hclose, sub_self]

theorem Accounting.heat_integrable (ha : Accounting A a c) :
    IntegrableOn A.heat (Ioc a c) :=
  ha.ac.intervalIntegrable_deriv.1.congr ha.rate

theorem Accounting.net_heat (ha : Accounting A a c) :
    ∫ t in Ioc a c, A.heat t = 0 := by
  rw [← integral_congr_ae (show deriv A.energy =ᵐ[volume.restrict (Ioc a c)] A.heat from ha.rate)]
  exact periodic_integral ha.time ha.ac ha.periodic

theorem flux_expand (A : Boundary) (t : ℝ) :
    exergyFlux A t = A.heat t - A.ambient * (A.heat t / A.wall t) := by
  rw [exergyFlux]
  ring

theorem Accounting.entropy_integrable (ha : Accounting A a c) :
    IntegrableOn (fun t => A.heat t / A.wall t) (Ioc a c) := by
  apply ((ha.heat_integrable.sub ha.flux).div_const A.ambient).congr
  filter_upwards with t
  rw [Pi.sub_apply, flux_expand, sub_sub_cancel, mul_div_cancel_left₀ _ ha.ambient_pos.ne']

theorem xi_nonneg (A : Boundary) (a c : ℝ) : 0 ≤ xiIn A a c ∧ 0 ≤ xiOut A a c :=
  ⟨integral_nonneg fun _ => le_max_right _ _, integral_nonneg fun _ => le_max_right _ _⟩

/-- This splitting is by sign of exergy flux, including when Tw < T₀. -/
theorem cyclic_exergy (ha : Accounting A a c) :
    xiIn A a c - xiOut A a c = A.ambient * boundaryEntropy A a c := by
  rw [xiIn, xiOut, ← integral_sub ha.flux.pos_part ha.flux.neg_part]
  simp_rw [max_zero_sub_max_neg_zero_eq_self, flux_expand]
  rw [integral_sub ha.heat_integrable (ha.entropy_integrable.const_mul A.ambient),
    integral_const_mul, ha.net_heat, boundaryEntropy]
  ring

/-- Cyclic theorem, part 1 in the weak dissipative case. -/
theorem cyclic_weak (ha : Accounting A a c) (hw : Clausius μ F A a c)
    (_positive : ∀ᵐ t ∂volume.restrict (Ioc a c), ∀ᵐ x ∂μ, 0 < F.T t x)
    (_space : ∀ᵐ t ∂volume.restrict (Ioc a c), Integrable (entropyDensity F t) μ)
    (_time : IntegrableOn (entropyRate μ F) (Ioc a c)) :
    xiIn A a c - xiOut A a c = -A.ambient * (∫ t in Ioc a c, A.heat t / A.wall t) ∧
    A.ambient * sigma μ F a c ≤ xiIn A a c - xiOut A a c := by
  rw [cyclic_exergy ha]
  exact ⟨by rw [boundaryEntropy, neg_mul, mul_neg],
    mul_le_mul_of_nonneg_left hw ha.ambient_pos.le⟩

/-- The lower bound on production gives an upper bound on efficiency. -/
theorem efficiency_bound (ha : Accounting A a c) (hw : Clausius μ F A a c)
    (hin : 0 < xiIn A a c) {L : ℝ} (hl : L ≤ sigma μ F a c) :
    efficiency A a c ≤ 1 - A.ambient / xiIn A a c * L := by
  have h : A.ambient * L ≤ xiIn A a c - xiOut A a c := by
    rw [cyclic_exergy ha]
    exact mul_le_mul_of_nonneg_left (hl.trans hw) ha.ambient_pos.le
  rw [efficiency, div_le_iff₀ hin, sub_mul, one_mul, mul_right_comm, div_mul_cancel₀ _ hin.ne']
  linarith

/-- Both inequalities of (cyc_eta), including the range of η. This applies
to the regular balance via its equality and to the weak hypothesis as given. -/
theorem cyclic_eta (hc : Cycle p a b c)
    (h₁ : Bounds μ (physical S p A.wall) a b U) (h₂ : Bounds μ (physical S p A.wall) b c W)
    (hU : U ≤ M) (hW : W ≤ M)
    (ha : Accounting A a c) (hw : Clausius μ (physical S p A.wall) A a c)
    (hin : 0 < xiIn A a c) :
    efficiency A a c ∈ Icc (0 : ℝ) 1 ∧
    efficiency A a c ≤ 1 - A.ambient / xiIn A a c *
      (1 / ((b - a) * U ^ 2) + 1 / ((c - b) * W ^ 2)) * ‖swing p a b‖ ^ 2 ∧
    1 - A.ambient / xiIn A a c *
      (1 / ((b - a) * U ^ 2) + 1 / ((c - b) * W ^ 2)) * ‖swing p a b‖ ^ 2 ≤
    1 - 4 * A.ambient / ((c - a) * M ^ 2 * xiIn A a c) * ‖swing p a b‖ ^ 2 := by
  obtain ⟨hfloor, htime⟩ := cyclic_sigma hc h₁ h₂ hU hW
  have he := efficiency_bound ha hw hin hfloor
  have ht := mul_le_mul_of_nonneg_left htime (div_nonneg ha.ambient_pos.le hin.le)
  refine ⟨⟨div_nonneg (xi_nonneg A a c).2 hin.le, ?_⟩, ?_, ?_⟩
  · simpa using efficiency_bound ha hw hin (sigma_nonneg (F := physical S p A.wall) S.positive)
  · rwa [← mul_assoc] at he
  · apply sub_le_sub_left
    rw [mul_assoc (A.ambient / xiIn A a c)]
    apply le_trans _ ht
    apply le_of_eq
    simp only [div_mul_eq_div_div]
    ring


/-! ## Regular phasewise proof of Clausius -/

variable {totalS : ℝ → ℝ} {t : ℝ} {D : Slice X Y} {slices : ℝ → Slice X Y}

/-- Removing the incompressible part of div(f(T)u) leaves f'(T) u·∇T. -/
theorem PhaseLaws.advection (hl : PhaseLaws μ F A totalS t D)
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ 1 f (Ioi 0)) :
    (∫ x, deriv f (F.T t x) * D.advT x ∂μ) = 0 := by
  refine Eq.trans (integral_congr_ae ?_) (hl.green_velocity f hf)
  filter_upwards [hl.incompressible] with x hx
  simp [hx]

theorem PhaseLaws.adv_zero (hl : PhaseLaws μ F A totalS t D) :
    (∫ x, D.advT x ∂μ) = 0 := by
  simpa using hl.advection id contDiffOn_id

theorem PhaseLaws.log_adv_zero (hl : PhaseLaws μ F A totalS t D) :
    (∫ x, D.advT x / F.T t x ∂μ) = 0 := by
  have hlog : ContDiffOn ℝ 1 Real.log (Ioi 0) :=
    Real.contDiffOn_log.mono fun _ hx => (show (0 : ℝ) < _ from hx).ne'
  refine Eq.trans (integral_congr_ae ?_) (hl.advection Real.log hlog)
  filter_upwards with x
  rw [Real.deriv_log, div_eq_mul_inv, mul_comm]

/-- First apply the constant test to identify the wall flux. Both the
latent jump in Reynolds' rule and the internal boundary flux are retained. -/
theorem PhaseLaws.wall_flux (hl : PhaseLaws μ F A totalS t D) :
    deriv A.energy t = D.wallFlux := by
  have hg := hl.green_heat (fun _ => 1) contDiffOn_const
  simp only [deriv_const, one_mul, zero_mul, add_zero] at hg
  have he : (∫ x, D.divFlux x ∂μ) = ∫ x, D.hdot x ∂μ := by
    rw [integral_congr_ae (show D.divFlux =ᵐ[μ]
      (fun x => D.hdot x + D.capacity * D.advT x) from hl.heat_eq.mono fun _ hx => hx.symm)]
    rw [integral_add hl.h_int (hl.adv_int.const_mul _), integral_const_mul,
      hl.adv_zero, mul_zero, add_zero]
  have hj : (∫ y, D.jumpFlux y ∂D.surface) = -(∫ y, D.latent * D.Vn y ∂D.surface) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [hl.stefan] with y hy
    rw [hy, neg_mul]
  rw [he, hj] at hg
  rw [hl.reynolds_heat]
  linarith

/-- The reciprocal-temperature test yields the power divided by T² via
the derivative of the reciprocal. The sign of the jump is fixed by Stefan. -/
theorem PhaseLaws.entropy_green (hl : PhaseLaws μ F A totalS t D) :
    (∫ x, D.divFlux x / F.T t x - entropyDensity F t x ∂μ) =
      D.wallFlux / A.wall t + ∫ y, D.latent / D.melt * D.Vn y ∂D.surface := by
  have hinv : ContDiffOn ℝ 1 (fun z : ℝ => z⁻¹) (Ioi 0) :=
    (contDiffOn_inv ℝ).mono fun _ hx => (show (0 : ℝ) < _ from hx).ne'
  have hg := hl.green_heat _ hinv
  have hj : (∫ y, D.melt⁻¹ * D.jumpFlux y ∂D.surface) =
      -(∫ y, D.latent / D.melt * D.Vn y ∂D.surface) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [hl.stefan] with y hy
    rw [hy]
    ring
  rw [hj, sub_neg_eq_add, mul_comm (A.wall t)⁻¹, ← div_eq_mul_inv] at hg
  refine Eq.trans (integral_congr_ae ?_) hg
  filter_upwards with x
  rw [deriv_inv, entropyDensity]
  ring

theorem PhaseLaws.bulk_entropy (hl : PhaseLaws μ F A totalS t D) :
    (∫ x, D.divFlux x / F.T t x - entropyDensity F t x ∂μ) =
      (∫ x, D.sdot x ∂μ) - entropyRate μ F t := by
  have he : (fun x => D.divFlux x / F.T t x - entropyDensity F t x) =ᵐ[μ]
      (fun x => D.sdot x + D.capacity * (D.advT x / F.T t x) - entropyDensity F t x) := by
    filter_upwards [hl.heat_eq, hl.chain] with x hq hs
    rw [← hq, hs]
    ring
  rw [integral_congr_ae he, integral_sub (hl.s_int.fun_add
    (hl.log_adv_int.const_mul _)) hl.prod_int,
    integral_add hl.s_int (hl.log_adv_int.const_mul _), integral_const_mul,
    hl.log_adv_zero, mul_zero, add_zero, entropyRate]

/-- Instantaneous entropy identity. The interface terms cancel across
the equation, without a zero-mean assumption on the interface speed. -/
theorem PhaseLaws.entropy_balance (hl : PhaseLaws μ F A totalS t D) :
    deriv totalS t = deriv A.energy t / A.wall t + entropyRate μ F t := by
  have hg := hl.entropy_green
  rw [hl.bulk_entropy] at hg
  rw [hl.reynolds_entropy, hl.wall_flux]
  linarith

/-- Integrate the regular entropy identity around the closed cycle. -/
theorem Regular.clausius (hr : Regular μ F A a c totalS slices) (ha : Accounting A a c) :
    sigma μ F a c = boundaryEntropy A a c := by
  have he : entropyRate μ F =ᵐ[volume.restrict (Ioc a c)]
      (fun t => deriv totalS t - A.heat t / A.wall t) := by
    filter_upwards [hr.laws, ha.rate] with t hl hq
    rw [hl.entropy_balance, hq, add_sub_cancel_left]
  rw [sigma, integral_congr_ae he,
    integral_sub hr.ac.intervalIntegrable_deriv.1 ha.entropy_integrable,
    periodic_integral ha.time hr.ac hr.periodic, zero_sub, boundaryEntropy]

/-- Cyclic theorem, part 1 for regular Stefan or smooth sensible phases.
The thermal medium here need not satisfy the pure conduction equation. -/
theorem cyclic_regular (ha : Accounting A a c)
    (hr : Regular μ F A a c totalS slices) (hK : PositiveK μ F.K)
    (_physical : ∀ᵐ t ∂volume.restrict (Ioc a c), 0 < (slices t).melt ∧ ∀ᵐ x ∂μ, 0 < F.T t x)
    (_integrable : ∀ᵐ t ∂volume.restrict (Ioc a c),
      Integrable (slices t).Vn (slices t).surface ∧ Integrable (slices t).jumpFlux (slices t).surface ∧
      ∀ f : ℝ → ℝ, ContDiffOn ℝ 1 f (Ioi 0) →
        Integrable (fun x => f (F.T t x) * (slices t).divU x +
          deriv f (F.T t x) * (slices t).advT x) μ ∧
        Integrable (fun x => f (F.T t x) * (slices t).divFlux x +
          deriv f (F.T t x) * power F t x) μ) :
    sigma μ F a c = -(∫ t in Ioc a c, A.heat t / A.wall t) ∧
    0 ≤ sigma μ F a c ∧
    xiIn A a c - xiOut A a c = A.ambient * sigma μ F a c := by
  exact ⟨hr.clausius ha, sigma_nonneg hK, by rw [cyclic_exergy ha, hr.clausius ha]⟩


/-! ## Links to physical tests and L² enthalpy sections -/

section
omit [CompleteSpace V]

theorem conducts_iff_spatial (S : Space V μ G) (wall : ℝ → ℝ) :
    Conducts p a b ↔ MemLp p.u 2 (volume.restrict (Ioc a b)) ∧
      (∀ v : V, AbsolutelyContinuousOnInterval (fun t => p.h t v) a b) ∧
      SpatialPDE S p wall a b := by
  have he (v : V) (t : ℝ) :
      (∫ x, ⟪S.grad v x, S.K x ((physical S p wall).gradT t x)⟫_ℝ ∂μ) =
        ⟪p.u t, v⟫_ℝ := (S.inner v (p.u t)).trans (real_inner_comm _ _)
  simp only [SpatialPDE, he]
  exact ⟨fun h => ⟨h.L2, h.ac, h.pde⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, h₃⟩⟩

/-- Dense tests separate L² enthalpies. -/
theorem sections_equal {I : Type*} {test : I → Lp ℝ 2 μ} (hdense : DenseRange test)
    {f g : Lp ℝ 2 μ} (h : ∀ v : I, ⟪f, test v⟫_ℝ = ⟪g, test v⟫_ℝ) : f = g := by
  have he : (fun w : Lp ℝ 2 μ => ⟪f, w⟫_ℝ) = (fun w => ⟪g, w⟫_ℝ) :=
    hdense.equalizer (by fun_prop) (by fun_prop) (funext h)
  exact ext_inner_right ℝ (congrFun he)

end

/-- Obstruction from a fixed pointwise law on L² enthalpy sections. Only
a.e. agreement with the dual path is needed for this argument. -/
theorem cyclic_obstruction_L2 {test : V → Lp ℝ 2 μ} {H : ℝ → Lp ℝ 2 μ} {Θ : X → ℝ → ℝ}
    (hc : Cycle p a b c) (hd : swing p a b ≠ 0)
    (law : TraceLaw S p wall test H Θ a c) :
    (1 / (b - a) + 1 / (c - b)) * ‖swing p a b‖ ^ 2 <
      dissipation μ (physical S p wall) a c ∧
    4 / (c - a) * ‖swing p a b‖ ^ 2 < dissipation μ (physical S p wall) a c := by
  rw [dissipation_eq_phi]
  suffices h : (1 / (b - a) + 1 / (c - b)) * ‖swing p a b‖ ^ 2 < phi p a c from
    ⟨h, lt_of_le_of_lt (cyclic_phi hc).2 h⟩
  apply cyclic_strict_of_state hc hd law.sections
  rintro t s ⟨ht, hT⟩ ⟨hs, hS⟩ he
  have hsections : H t = H s := sections_equal law.dense fun v => by
    rw [← ht, ← hs, he]
  apply S.same_lift (r := wall t) (s := wall s)
  filter_upwards [hT, hS] with x ht' hs'
  rw [hsections] at ht'
  exact ht'.trans hs'.symm


/-! ## Periodic extension and independence of the time origin -/

theorem period_integral {f : ℝ → ℝ} (hac : a < c) (hf : Function.Periodic f (c - a)) :
    (∫ t in Ioc 0 (c - a), f t) = ∫ t in Ioc a c, f t := by
  have h := hf.intervalIntegral_add_eq 0 a
  rwa [zero_add, add_sub_cancel, intervalIntegral.integral_of_le (sub_pos.mpr hac).le,
    intervalIntegral.integral_of_le hac.le] at h

section
omit [CompleteSpace V]

theorem Conducts.congr {q : Path V} (hp : Conducts p a b) (hab : a < b)
    (hh : EqOn p.h q.h (Icc a b)) (hu : EqOn p.u q.u (Ioc a b)) : Conducts q a b := by
  constructor
  · exact MemLp.ae_eq ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht => hu ht) hp.L2
  · intro v
    apply (hp.ac v).congr
    rw [uIcc_of_le hab.le]
    intro t ht
    simp only [hh ht]
  · intro v
    have hh' : ∀ᵐ t ∂volume.restrict (Ioc a b), t ∈ Ioo a b := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hh', hp.pde v] with t ht hv
    have he : (fun x => p.h x v) =ᶠ[𝓝 t] fun x => q.h x v := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
      rw [hh (Ioo_subset_Icc_self hx)]
    rw [← he.deriv_eq, hv, hu (Ioo_subset_Ioc_self ht)]

theorem Cycle.repeat_cycle (hc : Cycle p a b c) :
    let q := repeatPath (hc.ab.trans hc.bc) p
    Function.Periodic q.h (c - a) ∧ Function.Periodic q.u (c - a) ∧
    Cycle q a b c ∧ swing q a b = swing p a b ∧ phi q 0 (c - a) = phi p a c := by
  have hac := hc.ab.trans hc.bc
  let q := repeatPath hac p
  have he {t : ℝ} (ht : t ∈ Ioc a c) : toIocMod (sub_pos.mpr hac) a t = t := by
    apply (toIocMod_eq_self (sub_pos.mpr hac)).mpr
    rwa [add_sub_cancel]
  have hh : EqOn p.h q.h (Icc a c) := by
    intro t ht
    change p.h t = p.h (toIocMod (sub_pos.mpr hac) a t)
    rcases ht.1.eq_or_lt with h | h
    · subst t
      rw [toIocMod_apply_left, add_sub_cancel, hc.close]
    · rw [he ⟨h, ht.2⟩]
  have hu : EqOn p.u q.u (Ioc a c) := by
    intro t ht
    change p.u t = p.u (toIocMod (sub_pos.mpr hac) a t)
    rw [he ht]
  have ha : p.h a = q.h a := hh (left_mem_Icc.mpr hac.le)
  have hb : p.h b = q.h b := hh ⟨hc.ab.le, hc.bc.le⟩
  have hd : p.h c = q.h c := hh (right_mem_Icc.mpr hac.le)
  have hper : Function.Periodic q.u (c - a) := by
    intro t
    simp only [q, repeatPath, toIocMod_add_right]
  refine ⟨?_, hper, ⟨hc.ab, hc.bc, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro t
    simp only [repeatPath, toIocMod_add_right]
  · exact hc.charge.congr hc.ab (hh.mono (Icc_subset_Icc_right hc.bc.le))
      (hu.mono (Ioc_subset_Ioc_right hc.bc.le))
  · exact hc.discharge.congr hc.bc (hh.mono (Icc_subset_Icc_left hc.ab.le))
      (hu.mono (Ioc_subset_Ioc_left hc.ab.le))
  · exact hd.symm.trans (hc.close.trans ha)
  · exact congrArg₂ (· - ·) hb.symm ha.symm
  · change phi q 0 (c - a) = phi p a c
    rw [phi, period_integral hac (show Function.Periodic (fun t => ‖q.u t‖ ^ 2) (c - a)
      from fun t => by simp only [hper t]), phi]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [hu ht]

/-- Convert both spatial integrals from the paper's time origin to the cut
starting at the first selected instant, for periodic representatives. -/
theorem period_dissipations (S : Space V μ G) (hac : a < c)
    (hu : Function.Periodic p.u (c - a)) (hw : Function.Periodic wall (c - a)) :
    dissipation μ (physical S p wall) 0 (c - a) = dissipation μ (physical S p wall) a c ∧
    sigma μ (physical S p wall) 0 (c - a) = sigma μ (physical S p wall) a c := by
  constructor
  · rw [dissipation_eq_phi, dissipation_eq_phi]
    apply period_integral hac
    intro t
    simp only [hu t]
  · apply period_integral hac
    intro t
    simp only [entropyRate, entropyDensity, power, physical, hu t, hw t]

end

/-- A globally periodic kinematic witness with the prescribed swing, realizing
the minimum in the full-cycle integral based at zero. -/
theorem cyclic_periodic_saturation (S : Space V μ G) (wall : ℝ → ℝ)
    (hab : a < b) (hbc : b < c) (base d : StrongDual ℝ V) :
    let q := repeatPath (hab.trans hbc) (relaxed a b c base d)
    Function.Periodic q.h (c - a) ∧ Function.Periodic q.u (c - a) ∧
    Cycle q a b c ∧ swing q a b = d ∧
    dissipation μ (physical S q wall) 0 (c - a) =
      (1 / (b - a) + 1 / (c - b)) * ‖d‖ ^ 2 ∧
    (d ≠ 0 → (dissipation μ (physical S q wall) 0 (c - a) = 4 / (c - a) * ‖d‖ ^ 2 ↔
      b - a = c - b ∧ b - a = (c - a) / 2)) := by
  obtain ⟨hc, hs, he, ht⟩ := cyclic_saturation hab hbc base d
  obtain ⟨h₁, h₂, hq, hsw, hcost⟩ := hc.repeat_cycle
  simp only [dissipation_eq_phi, hcost]
  exact ⟨h₁, h₂, hq, hsw.trans hs, he, ht⟩

theorem Regular.toClausius (hr : Regular μ F A a c totalS slices) (ha : Accounting A a c) :
    Clausius μ F A a c := (hr.clausius ha).le


/-- The boundary quantities appearing in (clausius) and (cyc_eta) are
likewise independent of the chosen first instant. -/
theorem period_boundary (hac : a < c) (hq : Function.Periodic A.heat (c - a))
    (hw : Function.Periodic A.wall (c - a)) :
    xiIn A 0 (c - a) = xiIn A a c ∧ xiOut A 0 (c - a) = xiOut A a c ∧
    boundaryEntropy A 0 (c - a) = boundaryEntropy A a c ∧
    efficiency A 0 (c - a) = efficiency A a c := by
  have hi : xiIn A 0 (c - a) = xiIn A a c := by
    apply period_integral hac
    intro t
    simp only [exergyFlux, hq t, hw t]
  have ho : xiOut A 0 (c - a) = xiOut A a c := by
    apply period_integral hac
    intro t
    simp only [exergyFlux, hq t, hw t]
  refine ⟨hi, ho, ?_, by rw [efficiency, efficiency, hi, ho]⟩
  apply congrArg Neg.neg
  apply period_integral hac
  intro t
  simp only [hq t, hw t]

/-! ## A computed example with a nonzero swing and unequal durations -/

namespace TwoNode

theorem step_integral {f : ℝ → ℝ} (u v : ℝ) (hl : ∀ t ∈ Ioc 0 2, f t = u)
    (hr : ∀ t ∈ Ioc 2 5, f t = v) :
    IntegrableOn f (Ioc 0 5) ∧ (∫ t in Ioc 0 5, f t) = 2 * u + 3 * v := by
  have h₁ : f =ᵐ[volume.restrict (Ioc 0 2)] (fun _ => u) :=
    (ae_restrict_mem measurableSet_Ioc).mono hl
  have h₂ : f =ᵐ[volume.restrict (Ioc 2 5)] (fun _ => v) :=
    (ae_restrict_mem measurableSet_Ioc).mono hr
  have i₁ : IntegrableOn f (Ioc 0 2) := (integrable_const _).congr h₁.symm
  have i₂ : IntegrableOn f (Ioc 2 5) := (integrable_const _).congr h₂.symm
  constructor
  · rw [← Ioc_union_Ioc_eq_Ioc (show (0 : ℝ) ≤ 2 by norm_num) (by norm_num : (2 : ℝ) ≤ 5)]
    exact i₁.union i₂
  · rw [time_split (by norm_num) (by norm_num) i₁ i₂, integral_congr_ae h₁,
      integral_congr_ae h₂, setIntegral_const, setIntegral_const]
    norm_num [Real.volume_real_Ioc, smul_eq_mul]

theorem accounting : Accounting account 0 5 := by
  have hq := step_integral (f := q) 3 (-2) (fun t ht => by simp [q, ht.2])
    (fun t ht => by simp [q, not_le.mpr ht.1])
  have hi : IntervalIntegrable q volume 0 5 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hq.1
  have ht : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 5), 0 < account.wall t := by
    filter_upwards with t
    simp only [account]
    split <;> norm_num
  refine ⟨by norm_num, by norm_num [account], ?_, ?_, ?_, ?_, ht⟩
  · exact hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  · change (∫ t in (0 : ℝ)..5, q t) = ∫ t in (0 : ℝ)..0, q t
    rw [intervalIntegral.integral_of_le (by norm_num), hq.2]
    norm_num
  · filter_upwards [ae_restrict_of_ae hi.ae_hasDerivAt_integral,
      ae_restrict_mem measurableSet_Ioc] with t h ht
    have hm : t ∈ uIcc (0 : ℝ) 5 := by
      rw [uIcc_of_le (by norm_num)]
      exact Ioc_subset_Icc_self ht
    exact (h hm 0 (by simp)).deriv
  · refine (step_integral (5 / 2) (-1) ?_ ?_).1
    · intro t ht
      norm_num [exergyFlux, account, q, ht.2]
    · intro t ht
      norm_num [exergyFlux, account, q, not_le.mpr ht.1]

theorem wall_entropy : boundaryEntropy account 0 5 = 1 := by
  have h := step_integral (f := fun t => account.heat t / account.wall t) (1 / 4) (-1 / 2)
    (fun t ht => by norm_num [account, q, ht.2])
    (fun t ht => by norm_num [account, q, not_le.mpr ht.1])
  rw [boundaryEntropy, h.2]
  norm_num

theorem entropy : sigma Measure.count field 0 5 = 5 / 9 := by
  have h := step_integral (f := entropyRate Measure.count field) (1 / 9) (1 / 9)
    (fun t ht => by
      norm_num [entropyRate, entropyDensity, power, field, physical, body, liftNode,
        Fintype.sum_bool, path, relaxed, account, ht.2, potential, load, Real.inner_apply])
    (fun t ht => by
      norm_num [entropyRate, entropyDensity, power, field, physical, body, liftNode,
        Fintype.sum_bool, path, relaxed, account, not_le.mpr ht.1, potential, load, Real.inner_apply])
  rw [sigma, h.2]
  norm_num

theorem exergy : xiIn account 0 5 = 5 ∧ xiOut account 0 5 = 3 := by
  have h := step_integral (f := fun t => max (exergyFlux account t) 0) (5 / 2) 0
    (fun t ht => by norm_num [exergyFlux, account, q, ht.2])
    (fun t ht => by norm_num [exergyFlux, account, q, not_le.mpr ht.1])
  have hx := cyclic_exergy accounting
  have hi : xiIn account 0 5 = 5 := by rw [xiIn, h.2]; norm_num
  rw [wall_entropy, hi] at hx
  change 5 - xiOut account 0 5 = 2 * 1 at hx
  exact ⟨hi, by linarith⟩

/-- A finite conductive system realizing the first floor exactly. The
coarser floor is 144/5, the actual cost is 30, and the weak Clausius
inequality is strict. -/
theorem example_cycle :
    Cycle path 0 2 5 ∧ ‖swing path 0 2‖ = 6 ∧
    dissipation Measure.count field 0 5 = 30 ∧
    4 / (5 - 0) * ‖swing path 0 2‖ ^ 2 = 144 / 5 ∧
    sigma Measure.count field 0 5 = 5 / 9 ∧
    sigma Measure.count field 0 5 < boundaryEntropy account 0 5 ∧
    Accounting account 0 5 ∧ efficiency account 0 5 = 3 / 5 := by
  have h := cyclic_saturation_spatial body account.wall (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (2 : ℝ) < 5) 0 load
  have hn : ‖load‖ = 6 := by norm_num [load]
  have hs : ‖swing path 0 2‖ = 6 := by rw [path, h.2.1, hn]
  refine ⟨h.1, hs, ?_, ?_, entropy, ?_, accounting, ?_⟩
  · rw [field, path, h.2.2.1, hn]
    norm_num
  · rw [hs]
    norm_num
  · rw [entropy, wall_entropy]
    norm_num
  · rw [efficiency, exergy.1, exergy.2]

end TwoNode

end Melting.Thermo
