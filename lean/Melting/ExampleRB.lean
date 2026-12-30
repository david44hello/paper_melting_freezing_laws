-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions
public import Melting.Convection

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology
open Melting.Convection
namespace Melting.ExampleRB

/-!
A family of initially solid unit cubes heated from either wall up to and including
first complete melting. The choice k = 1 / (4 x²) makes the front √t for
every positive Neumann parameter x. Horizontal area is two-dimensional
Lebesgue measure on the unit square. The half-open conventions are those
of Convection.seg. Profile.joint and Profile.upper_joint certify the two
orientations. rb_joint_witness gives both at any positive Stefan number.

Two identities for the similarity profile drive the proof. The heat above
a fixed level is a primitive in time of the upward flux. The potential
and the squared gradient have spatial integrals in a fixed ratio.
-/

section Definitions

/-- A positive Neumann similarity parameter. -/
structure Profile where
  x : ℝ
  pos : 0 < x

namespace Profile
variable (a : Profile)

def g (y : ℝ) := Real.exp (-((a.x * y) ^ 2))
def U (y : ℝ) := ∫ r in y..1, a.g r
def k := 1 / (4 * a.x ^ 2)
def L := 2 * a.k * a.g 1
def D := a.U 0
def E (y : ℝ) := a.U y + a.L
def P (y : ℝ) := a.D * a.L + a.U y * (a.D - a.U y / 2)

/-- Primitive for integrating enthalpy from a level to the front. -/
def tail (y : ℝ) := 2 * a.k * a.g y - y * a.E y

/-- Primitive for the difference of potential and scaled dissipation. -/
def defect (y : ℝ) := y * a.P y - 2 * a.k * (a.D - a.U y) * a.g y

def θ (t z : ℝ) := if z ≤ Real.sqrt t then a.U (z / Real.sqrt t) else 0
def χ (t z : ℝ) : ℝ := if z ≤ Real.sqrt t then 1 else 0
def q (t z : ℝ) := if z ≤ Real.sqrt t then a.g (z / Real.sqrt t) / Real.sqrt t else 0
def h (t z : ℝ) := a.θ t z + a.L * χ t z
def potential (t z : ℝ) := a.D * a.L * χ t z + a.θ t z * (a.D - a.θ t z / 2)

def flow : Flow Plane where
  area := (seg 1).prod (seg 1)
  finite := inferInstance
  θ := fun r => a.θ r.1 r.2.2
  χ := fun r => χ r.1 r.2.2
  u := 0
  speed := 0
  θgrad := fun r => a.q r.1 r.2.2
  ugrad := 0
  θz := fun r => -a.q r.1 r.2.2
  uz := 0

/-- Reflection at the middle plane of the cube. -/
def mirror : Point Plane ≃ᵐ Point Plane :=
  (MeasurableEquiv.refl Plane).prodCongr (MeasurableEquiv.subLeft (1 : ℝ))

def reflect : (ℝ × Point Plane) ≃ᵐ (ℝ × Point Plane) :=
  (MeasurableEquiv.refl ℝ).prodCongr mirror

/-- Top heating. The vertical derivative changes sign under reflection. -/
def upper : Flow Plane where
  area := a.flow.area
  finite := inferInstance
  θ := a.flow.θ ∘ reflect
  χ := a.flow.χ ∘ reflect
  u := 0
  speed := 0
  θgrad := a.flow.θgrad ∘ reflect
  ugrad := 0
  θz := fun r => -(a.flow.θz (reflect r))
  uz := 0

def params (a : Profile) : Params where
  ρ := 1
  cp := 1
  L := a.L
  k := a.k
  μ := 1
  A := 1
  H := 1
  D := a.D
  T := 1
  b := 1
  K := 0
  ρpos := zero_lt_one
  cppos := zero_lt_one
  Lpos := by
    have := a.pos
    unfold L k g
    positivity
  kpos := by
    have := a.pos
    unfold k
    positivity
  μpos := zero_lt_one
  Apos := zero_lt_one
  Hpos := zero_lt_one
  Dpos := by
    have hg : Continuous a.g := by unfold g; fun_prop
    exact intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1)
      hg.continuousOn (fun _ _ => (Real.exp_pos _).le) ⟨1, by simp, Real.exp_pos _⟩
  Tpos := zero_lt_one
  bnn := zero_le_one
  Knn := le_rfl

end Profile
end Definitions

namespace Profile
variable (a : Profile)

theorem k_pos : 0 < a.k := a.params.kpos

theorem L_pos : 0 < a.L := a.params.Lpos

theorem D_pos : 0 < a.D := a.params.Dpos

theorem g_cont : Continuous a.g := by unfold g; fun_prop

theorem g_pos (y : ℝ) : 0 < a.g y := Real.exp_pos _

theorem g_deriv (y : ℝ) : HasDerivAt a.g (-(2 * a.x ^ 2 * y) * a.g y) y := by
  unfold g
  convert! (((((hasDerivAt_id' y).const_mul a.x).pow 2).neg).exp) using 1
  simp only [Pi.neg_apply, Pi.pow_apply]
  ring

theorem U_deriv (y : ℝ) : HasDerivAt a.U (-a.g y) y :=
  intervalIntegral.integral_hasDerivAt_left (a.g_cont.intervalIntegrable _ _)
    a.g_cont.aestronglyMeasurable.stronglyMeasurableAtFilter a.g_cont.continuousAt

theorem U_cont : Continuous a.U := continuous_iff_continuousAt.mpr
  fun y => (a.U_deriv y).continuousAt

@[simp] theorem U_one : a.U 1 = 0 := by simp [U]

theorem U_range {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : a.U y ∈ Icc (0 : ℝ) a.D := by
  constructor
  · exact intervalIntegral.integral_nonneg hy.2 fun x _ => (a.g_pos x).le
  · have hm := intervalIntegral.integral_add_adjacent_intervals
      (a.g_cont.intervalIntegrable (μ := volume) 0 y) (a.g_cont.intervalIntegrable y 1)
    unfold D U
    rw [← hm]
    exact le_add_of_nonneg_left
      (intervalIntegral.integral_nonneg hy.1 fun x _ => (a.g_pos x).le)

theorem E_cont : Continuous a.E := a.U_cont.add continuous_const

theorem P_cont : Continuous a.P :=
  continuous_const.add (a.U_cont.mul (continuous_const.sub (a.U_cont.div_const _)))

theorem tail_deriv (y : ℝ) : HasDerivAt a.tail (-a.E y) y := by
  have hx := a.pos
  have hh : HasDerivAt a.E (-a.g y) y := (a.U_deriv y).add_const _
  convert! ((a.g_deriv y).const_mul (2 * a.k)).sub ((hasDerivAt_id' y).mul hh) using 1
  unfold k
  field_simp
  ring

@[simp] theorem tail_one : a.tail 1 = 0 := by simp [tail, E, L]

theorem defect_deriv (y : ℝ) :
    HasDerivAt a.defect (a.P y - 2 * a.k * a.g y ^ 2) y := by
  have hx := a.pos
  have hp : HasDerivAt a.P (-(a.D - a.U y) * a.g y) y := by
    convert! (((a.U_deriv y).mul (((a.U_deriv y).div_const 2).const_sub a.D)).const_add
      (a.D * a.L)) using 1
    ring
  convert! ((hasDerivAt_id' y).mul hp).sub
    ((((a.U_deriv y).const_sub a.D).const_mul (2 * a.k)).mul (a.g_deriv y)) using 1
  unfold k
  field_simp
  ring

/-- Exact thermal identity in the similarity coordinate. -/
theorem profile_energy :
    (∫ y in (0 : ℝ)..1, a.P y) = 2 * a.k * ∫ y in (0 : ℝ)..1, a.g y ^ 2 := by
  have hi : IntervalIntegrable (fun y => a.g y ^ 2) volume 0 1 := (a.g_cont.pow 2).intervalIntegrable (μ := volume) (0 : ℝ) 1
  have hp := a.P_cont.intervalIntegrable (μ := volume) (0 : ℝ) 1
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => a.defect_deriv y) (hp.sub (hi.const_mul (2 * a.k)))
  rw [intervalIntegral.integral_sub hp (hi.const_mul _),
    intervalIntegral.integral_const_mul] at he
  have h0 : a.defect 0 = 0 := by simp [defect, D]
  have h1 : a.defect 1 = 0 := by simp [defect, P, L]; ring
  rw [h1, h0, sub_zero] at he
  exact sub_eq_zero.mp he

/-! Cutting an integral at the moving front. -/

theorem cut {b s : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s) (f : ℝ → ℝ) :
    (∫ z in (0 : ℝ)..b, if z ≤ s then f z else 0) = ∫ z in (0 : ℝ)..min b s, f z := by
  rcases le_total b s with h | h
  · rw [min_eq_left h]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hb]
    exact fun z hz => ite_eq_left (hz.2.trans h)
  · rw [min_eq_right h]
    exact intervalIntegral.integral_indicator (f := f) (show s ∈ Icc 0 b from ⟨hs,h⟩)

theorem scale_cut {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (f : ℝ → ℝ) :
    (∫ z, (if z ≤ s then f (z / s) else 0) ∂seg 1) =
      s * ∫ y in (0 : ℝ)..1, f y := by
  rw [← intervalIntegral.integral_of_le zero_le_one,
    cut zero_le_one hs.1.le (fun z => f (z / s)), min_eq_right hs.2,
    intervalIntegral.integral_comp_div f hs.1.ne', zero_div, div_self hs.1.ne', smul_eq_mul]

theorem root_range {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : Real.sqrt t ∈ Ioc (0 : ℝ) 1 :=
  ⟨Real.sqrt_pos.mpr ht.1, by simpa using Real.sqrt_le_sqrt ht.2⟩

theorem θ_range (t : ℝ) {z : ℝ} (hz : 0 ≤ z) : a.θ t z ∈ Icc (0 : ℝ) a.D := by
  unfold θ
  split_ifs with h
  · refine a.U_range ⟨div_nonneg hz (Real.sqrt_nonneg _), ?_⟩
    rcases (Real.sqrt_nonneg t).eq_or_lt with he | hp
    · simp [← he]
    · exact (div_le_one hp).mpr h
  · exact ⟨le_rfl,a.D_pos.le⟩

theorem χ_range (t z : ℝ) : χ t z ∈ Icc (0 : ℝ) 1 := by
  unfold χ
  split <;> simp

theorem graph (t z : ℝ) : 0 < a.θ t z → χ t z = 1 := by
  by_cases hz : z ≤ Real.sqrt t <;> simp [χ, θ, hz]

theorem wall (t : ℝ) : a.θ t 0 = a.D := by
  simp [θ, D, Real.sqrt_nonneg]

theorem warm_interior {t z : ℝ} (hz : 0 ≤ z) (h : z < Real.sqrt t) : 0 < a.θ t z := by
  rw [θ, ite_eq_left h.le]
  have hy := (div_lt_one (hz.trans_lt h)).mpr h
  exact intervalIntegral.integral_pos hy a.g_cont.continuousOn (fun _ _ => (a.g_pos _).le)
    ⟨1, right_mem_Icc.mpr hy.le, a.g_pos 1⟩

theorem θ_cont {t : ℝ} (ht : 0 < t) : Continuous (a.θ t) := by
  refine Continuous.if_le (a.U_cont.comp (continuous_id.div_const (Real.sqrt t)))
    continuous_const continuous_id continuous_const ?_
  intro z hz
  change z = Real.sqrt t at hz
  rw [hz, div_self (Real.sqrt_pos.mpr ht).ne', U_one]

/-- With unit density and buoyancy coefficient, a hydrostatic pressure
balances the entire vertical forcing. This holds in both orientations. -/
theorem hydrostatic {t : ℝ} (ht : 0 < t) (x : Plane) (z : ℝ) :
    HasDerivAt (fun y => ∫ r in (0 : ℝ)..y, a.flow.θ (t,x,r))
      (a.params.ρ * a.params.b * a.flow.θ (t,x,z)) z ∧
    HasDerivAt (fun y => ∫ r in (0 : ℝ)..y, a.upper.θ (t,x,r))
      (a.params.ρ * a.params.b * a.upper.θ (t,x,z)) z := by
  have hf (f : ℝ → ℝ) (hc : Continuous f) :
      HasDerivAt (fun y => ∫ r in (0 : ℝ)..y, f r) (f z) z :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  rw [show a.params.ρ = 1 from rfl, show a.params.b = 1 from rfl, one_mul, one_mul, one_mul]
  exact ⟨hf _ (a.θ_cont ht), hf (fun r => a.θ t (1 - r))
    ((a.θ_cont ht).comp (continuous_const.sub continuous_id))⟩

/-- Local Stefan condition at the moving interface using the liquid-side flux. -/
theorem interface {t : ℝ} (ht : 0 < t) :
    a.θ t (Real.sqrt t) = 0 ∧
    a.params.ρ * a.params.L * deriv Real.sqrt t = a.params.k * a.q t (Real.sqrt t) := by
  have hs := (Real.sqrt_pos.mpr ht).ne'
  constructor
  · simp [θ, hs]
  · change 1 * a.L * deriv Real.sqrt t = a.k * a.q t (Real.sqrt t)
    rw [(Real.hasDerivAt_sqrt ht.ne').deriv, q, ite_eq_left le_rfl, div_self hs, L]
    ring

theorem cold_top {t : ℝ} (ht : t ≤ 1) : a.θ t 1 = 0 := by
  have hh : Real.sqrt t ≤ 1 := by simpa using Real.sqrt_le_sqrt ht
  rcases hh.eq_or_lt with he | he
  · simp [θ, he]
  · simp [θ, he.not_ge]

theorem q_nonneg (t z : ℝ) : 0 ≤ a.q t z := by
  unfold q
  split
  · exact div_nonneg (a.g_pos _).le (Real.sqrt_nonneg _)
  · exact le_rfl

theorem fibre {t : ℝ} (ht : 0 < t) :
    Primitive 1 (a.θ t) (fun z => -a.q t z) := by
  intro z hz
  have hs := Real.sqrt_pos.mpr ht
  have hh : ∀ r : ℝ, HasDerivAt (fun w => a.U (w / Real.sqrt t))
      (-(a.g (r / Real.sqrt t) / Real.sqrt t)) r := by
    intro r
    convert! (a.U_deriv (r / Real.sqrt t)).comp r
      ((hasDerivAt_id' r).div_const (Real.sqrt t)) using 1
    ring
  have hc : Continuous (fun r => -(a.g (r / Real.sqrt t) / Real.sqrt t)) :=
    (a.g_cont.comp (continuous_id.div_const _)).div_const _ |>.neg
  have he : (fun r => -a.q t r) =
      (fun r => if r ≤ Real.sqrt t then -(a.g (r / Real.sqrt t) / Real.sqrt t) else 0) := by
    ext r
    unfold q
    split <;> simp
  rw [he, cut hz.1 hs.le, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hh r)
    (hc.intervalIntegrable _ _), a.wall, zero_div]
  rcases le_total z (Real.sqrt t) with h | h
  · simp [θ, h, D]
  · rw [min_eq_right h, div_self hs.ne', a.U_one]
    rcases h.eq_or_lt with heq | hlt
    · simp [θ, ← heq, hs.ne', D]
    · simp [θ, hlt.not_ge, D]

theorem area : a.flow.area.real univ = 1 := by
  change ((seg 1).prod (seg 1)).real univ = 1
  simpa [integral_const, seg_real zero_le_one] using
    (integral_fun_snd (μ := seg 1) (ν := seg 1) (fun _ => (1 : ℝ)))

theorem height (f : ℝ → ℝ) : (∫ x, f x.2 ∂a.flow.space 1) = ∫ z, f z ∂seg 1 := by
  rw [integral_fun_snd, a.area, one_smul]

theorem potential_integral {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    (∫ z, a.potential t z ∂seg 1) = Real.sqrt t * (2 * a.k * ∫ y in (0 : ℝ)..1, a.g y ^ 2) := by
  rw [← a.profile_energy, ← scale_cut (root_range ht)]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    by_cases h : z ≤ Real.sqrt t <;> simp [potential, P, θ, χ, h]

theorem square_integral {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    (∫ z, a.q t z ^ 2 ∂seg 1) = (∫ y in (0 : ℝ)..1, a.g y ^ 2) / Real.sqrt t := by
  have hh := root_range ht
  have he : (fun z => a.q t z ^ 2) =
      fun z => if z ≤ Real.sqrt t then (a.g (z / Real.sqrt t) / Real.sqrt t) ^ 2 else 0 := by
    ext z
    by_cases h : z ≤ Real.sqrt t <;> simp [q, h]
  rw [he, scale_cut hh (fun y => (a.g y / Real.sqrt t) ^ 2)]
  simp_rw [div_pow, intervalIntegral.integral_div]
  have hs := hh.1
  field_simp

/-! Space and time primitives for the exact weak balance. -/

theorem h_piece (t z : ℝ) :
    a.h t z = if z ≤ Real.sqrt t then a.E (z / Real.sqrt t) else 0 := by
  by_cases he : z ≤ Real.sqrt t <;> simp [h, θ, χ, E, he]

theorem heat_above {t z : ℝ} (ht : t ≤ 1) (hz : z ∈ Ioc (0 : ℝ) 1) :
    (∫ r in z..1, a.h t r) =
      if z ≤ Real.sqrt t then Real.sqrt t * a.tail (z / Real.sqrt t) else 0 := by
  simp_rw [h_piece]
  split_ifs with h
  · have hs := hz.1.trans_le h
    have hs' : Real.sqrt t ∈ Icc z 1 := ⟨h, by simpa using Real.sqrt_le_sqrt ht⟩
    change (∫ r in z..1, {u | u ≤ Real.sqrt t}.indicator
      (fun v => a.E (v / Real.sqrt t)) r) = _
    rw [intervalIntegral.integral_indicator hs',
      intervalIntegral.integral_comp_div a.E hs.ne', div_self hs.ne', smul_eq_mul]
    have hi : IntervalIntegrable (fun y => -a.E y) volume (z / Real.sqrt t) 1 :=
      a.E_cont.neg.intervalIntegrable _ _
    have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => a.tail_deriv r) hi
    rw [intervalIntegral.integral_neg, tail_one, zero_sub] at hd
    rw [neg_inj.mp hd]
  · rw [intervalIntegral.integral_of_le hz.2]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
    exact ite_eq_right fun hr' => h (hr.1.le.trans hr')

theorem time_deriv {t : ℝ} (ht : 0 < t) (z : ℝ) :
    HasDerivAt (fun s => Real.sqrt s * a.tail (z / Real.sqrt s))
      (a.k * (a.g (z / Real.sqrt t) / Real.sqrt t)) t := by
  have hs := Real.hasDerivAt_sqrt ht.ne'
  have hp := Real.sqrt_pos.mpr ht
  have hy := (hasDerivAt_const t z).div hs hp.ne'
  convert! hs.mul ((a.tail_deriv (z / Real.sqrt t)).comp t hy) using 1
  simp only [Function.comp_apply, Pi.div_apply, tail]
  field_simp
  ring

theorem flux_time {t z : ℝ} (hz : 0 < z) :
    a.k * (∫ s, a.q s z ∂seg t) =
      if z ≤ Real.sqrt t then Real.sqrt t * a.tail (z / Real.sqrt t) else 0 := by
  have hpos : 0 < z ^ 2 := sq_pos_of_pos hz
  have he : (fun s => a.q s z) =
      (Ici (z ^ 2)).indicator (fun s => a.g (z / Real.sqrt s) / Real.sqrt s) := by
    ext s
    simp only [q, Real.le_sqrt' hz, indicator, mem_Ici]
  have hs : Ici (z ^ 2) ∩ Ioc 0 t = Icc (z ^ 2) t := by
    ext s
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hpos.trans_le h.1,h.2⟩⟩
  rw [he, integral_indicator measurableSet_Ici, seg, Measure.restrict_restrict measurableSet_Ici,
    hs]
  simp only [Real.le_sqrt' hz]
  split_ifs with ht
  · rw [← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le ht,
      ← intervalIntegral.integral_const_mul]
    have hp : ∀ s ∈ uIcc (z ^ 2) t, 0 < s := by
      rw [uIcc_of_le ht]
      exact fun _ h => hpos.trans_le h.1
    have hc : ContinuousOn (fun s => a.k * (a.g (z / Real.sqrt s) / Real.sqrt s))
        (uIcc (z ^ 2) t) := by
      have hn : ∀ s ∈ uIcc (z ^ 2) t, Real.sqrt s ≠ 0 :=
        fun s h => (Real.sqrt_pos.mpr (hp s h)).ne'
      have hd := continuousOn_const (c := z) |>.div Real.continuous_sqrt.continuousOn hn
      exact continuousOn_const.mul
        ((a.g_cont.comp_continuousOn hd).div Real.continuous_sqrt.continuousOn hn)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s h => a.time_deriv (hp s h) z) hc.intervalIntegrable,
      Real.sqrt_sq hz.le, div_self hz.ne', tail_one, mul_zero, sub_zero]
  · simp [Icc_eq_empty_of_lt (lt_of_not_ge ht)]

/-- The liquid contains exactly the energy delivered through each level. -/
theorem flux_identity {t z : ℝ} (ht : t ≤ 1) (hz : z ∈ Ioc (0 : ℝ) 1) :
    (∫ r in z..1, a.h t r) = a.k * ∫ s, a.q s z ∂seg t := by
  rw [a.heat_above ht hz, a.flux_time hz.1]

/-! The singularity at the initial wall is integrable in space-time. -/

theorem q_meas {Y : Type*} [MeasurableSpace Y] {t z : Y → ℝ}
    (ht : Measurable t) (hz : Measurable z) :
    Measurable (fun y => a.q (t y) (z y)) := by
  have hs := Real.continuous_sqrt.measurable.comp ht
  exact Measurable.ite (measurableSet_le hz hs)
    ((a.g_cont.measurable.comp (hz.div hs)).div hs) measurable_const

theorem q_sq_space (t : ℝ) :
    Integrable (fun x => a.q t x.2 ^ 2) (a.flow.space 1) := by
  have hc : Continuous (fun z => (a.g (z / Real.sqrt t) / Real.sqrt t) ^ 2) :=
    ((a.g_cont.comp (continuous_id.div_const _)).div_const _).pow _
  have hi : Integrable (fun z => (a.g (z / Real.sqrt t) / Real.sqrt t) ^ 2) (seg 1) :=
    hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he : (fun z => a.q t z ^ 2) =
      (Iic (Real.sqrt t)).indicator (fun z => (a.g (z / Real.sqrt t) / Real.sqrt t) ^ 2) := by
    ext z
    by_cases h : z ≤ Real.sqrt t <;> simp [q, indicator, h]
  exact (show Integrable (fun z => a.q t z ^ 2) (seg 1) by
    rw [he]; exact hi.indicator measurableSet_Iic).comp_snd _

theorem invroot_int (C : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun s => C / Real.sqrt s) (seg t) := by
  have hi : Integrable (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) (seg t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  apply (hi.const_mul C).congr
  filter_upwards [ae_seg t] with s hs
  simp [Real.rpow_neg hs.1, Real.sqrt_eq_rpow, div_eq_mul_inv]

theorem invroot_integral (C : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s, C / Real.sqrt s ∂seg t) = 2 * C * Real.sqrt t := by
  have hd : ∀ s ∈ Ioo 0 t, HasDerivAt (fun r => 2 * C * Real.sqrt r)
      (C / Real.sqrt s) s := by
    intro s hs
    convert! (Real.hasDerivAt_sqrt hs.1.ne').const_mul (2 * C) using 1
    ring
  rw [← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      (continuous_const.mul Real.continuous_sqrt).continuousOn hd
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr (invroot_int C ht))]
  simp

theorem q_sq_int :
    Integrable (fun r => a.flow.θgrad r ^ 2) (a.flow.cyl 1 1) := by
  have hm : Measurable a.flow.θgrad :=
    a.q_meas measurable_fst (measurable_snd.comp measurable_snd)
  refine (integrable_prod_iff (hm.pow_const (2 : ℕ)).aestronglyMeasurable).mpr
    ⟨ae_of_all _ a.q_sq_space, ?_⟩
  apply (invroot_int (∫ y in (0 : ℝ)..1, a.g y ^ 2) zero_le_one).congr
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
  change _ = ∫ x, ‖a.q t x.2 ^ 2‖ ∂a.flow.space 1
  simp_rw [Real.norm_eq_abs, abs_pow, sq_abs]
  rw [a.height (fun z => a.q t z ^ 2), a.square_integral ht]

theorem q_L2 : MemLp a.flow.θgrad 2 (a.flow.cyl 1 1) := by
  have hm : Measurable a.flow.θgrad :=
    a.q_meas measurable_fst (measurable_snd.comp measurable_snd)
  exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr a.q_sq_int

theorem dissipation {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    a.flow.diss a.params t = a.k * (2 * (∫ y in (0 : ℝ)..1, a.g y ^ 2) * Real.sqrt t) := by
  have hi := a.q_sq_int.mono_measure (cyl_mono a.flow ht.2 le_rfl)
  change a.k * (∫ r, a.flow.θgrad r ^ 2 ∂a.flow.cyl t 1) = _
  rw [integral_prod _ hi, ← invroot_integral _ ht.1]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
  change (∫ x, a.q s x.2 ^ 2 ∂a.flow.space 1) = _
  rw [a.height (fun z => a.q s z ^ 2), a.square_integral ⟨hs.1, hs.2.trans ht.2⟩]

/-! Bounded sections, traces and initial data. -/

theorem flow_h (t : ℝ) (x : Point Plane) : a.flow.h a.params (t,x) = a.h t x.2 := by
  simp [Flow.h, Params.enthalpy, params, flow, h]

theorem flow_Ψ (t : ℝ) (x : Point Plane) :
    a.flow.Ψ a.params (t,x) = a.potential t x.2 := by
  simp [Flow.Ψ, Params.potential, params, flow, potential]

theorem θ_meas {Y : Type*} [MeasurableSpace Y] {t z : Y → ℝ}
    (ht : Measurable t) (hz : Measurable z) :
    Measurable (fun y => a.θ (t y) (z y)) := by
  have hs := Real.continuous_sqrt.measurable.comp ht
  exact Measurable.ite (measurableSet_le hz hs)
    (a.U_cont.measurable.comp (hz.div hs)) measurable_const

theorem χ_meas : Measurable a.flow.χ := by
  change Measurable (fun r : ℝ × Point Plane =>
    if r.2.2 ≤ Real.sqrt r.1 then (1 : ℝ) else 0)
  exact Measurable.ite (measurableSet_le (measurable_snd.comp measurable_snd)
    (Real.continuous_sqrt.measurable.comp measurable_fst)) measurable_const measurable_const

theorem h_meas (t : ℝ) : Measurable (a.h t) := by
  simp_rw [show a.h t = fun z => if z ≤ Real.sqrt t then a.E (z / Real.sqrt t) else 0
    from funext (a.h_piece t)]
  exact Measurable.ite (measurableSet_le measurable_id measurable_const)
    (a.E_cont.measurable.comp (measurable_id.div measurable_const)) measurable_const

theorem h_bound (t : ℝ) {z : ℝ} (hz : 0 ≤ z) : ‖a.h t z‖ ≤ a.D + a.L := by
  have hu := a.θ_range t hz
  have hv := χ_range t z
  rw [Real.norm_eq_abs, h, abs_of_nonneg (add_nonneg hu.1 (mul_nonneg a.L_pos.le hv.1))]
  exact add_le_add hu.2 (mul_le_of_le_one_right a.L_pos.le hv.2)

theorem h_int (t : ℝ) : Integrable (a.h t) (seg 1) := by
  apply (integrable_const (a.D + a.L)).mono' (a.h_meas t).aestronglyMeasurable
  exact (ae_seg 1).mono fun _ hz => a.h_bound t hz.1

theorem h_at {z t : ℝ} (hz : 0 ≤ z) (hne : z ≠ Real.sqrt t) :
    ContinuousAt (fun s => a.h s z) t := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hp : Real.sqrt t ≠ 0 := (hz.trans_lt hlt).ne'
    have hc : ContinuousAt (fun s => a.E (z / Real.sqrt s)) t :=
      a.E_cont.continuousAt.comp (continuousAt_const.div Real.continuous_sqrt.continuousAt hp)
    apply hc.congr_of_eventuallyEq
    filter_upwards [Real.continuous_sqrt.continuousAt.eventually (lt_mem_nhds hlt)] with s hs
    rw [a.h_piece, ite_eq_left (le_of_lt hs)]
  · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [Real.continuous_sqrt.continuousAt.eventually (gt_mem_nhds hgt)] with s hs
    rw [a.h_piece, ite_eq_right (not_le_of_gt hs)]

theorem canonical : TimeTrace a.params a.flow := by
  intro S _ t _
  simp_rw [flow_h]
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_of_dominated (bound := fun _ => a.D + a.L)
  · exact Eventually.of_forall fun r => ((a.h_meas r).comp measurable_snd).aestronglyMeasurable
  · refine Eventually.of_forall fun r => ae_restrict_of_ae ?_
    filter_upwards [ae_height a.flow 1] with x hx
    exact a.h_bound r hx.1
  · exact integrable_const _
  · apply ae_restrict_of_ae
    have he : ∀ᵐ x ∂a.flow.space 1, x.2 ≠ Real.sqrt t :=
      Measure.quasiMeasurePreserving_snd.ae ((seg 1).ae_ne _)
    filter_upwards [ae_height a.flow 1, he] with x hx hn
    exact a.h_at hx.1 hn

theorem cold {z : ℝ} (hz : 0 < z) :
    a.θ 0 z = 0 ∧ χ 0 z = 0 ∧ a.h 0 z = 0 ∧ a.potential 0 z = 0 := by
  simp [potential, h, θ, χ, hz.not_ge]

theorem space_heights : ∀ᵐ x ∂a.flow.space 1, x.2 ∈ Ioc (0 : ℝ) 1 :=
  Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)

theorem initial_solid :
    ∀ᵐ x ∂a.flow.space a.params.H, a.flow.θ (0,x) = 0 ∧ a.flow.χ (0,x) = 0 ∧
      a.flow.h a.params (0,x) = 0 := by
  filter_upwards [a.space_heights] with x hx
  have hc := a.cold hx.1
  rw [a.flow_h]
  exact ⟨hc.1, hc.2.1, hc.2.2.1⟩

theorem eta_zero : a.flow.eta a.params = 0 := by
  have hi : a.flow.initial a.params = 0 :=
    integral_eq_zero_of_ae (a.initial_solid.mono fun _ h => h.2.2)
  rw [Flow.eta, hi, zero_div]

theorem thermal_energy {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    a.flow.diss a.params t =
      ∫ x, a.flow.Ψ a.params (t,x) - a.flow.Ψ a.params (0,x) ∂a.flow.space a.params.H := by
  rcases ht.1.eq_or_lt with he | hp
  · subst t
    simp [a.dissipation ht]
  have hi : (fun x => a.flow.Ψ a.params (t,x) - a.flow.Ψ a.params (0,x)) =ᵐ[a.flow.space 1]
      fun x => a.potential t x.2 := by
    filter_upwards [a.space_heights] with x hx
    rw [a.flow_Ψ, a.flow_Ψ, (a.cold hx.1).2.2.2, sub_zero]
  change _ = ∫ x, _ ∂a.flow.space 1
  rw [a.dissipation ht, integral_congr_ae hi, a.height (a.potential t),
    a.potential_integral ⟨hp,ht.2⟩]
  ring

/-! The weak balance. Allow the test to depend on both horizontal
coordinates, with an L² vertical derivative and zero bottom trace. -/

theorem column_balance {t : ℝ} (ht : t ≤ 1) {v w : ℝ → ℝ} (hw : Integrable w (seg 1))
    (hv : ∀ z ∈ Icc (0 : ℝ) 1, v z = ∫ r in (0 : ℝ)..z, w r) :
    (∫ z, a.h t z * v z ∂seg 1) =
      ∫ z, a.k * ((∫ s, a.q s z ∂seg t) * w z) ∂seg 1 := by
  calc
    _ = ∫ z, a.h t z * (∫ r, w r ∂seg z) ∂seg 1 := by
      apply integral_congr_ae
      filter_upwards [ae_seg 1] with z hz
      rw [hv z hz, intervalIntegral.integral_of_le hz.1]
    _ = _ := by
      rw [(Mixed.triangle (a.h_int t) hw).2]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with z hz
      rw [a.flux_identity ht hz, mul_assoc]

/-- The three-dimensional integral identity holds for arbitrary integrable
tests with the indicated fibre representatives. No horizontal regularity
of the test is needed since both horizontal heat-flux components vanish. -/
theorem balance_3d {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {v w : Point Plane → ℝ} (hv : Integrable v (a.flow.space 1))
    (hw : MemLp w 2 (a.flow.space 1))
    (hp : ∀ᵐ x ∂a.flow.area, ∀ z ∈ Icc (0 : ℝ) 1, v (x,z) = ∫ r in (0 : ℝ)..z, w (x,r)) :
    (∫ x, (a.flow.h a.params (t,x) - a.flow.h a.params (0,x)) * v x ∂a.flow.space 1) =
      -a.k * ∫ r, a.flow.θz r * w r.2 ∂a.flow.cyl t 1 := by
  have hl : Integrable (fun x => a.h t x.2 * v x) (a.flow.space 1) := by
    apply hv.bdd_mul (c := a.D + a.L) ((a.h_int t).comp_snd a.flow.area).aestronglyMeasurable
    exact (ae_height a.flow 1).mono fun x hx => a.h_bound t hx.1
  have hr : Integrable (fun r => a.flow.θgrad r * w r.2) (a.flow.cyl t 1) :=
    (a.q_L2.mono_measure (cyl_mono a.flow ht.2 le_rfl)).integrable_mul (hw.comp_snd _)
  have he : (fun x => (a.flow.h a.params (t,x) - a.flow.h a.params (0,x)) * v x)
      =ᵐ[a.flow.space 1] fun x => a.h t x.2 * v x := by
    filter_upwards [a.initial_solid] with x hx
    rw [hx.2.2, sub_zero, a.flow_h]
  have hd : (fun r => a.flow.θz r * w r.2) =
      fun r => -(a.flow.θgrad r * w r.2) := by
    ext r
    exact neg_mul _ _
  rw [integral_congr_ae he, integral_prod _ hl, hd, integral_neg, neg_mul_neg,
    integral_prod_symm _ hr, ← integral_const_mul,
    integral_prod _ (hr.integral_prod_right.const_mul a.k)]
  apply integral_congr_ae
  filter_upwards [hp, (hw.integrable (by norm_num)).prod_right_ae] with x hx hi
  rw [a.column_balance ht.2 (v := fun z => v (x,z)) (w := fun z => w (x,z)) hi hx]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by simp only [flow, integral_mul_const]

theorem test_regular {v w : ℝ → ℝ} (hw : Vertical 1 v w) :
    Integrable v (seg 1) ∧ MemLp w 2 (seg 1) := by
  obtain ⟨hpr,hm,C,hC⟩ := hw
  have hl : MemLp w 2 (seg 1) :=
    MemLp.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun z => by simpa using hC z)
  refine ⟨?_,hl⟩
  have hi := (Mixed.triangle (integrable_const (1 : ℝ)) (hl.integrable (by norm_num))).1
  apply (hi.add (integrable_const (v 0))).congr
  filter_upwards [ae_seg 1] with z hz
  change 1 * (∫ r, w r ∂seg z) + v 0 = v z
  rw [one_mul, ← intervalIntegral.integral_of_le hz.1, ← hpr z hz, sub_add_cancel]

theorem vertical_balance {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {v w : ℝ → ℝ} (hw : Vertical 1 v w) (h0 : v 0 = 0) :
    a.flow.moment a.params t v =
      -a.k * ∫ r, a.flow.θz r * w r.2.2 ∂a.flow.cyl t 1 := by
  obtain ⟨hi,hl⟩ := test_regular hw
  have hv : ∀ z ∈ Icc (0 : ℝ) 1, v z = ∫ r in (0 : ℝ)..z, w r := by
    intro z hz
    simpa only [h0, sub_zero] using hw.1 z hz
  exact a.balance_3d ht (hi.comp_snd a.flow.area) (hl.comp_snd a.flow.area)
    (ae_of_all _ fun _ => hv)

theorem kinetic_energy (t : ℝ) :
    a.flow.kin a.params t + a.flow.visc a.params t =
      a.params.K + a.params.ρ * a.params.b * a.flow.work a.params t := by
  simp [Flow.kin, Flow.visc, Flow.work, flow, params]

theorem gaussGreen : GaussGreen a.params a.flow :=
  ae_of_all _ fun _ => ae_of_all _ fun _ => by simp [flow]

theorem incompressible : Incomp a.params a.flow :=
  ae_of_all _ fun _ => by simp [flow]

theorem weak : Weak a.params a.flow .bottom where
  area := a.area
  seed := by rw [a.eta_zero]; exact zero_lt_one
  section_h := by
    intro t _
    simp_rw [a.flow_h]
    exact (a.h_int t).comp_snd a.flow.area
  initial := (ae_height a.flow 1).mono fun x hx => ⟨a.θ_range _ hx.1, χ_range _ _⟩
  bulk := (Measure.quasiMeasurePreserving_snd.ae (ae_height a.flow 1)).mono
    fun r hr => ⟨a.θ_range _ hr.1, χ_range _ _⟩
  initialL2 := by
    exact (memLp_const (0 : ℝ)).ae_eq (a.initial_solid.mono fun _ h => h.1.symm)
  initial_kin := by simp [Flow.kin, flow, params]
  initialSpeed := memLp_const (0 : ℝ)
  speedL2 := memLp_const (0 : ℝ)
  component := ae_of_all _ fun _ => ae_of_all _ fun _ => le_rfl
  noSeep := ae_of_all _ fun _ _ => rfl
  fibreθ := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact ae_of_all _ fun _ => ⟨a.fibre ht.1, a.wall _⟩
  fibreu := ae_of_all _ fun _ => ae_of_all _ fun _ => ⟨fun z _ => by simp [flow], rfl⟩
  face_meas := fun _ _ => (a.θ_meas measurable_fst measurable_const).aestronglyMeasurable
  dz_le := ae_of_all _ fun r => (neg_sq (a.q r.1 r.2.2)).le
  uL2 := memLp_const (0 : ℝ)
  θL2 := memLp_of_bounded
    ((Measure.quasiMeasurePreserving_snd.ae (ae_height a.flow 1)).mono
      fun r hr => a.θ_range r.1 hr.1)
    (a.θ_meas measurable_fst (measurable_snd.comp measurable_snd)).aestronglyMeasurable _
  uzL2 := memLp_const (0 : ℝ)
  θzL2 := a.q_L2.neg
  ugradL2 := memLp_const (0 : ℝ)
  θgradL2 := a.q_L2
  balance := by
    intro t ht v w hw hv
    have hu : a.flow.u = 0 := rfl
    simp only [hu, Pi.zero_apply, mul_zero, zero_mul, integral_zero, sub_zero]
    exact a.vertical_balance ht hw hv
  energy := (ae_seg 1).mono fun _ ht => (a.thermal_energy ht).le
  leray := ae_of_all _ fun t => (a.kinetic_energy t).le

/-! The example actually reaches the melting threshold at the terminal time. -/

theorem fraction {t : ℝ} (ht : t ≤ 1) :
    (∫ x, a.flow.χ (t,x) ∂a.flow.space 1) = Real.sqrt t := by
  change (∫ x, χ t x.2 ∂a.flow.space 1) = _
  have hh : Real.sqrt t ≤ 1 := by simpa using Real.sqrt_le_sqrt ht
  rw [a.height (χ t), ← intervalIntegral.integral_of_le zero_le_one]
  unfold χ
  rw [cut zero_le_one (Real.sqrt_nonneg _) (fun _ => 1), min_eq_right hh]
  simp

theorem liquid_iff {t : ℝ} (ht : t ≤ 1) :
    (∀ᵐ x ∂a.flow.space a.params.H, a.params.ρ * a.params.L ≤ a.flow.h a.params (t,x)) ↔
      1 = Real.sqrt t := by
  constructor
  · intro h
    have he : (fun x => a.flow.χ (t,x)) =ᵐ[a.flow.space 1] fun _ => (1 : ℝ) := by
      filter_upwards [h, ae_height a.flow 1] with x hx hz
      exact (melt_iff_liquid (p := a.params) (a.θ_range t hz.1).1
        (χ_range t x.2).2 (a.graph t x.2)).mp hx
    rw [← a.fraction ht, integral_congr_ae he]
    have hv : (a.flow.space 1).real univ = 1 := by
      simpa [params] using volume_slab a.weak
    simp [hv]
  · intro h
    filter_upwards [ae_height a.flow 1] with x hx
    apply (melt_iff_liquid (p := a.params) (a.θ_range t hx.1).1
      (χ_range t x.2).2 (a.graph t x.2)).mpr
    exact ite_eq_left (hx.2.trans_eq h)

theorem front_eq (t : ℝ) : 2 * a.x * Real.sqrt (a.params.α * t) = Real.sqrt t := by
  have hx := a.pos
  have hk : a.params.α = 1 / (2 * a.x) ^ 2 := by
    simp [Params.α, params, k]
    ring
  rw [Real.sqrt_mul a.params.αpos.le, hk, Real.sqrt_div zero_le_one, Real.sqrt_one,
    Real.sqrt_sq (by positivity : 0 ≤ 2 * a.x)]
  field_simp

theorem front : NeumannFront a.params a.flow a.x := by
  intro t ht _
  rw [a.front_eq]
  exact a.liquid_iff ht.2

theorem neumann : Neumann a.params.Ste a.x := by
  have hx := a.pos
  have hd : a.D = a.x⁻¹ * ∫ y in (0 : ℝ)..a.x, Real.exp (-(y ^ 2)) := by
    unfold D U g
    rw [intervalIntegral.integral_comp_mul_left (fun y => Real.exp (-(y ^ 2))) hx.ne',
      mul_zero, mul_one, smul_eq_mul]
  refine ⟨hx, ?_⟩
  change _ = (1 * a.D / a.L) / Real.sqrt Real.pi
  rw [hd, L, g, mul_one, Real.exp_neg, k, erf]
  have he := Real.exp_pos (a.x ^ 2)
  have hp := Real.sqrt_pos.mpr Real.pi_pos
  field_simp
  ring

theorem hits : 1 ∈ a.flow.melt a.params :=
  ⟨⟨zero_le_one,le_rfl⟩, (a.liquid_iff le_rfl).mpr Real.sqrt_one.symm⟩

theorem attainment :
    a.flow.meltTime a.params = some 1 ∧ a.flow.Nu a.params = 2 * a.x ^ 2 / a.params.Ste := by
  have hm := neumann_attainment a.neumann a.front ⟨1, a.hits⟩
  have ht : a.params.H ^ 2 / (4 * a.x ^ 2 * a.params.α) = 1 := by
    have hx := a.pos
    simp [Params.α, params, k]
    field_simp
  rw [ht] at hm
  exact hm

theorem bottom : BottomConclusions a.params a.flow :=
  rb_stefan_bottom a.weak a.canonical a.gaussGreen a.incompressible


/-- Joint hypotheses for bottom heating, with initially solid data, positive
buoyancy and a positive finite melting time. -/
theorem joint :
    Weak a.params a.flow .bottom ∧ TimeTrace a.params a.flow ∧
    GaussGreen a.params a.flow ∧ Incomp a.params a.flow ∧
    (∀ t z, 0 < a.θ t z → χ t z = 1) ∧
    0 < a.params.b ∧ a.flow.eta a.params = 0 ∧
    a.flow.meltTime a.params = some 1 ∧ 0 < a.flow.Nu a.params := by
  refine ⟨a.weak, a.canonical, a.gaussGreen, a.incompressible, a.graph, zero_lt_one,
    a.eta_zero, a.attainment.1, ?_⟩
  rw [a.attainment.2]
  have hx := a.pos
  have hs := a.params.Stepos
  positivity

/-! Reflection to the top-heated cube. -/

theorem mirror_z (x : Point Plane) : (mirror x).2 = 1 - x.2 := rfl

theorem mirror_invol (x : Point Plane) : mirror (mirror x) = x :=
  Prod.ext rfl (show 1 - (1 - x.2) = x.2 by ring)

theorem reflect_invol (r : ℝ × Point Plane) : reflect (reflect r) = r :=
  Prod.ext rfl (mirror_invol r.2)

theorem reverse_seg : MeasurePreserving (fun z : ℝ => 1 - z) (seg 1) (seg 1) := by
  unfold seg
  rw [restrict_Ioc_eq_restrict_Icc]
  have he : (fun z : ℝ => 1 - z) ⁻¹' Icc 0 1 = Icc 0 1 := by
    ext z
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have hp := ((volume : Measure ℝ).measurePreserving_sub_left 1).restrict_preimage
    (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
  rw [he] at hp
  exact hp

theorem mirror_space : MeasurePreserving mirror (a.flow.space 1) (a.flow.space 1) :=
  (MeasurePreserving.id _).prod reverse_seg

theorem reflect_cyl (t : ℝ) :
    MeasurePreserving reflect (a.flow.cyl t 1) (a.flow.cyl t 1) :=
  (MeasurePreserving.id _).prod a.mirror_space

theorem reverse_primitive {v w : ℝ → ℝ} (hp : Primitive 1 v w)
    (hi : Integrable w (seg 1)) :
    Primitive 1 (fun z => v (1 - z)) (fun z => -w (1 - z)) := by
  intro z hz
  have hz' : 1 - z ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hz.2,sub_le_self _ hz.1⟩
  have hi₁ := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi
  have hi₂ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hz'.1).mpr
    (hi.mono_measure (seg_mono hz'.2))
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left w, sub_zero,
    ← intervalIntegral.integral_interval_sub_left hi₁ hi₂,
    ← hp (1 - z) hz', ← hp 1 (right_mem_Icc.mpr zero_le_one)]
  simp only [sub_zero]
  ring

theorem upper_fibre {t : ℝ} (ht : 0 < t) (x : Plane) :
    Primitive 1 (fun z => a.upper.θ (t,x,z)) (fun z => a.upper.θz (t,x,z)) ∧
      a.upper.θ (t,x,1) = a.D := by
  have hc : Continuous (fun z => a.g (z / Real.sqrt t) / Real.sqrt t) :=
    (a.g_cont.comp (continuous_id.div_const _)).div_const _
  have hi : Integrable (a.q t) (seg 1) := by
    have hi₀ : Integrable (fun z => a.g (z / Real.sqrt t) / Real.sqrt t) (seg 1) :=
      hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    exact hi₀.indicator measurableSet_Iic
  refine ⟨reverse_primitive (a.fibre ht) hi.neg, ?_⟩
  change a.θ t (1 - 1) = _
  rw [sub_self, a.wall]

theorem upper_canonical : TimeTrace a.params a.upper := by
  intro S hS
  have hs := hS.preimage mirror.measurable
  have hp := a.mirror_space.restrict_preimage hs
  have he : mirror ⁻¹' (mirror ⁻¹' S) = S := by
    ext x
    simp only [mem_preimage, mirror_invol]
  rw [he] at hp
  have hh : (fun t => ∫ x in S, a.upper.h a.params (t,x) ∂a.upper.space a.params.H) =
      fun t => ∫ x in mirror ⁻¹' S, a.flow.h a.params (t,x) ∂a.flow.space a.params.H := by
    funext t
    exact hp.integral_comp' (fun x => a.flow.h a.params (t,x))
  rw [hh]
  exact a.canonical _ hs

theorem upper_thermal {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    a.upper.diss a.params t =
      ∫ x, a.upper.Ψ a.params (t,x) - a.upper.Ψ a.params (0,x) ∂a.upper.space 1 := by
  have h₁ : a.upper.diss a.params t = a.flow.diss a.params t :=
    congrArg (a.k * ·) ((a.reflect_cyl t).integral_comp' (fun q => a.flow.θgrad q ^ 2))
  exact h₁.trans ((a.thermal_energy ht).trans (a.mirror_space.integral_comp'
    (fun x => a.flow.Ψ a.params (t,x) - a.flow.Ψ a.params (0,x))).symm)

theorem upper_balance_3d {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {v w : Point Plane → ℝ} (hv : Integrable v (a.upper.space 1))
    (hw : MemLp w 2 (a.upper.space 1))
    (hp : ∀ᵐ x ∂a.upper.area, Primitive 1 (fun z => v (x,z)) (fun z => w (x,z)) ∧ v (x,1) = 0) :
    (∫ x, (a.upper.h a.params (t,x) - a.upper.h a.params (0,x)) * v x ∂a.upper.space 1) =
      -a.k * ∫ r, a.upper.θz r * w r.2 ∂a.upper.cyl t 1 := by
  have hvr : Integrable (v ∘ mirror) (a.flow.space 1) :=
    (a.mirror_space.integrable_comp_emb mirror.measurableEmbedding).mpr hv
  have hwr : MemLp (fun x => -w (mirror x)) 2 (a.flow.space 1) :=
    (hw.comp_measurePreserving a.mirror_space).neg
  have he (s : ℝ) (x : Point Plane) :
      a.upper.h a.params (s,mirror x) = a.flow.h a.params (s,x) := by
    change a.flow.h a.params (s,mirror (mirror x)) = _
    rw [mirror_invol]
  have hd (r : ℝ × Point Plane) : a.upper.θz (reflect r) = -a.flow.θz r := by
    change -(a.flow.θz (reflect (reflect r))) = _
    rw [reflect_invol]
  have h₁ := a.mirror_space.integral_comp' (fun x =>
    (a.upper.h a.params (t,x) - a.upper.h a.params (0,x)) * v x)
  have h₂ := (a.reflect_cyl t).integral_comp' (fun r => a.upper.θz r * w r.2)
  simp only [he] at h₁
  simp only [hd, neg_mul] at h₂
  refine h₁.symm.trans (Eq.trans ?_ (congrArg (-a.k * ·) h₂))
  have hc : ∀ᵐ x ∂a.flow.area, ∀ z ∈ Icc (0 : ℝ) 1,
      (v ∘ mirror) (x,z) = ∫ r in (0 : ℝ)..z, -w (mirror (x,r)) := by
    filter_upwards [hp, (hw.integrable (by norm_num)).prod_right_ae] with x hx hi
    intro z hz
    have hr := reverse_primitive hx.1 hi z hz
    simp only [sub_zero, hx.2] at hr
    exact hr
  have hh := a.balance_3d ht hvr hwr hc
  simp only [mul_neg] at hh
  exact hh

theorem upper_initial :
    ∀ᵐ x ∂a.upper.space a.params.H, a.upper.θ (0,x) = 0 ∧ a.upper.χ (0,x) = 0 ∧
      a.upper.h a.params (0,x) = 0 :=
  a.mirror_space.quasiMeasurePreserving.ae a.initial_solid

theorem upper_eta : a.upper.eta a.params = 0 := by
  have hi : a.upper.initial a.params = 0 :=
    integral_eq_zero_of_ae (a.upper_initial.mono fun _ h => h.2.2)
  rw [Flow.eta, hi, zero_div]

theorem upper_moment : a.upper.muTop a.params = 0 := by
  have hi : a.upper.topInitial a.params = 0 := by
    unfold Flow.topInitial
    apply integral_eq_zero_of_ae
    filter_upwards [a.upper_initial] with x hx
    rw [hx.2.2, mul_zero]
    rfl
  rw [Flow.muTop, hi, mul_zero, zero_div]

theorem upper_kinetic (t : ℝ) :
    a.upper.kin a.params t + a.upper.visc a.params t =
      a.params.K + a.params.ρ * a.params.b * a.upper.work a.params t := by
  simp [Flow.kin, Flow.visc, Flow.work, upper, params]

theorem upper_gauss : GaussGreen a.params a.upper :=
  ae_of_all _ fun _ => ae_of_all _ fun _ => by simp [upper]

theorem upper_weak : Weak a.params a.upper .top where
  area := a.area
  seed := by rw [a.upper_eta]; exact zero_lt_one
  section_h := fun t ht =>
    (a.mirror_space.integrable_comp_emb mirror.measurableEmbedding).mpr (a.weak.section_h t ht)
  initial := a.mirror_space.quasiMeasurePreserving.ae a.weak.initial
  bulk := (a.reflect_cyl 1).quasiMeasurePreserving.ae a.weak.bulk
  initialL2 := a.weak.initialL2.comp_measurePreserving a.mirror_space
  initial_kin := by simp [Flow.kin, upper, params]
  initialSpeed := memLp_const (0 : ℝ)
  speedL2 := memLp_const (0 : ℝ)
  component := ae_of_all _ fun _ => ae_of_all _ fun _ => le_rfl
  noSeep := ae_of_all _ fun _ _ => rfl
  fibreθ := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact ae_of_all _ (a.upper_fibre ht.1)
  fibreu := ae_of_all _ fun _ => ae_of_all _ fun _ => ⟨fun z _ => by simp [upper], rfl⟩
  face_meas := fun z _ =>
    (a.θ_meas measurable_fst (measurable_const (a := 1 - z))).aestronglyMeasurable
  dz_le := by
    apply ae_of_all
    intro r
    change (-a.flow.θz (reflect r)) ^ 2 ≤ a.flow.θgrad (reflect r) ^ 2
    rw [neg_sq]
    exact (neg_sq _).le
  uL2 := memLp_const (0 : ℝ)
  θL2 := a.weak.θL2.comp_measurePreserving (a.reflect_cyl 1)
  uzL2 := memLp_const (0 : ℝ)
  θzL2 := (a.weak.θzL2.comp_measurePreserving (a.reflect_cyl 1)).neg
  ugradL2 := memLp_const (0 : ℝ)
  θgradL2 := a.q_L2.comp_measurePreserving (a.reflect_cyl 1)
  balance := by
    intro t ht v w hw hv
    have hu : a.upper.u = 0 := rfl
    simp only [hu, Pi.zero_apply, mul_zero, zero_mul, integral_zero, sub_zero]
    obtain ⟨hi,hl⟩ := test_regular hw
    exact a.upper_balance_3d ht (hi.comp_snd a.upper.area) (hl.comp_snd a.upper.area)
      (ae_of_all _ fun _ => ⟨hw.1,hv⟩)
  energy := (ae_seg 1).mono fun _ ht => (a.upper_thermal ht).le
  leray := ae_of_all _ fun t => (a.upper_kinetic t).le

theorem upper_front : NeumannFront a.params a.upper a.x := by
  intro t ht hf
  refine Iff.trans ?_ (a.front t ht hf)
  constructor
  · intro hh
    have he := a.mirror_space.quasiMeasurePreserving.ae hh
    filter_upwards [he] with x hx
    change a.params.ρ * a.params.L ≤ a.flow.h a.params (t,mirror (mirror x)) at hx
    rwa [mirror_invol] at hx
  · exact fun hh => a.mirror_space.quasiMeasurePreserving.ae hh

theorem upper_attainment :
    a.upper.meltTime a.params = some 1 ∧ a.upper.Nu a.params = 2 * a.x ^ 2 / a.params.Ste := by
  have hi : 1 ∈ a.upper.melt a.params :=
    ⟨a.hits.1,a.mirror_space.quasiMeasurePreserving.ae a.hits.2⟩
  have hu := neumann_attainment a.neumann a.upper_front ⟨1,hi⟩
  have hb := neumann_attainment a.neumann a.front ⟨1,a.hits⟩
  exact ⟨hu.1.trans (hb.1.symm.trans a.attainment.1),hu.2⟩

theorem top : TopConclusions a.params a.upper :=
  rb_stefan_top a.upper_weak a.upper_canonical a.upper_gauss

theorem upper_joint :
    Weak a.params a.upper .top ∧ TimeTrace a.params a.upper ∧
    GaussGreen a.params a.upper ∧
    (∀ q, 0 < a.upper.θ q → a.upper.χ q = 1) ∧
    0 < a.params.b ∧ a.upper.eta a.params = 0 ∧ a.upper.muTop a.params = 0 ∧
    a.upper.meltTime a.params = some 1 ∧ 0 < a.upper.Nu a.params := by
  refine ⟨a.upper_weak, a.upper_canonical, a.upper_gauss, fun r => a.graph r.1 (1 - r.2.2),
    zero_lt_one, a.upper_eta, a.upper_moment, a.upper_attainment.1, ?_⟩
  rw [a.upper_attainment.2]
  have hx := a.pos
  have hs := a.params.Stepos
  positivity

theorem for_stefan {S : ℝ} (hS : 0 < S) : ∃ b : Profile, b.params.Ste = S := by
  obtain ⟨y,hy⟩ := neumann_exists hS
  let b : Profile := ⟨y,hy.1⟩
  refine ⟨b, ?_⟩
  have he := b.neumann.2.symm.trans hy.2
  exact (div_left_inj₀ (Real.sqrt_pos.mpr Real.pi_pos).ne').mp he


/-- Before breakthrough the insulating wall stays at melting temperature. -/
theorem cold_prefix {t : ℝ} (ht : t ≤ 1) :
    ∀ᵐ q ∂a.flow.face t, a.flow.traceT a.params.H q = 0 :=
  (Measure.quasiMeasurePreserving_fst.ae (ae_seg t)).mono fun _ h => a.cold_top (h.2.trans ht)

/-- The moment part of the breakthrough estimate is an equality. -/
theorem first_moment {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    a.flow.moment a.params t id = a.params.k * a.params.A * a.params.D * t := by
  have h := bottom_balance a.weak a.gaussGreen ht
  have hw : a.flow.work a.params t = 0 := by simp [Flow.work, flow]
  have he : a.flow.heat a.params t a.params.H = t * a.params.A * a.params.D := by
    unfold Flow.heat
    rw [integral_congr_ae (g := fun _ => a.params.D)
      ((a.cold_prefix ht.2).mono fun _ hc => by rw [hc,sub_zero]),
      integral_const, volume_face a.weak ht.1, smul_eq_mul]
  rw [hw, he, mul_zero] at h
  exact (sub_eq_zero.mp h.symm).trans (by ring)

theorem ra_bound : a.params.Ra ≤ 2 * a.params.Ste := by
  have hd : a.D ≤ 1 := by
    have hh : (∫ y in (0 : ℝ)..1, a.g y) ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
      intervalIntegral.integral_mono_on zero_le_one (a.g_cont.intervalIntegrable _ _)
        intervalIntegrable_const (fun y _ => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
    simpa [D,U] using hh
  have he : a.params.Ra = a.D * (4 * a.x ^ 2) := by
    simp [Params.Ra, Params.α, Params.ν, params, k, div_eq_mul_inv]
  rw [he]
  exact (mul_le_of_le_one_left (by positivity : 0 ≤ 4 * a.x ^ 2) hd).trans
    (by linarith [a.neumann.bounds.1])

/-- Both the actual rate and the bound converge to one on these solutions.
Here K and eta vanish identically, while Ra is positive and tends to zero. -/
theorem saturation {ι : Type*} {l : Filter ι} {b : ι → Profile}
    (hs : Tendsto (fun i => (b i).params.Ste) l (𝓝 0)) :
    Tendsto (fun i => (b i).params.Ra) l (𝓝 0) ∧
    Tendsto (fun i => (b i).flow.Nu (b i).params) l (𝓝 1) ∧
    Tendsto (fun i => ceiling (b i).params.Ra (b i).params.Ste
      ((b i).flow.eta (b i).params) (b i).params.calK) l (𝓝 1) := by
  have hr : Tendsto (fun i => (b i).params.Ra) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hs.const_mul 2 : Tendsto (fun i => 2 * (b i).params.Ste) l (𝓝 0))
      (fun i => (b i).params.Ra_nonneg) (fun i => (b i).ra_bound)
  refine ⟨hr, neumann_saturation (root := fun i => (b i).x) hs ?_, conduction_limit hr hs ?_ ?_⟩
  · exact Eventually.of_forall fun i => ⟨(b i).neumann,(b i).front,1,(b i).hits⟩
  · simp only [eta_zero]
    exact tendsto_const_nhds
  · simp [Params.calK,params]
    exact tendsto_const_nhds

end Profile

/-- For every positive Stefan number, the same material parameters work
for the two wall choices, with separate quiescent flows on a unit cube.
Both reach complete melt, so the finite-time clauses of Theorem 1 apply. -/
theorem rb_joint_witness {S : ℝ} (hS : 0 < S) :
    ∃ (p : Params) (F G : Flow Plane) (x : ℝ),
      p.Ste = S ∧ 0 < p.Ra ∧ p.K = 0 ∧ p.T = 1 ∧
      F.area = (seg 1).prod (seg 1) ∧ G.area = F.area ∧
      F.speed = 0 ∧ G.speed = 0 ∧
      (∀ q, 0 < F.θ q → F.χ q = 1) ∧ (∀ q, 0 < G.θ q → G.χ q = 1) ∧
      F.eta p = 0 ∧ G.eta p = 0 ∧ G.muTop p = 0 ∧
      Weak p F .bottom ∧ TimeTrace p F ∧ GaussGreen p F ∧ Incomp p F ∧
      Weak p G .top ∧ TimeTrace p G ∧ GaussGreen p G ∧
      Neumann S x ∧ NeumannFront p F x ∧ NeumannFront p G x ∧
      F.meltTime p = some 1 ∧ G.meltTime p = some 1 ∧
      F.Nu p = 2 * x ^ 2 / S ∧ G.Nu p = 2 * x ^ 2 / S ∧
      BottomConclusions p F ∧ TopConclusions p G := by
  obtain ⟨a,ha⟩ := Profile.for_stefan hS
  subst S
  exact ⟨a.params, a.flow, a.upper, a.x, rfl, a.params.Ra_pos_iff.mpr zero_lt_one,
    rfl, rfl, rfl, rfl, rfl, rfl, fun q => a.graph q.1 q.2.2,
    fun q => a.graph q.1 (1 - q.2.2), a.eta_zero, a.upper_eta, a.upper_moment,
    a.weak, a.canonical, a.gaussGreen, a.incompressible, a.upper_weak,
    a.upper_canonical, a.upper_gauss, a.neumann, a.front, a.upper_front,
    a.attainment.1, a.upper_attainment.1, a.attainment.2, a.upper_attainment.2,
    a.bottom, a.top⟩

/-- A sequence of actual solutions saturates the conduction ceiling.
The Stefan numbers are 1/(n+1), and every hit occurs at time one. -/
theorem rb_sharpness :
    ∃ b : ℕ → Profile,
      (∀ n, (b n).params.Ste = 1 / ((n : ℝ) + 1) ∧
        Weak (b n).params (b n).flow .bottom ∧
        (b n).flow.meltTime (b n).params = some 1) ∧
      Tendsto (fun n => (b n).params.Ste) atTop (𝓝 0) ∧
      Tendsto (fun n => (b n).params.Ra) atTop (𝓝 0) ∧
      Tendsto (fun n => (b n).flow.Nu (b n).params) atTop (𝓝 1) ∧
      Tendsto (fun n => ceiling (b n).params.Ra (b n).params.Ste
        ((b n).flow.eta (b n).params) (b n).params.calK) atTop (𝓝 1) := by
  choose b hb using fun n : ℕ =>
    Profile.for_stefan (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
  have hs : Tendsto (fun n => (b n).params.Ste) atTop (𝓝 0) := by
    simp_rw [hb]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨b, fun n => ⟨hb n, (b n).weak, (b n).attainment.1⟩, hs, Profile.saturation hs⟩

end Melting.ExampleRB
