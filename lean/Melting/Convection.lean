-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Convection

/-! # Theorem thm:rb_stefan

The cross-section X is an arbitrary finite area space. In particular a torus
with periodic horizontal data and a bounded cross-section with impermeable
sides have identical conclusions once their slice flux and vertical-gradient
facts are supplied. TimeTrace is only weak continuity against indicator functions.

See the definitions below for the interface, rb_endpoints
and rb_slice for Step 1, rb_visc_all through rb_top_time for Step 2,
rb_bl, wirtinger, boundary_factor, boundary_maximum and rb_tmelt for Step 3,
and rb_topheat, rb_top_nu and rb_top_nu_rest for Step 4.

The parameter limits are conduction_limit and rayleigh_limit. For the
classical 1D family, neumann_exists, neumann_unique, neumann_limit,
neumann_attainment and neumann_saturation separate the scalar analysis
from the moving-front input. See InitialExample.eta_lt_one_insufficient
for an explicit initial-data example.
-/

section Definitions

/-! Physical parameters. Write b for g β and D for ΔT. -/
namespace Params
variable (p : Params)
def Fo (t : ℝ) := p.α * t / p.H ^ 2
end Params

def boundaryQuadratic (η B x : ℝ) := 2 * (1 - η) * x - (1 + 2 * B) * x ^ 2

def optimal (η B : ℝ) := (1 - η) / (1 + 2 * B)


variable {X : Type*} [MeasurableSpace X]

namespace Flow
variable (F : Flow X)
end Flow

def ramp (d z : ℝ) := min (z / d) 1
def slope (d : ℝ) := (Iic d).indicator (fun _ => 1 / d)

/-- Hardy–Littlewood–Pólya, Theorem 256 (outside theorem 2), squared form. -/
def Wirtinger : Prop := ∀ (d : ℝ), 0 < d → ∀ f g : ℝ → ℝ,
  Primitive d f g → f 0 = 0 → Integrable g (seg d) →
  Integrable (fun z => g z ^ 2) (seg d) →
  (∫ z, f z ^ 2 ∂seg d) ≤ (2 * d / Real.pi) ^ 2 * ∫ z, g z ^ 2 ∂seg d

/-! An explicit initial profile for the warning following eq:rb_topheat.
The lower three eighths of a unit-height slab are fully melted and hot.
The example concerns initial data only. It makes no existence assertion. -/
namespace InitialExample

def params : Params where
  ρ := 1
  cp := 1
  L := 1
  k := 1
  μ := 1
  A := 1
  H := 1
  D := 1
  T := 1
  b := 1
  K := 0
  ρpos := by norm_num
  cppos := by norm_num
  Lpos := by norm_num
  kpos := by norm_num
  μpos := by norm_num
  Apos := by norm_num
  Hpos := by norm_num
  Dpos := by norm_num
  Tpos := by norm_num
  bnn := by norm_num
  Knn := by norm_num

def layer (z : ℝ) := if z ≤ 3 / 8 then (1 : ℝ) else 0

/-- A unit area represented by a single point suffices for horizontal averages. -/
def data : Flow Unit where
  area := Measure.dirac ()
  finite := inferInstance
  θ := fun q => layer q.2.2
  χ := fun q => layer q.2.2
  u := 0
  speed := 0
  θgrad := 0
  ugrad := 0
  θz := 0
  uz := 0

end InitialExample

end Definitions

section Statements

/-! The main propositions, organized by the driven face. The time-integrated trace
deficit is Flow.heat. The incoming heat flux multiplies it by the conductivity. -/
variable {X : Type*} [MeasurableSpace X]

end Statements

/-! ## Proofs -/

section Measure

variable {X : Type*} [MeasurableSpace X] {p : Params} {F : Flow X}
  {wall : Wall} {t d : ℝ}

theorem Params.ELpos (p : Params) : 0 < p.EL :=
  mul_pos (mul_pos (mul_pos p.ρpos p.Lpos) p.Apos) p.Hpos

theorem Params.Stepos (p : Params) : 0 < p.Ste := div_pos (mul_pos p.cppos p.Dpos) p.Lpos

theorem Params.Bnn (p : Params) : 0 ≤ p.B := by unfold Params.B factor; positivity

theorem seg_mono {a b : ℝ} (h : a ≤ b) : seg a ≤ seg b :=
  Measure.restrict_mono (Ioc_subset_Ioc_right h) le_rfl

theorem cyl_mono (F : Flow X) {T H : ℝ} (ht : t ≤ T) (hd : d ≤ H) :
    F.cyl t d ≤ F.cyl T H :=
  Measure.prod_mono (seg_mono ht) (Measure.prod_mono le_rfl (seg_mono hd))

theorem ae_seg (a : ℝ) : ∀ᵐ z ∂seg a, z ∈ Icc 0 a :=
  (ae_restrict_mem measurableSet_Ioc).mono fun _ h => Ioc_subset_Icc_self h

theorem ae_height (F : Flow X) (H : ℝ) :
    ∀ᵐ x ∂F.space H, x.2 ∈ Icc 0 H :=
  Measure.quasiMeasurePreserving_snd.ae (ae_seg H)

theorem seg_real (h : 0 ≤ t) : (seg t).real univ = t := by
  simp [seg, measureReal_def, Real.volume_Ioc, h]

theorem volume_slab (W : Weak p F wall) : (F.space p.H).real univ = p.A * p.H := by
  simpa [integral_const, W.area, seg_real p.Hpos.le] using
    (integral_fun_snd (μ := F.area) (ν := seg p.H) (fun _ => (1 : ℝ)))

theorem volume_face (W : Weak p F wall) (ht : 0 ≤ t) : (F.face t).real univ = t * p.A := by
  simpa [integral_const, W.area, seg_real ht] using
    (integral_fun_snd (μ := seg t) (ν := F.area) (fun _ => (1 : ℝ)))

theorem integral_height (W : Weak p F wall) (f : ℝ → ℝ) :
    (∫ x, f x.2 ∂F.space p.H) = p.A * ∫ z in (0 : ℝ)..p.H, f z := by
  rw [intervalIntegral.integral_of_le p.Hpos.le, integral_fun_snd, W.area, smul_eq_mul]

theorem integral_z (W : Weak p F wall) :
    (∫ x, x.2 ∂F.space p.H) = p.A * (p.H ^ 2 / 2) := by
  simpa [integral_id] using integral_height W (fun z => z)

theorem integral_top (W : Weak p F wall) :
    (∫ x, p.H - x.2 ∂F.space p.H) = p.A * (p.H ^ 2 / 2) := by
  rw [integral_height W (fun z => p.H - z), intervalIntegral.integral_sub
    intervalIntegrable_const ((show Continuous (fun z : ℝ => z) from continuous_id).intervalIntegrable _ _),
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem ramp_range (hd : 0 < d) {z : ℝ} (hz : 0 ≤ z) : ramp d z ∈ Icc 0 1 :=
  ⟨le_min (div_nonneg hz hd.le) zero_le_one, min_le_right _ _⟩

theorem ramp_integral (W : Weak p F wall) (hd : d ∈ Ioc 0 p.H) :
    (∫ x, ramp d x.2 ∂F.space p.H) = p.A * (p.H - d / 2) := by
  have hc : Continuous (ramp d) := by unfold ramp; fun_prop
  have h₁ : EqOn (ramp d) (fun z => z / d) (uIcc 0 d) := by
    rw [uIcc_of_le hd.1.le]
    exact fun _ hz => min_eq_left ((div_le_one hd.1).mpr hz.2)
  have h₂ : EqOn (ramp d) (fun _ => 1) (uIcc d p.H) := by
    rw [uIcc_of_le hd.2]
    exact fun _ hz => min_eq_right ((one_le_div hd.1).mpr hz.1)
  rw [integral_height W (ramp d), ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 d) (hc.intervalIntegrable d p.H),
    intervalIntegral.integral_congr h₁, intervalIntegral.integral_congr h₂,
    intervalIntegral.integral_div, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  have := hd.1
  field_simp
  ring

theorem vertical_z (H : ℝ) : Vertical H id (fun _ => 1) := by
  refine ⟨fun z _ => ?_, measurable_const, 1, fun _ => by simp⟩
  simp

theorem vertical_top (H : ℝ) : Vertical H (fun z => H - z) (fun _ => -1) := by
  refine ⟨fun z _ => ?_, measurable_const, 1, fun _ => by simp⟩
  simp

theorem vertical_ramp (H : ℝ) (hd : 0 < d) : Vertical H (ramp d) (slope d) := by
  refine ⟨?_, measurable_const.indicator measurableSet_Iic, |1 / d|, ?_⟩
  · intro z hz
    have hr : ramp d 0 = 0 := by simp [ramp]
    rw [hr, sub_zero]
    rcases le_total d z with h | h
    · change ramp d z = ∫ r in (0 : ℝ)..z, {x | x ≤ d}.indicator (fun _ => 1 / d) r
      rw [intervalIntegral.integral_indicator (show d ∈ Icc 0 z from ⟨hd.le, h⟩),
          intervalIntegral.integral_const, smul_eq_mul, sub_zero,
          show ramp d z = 1 from min_eq_right ((one_le_div hd).mpr h)]
      field_simp
    · have he : EqOn (slope d) (fun _ => 1 / d) (uIcc 0 z) := by
        rw [uIcc_of_le hz.1]
        exact fun _ hr => indicator_of_mem (mem_Iic.mpr (hr.2.trans h)) _
      rw [intervalIntegral.integral_congr he, intervalIntegral.integral_const,
          smul_eq_mul, sub_zero, show ramp d z = z / d from min_eq_left ((div_le_one hd).mpr h)]
      ring
  · intro z
    by_cases h : z ≤ d <;> simp [slope, h]

theorem slope_integral (F : Flow X) {H : ℝ} (hd : d ≤ H) (f : Field X) (t : ℝ) :
    (∫ q, f q * slope d q.2.2 ∂F.cyl t H) = (∫ q, f q ∂F.cyl t d) / d := by
  let S : Set (ℝ × Point X) := univ ×ˢ (univ ×ˢ Iic d)
  have hs : MeasurableSet S := MeasurableSet.prod .univ (MeasurableSet.prod .univ measurableSet_Iic)
  have he : (F.cyl t H).restrict S = F.cyl t d := by
    unfold S Flow.cyl Flow.space seg
    rw [← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ,
        Measure.restrict_univ, Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioc_of_le hd]
  have heq : (fun q => f q * slope d q.2.2) = S.indicator (fun q => f q / d) := by
    ext q
    by_cases h : q.2.2 ≤ d <;> simp [S, slope, indicator, h, div_eq_mul_inv]
  rw [heq, integral_indicator hs, he, integral_div]

theorem cum_continuous {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    [IsFiniteMeasure μ] {f : ℝ × Y → ℝ} {T : ℝ} (hT : 0 < T)
    (hf : Integrable f ((seg T).prod μ)) :
    ContinuousOn (fun t => ∫ q, f q ∂(seg t).prod μ) (Icc 0 T) := by
  have hi : IntervalIntegrable (fun s => ∫ x, f (s,x) ∂μ) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hf.integral_prod_left
  have hc := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  rw [uIcc_of_le hT.le] at hc
  refine hc.congr fun t ht => ?_
  dsimp only
  rw [integral_prod _ (hf.mono_measure (Measure.prod_mono (seg_mono ht.2) le_rfl)),
    intervalIntegral.integral_of_le ht.1]

theorem extend_le {f g : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (h : ∀ᵐ s ∂seg T, f s ≤ g s) : ∀ t ∈ Icc 0 T, f t ≤ g t := by
  have he : (fun s => min (f s) (g s)) =ᵐ[seg T] f := h.mono fun _ => min_eq_left
  unfold seg at he
  rw [restrict_Ioc_eq_restrict_Icc] at he
  intro t ht
  exact min_eq_left_iff.mp (Measure.eqOn_Icc_of_ae_eq volume hT.ne he (hf.inf hg) hf ht)

namespace Weak

theorem phases (W : Weak p F wall) :
    ∀ᵐ s ∂seg p.T, ∀ᵐ x ∂F.space p.H, F.θ (s,x) ∈ Icc 0 p.D ∧ F.χ (s,x) ∈ Icc 0 1 :=
  Measure.ae_ae_of_ae_prod W.bulk

theorem u_int (W : Weak p F wall) : Integrable F.u (F.cyl p.T p.H) :=
  W.uL2.integrable (by norm_num)

theorem uz_int (W : Weak p F wall) : Integrable F.uz (F.cyl p.T p.H) :=
  W.uzL2.integrable (by norm_num)

theorem θz_int (W : Weak p F wall) : Integrable F.θz (F.cyl p.T p.H) :=
  W.θzL2.integrable (by norm_num)

theorem work_int (W : Weak p F wall) :
    Integrable (fun q => F.θ q * F.u q) (F.cyl p.T p.H) :=
  W.θL2.integrable_mul W.uL2

theorem shift_sq (W : Weak p F wall) :
    Integrable (fun q => (F.θ q - p.D) ^ 2) (F.cyl p.T p.H) :=
  (W.θL2.sub (memLp_const p.D)).integrable_sq

/-- The temperature bounds hold at each fixed height including either endpoint.
First extend on good vertical lines, then remove the dependence on representatives. -/
theorem face_bounds (W : Weak p F wall) (z : ℝ) (hz : z ∈ Icc 0 p.H) :
    ∀ᵐ q ∂F.face p.T, F.traceT z q ∈ Icc 0 p.D := by
  have hm := W.face_meas z hz
  have good : ∀ᵐ s ∂seg p.T, ∀ᵐ x ∂F.area, F.θ (s,x,z) ∈ Icc 0 p.D := by
    filter_upwards [W.fibreθ, W.phases, W.θz_int.prod_right_ae] with s hs ha hi
    filter_upwards [hs, Measure.ae_ae_of_ae_prod ha, hi.prod_right_ae] with x hx ht hgi
    have hgi' : IntervalIntegrable (fun r => F.θz (s,x,r)) volume 0 p.H :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le p.Hpos.le).mpr hgi
    have hc := intervalIntegral.continuousOn_primitive_interval' hgi' left_mem_uIcc
    rw [uIcc_of_le p.Hpos.le] at hc
    have hv : ContinuousOn (fun r => F.θ (s,x,r)) (Icc 0 p.H) := by
      refine (hc.add (continuousOn_const (c := F.θ (s,x,0)))).congr fun r hr => ?_
      exact sub_eq_iff_eq_add.mp (hx.1 r hr)
    exact ⟨extend_le p.Hpos continuousOn_const hv (ht.mono fun _ h => h.1.1) z hz,
      extend_le p.Hpos hv continuousOn_const (ht.mono fun _ h => h.1.2) z hz⟩
  have hmk : ∀ᵐ q ∂F.face p.T, hm.mk (F.traceT z) q ∈ Icc 0 p.D := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage hm.measurable_mk)).mpr
    filter_upwards [good, Measure.ae_ae_of_ae_prod hm.ae_eq_mk] with s hs he
    filter_upwards [hs, he] with x hx heq
    rw [← heq]
    exact hx
  filter_upwards [hmk, hm.ae_eq_mk] with q hq he
  exact he.symm ▸ hq

theorem face_int (W : Weak p F wall) (z : ℝ) (hz : z ∈ Icc 0 p.H) :
    Integrable (F.traceT z) (F.face p.T) := by
  refine (integrable_const p.D).mono' (W.face_meas z hz) ?_
  filter_upwards [W.face_bounds z hz] with q hq
  simpa only [Real.norm_eq_abs, abs_of_nonneg hq.1] using hq.2

end Weak

end Measure

section Energy

variable {X : Type*} [MeasurableSpace X] {p : Params} {F : Flow X}
  {wall : Wall} {t : ℝ}

theorem Params.start (p : Params) : (0 : ℝ) ∈ Icc 0 p.T := ⟨le_rfl, p.Tpos.le⟩

theorem enthalpy_bounds (p : Params) {θ χ : ℝ} (hθ : θ ∈ Icc 0 p.D) (hχ : χ ∈ Icc 0 1) :
    0 ≤ p.enthalpy θ χ ∧ p.enthalpy θ χ ≤ p.ρ * p.L + p.ρ * p.cp * p.D := by
  have a := mul_pos p.ρpos p.cppos
  have b := mul_pos p.ρpos p.Lpos
  exact ⟨add_nonneg (mul_nonneg a.le hθ.1) (mul_nonneg b.le hχ.1), by
    unfold Params.enthalpy
    linarith only [mul_le_mul_of_nonneg_left hθ.2 a.le, mul_le_mul_of_nonneg_left hχ.2 b.le]⟩

theorem potential_bounds (p : Params) {θ χ : ℝ} (hθ : θ ∈ Icc 0 p.D) (hχ : χ ∈ Icc 0 1) :
    0 ≤ p.potential θ χ ∧ p.potential θ χ ≤ p.D * p.ρ * p.L + p.ρ * p.cp * p.D ^ 2 / 2 := by
  have a := mul_pos p.ρpos p.cppos
  have b := mul_pos (mul_pos p.Dpos p.ρpos) p.Lpos
  constructor
  · exact add_nonneg (mul_nonneg b.le hχ.1)
      (mul_nonneg (mul_nonneg a.le hθ.1) (by linarith [hθ.1, hθ.2]))
  · unfold Params.potential
    linarith only [mul_le_mul_of_nonneg_left hχ.2 b.le, mul_nonneg a.le (sq_nonneg (p.D - θ))]

theorem potential_eq (p : Params) (θ χ : ℝ) :
    p.potential θ χ = p.D * p.enthalpy θ χ - p.ρ * p.cp / 2 * θ ^ 2 := by
  unfold Params.potential Params.enthalpy
  ring

theorem Weak.potential_int (W : Weak p F wall) :
    ∀ᵐ s ∂seg p.T, Integrable (fun x => F.Ψ p (s,x) - F.Ψ p (0,x)) (F.space p.H) := by
  filter_upwards [W.θL2.integrable_sq.prod_right_ae, ae_seg p.T] with s hi hs
  simp only [Flow.Ψ, potential_eq]
  exact (((W.section_h s hs).const_mul p.D).sub (hi.const_mul _)).sub
    (((W.section_h 0 p.start).const_mul p.D).sub (W.initialL2.integrable_sq.const_mul _))

theorem TimeTrace.closed (C : TimeTrace p F) (W : Weak p F wall) :
    IsClosed (F.melt p) := by
  let E (s : Set (Point X)) := {t ∈ Icc 0 p.T |
    (∫ _ in s, p.ρ * p.L ∂F.space p.H) ≤ ∫ x in s, F.h p (t,x) ∂F.space p.H}
  have eq : F.melt p = Icc 0 p.T ∩ ⋂ s, ⋂ (_ : MeasurableSet s), E s := by
    ext t
    simp only [Flow.melt, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    refine ⟨fun h => ⟨h.1, fun s _ => ⟨h.1, ?_⟩⟩, fun h => ⟨h.1, ?_⟩⟩
    · exact integral_mono_ae (integrable_const _) (W.section_h t h.1).integrableOn
        (ae_restrict_of_ae h.2)
    · exact ae_le_of_forall_setIntegral_le (integrable_const (p.ρ * p.L)) (W.section_h t h.1)
        (fun s hs _ => (h.2 s hs).2)
  rw [eq]
  exact isClosed_Icc.inter (isClosed_iInter fun s => isClosed_iInter fun hs =>
    isClosed_Icc.isClosed_le continuousOn_const (C s hs))

theorem TimeTrace.bounds (C : TimeTrace p F) (W : Weak p F wall) (ht : t ∈ Icc 0 p.T) :
    ∀ᵐ x ∂F.space p.H, 0 ≤ F.h p (t,x) ∧ F.h p (t,x) ≤ p.ρ * p.L + p.ρ * p.cp * p.D := by
  have ha : ∀ᵐ s ∂seg p.T, ∀ᵐ x ∂F.space p.H,
      0 ≤ F.h p (s,x) ∧ F.h p (s,x) ≤ p.ρ * p.L + p.ρ * p.cp * p.D :=
    W.phases.mono fun _ h => h.mono fun _ hx => enthalpy_bounds p hx.1 hx.2
  refine Filter.Eventually.and ?_ ?_
  · refine ae_le_of_forall_setIntegral_le (integrable_const 0) (W.section_h t ht) ?_
    intro s hs _
    refine extend_le p.Tpos continuousOn_const (C s hs) ?_ t ht
    filter_upwards [ha, ae_seg p.T] with r hr hrt
    exact integral_mono_ae (integrable_const _) (W.section_h r hrt).integrableOn
      (ae_restrict_of_ae (hr.mono fun _ h => h.1))
  · refine ae_le_of_forall_setIntegral_le (W.section_h t ht) (integrable_const _) ?_
    intro s hs _
    refine extend_le p.Tpos (C s hs) continuousOn_const ?_ t ht
    filter_upwards [ha, ae_seg p.T] with r hr hrt
    exact integral_mono_ae (W.section_h r hrt).integrableOn (integrable_const _)
      (ae_restrict_of_ae (hr.mono fun _ h => h.2))

theorem initial_nonneg (W : Weak p F wall) : ∀ᵐ x ∂F.space p.H, 0 ≤ F.h p (0,x) :=
  W.initial.mono fun _ h => (enthalpy_bounds p h.1 h.2).1

theorem eta_nonneg (W : Weak p F wall) : 0 ≤ F.eta p :=
  div_nonneg (integral_nonneg_of_ae (initial_nonneg W)) p.ELpos.le

theorem initial_eq (p : Params) (F : Flow X) : F.initial p = F.eta p * p.EL :=
  (div_mul_cancel₀ _ p.ELpos.ne').symm

theorem melt_pos (W : Weak p F wall) (ht : t ∈ F.melt p) : 0 < t := by
  refine ht.1.1.lt_of_ne ?_
  rintro rfl
  have hi : p.EL ≤ F.initial p := by
    calc
      _ = ∫ _ : Point X, p.ρ * p.L ∂F.space p.H := by
        rw [integral_const, smul_eq_mul, volume_slab W]
        unfold Params.EL
        ring
      _ ≤ _ := integral_mono_ae (integrable_const _) (W.section_h 0 p.start) ht.2
  exact (not_lt.mpr hi) ((div_lt_one p.ELpos).mp W.seed)

theorem meltTime_spec (C : TimeTrace p F) (W : Weak p F wall) :
    (F.meltTime p = none ∧ F.melt p = ∅ ∧ F.Nu p = 0) ∨
    ∃ t ∈ Ioc 0 p.T, F.meltTime p = some t ∧ IsLeast (F.melt p) t ∧ F.Nu p = p.rate t := by
  classical
  by_cases h : (F.melt p).Nonempty
  · have hb : BddBelow (F.melt p) := ⟨0, fun _ ht => ht.1.1⟩
    have he := (C.closed W).csInf_mem h hb
    have hh : F.meltTime p = some (sInf (F.melt p)) := by simp [Flow.meltTime, h]
    exact Or.inr ⟨_, ⟨melt_pos W he, he.1.2⟩, hh, ⟨he, fun _ ht => csInf_le hb ht⟩,
      by simp [Flow.Nu, hh]⟩
  · left
    have hh : F.meltTime p = none := by simp [Flow.meltTime, h]
    exact ⟨hh, not_nonempty_iff_eq_empty.mp h, by simp [Flow.Nu, hh]⟩

theorem Nu_le (C : TimeTrace p F) (W : Weak p F wall) {M : ℝ} (hn : 0 ≤ M)
    (h : ∀ r ∈ F.melt p, p.rate r ≤ M) : F.Nu p ≤ M := by
  rcases meltTime_spec C W with ⟨_, _, he⟩ | ⟨r, _, _, hr, he⟩
  · exact he.trans_le hn
  · exact he.trans_le (h r hr.1)

theorem kin_nonneg (p : Params) (F : Flow X) (t : ℝ) : 0 ≤ F.kin p t :=
  mul_nonneg (div_nonneg p.ρpos.le (by norm_num)) (integral_nonneg fun _ => sq_nonneg _)

theorem visc_nonneg (p : Params) (F : Flow X) (t : ℝ) : 0 ≤ F.visc p t :=
  mul_nonneg p.μpos.le (integral_nonneg fun _ => sq_nonneg _)

/-- Both inequalities in eq:rb_endpoints, including the final time. -/
theorem rb_endpoints (W : Weak p F wall) (ht : t ∈ Icc 0 p.T) :
    F.diss p t ≤ p.D * p.EL * (1 + p.Ste / 2) ∧
    F.visc p t ≤ p.K + p.ρ * p.b * F.work p t := by
  constructor
  · refine extend_le (f := F.diss p) p.Tpos
      (continuousOn_const.mul (cum_continuous p.Tpos W.θgradL2.integrable_sq)) continuousOn_const ?_ t ht
    filter_upwards [W.energy, W.potential_int, W.phases] with r hr hi hp
    refine hr.trans ?_
    calc
      _ ≤ ∫ _ : Point X, p.D * p.ρ * p.L + p.ρ * p.cp * p.D ^ 2 / 2 ∂F.space p.H := by
        apply integral_mono_ae hi (integrable_const _)
        filter_upwards [hp, W.initial] with x hx h0
        exact (sub_le_self _ (potential_bounds p h0.1 h0.2).1).trans
          (potential_bounds p hx.1 hx.2).2
      _ = _ := by
        rw [integral_const, smul_eq_mul, volume_slab W]
        unfold Params.EL Params.Ste
        have := p.Lpos
        field_simp
  · refine extend_le (f := F.visc p) (g := fun s => p.K + p.ρ * p.b * F.work p s) p.Tpos
      (continuousOn_const.mul (cum_continuous p.Tpos W.ugradL2.integrable_sq))
      (continuousOn_const.add (continuousOn_const.mul (cum_continuous p.Tpos W.work_int))) ?_ t ht
    exact W.leray.mono fun s h => (le_add_of_nonneg_left (kin_nonneg p F s)).trans h

end Energy

section Weak

variable {X : Type*} [MeasurableSpace X] {p : Params} {F : Flow X}
  {wall : Wall} {t d : ℝ}

theorem weight_int {v w : ℝ → ℝ} (hw : Vertical p.H v w) {f : Field X}
    (hi : Integrable f (F.cyl t p.H)) :
    Integrable (fun q => f q * w q.2.2) (F.cyl t p.H) := by
  obtain ⟨C,hC⟩ := hw.2.2
  refine hi.mul_bdd (c := C)
    (hw.2.1.comp (measurable_snd.comp measurable_snd)).aestronglyMeasurable ?_
  exact ae_of_all _ fun q => by simpa using hC q.2.2

theorem weighted_flux (W : Weak p F wall) (G : GaussGreen p F) (ht : t ∈ Icc 0 p.T)
    {v w : ℝ → ℝ} (hw : Vertical p.H v w) :
    (∫ q, F.u q * w q.2.2 ∂F.cyl t p.H) = 0 := by
  have hi := weight_int hw (W.u_int.mono_measure (cyl_mono F ht.2 le_rfl))
  rw [integral_prod _ hi]
  refine (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans (integral_zero _ _)
  filter_upwards [ae_mono (seg_mono ht.2) G, hi.prod_right_ae] with s hs hsi
  rw [integral_prod_symm _ hsi]
  refine (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans (integral_zero _ _)
  filter_upwards [hs] with z hz
  rw [integral_mul_const, hz, zero_mul]

/-- Equality eq:rb_slice integrated in time, before specializing the test. -/
theorem rb_slice (W : Weak p F wall) (G : GaussGreen p F) (ht : t ∈ Icc 0 p.T)
    {v w : ℝ → ℝ} (hw : Vertical p.H v w) :
    (∫ q, F.h p q * F.u q * w q.2.2 ∂F.cyl t p.H) =
      p.ρ * p.cp * ∫ q, F.θ q * F.u q * w q.2.2 ∂F.cyl t p.H := by
  have hm := cyl_mono F ht.2 (le_refl p.H)
  have he : (fun q => F.h p q * F.u q * w q.2.2) =ᵐ[F.cyl t p.H]
      fun q => p.ρ * p.cp * (F.θ q * F.u q * w q.2.2) + p.ρ * p.L * (F.u q * w q.2.2) := by
    filter_upwards [ae_mono hm W.noSeep, ae_mono hm (W.bulk.mono fun _ h => h.2.2)] with q hq hχ
    unfold Flow.h Params.enthalpy
    rcases hχ.eq_or_lt with h | h
    · rw [h]
      ring
    · simp [hq h]
  rw [integral_congr_ae he,
    integral_add ((weight_int hw (W.work_int.mono_measure hm)).const_mul _)
      ((weight_int hw (W.u_int.mono_measure hm)).const_mul _),
    integral_const_mul, integral_const_mul, weighted_flux W G ht hw, mul_zero, add_zero]

theorem heat_int (W : Weak p F wall) (ht : t ∈ Icc 0 p.T) (hd : d ∈ Icc 0 p.H) :
    Integrable (fun q => p.D - F.traceT d q) (F.face t) :=
  (integrable_const _).sub ((W.face_int d hd).mono_measure (Measure.prod_mono (seg_mono ht.2) le_rfl))

theorem heat_range (W : Weak p F wall) (ht : t ∈ Icc 0 p.T) (hd : d ∈ Icc 0 p.H) :
    F.heat p t d ∈ Icc 0 (p.A * p.D * t) := by
  have ha : ∀ᵐ q ∂F.face t, F.traceT d q ∈ Icc 0 p.D := ae_mono (show F.face t ≤ F.face p.T from Measure.prod_mono (seg_mono ht.2) le_rfl)
    (W.face_bounds d hd)
  constructor
  · exact integral_nonneg_of_ae (ha.mono fun _ h => sub_nonneg.mpr h.2)
  · calc
      _ ≤ ∫ _ : ℝ × X, p.D ∂F.face t :=
        integral_mono_ae (heat_int W ht hd) (integrable_const _)
          (ha.mono fun _ h => sub_le_self _ h.1)
      _ = _ := by rw [integral_const, volume_face W ht.1, smul_eq_mul]; ring

theorem heat_driven (W : Weak p F wall) (ht : t ∈ Icc 0 p.T) :
    F.heat p t (drive wall p.H) = 0 := by
  have hd : drive wall p.H ∈ Icc 0 p.H := by
    cases wall <;> simp [drive, p.Hpos.le]
  unfold Flow.heat
  rw [integral_prod _ (heat_int W ht hd)]
  calc
    _ = ∫ _ : ℝ, (0 : ℝ) ∂seg t := by
      refine integral_congr_ae ?_
      filter_upwards [ae_mono (seg_mono ht.2) W.fibreθ] with s hs
      refine (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans (integral_zero _ _)
      exact hs.mono fun x hx => sub_eq_zero.mpr hx.2.symm
    _ = 0 := integral_zero _ _

/-- Fundamental theorem on the vertical fibres followed by Fubini. -/
theorem fibre_flux (W : Weak p F wall) (ht : t ∈ Icc 0 p.T) (hd : d ∈ Icc 0 p.H) :
    (∫ q, F.θz q ∂F.cyl t d) = F.heat p t 0 - F.heat p t d := by
  have hi := W.θz_int.mono_measure (cyl_mono F ht.2 hd.2)
  have hj : Integrable (fun q => p.D - F.traceT 0 q - (p.D - F.traceT d q)) (F.face t) :=
    (heat_int W ht ⟨le_rfl, p.Hpos.le⟩).sub (heat_int W ht hd)
  unfold Flow.heat
  rw [← integral_sub (heat_int W ht ⟨le_rfl, p.Hpos.le⟩) (heat_int W ht hd),
    integral_prod _ hi, integral_prod _ hj]
  refine integral_congr_ae ?_
  filter_upwards [ae_mono (seg_mono ht.2) W.fibreθ, hi.prod_right_ae] with s hs hsi
  rw [integral_prod _ hsi]
  refine integral_congr_ae ?_
  filter_upwards [hs] with x hx
  have he := hx.1 d hd
  rw [intervalIntegral.integral_of_le hd.1] at he
  unfold Flow.traceT
  dsimp only at he ⊢
  exact he.symm.trans (by ring)

theorem bottom_balance (W : Weak p F .bottom) (G : GaussGreen p F) (ht : t ∈ Icc 0 p.T) :
    p.ρ * p.cp * F.work p t = F.moment p t id - p.k * F.heat p t p.H := by
  have h := W.balance t ht _ _ (vertical_z p.H) rfl
  rw [rb_slice W G ht (vertical_z p.H)] at h
  simp only [mul_one, fibre_flux W ht (show p.H ∈ Icc 0 p.H from ⟨p.Hpos.le, le_rfl⟩),
    show F.heat p t 0 = 0 from heat_driven W ht] at h
  unfold Flow.work
  linarith only [h]

theorem top_balance (W : Weak p F .top) (G : GaussGreen p F) (ht : t ∈ Icc 0 p.T) :
    F.moment p t (fun z => p.H - z) + p.ρ * p.cp * F.work p t = p.k * F.heat p t 0 := by
  have h := W.balance t ht _ _ (vertical_top p.H) (sub_self _)
  rw [rb_slice W G ht (vertical_top p.H)] at h
  simp only [mul_neg_one, integral_neg, fibre_flux W ht (show p.H ∈ Icc 0 p.H from ⟨p.Hpos.le, le_rfl⟩),
    show F.heat p t p.H = 0 from heat_driven W ht] at h
  unfold Flow.work
  linarith only [h]

end Weak

section Moments

variable {X : Type*} [MeasurableSpace X] {p : Params} {F : Flow X}
  {wall : Wall} {t d : ℝ}

theorem bounded_weight {f : Point X → ℝ} (hi : Integrable f (F.space p.H))
    {v : ℝ → ℝ} (hv : Continuous v) {b : ℝ} (hb : ∀ z ∈ Icc 0 p.H, v z ∈ Icc 0 b) :
    Integrable (fun x => f x * v x.2) (F.space p.H) := by
  refine hi.mul_bdd (c := b) (hv.measurable.comp measurable_snd).aestronglyMeasurable ?_
  filter_upwards [ae_height F p.H] with x hx
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hb _ hx).1] using (hb _ hx).2

theorem top_range (H : ℝ) : ∀ z ∈ Icc 0 H, H - z ∈ Icc 0 H :=
  fun _ h => ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩

theorem top_initial_int (W : Weak p F wall) :
    Integrable (fun x => (p.H - x.2) * F.h p (0,x)) (F.space p.H) := by
  simpa only [mul_comm] using bounded_weight (W.section_h 0 p.start)
    (show Continuous (fun z => p.H - z) by fun_prop) (top_range p.H)

theorem muTop_range (W : Weak p F wall) : F.muTop p ∈ Icc 0 (2 * F.eta p) := by
  have h₀ : 0 ≤ F.topInitial p := by
    apply integral_nonneg_of_ae
    filter_upwards [initial_nonneg W, ae_height F p.H] with x hx hz
    exact mul_nonneg (sub_nonneg.mpr hz.2) hx
  have h₁ : F.topInitial p ≤ p.H * F.initial p := by
    unfold Flow.topInitial Flow.initial
    rw [← integral_const_mul]
    refine integral_mono_ae (top_initial_int W) ((W.section_h 0 p.start).const_mul _) ?_
    filter_upwards [initial_nonneg W, ae_height F p.H] with x hx hz
    exact mul_le_mul_of_nonneg_right (sub_le_self _ hz.1) hx
  have hpos := mul_pos p.Hpos p.ELpos
  refine ⟨div_nonneg (by positivity) hpos.le, (div_le_iff₀ hpos).mpr ?_⟩
  rw [initial_eq] at h₁
  linarith only [h₁]

theorem moment_upper (C : TimeTrace p F) (W : Weak p F wall) (ht : t ∈ Icc 0 p.T) :
    F.moment p t id ≤ p.H * p.EL * (1 + p.Ste) / 2 := by
  have hv := fun z (h : z ∈ Icc 0 p.H) => h
  have hi := bounded_weight ((W.section_h t ht).sub (W.section_h 0 p.start)) continuous_id hv
  let B := p.ρ * p.L + p.ρ * p.cp * p.D
  calc
    _ ≤ ∫ x, B * x.2 ∂F.space p.H := by
      refine integral_mono_ae hi (bounded_weight (integrable_const B) continuous_id hv) ?_
      filter_upwards [initial_nonneg W, C.bounds W ht, ae_height F p.H] with x hx h hZ
      exact mul_le_mul_of_nonneg_right ((sub_le_self _ hx).trans h.2) hZ.1
    _ = _ := by
      rw [integral_const_mul, integral_z W]
      unfold B Params.Ste Params.EL
      have := p.Lpos
      field_simp

theorem moment_top_lower (W : Weak p F wall) (ht : t ∈ F.melt p) :
    p.H * p.EL / 2 * (1 - F.muTop p) ≤ F.moment p t (fun z => p.H - z) := by
  have hi := bounded_weight ((W.section_h _ ht.1).sub (W.section_h _ p.start))
    (show Continuous (fun z => p.H - z) by fun_prop) (top_range p.H)
  have hw := bounded_weight (F := F) (integrable_const (p.ρ * p.L))
    (show Continuous (fun z => p.H - z) by fun_prop) (top_range p.H)
  calc
    _ = ∫ x, p.ρ * p.L * (p.H - x.2) - (p.H - x.2) * F.h p (0,x) ∂F.space p.H := by
      rw [integral_sub hw (top_initial_int W), integral_const_mul, integral_top W]
      change _ = _ - F.topInitial p
      unfold Flow.muTop
      have he := p.ELpos
      have hh := p.Hpos
      field_simp
      unfold Params.EL
      ring
    _ ≤ _ := by
      refine integral_mono_ae (hw.sub (top_initial_int W)) hi ?_
      filter_upwards [ht.2, ae_height F p.H] with x hx hz
      linarith only [mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hz.2)]

theorem ramp_lower (W : Weak p F wall) (ht : t ∈ F.melt p) (hd : d ∈ Ioc 0 p.H) :
    p.EL * (1 - F.eta p - d / p.H / 2) ≤ F.moment p t (ramp d) := by
  have hv := fun z (h : z ∈ Icc 0 p.H) => ramp_range hd.1 h.1
  have hc : Continuous (ramp d) := by unfold ramp; fun_prop
  have hi := bounded_weight ((W.section_h _ ht.1).sub (W.section_h _ p.start)) hc hv
  have hw := bounded_weight (F := F) (integrable_const (p.ρ * p.L)) hc hv
  calc
    _ = ∫ x, p.ρ * p.L * ramp d x.2 - F.h p (0,x) ∂F.space p.H := by
      rw [integral_sub hw (W.section_h _ p.start), integral_const_mul, ramp_integral W hd]
      change _ = _ - F.initial p
      rw [initial_eq]
      unfold Params.EL
      have := p.Hpos
      field_simp
      ring
    _ ≤ _ := by
      refine integral_mono_ae (hw.sub (W.section_h _ p.start)) hi ?_
      filter_upwards [ht.2, ae_height F p.H, initial_nonneg W] with x hx hz hx₀
      linarith only [mul_le_mul_of_nonneg_right hx (hv _ hz).1,
        mul_le_mul_of_nonneg_left (hv _ hz).2 hx₀]

end Moments

section Budgets

variable {X : Type*} [MeasurableSpace X] {p : Params} {F : Flow X}
  {wall : Wall} {t : ℝ}

theorem work_bottom (W : Weak p F .bottom) (G : GaussGreen p F) (ht : t ∈ Icc 0 p.T) :
    p.ρ * p.b * F.work p t =
      p.b / p.cp * (F.moment p t id - p.k * F.heat p t p.H) := by
  rw [← bottom_balance W G ht]
  have := p.cppos
  field_simp

theorem work_top (W : Weak p F .top) (G : GaussGreen p F) (ht : t ∈ Icc 0 p.T) :
    p.ρ * p.b * F.work p t =
      p.b / p.cp * (p.k * F.heat p t 0 - F.moment p t (fun z => p.H - z)) := by
  rw [← top_balance W G ht, add_sub_cancel_left]
  have := p.cppos
  field_simp

/-- Eq:rb_visc_all, with the endpoint and a.e. versions separated. -/
theorem rb_visc_all (W : Weak p F .bottom) (G : GaussGreen p F) (ht : t ∈ Icc 0 p.T) :
    F.visc p t ≤ p.K + p.b / p.cp * (F.moment p t id - p.k * F.heat p t p.H) := by
  rw [← work_bottom W G ht]
  exact (rb_endpoints W ht).2

theorem rb_visc_all_ae (W : Weak p F .bottom) (G : GaussGreen p F) :
    ∀ᵐ t ∂seg p.T, F.kin p t + F.visc p t ≤
      p.K + p.b / p.cp * (F.moment p t id - p.k * F.heat p t p.H) := by
  filter_upwards [ae_seg p.T, W.leray] with s hs h
  rwa [← work_bottom W G hs]

/-- Eq:rb_visc_budget holds even away from the first melt. -/
theorem rb_visc_budget (W : Weak p F .bottom) (C : TimeTrace p F) (G : GaussGreen p F)
    (ht : t ∈ Icc 0 p.T) :
    F.visc p t ≤ p.K + p.b / (2 * p.cp) * p.H * p.EL * (1 + p.Ste) := by
  have h₀ := mul_nonneg p.kpos.le (heat_range W ht (show p.H ∈ Icc 0 p.H from ⟨p.Hpos.le, le_rfl⟩)).1
  have hm := (sub_le_self (F.moment p t id) h₀).trans (moment_upper C W ht)
  refine (rb_visc_all W G ht).trans ?_
  exact (add_le_add_right (mul_le_mul_of_nonneg_left hm (div_nonneg p.bnn p.cppos.le)) p.K).trans_eq
    (by ring)

/-- Eq:rb_top, given the actual vanishing opposite trace on the whole prefix. -/
theorem rb_top (W : Weak p F .bottom) (G : GaussGreen p F) (ht : t ∈ Icc 0 p.T)
    (cold : ∀ᵐ q ∂F.face t, F.traceT p.H q = 0) :
    p.b / p.cp * p.k * p.A * p.D * t + F.visc p t ≤ p.K + p.b / p.cp * F.moment p t id := by
  have he : F.heat p t p.H = t * p.A * p.D := by
    unfold Flow.heat
    rw [integral_congr_ae (g := fun _ => p.D) (cold.mono fun _ h => by rw [h, sub_zero]),
      integral_const, volume_face W ht.1, smul_eq_mul]
  have h := rb_visc_all W G ht
  rw [he] at h
  linarith only [h]

theorem rb_top_time (W : Weak p F .bottom) (C : TimeTrace p F) (G : GaussGreen p F)
    (ht : t ∈ Icc 0 p.T) (cold : ∀ᵐ q ∂F.face t, F.traceT p.H q = 0)
    (hb : 0 < p.b) (hK : p.K = 0) :
    t ≤ F.moment p t id / (p.k * p.A * p.D) ∧
    F.moment p t id / (p.k * p.A * p.D) ≤ p.ρ * p.L * p.H ^ 2 / (2 * p.k * p.D) * (1 + p.Ste) ∧
    (0 < (∫ q, F.ugrad q ^ 2 ∂F.cyl t p.H) → t < F.moment p t id / (p.k * p.A * p.D)) := by
  have h := rb_top W G ht cold
  rw [hK] at h
  have hx := div_pos hb p.cppos
  have hd := mul_pos (mul_pos p.kpos p.Apos) p.Dpos
  refine ⟨(le_div_iff₀ hd).mpr ((mul_le_mul_iff_right₀ hx).mp ?_), ?_,
    fun hv => (lt_div_iff₀ hd).mpr ((mul_lt_mul_iff_right₀ hx).mp ?_)⟩
  · linarith only [h, visc_nonneg p F t]
  · rw [div_le_iff₀ hd]
    refine (moment_upper C W ht).trans_eq ?_
    unfold Params.EL
    have := p.kpos
    have := p.Dpos
    field_simp
  · have hv' : 0 < F.visc p t := mul_pos p.μpos hv
    linarith only [h, hv']

/-- Eq:rb_topheat, without dividing by b. -/
theorem rb_topheat (W : Weak p F .top) (G : GaussGreen p F) (ht : t ∈ Icc 0 p.T) :
    p.b / p.cp * F.moment p t (fun z => p.H - z) + F.visc p t ≤
      p.K + p.b / p.cp * p.k * F.heat p t 0 := by
  have h := (rb_endpoints W ht).2
  rw [work_top W G ht] at h
  linarith only [h]

theorem rb_topheat_ae (W : Weak p F .top) (G : GaussGreen p F) :
    ∀ᵐ t ∂seg p.T, p.b / p.cp * F.moment p t (fun z => p.H - z) + F.kin p t + F.visc p t ≤
      p.K + p.b / p.cp * p.k * F.heat p t 0 := by
  filter_upwards [ae_seg p.T, W.leray] with s hs h
  rw [work_top W G hs] at h
  linarith only [h]

end Budgets

section Top

variable {X : Type*} [MeasurableSpace X] {p : Params} {F : Flow X}
  {wall : Wall} {t : ℝ}

theorem Params.αpos (p : Params) : 0 < p.α := div_pos p.kpos (mul_pos p.ρpos p.cppos)
theorem Params.νpos (p : Params) : 0 < p.ν := div_pos p.μpos p.ρpos
theorem Params.Ra_nonneg (p : Params) : 0 ≤ p.Ra :=
  div_nonneg (mul_nonneg (mul_nonneg p.bnn p.Dpos.le) (pow_nonneg p.Hpos.le 3))
    (mul_pos p.νpos p.αpos).le

theorem Params.calK_nonneg (p : Params) : 0 ≤ p.calK := by
  have := p.ρpos
  have := p.cppos
  have := p.Dpos
  have := p.Knn
  have := p.μpos
  have := p.αpos
  have := p.ELpos
  unfold Params.calK
  positivity

theorem Params.Ra_pos_iff (p : Params) : 0 < p.Ra ↔ 0 < p.b := by
  refine ⟨fun h => p.bnn.lt_of_ne (fun he => ?_), fun h =>
    div_pos (mul_pos (mul_pos h p.Dpos) (pow_pos p.Hpos _)) (mul_pos p.νpos p.αpos)⟩
  simp [Params.Ra, ← he] at h

theorem tildeK_eq (p : Params) (hb : 0 < p.b) : p.tildeK = p.calK / p.Ra := by
  have := p.ELpos
  have := p.αpos
  have := p.ρpos
  have := p.μpos
  have := p.Hpos
  have := p.Dpos
  unfold Params.tildeK Params.calK Params.Ra Params.ν
  field_simp

theorem tildeK_nonneg (p : Params) : 0 ≤ p.tildeK :=
  div_nonneg (mul_nonneg (mul_nonneg (by norm_num) p.cppos.le) p.Knn)
    (mul_nonneg (mul_nonneg p.bnn p.Hpos.le) p.ELpos.le)

theorem quiescent_K (W : Weak p F wall) (rest : ∀ᵐ x ∂F.space p.H, F.speed (0,x) = 0) :
    p.K = 0 ∧ p.calK = 0 := by
  have hk : p.K = 0 := by
    rw [← W.initial_kin]
    unfold Flow.kin
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (rest.mono fun _ h => by simp [h])]
    simp
  exact ⟨hk, by simp [Params.calK, hk]⟩

theorem zero_gravity_rest (W : Weak p F wall) (hb : p.b = 0) (hK : p.K = 0) :
    ∀ᵐ s ∂seg p.T, ∀ᵐ x ∂F.space p.H, F.speed (s,x) = 0 ∧ F.u (s,x) = 0 := by
  filter_upwards [W.leray, W.speedL2.integrable_sq.prod_right_ae, W.component] with s h hi hc
  simp only [hb, hK, mul_zero, zero_mul, add_zero] at h
  have hkin : F.kin p s = 0 :=
    le_antisymm ((le_add_of_nonneg_right (visc_nonneg p F s)).trans h) (kin_nonneg p F s)
  have he := (mul_eq_zero.mp hkin).resolve_left (div_pos p.ρpos (by norm_num)).ne'
  have hx := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp he
  filter_upwards [hx, hc] with x h₀ h₁
  change F.speed (s,x) ^ 2 = 0 at h₀
  exact ⟨sq_eq_zero_iff.mp h₀, sq_eq_zero_iff.mp ((h₁.trans_eq h₀).antisymm (sq_nonneg _))⟩

theorem work_zero (W : Weak p F wall) (hb : p.b = 0) (hK : p.K = 0) (ht : t ∈ Icc 0 p.T) :
    F.work p t = 0 := by
  unfold Flow.work
  rw [integral_prod _ (W.work_int.mono_measure (cyl_mono F ht.2 le_rfl))]
  refine (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans (integral_zero _ _)
  filter_upwards [ae_mono (seg_mono ht.2) (zero_gravity_rest W hb hK)] with s hs
  exact (integral_congr_ae (g := fun _ => (0 : ℝ)) (hs.mono fun _ h =>
    show _ * _ = _ by rw [h.2, mul_zero])).trans (integral_zero _ _)

/-- The bound on the unscaled top moment, first for positive gravity. -/
theorem top_moment_budget (W : Weak p F .top) (G : GaussGreen p F) (hb : 0 < p.b)
    (ht : t ∈ Icc 0 p.T) :
    F.moment p t (fun z => p.H - z) ≤ p.cp * p.K / p.b + p.k * p.A * p.D * t := by
  have hk : p.b / p.cp * (p.cp * p.K / p.b) = p.K := by
    have := p.cppos
    field_simp
  have hh := mul_le_mul_of_nonneg_left
    (heat_range W ht (show (0 : ℝ) ∈ Icc 0 p.H from ⟨le_rfl, p.Hpos.le⟩)).2
    (mul_pos (div_pos hb p.cppos) p.kpos).le
  apply (mul_le_mul_iff_right₀ (div_pos hb p.cppos)).mp
  linarith only [hk, hh, rb_topheat W G ht, visc_nonneg p F t]

theorem top_moment_rest (W : Weak p F .top) (G : GaussGreen p F) (hK : p.K = 0)
    (ht : t ∈ Icc 0 p.T) :
    F.moment p t (fun z => p.H - z) ≤ p.k * p.A * p.D * t := by
  rcases p.bnn.eq_or_lt with hb | hb
  · have h := top_balance W G ht
    rw [work_zero W hb.symm hK ht, mul_zero, add_zero] at h
    rw [h]
    exact (mul_le_mul_of_nonneg_left
      (heat_range W ht (show (0 : ℝ) ∈ Icc 0 p.H from ⟨le_rfl, p.Hpos.le⟩)).2
      p.kpos.le).trans_eq (by ring)
  · simpa only [hK, mul_zero, zero_div, zero_add] using top_moment_budget W G hb ht

theorem rate_bound_iff (p : Params) {m : ℝ} (ht : 0 < t) (hm : 0 < m) :
    p.rate t ≤ 1 / m ↔ p.H * p.EL / 2 * m ≤ p.k * p.A * p.D * t := by
  have hd := mul_pos (mul_pos (mul_pos (mul_pos (show (0 : ℝ) < 2 by norm_num) p.kpos)
    p.Apos) p.Dpos) ht
  unfold Params.rate
  rw [div_le_div_iff₀ hd hm]
  constructor <;> intro h <;> linarith only [h]

/-- Eq:rb_top_nu including the identification of the two energy parameters. -/
theorem rb_top_nu (W : Weak p F .top) (C : TimeTrace p F) (G : GaussGreen p F)
    (hRa : 0 < p.Ra) (hm : F.muTop p + p.calK / p.Ra < 1) :
    F.Nu p ≤ 1 / (1 - F.muTop p - p.tildeK) ∧
      1 / (1 - F.muTop p - p.tildeK) = 1 / (1 - F.muTop p - p.calK / p.Ra) := by
  have hb := p.Ra_pos_iff.mp hRa
  have he := tildeK_eq p hb
  have hp : 0 < 1 - F.muTop p - p.tildeK := by linarith only [he, hm]
  refine ⟨Nu_le C W (by positivity) ?_, by rw [he]⟩
  intro s hs
  rw [rate_bound_iff p (melt_pos W hs) hp]
  have hk : p.H * p.EL / 2 * p.tildeK = p.cp * p.K / p.b := by
    have := p.ELpos
    have := p.Hpos
    unfold Params.tildeK
    field_simp
  linarith only [hk, moment_top_lower W hs, top_moment_budget W G hb hs.1]

/-- Ra-independent bound, valid also at b = 0. -/
theorem rb_top_nu_rest (W : Weak p F .top) (C : TimeTrace p F) (G : GaussGreen p F)
    (hK : p.K = 0) (hm : F.muTop p < 1) :
    F.Nu p ≤ (1 - F.muTop p)⁻¹ := by
  rw [← one_div]
  have hp := sub_pos.mpr hm
  refine Nu_le C W (by positivity) ?_
  intro s hs
  rw [rate_bound_iff p (melt_pos W hs) hp]
  exact (moment_top_lower W hs).trans (top_moment_rest W G hK hs.1)

end Top

section Layer

variable {X : Type*} [MeasurableSpace X] {p : Params} {F : Flow X} {t d : ℝ}

theorem integrated_bound {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure Y} {ν : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f g : Y × Z → ℝ} {c : ℝ} (hf : Integrable f (μ.prod ν)) (hg : Integrable g (μ.prod ν))
    (h : ∀ᵐ x ∂μ, (∫ y, f (x,y) ∂ν) ≤ c * ∫ y, g (x,y) ∂ν) :
    (∫ q, f q ∂μ.prod ν) ≤ c * ∫ q, g q ∂μ.prod ν := by
  rw [integral_prod _ hf, integral_prod _ hg, ← integral_const_mul]
  exact integral_mono_ae hf.integral_prod_left (hg.integral_prod_left.const_mul _) h

/-- Lift the one-dimensional inequality over the horizontal section and time.
Only then enlarge the integration region for the derivative. -/
theorem mixed_layer (P : Wirtinger) (ht : t ∈ Icc 0 p.T) (hd : d ∈ Ioc 0 p.H)
    {f g : Field X} (hf : Integrable (fun q => f q ^ 2) (F.cyl p.T p.H))
    (hg : Integrable (fun q => g q ^ 2) (F.cyl p.T p.H)) (hg' : Integrable g (F.cyl p.T p.H))
    (h : ∀ᵐ s ∂seg p.T, ∀ᵐ x ∂F.area,
      Primitive p.H (fun z => f (s,x,z)) (fun z => g (s,x,z)) ∧ f (s,x,0) = 0) :
    (∫ q, f q ^ 2 ∂F.cyl t d) ≤
      (2 * d / Real.pi) ^ 2 * ∫ q, g q ^ 2 ∂F.cyl t p.H := by
  have hm := cyl_mono F ht.2 hd.2
  have fi := hf.mono_measure hm
  have gi := hg.mono_measure hm
  have gi' := hg'.mono_measure hm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (integral_mono_measure (cyl_mono F le_rfl hd.2)
    (ae_of_all _ fun _ => sq_nonneg _) (hg.mono_measure (cyl_mono F ht.2 le_rfl))) (sq_nonneg _))
  apply integrated_bound fi gi
  filter_upwards [fi.prod_right_ae, gi.prod_right_ae, gi'.prod_right_ae,
    ae_mono (seg_mono ht.2) h] with s hs gs gs' h₀
  apply integrated_bound hs gs
  filter_upwards [h₀, gs.prod_right_ae, gs'.prod_right_ae] with x hx hgi hgi'
  exact P d hd.1 (fun z => f (s,x,z)) (fun z => g (s,x,z))
    (fun z hz => hx.1 z ⟨hz.1, hz.2.trans hd.2⟩) hx.2 hgi' hgi

theorem velocity_layer (W : Weak p F .bottom) (P : Wirtinger) (I : Incomp p F)
    (ht : t ∈ Icc 0 p.T) (hd : d ∈ Ioc 0 p.H) :
    (∫ q, F.u q ^ 2 ∂F.cyl t d) ≤ (d / Real.pi) ^ 2 * ∫ q, F.ugrad q ^ 2 ∂F.cyl t p.H := by
  have hm := cyl_mono F ht.2 (le_refl p.H)
  have h := integrated_bound (c := (1 / 2 : ℝ) ^ 2)
    (W.uzL2.integrable_sq.mono_measure hm) (W.ugradL2.integrable_sq.mono_measure hm) (ae_mono (seg_mono ht.2) I)
  exact (mixed_layer P ht hd W.uL2.integrable_sq W.uzL2.integrable_sq W.uz_int W.fibreu).trans
    ((mul_le_mul_of_nonneg_left h (sq_nonneg (2 * d / Real.pi))).trans_eq (by ring))

theorem thermal_layer (W : Weak p F .bottom) (P : Wirtinger)
    (ht : t ∈ Icc 0 p.T) (hd : d ∈ Ioc 0 p.H) :
    (∫ q, (F.θ q - p.D) ^ 2 ∂F.cyl t d) ≤
      (2 * d / Real.pi) ^ 2 * ∫ q, F.θgrad q ^ 2 ∂F.cyl t p.H := by
  have hm := cyl_mono F ht.2 (le_refl p.H)
  have h := integral_mono_ae (W.θzL2.integrable_sq.mono_measure hm) (W.θgradL2.integrable_sq.mono_measure hm)
    (ae_mono hm W.dz_le)
  refine le_trans (mixed_layer (f := fun q => F.θ q - p.D) P ht hd W.shift_sq W.θzL2.integrable_sq
    W.θz_int ?_) (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  filter_upwards [W.fibreθ] with s hs
  filter_upwards [hs] with x hx
  refine ⟨fun z hz => ?_, sub_eq_zero.mpr hx.2⟩
  rw [← hx.1 z hz]
  ring

/-- Real integral Cauchy–Schwarz, including the zero-norm cases. -/
theorem integral_CS {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {f g : Y → ℝ}
    (hf : Integrable (fun y => f y ^ 2) μ) (hg : Integrable (fun y => g y ^ 2) μ)
    (hp : Integrable (fun y => f y * g y) μ) :
    (∫ y, f y * g y ∂μ) ^ 2 ≤ (∫ y, f y ^ 2 ∂μ) * ∫ y, g y ^ 2 ∂μ := by
  have hn : ∀ r : ℝ, 0 ≤ (∫ y, f y ^ 2 ∂μ) * (r * r) +
      (2 * ∫ y, f y * g y ∂μ) * r + ∫ y, g y ^ 2 ∂μ := by
    intro r
    have h1 : Integrable (fun y => (r * r) * f y ^ 2) μ := hf.const_mul _
    have h2 : Integrable (fun y => (2 * r) * (f y * g y)) μ := hp.const_mul _
    have h3 : Integrable (fun y => (r * r) * f y ^ 2 + (2 * r) * (f y * g y)) μ := h1.add h2
    have h : 0 ≤ ∫ y, (r * r) * f y ^ 2 + (2 * r) * (f y * g y) + g y ^ 2 ∂μ := by
      apply integral_nonneg
      intro y
      simp only [Pi.zero_apply]
      linarith only [sq_nonneg (r * f y + g y)]
    rw [integral_add h3 hg, integral_add h1 h2, integral_const_mul, integral_const_mul] at h
    linarith only [h]
  have h := discrim_le_zero hn
  unfold discrim at h
  linarith only [h]

theorem shift_product (W : Weak p F .bottom) (ht : t ∈ Icc 0 p.T) (hd : d ∈ Ioc 0 p.H) :
    Integrable (fun q => (F.θ q - p.D) * F.u q) (F.cyl t d) := by
  simp_rw [sub_mul]
  exact (W.work_int.sub (W.u_int.const_mul _)).mono_measure (cyl_mono F ht.2 hd.2)

theorem layer_flux_zero (W : Weak p F .bottom) (G : GaussGreen p F)
    (ht : t ∈ Icc 0 p.T) (hd : d ∈ Ioc 0 p.H) :
    (∫ q, F.u q ∂F.cyl t d) = 0 := by
  have h := weighted_flux W G ht (vertical_ramp p.H hd.1)
  rw [slope_integral F hd.2] at h
  exact (div_eq_zero_iff.mp h).resolve_right hd.1.ne'

/-- Eq:rb_bl with the diffusive integral already evaluated at height d. -/
theorem rb_bl (W : Weak p F .bottom) (G : GaussGreen p F) (ht : t ∈ Icc 0 p.T)
    (hd : d ∈ Ioc 0 p.H) :
    F.moment p t (ramp d) =
      p.ρ * p.cp / d * (∫ q, (F.θ q - p.D) * F.u q ∂F.cyl t d) + p.k / d * F.heat p t d := by
  have hm := cyl_mono F ht.2 hd.2
  have hr := vertical_ramp p.H hd.1
  have h := W.balance t ht _ _ hr (by simp [drive, ramp])
  rw [rb_slice W G ht hr, slope_integral F hd.2 (fun q => F.θ q * F.u q),
    slope_integral F hd.2, fibre_flux W ht ⟨hd.1.le, hd.2⟩, show F.heat p t 0 = 0 from
    heat_driven W ht] at h
  simp_rw [sub_mul]
  rw [integral_sub (W.work_int.mono_measure hm) ((W.u_int.mono_measure hm).const_mul _),
    integral_const_mul, layer_flux_zero W G ht hd]
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

end Layer

section Wirtinger

/-! A proof of the sharp mixed-boundary inequality. For c below π/(2d),
weighted Cauchy–Schwarz uses the strictly positive cosine on [0,d].
Fubini evaluates the integral over 0 < y ≤ x ≤ d before c goes to the endpoint. -/
namespace Mixed

variable {d c : ℝ}

theorem triangle {a b : ℝ → ℝ} (ha : Integrable a (seg d)) (hb : Integrable b (seg d)) :
    Integrable (fun x => a x * ∫ y, b y ∂seg x) (seg d) ∧
    (∫ x, a x * (∫ y, b y ∂seg x) ∂seg d) =
      (∫ y, (∫ x in y..d, a x) * b y ∂seg d) := by
  let K := {q : ℝ × ℝ | q.2 ≤ q.1}.indicator (fun q => a q.1 * b q.2)
  have hi : Integrable K ((seg d).prod (seg d)) :=
    (ha.mul_prod hb).indicator (measurableSet_le measurable_snd measurable_fst)
  have hl : (fun x => ∫ y, K (x,y) ∂seg d) =ᵐ[seg d] fun x => a x * ∫ y, b y ∂seg x := by
    filter_upwards [ae_seg d] with x hx
    have h : (fun y => K (x,y)) = (Iic x).indicator (fun y => a x * b y) := by
      ext y
      by_cases h : y ≤ x <;> simp [K, indicator, h]
    rw [h, integral_indicator measurableSet_Iic]
    unfold seg
    rw [Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioc_of_le hx.2, integral_const_mul]
  have hr : (fun y => ∫ x, K (x,y) ∂seg d) =ᵐ[seg d] fun y => (∫ x in y..d, a x) * b y := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := d))]
      with y hy
    have h : (fun x => K (x,y)) = (Ici y).indicator (fun x => a x * b y) := by
      ext x
      by_cases h : y ≤ x <;> simp [K, indicator, h]
    have hy' : Ici y ∩ Ioc 0 d = Icc y d := by
      ext x
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hy.1.trans_le h.1, h.2⟩⟩
    rw [h, integral_indicator measurableSet_Ici]
    unfold seg
    rw [Measure.restrict_restrict measurableSet_Ici, hy', ← restrict_Ioc_eq_restrict_Icc,
      intervalIntegral.integral_of_le hy.2, integral_mul_const]
  refine ⟨hi.integral_prod_left.congr hl, ?_⟩
  rw [← integral_congr_ae hl, ← integral_prod _ hi, integral_prod_symm _ hi, integral_congr_ae hr]

theorem weighted_CS {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {g w : Y → ℝ} (hw : ∀ᵐ y ∂μ, 0 < w y) (iw : Integrable w μ) (ig : Integrable g μ)
    (ib : Integrable (fun y => g y ^ 2 / w y) μ) :
    (∫ y, g y ∂μ) ^ 2 ≤ (∫ y, w y ∂μ) * ∫ y, g y ^ 2 / w y ∂μ := by
  have ha : w =ᵐ[μ] (fun y => Real.sqrt (w y) ^ 2) := hw.mono fun _ h => (Real.sq_sqrt h.le).symm
  have hb : (fun y => g y ^ 2 / w y) =ᵐ[μ] fun y => (g y / Real.sqrt (w y)) ^ 2 := by
    filter_upwards [hw] with y h
    rw [div_pow, Real.sq_sqrt h.le]
  have hp : g =ᵐ[μ] fun y => Real.sqrt (w y) * (g y / Real.sqrt (w y)) := by
    filter_upwards [hw] with y h
    rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr h).ne']
  rw [integral_congr_ae hp, integral_congr_ae ha, integral_congr_ae hb]
  exact integral_CS (f := fun y => Real.sqrt (w y)) (g := fun y => g y / Real.sqrt (w y))
    (iw.congr ha) (ib.congr hb) (ig.congr hp)

theorem cos_pos (hc : 0 < c) (hcd : c * d < Real.pi / 2) {y : ℝ} (hy : y ∈ Icc 0 d) :
    0 < Real.cos (c * y) :=
  Real.cos_pos_of_mem_Ioo ⟨lt_of_lt_of_le (by linarith [Real.pi_pos])
    (mul_nonneg hc.le hy.1), (mul_le_mul_of_nonneg_left hy.2 hc.le).trans_lt hcd⟩

theorem bound_below {f g : ℝ → ℝ} (hd : 0 < d) (hf : Primitive d f g) (h0 : f 0 = 0)
    (ig : Integrable g (seg d)) (ig₂ : Integrable (fun z => g z ^ 2) (seg d))
    (hc : 0 < c) (hcd : c * d < Real.pi / 2) :
    c ^ 2 * (∫ z, f z ^ 2 ∂seg d) ≤ ∫ z, g z ^ 2 ∂seg d := by
  let w (z : ℝ) := Real.cos (c * z)
  let a (z : ℝ) := c⁻¹ * Real.sin (c * z)
  let b (z : ℝ) := g z ^ 2 / w z
  have hw : Continuous w := by unfold w; fun_prop
  have ha : Continuous a := by unfold a; fun_prop
  have iw : Integrable w (seg d) := hw.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have ia : Integrable a (seg d) := ha.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have ib : Integrable b (seg d) := by
    have hv : ContinuousOn (fun z => (w z)⁻¹) (Icc 0 d) :=
      hw.continuousOn.inv₀ fun _ hz => (cos_pos hc hcd hz).ne'
    have hi : IntegrableOn (fun z => g z ^ 2) (Ioc 0 d) volume := ig₂
    simpa only [b, div_eq_mul_inv] using!
      hi.mul_continuousOn_of_subset hv measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self
  have hp : ∀ᵐ z ∂seg d, 0 < w z := (ae_seg d).mono fun _ hz => cos_pos hc hcd hz
  have hA : ∀ x ∈ Icc 0 d, (∫ y, w y ∂seg x) = a x := by
    intro x hx
    unfold w a seg
    rw [← intervalIntegral.integral_of_le hx.1,
      intervalIntegral.integral_comp_mul_left Real.cos hc.ne', integral_cos]
    simp
  have hB : ∀ y ∈ Icc 0 d, (∫ x in y..d, a x) = c⁻¹ * (c⁻¹ * (w y - w d)) := by
    intro y _
    unfold a w
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left Real.sin hc.ne',
      integral_sin, smul_eq_mul]
  obtain ⟨hi, he⟩ := triangle ia ib
  have hu : (∫ x, f x ^ 2 ∂seg d) ≤ ∫ x, a x * (∫ y, b y ∂seg x) ∂seg d := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hi ?_
    filter_upwards [ae_seg d] with x hx
    have heq := hf x hx
    rw [h0, sub_zero, intervalIntegral.integral_of_le hx.1] at heq
    rw [heq, ← hA x hx]
    have hm := seg_mono hx.2
    exact weighted_CS (w := w) (ae_mono hm hp) (iw.mono_measure hm) (ig.mono_measure hm)
      (ib.mono_measure hm)
  rw [he] at hu
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans ?_
  rw [← integral_const_mul]
  have it : Integrable (fun y => (∫ x in y..d, a x) * b y) (seg d) := by
    have hcont : Continuous (fun y => c⁻¹ * (c⁻¹ * (w y - w d))) := by fun_prop
    have hi' : IntegrableOn b (Ioc 0 d) volume := ib
    have hci := IntegrableOn.continuousOn_mul_of_subset hcont.continuousOn hi'
      (isCompact_Icc (a := (0 : ℝ)) (b := d)) measurableSet_Ioc Ioc_subset_Icc_self
    exact hci.integrable.congr ((ae_seg d).mono fun y hy => congrArg (· * b y) (hB y hy).symm)
  refine integral_mono_ae (it.const_mul _) ig₂ ?_
  filter_upwards [ae_seg d] with y hy
  have hy' : 0 < w y := cos_pos hc hcd hy
  have hd' : 0 < w d := cos_pos hc hcd ⟨hd.le, le_rfl⟩
  rw [hB y hy]
  unfold b
  field_simp
  nlinarith only [mul_nonneg hd'.le (sq_nonneg (g y))]

end Mixed

theorem wirtinger : Wirtinger := by
  intro d hd f g hf h0 ig ig₂
  let C := Real.pi / (2 * d)
  have hC : 0 < C := by unfold C; positivity
  have hb : ∀ c ∈ Ioo 0 C, c ^ 2 * (∫ z, f z ^ 2 ∂seg d) ≤ ∫ z, g z ^ 2 ∂seg d := by
    intro c hc
    refine Mixed.bound_below hd hf h0 ig ig₂ hc.1 ?_
    have := (lt_div_iff₀ (by positivity : 0 < 2 * d)).mp hc.2
    linarith only [this]
  have hm : C ∈ closure (Ioo 0 C) := by rw [closure_Ioo hC.ne]; exact ⟨hC.le, le_rfl⟩
  have h := le_on_closure (f := fun c => c ^ 2 * ∫ z, f z ^ 2 ∂seg d)
    (g := fun _ => ∫ z, g z ^ 2 ∂seg d) hb (by fun_prop) continuousOn_const hm
  have he : 2 * d / Real.pi = C⁻¹ := (inv_div _ _).symm
  rw [he, inv_pow, le_inv_mul_iff₀ (pow_pos hC _)]
  exact h

end Wirtinger

section Optimize

variable {X : Type*} [MeasurableSpace X] {p : Params} {F : Flow X} {t d : ℝ}

theorem factor_sq (p : Params) : p.B ^ 2 =
    2 / Real.pi ^ 4 * (((1 + p.Ste) * p.Ra + p.calK) * (1 + p.Ste / 2)) := by
  have := p.Stepos
  have := p.Ra_nonneg
  have := p.calK_nonneg
  unfold Params.B factor
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
  ring

/- Dimensional reduction of the square. This computation does not cancel b. -/
set_option maxHeartbeats 800000 in
theorem boundary_factor (p : Params) (hd : 0 < d) :
    (p.ρ * p.cp / d) ^ 2 *
      (((2 * d / Real.pi) ^ 2 * (p.D * p.EL * (1 + p.Ste / 2) / p.k)) *
      ((d / Real.pi) ^ 2 * ((p.K + p.b / (2 * p.cp) * p.H * p.EL * (1 + p.Ste)) / p.μ))) =
    (p.B * (d / p.H) * p.EL) ^ 2 := by
  have := p.ELpos
  have := p.Hpos
  have := p.μpos
  have := p.cppos
  have := p.ρpos
  have := p.kpos
  have := Real.pi_pos
  rw [mul_pow (p.B * (d / p.H)), mul_pow p.B, factor_sq]
  unfold Params.calK Params.Ra Params.ν Params.α
  field_simp
  ring

theorem advective_bound (W : Weak p F .bottom) (C : TimeTrace p F) (G : GaussGreen p F)
    (I : Incomp p F) (ht : t ∈ Icc 0 p.T) (hd : d ∈ Ioc 0 p.H) :
    p.ρ * p.cp / d * (∫ q, (F.θ q - p.D) * F.u q ∂F.cyl t d) ≤ p.B * (d / p.H) * p.EL := by
  have hm := cyl_mono F ht.2 hd.2
  have ht' := le_div_iff₀' p.kpos |>.mpr (rb_endpoints W ht).1
  have hv' := le_div_iff₀' p.μpos |>.mpr (rb_visc_budget W C G ht)
  have ht₂ := (thermal_layer W wirtinger ht hd).trans
    (mul_le_mul_of_nonneg_left ht' (sq_nonneg _))
  have hv₂ := (velocity_layer W wirtinger I ht hd).trans
    (mul_le_mul_of_nonneg_left hv' (sq_nonneg _))
  have hcs := integral_CS (f := fun q => F.θ q - p.D) (g := F.u)
    (W.shift_sq.mono_measure hm) (W.uL2.integrable_sq.mono_measure hm) (shift_product W ht hd)
  have hprod := hcs.trans (mul_le_mul ht₂ hv₂ (integral_nonneg fun _ => sq_nonneg _)
    ((integral_nonneg fun _ => sq_nonneg _).trans ht₂))
  have hs := mul_le_mul_of_nonneg_left hprod (sq_nonneg (p.ρ * p.cp / d))
  rw [← mul_pow, boundary_factor p hd.1] at hs
  exact le_of_sq_le_sq hs (mul_nonneg (mul_nonneg p.Bnn (div_nonneg hd.1.le p.Hpos.le)) p.ELpos.le)

theorem optimal_mem {η B : ℝ} (he : η ∈ Ico 0 1) (hb : 0 ≤ B) :
    optimal η B ∈ Ioc 0 1 := by
  have hp : 0 < 1 + 2 * B := by positivity
  exact ⟨div_pos (sub_pos.mpr he.2) hp, (div_le_one hp).mpr (by linarith [he.1])⟩

theorem boundary_square (η B x : ℝ) (hb : 0 ≤ B) :
    boundaryQuadratic η B x =
    (1 - η) ^ 2 / (1 + 2 * B) - (1 + 2 * B) * (x - optimal η B) ^ 2 := by
  have hp : 0 < 1 + 2 * B := by positivity
  unfold boundaryQuadratic optimal
  field_simp
  ring

theorem boundary_maximum {η B : ℝ} (he : η ∈ Ico 0 1) (hb : 0 ≤ B) :
    optimal η B ∈ Ioc 0 1 ∧ ∀ x : ℝ,
      boundaryQuadratic η B x ≤ (1 - η) ^ 2 / (1 + 2 * B) ∧
      (boundaryQuadratic η B x = (1 - η) ^ 2 / (1 + 2 * B) ↔ x = optimal η B) := by
  refine ⟨optimal_mem he hb, fun x => ?_⟩
  rw [boundary_square η B x hb]
  have hp : 0 < 1 + 2 * B := by positivity
  exact ⟨sub_le_self _ (by positivity), by
    rw [sub_eq_self, mul_eq_zero, or_iff_right hp.ne', sq_eq_zero_iff, sub_eq_zero]⟩

/-- The entire family of layer bounds, in the variable x = d/H. -/
theorem layer_time (W : Weak p F .bottom) (C : TimeTrace p F) (G : GaussGreen p F)
    (I : Incomp p F) (ht : t ∈ F.melt p) {x : ℝ} (hx : x ∈ Ioc 0 1) :
    p.H * p.EL * boundaryQuadratic (F.eta p) p.B x ≤ 2 * p.k * p.A * p.D * t := by
  have hd : x * p.H ∈ Ioc 0 p.H :=
    ⟨mul_pos hx.1 p.Hpos, mul_le_of_le_one_left p.Hpos.le hx.2⟩
  have h := ramp_lower W ht hd
  rw [rb_bl W G ht.1 hd] at h
  have hdiff := mul_le_mul_of_nonneg_left (heat_range W ht.1 ⟨hd.1.le, hd.2⟩).2
    (div_pos p.kpos hd.1).le
  have hh := h.trans (add_le_add (advective_bound W C G I ht.1 hd) hdiff)
  rw [mul_div_cancel_right₀ x p.Hpos.ne'] at hh
  have hmul := mul_le_mul_of_nonneg_left hh hd.1.le
  rw [mul_add, ← mul_assoc _ (p.k / (x * p.H)), mul_div_cancel₀ _ hd.1.ne'] at hmul
  unfold boundaryQuadratic
  linarith only [hmul]

theorem optimized_time (W : Weak p F .bottom) (C : TimeTrace p F) (G : GaussGreen p F)
    (I : Incomp p F) (ht : t ∈ F.melt p) :
    p.H * p.EL * ((1 - F.eta p) ^ 2 / (1 + 2 * p.B)) ≤ 2 * p.k * p.A * p.D * t := by
  obtain ⟨ho, hu⟩ := boundary_maximum (η := F.eta p) ⟨eta_nonneg W, W.seed⟩ p.Bnn
  have h := layer_time W C G I ht ho
  rwa [(hu _).2.mpr rfl] at h

end Optimize

section Bottom

variable {X : Type*} [MeasurableSpace X] {p : Params} {F : Flow X} {t : ℝ}

theorem rate_eq_Fo (p : Params) (ht : 0 < t) : p.rate t = 1 / (2 * p.Ste * p.Fo t) := by
  have := p.kpos
  have := p.Hpos
  have := p.ρpos
  have := p.Dpos
  have := p.cppos
  have := p.Lpos
  have := p.Apos
  unfold Params.rate Params.Fo Params.EL Params.α Params.Ste
  field_simp

theorem rate_ceiling_iff (p : Params) {η : ℝ} (he : η < 1) (ht : 0 < t) :
    p.rate t ≤ ceiling p.Ra p.Ste η p.calK ↔
    p.H * p.EL * ((1 - η) ^ 2 / (1 + 2 * p.B)) ≤ 2 * p.k * p.A * p.D * t := by
  have hd := mul_pos (mul_pos (mul_pos (mul_pos (show (0 : ℝ) < 2 by norm_num) p.kpos)
    p.Apos) p.Dpos) ht
  have hb : 0 < 1 + 2 * p.B := by linarith only [p.Bnn]
  change p.EL * p.H / _ ≤ (1 + 2 * p.B) / (1 - η) ^ 2 ↔ _
  rw [div_le_div_iff₀ hd (pow_pos (sub_pos.mpr he) 2), ← mul_div_assoc, div_le_iff₀ hb]
  constructor <;> intro h <;> linarith only [h]

theorem time_ceiling_iff (p : Params) {η : ℝ} (he : η < 1) (ht : 0 < t) :
    p.rate t ≤ ceiling p.Ra p.Ste η p.calK ↔
    p.ρ * p.L * p.H ^ 2 * (1 - η) ^ 2 / (2 * p.k * p.D) * (1 + 2 * p.B)⁻¹ ≤ t := by
  rw [rate_ceiling_iff p he ht]
  have := p.kpos
  have := p.Dpos
  have := p.Apos
  have hb : 0 < 1 + 2 * p.B := by linarith only [p.Bnn]
  unfold Params.EL
  field_simp

/-- Eq:rb_nu, with Nu = 0 at infinite melting time. -/
theorem rb_nu (W : Weak p F .bottom) (C : TimeTrace p F) (G : GaussGreen p F)
    (I : Incomp p F) :
    F.Nu p ≤ ceiling p.Ra p.Ste (F.eta p) p.calK := by
  have hb : 0 < 1 + 2 * p.B := by linarith only [p.Bnn]
  refine Nu_le C W (div_nonneg hb.le (sq_nonneg _)) ?_
  exact fun _ hs => (rate_ceiling_iff p W.seed (melt_pos W hs)).mpr (optimized_time W C G I hs)

/-- Eq:rb_tmelt, stated for a finite hitting time. -/
theorem rb_tmelt (W : Weak p F .bottom) (C : TimeTrace p F) (G : GaussGreen p F)
    (I : Incomp p F) (ht : F.meltTime p = some t) :
    t ∈ Ioc 0 p.T ∧ p.ρ * p.L * p.H ^ 2 * (1 - F.eta p) ^ 2 /
      (2 * p.k * p.D) * (1 + 2 * p.B)⁻¹ ≤ t := by
  rcases meltTime_spec C W with ⟨h, _⟩ | ⟨s, hs, he, _, hn⟩
  · simp [ht] at h
  · obtain rfl := Option.some.inj (he.symm.trans ht)
    refine ⟨hs, (time_ceiling_iff p W.seed hs.1).mp ?_⟩
    rw [← hn]
    exact rb_nu W C G I

theorem ceiling_formula (Ra Ste η K : ℝ) : ceiling Ra Ste η K =
    1 / (1 - η) ^ 2 * (1 + 2 * Real.sqrt 2 / Real.pi ^ 2 *
      Real.sqrt (((1 + Ste) * Ra + K) * (1 + Ste / 2))) := by
  unfold ceiling factor
  ring

end Bottom

section Limits

/-- Joint limit, along any filter. In particular no relative rates of
decay of the four inputs are required. -/
theorem conduction_limit {ι : Type*} {l : Filter ι} {R S η K : ι → ℝ}
    (hR : Tendsto R l (𝓝 0)) (hS : Tendsto S l (𝓝 0))
    (hη : Tendsto η l (𝓝 0)) (hK : Tendsto K l (𝓝 0)) :
    Tendsto (fun i => ceiling (R i) (S i) (η i) (K i)) l (𝓝 1) := by
  have h0 : Tendsto (fun _ : ι => (1 : ℝ)) l (𝓝 1) := tendsto_const_nhds
  have h1 := ((((h0.add hS).mul hR).add hK).mul (h0.add (hS.div_const 2))).sqrt
  have h2 := h0.add ((h1.const_mul (Real.sqrt 2 / Real.pi ^ 2)).const_mul 2)
  simpa [ceiling, factor] using! h2.div ((h0.sub hη).pow 2) (by norm_num)

/-- Leading coefficient in the large-Rayleigh ceiling for fixed data. -/
theorem rayleigh_limit (S η K : ℝ) (hs : 0 ≤ S) (_he : η < 1) (hk : 0 ≤ K) :
    Tendsto (fun R => ceiling R S η K / Real.sqrt R) atTop
      (𝓝 (2 * (Real.sqrt 2 / Real.pi ^ 2 * Real.sqrt ((1 + S) * (1 + S / 2))) /
        (1 - η) ^ 2)) := by
  have h1 : Tendsto (fun R : ℝ => (1 + S + K / R) * (1 + S / 2)) atTop
      (𝓝 ((1 + S) * (1 + S / 2))) := by
    simpa using ((tendsto_const_nhds (x := 1 + S)).add
      (tendsto_const_nhds (x := K) |>.div_atTop tendsto_id)).mul_const (1 + S / 2)
  have h2 := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop Real.tendsto_sqrt_atTop
  have h3 := (h2.add ((h1.sqrt.const_mul (Real.sqrt 2 / Real.pi ^ 2)).const_mul 2)).div_const
    ((1 - η) ^ 2)
  rw [zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have heq : (1 + S + K / R) * (1 + S / 2) = (((1 + S) * R + K) * (1 + S / 2)) / R := by
    field_simp
  unfold ceiling factor
  rw [heq, Real.sqrt_div (by positivity)]
  ring

end Limits

section Neumann

/-! The classical Neumann solution (outside theorem 8) supplies the front
position and the scalar equation. We prove existence of the scalar parameter,
the formula for the rate at breakthrough, and its small-Stefan-number limit. -/

theorem erf_continuous : Continuous erf := by
  have hc : Continuous (fun y : ℝ => Real.exp (-(y ^ 2))) := by fun_prop
  exact continuous_const.mul (intervalIntegral.continuous_primitive
    (μ := volume) (fun a b => hc.intervalIntegrable a b) 0)

theorem gaussian_bounds {x : ℝ} (hx : 0 ≤ x) :
    x * Real.exp (-(x ^ 2)) ≤ (∫ y in (0 : ℝ)..x, Real.exp (-(y ^ 2))) ∧
    (∫ y in (0 : ℝ)..x, Real.exp (-(y ^ 2))) ≤ x := by
  have hc : Continuous (fun y : ℝ => Real.exp (-(y ^ 2))) := by fun_prop
  have h1 : (∫ _ in (0 : ℝ)..x, Real.exp (-(x ^ 2))) ≤
      (∫ y in (0 : ℝ)..x, Real.exp (-(y ^ 2))) := by
    apply intervalIntegral.integral_mono_on hx intervalIntegrable_const (hc.intervalIntegrable _ _)
    intro y hy
    exact Real.exp_le_exp.mpr (neg_le_neg (pow_le_pow_left₀ hy.1 hy.2 _))
  have h2 : (∫ y in (0 : ℝ)..x, Real.exp (-(y ^ 2))) ≤ ∫ _ in (0 : ℝ)..x, (1 : ℝ) := by
    apply intervalIntegral.integral_mono_on hx (hc.intervalIntegrable _ _) intervalIntegrable_const
    exact fun y _ => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg y))
  simpa using And.intro h1 h2

theorem neumann_sandwich {x : ℝ} (hx : 0 ≤ x) :
    2 * x ^ 2 ≤ x * Real.exp (x ^ 2) * erf x * Real.sqrt Real.pi ∧
    x * Real.exp (x ^ 2) * erf x * Real.sqrt Real.pi ≤ 2 * x ^ 2 * Real.exp (x ^ 2) := by
  have he : x * Real.exp (x ^ 2) * erf x * Real.sqrt Real.pi =
      (2 * x * Real.exp (x ^ 2)) * ∫ y in (0 : ℝ)..x, Real.exp (-(y ^ 2)) := by
    have := Real.pi_pos
    unfold erf
    field_simp
  rw [he]
  have hn : 0 ≤ 2 * x * Real.exp (x ^ 2) := by positivity
  constructor
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (gaussian_bounds hx).1 hn)
    rw [Real.exp_neg]
    field_simp
  · exact (mul_le_mul_of_nonneg_left (gaussian_bounds hx).2 hn).trans_eq (by ring)

theorem neumann_exists {S : ℝ} (hs : 0 < S) : ∃ x, Neumann S x := by
  let f (x : ℝ) := x * Real.exp (x ^ 2) * erf x * Real.sqrt Real.pi
  have hc : Continuous f := ((continuous_id.mul ((continuous_id.pow 2).rexp)).mul
    erf_continuous).mul continuous_const
  have h₀ : f 0 = 0 := by simp [f]
  have h₁ : S ≤ f (Real.sqrt (S / 2)) := by
    refine le_trans ?_ (neumann_sandwich (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt (by positivity)]
    exact le_of_eq (by ring)
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc (Real.sqrt_nonneg (S / 2)) hc.continuousOn
    (show S ∈ Icc (f 0) (f (Real.sqrt (S / 2))) from ⟨h₀.trans_le hs.le, h₁⟩)
  have hp : 0 < x := hx.1.lt_of_ne fun h => hs.ne (h₀.symm.trans ((congrArg f h).trans he))
  exact ⟨x, hp, (eq_div_iff (Real.sqrt_pos.mpr Real.pi_pos).ne').mpr he⟩

theorem Neumann.bounds {S x : ℝ} (h : Neumann S x) :
    2 * x ^ 2 ≤ S ∧ S ≤ 2 * x ^ 2 * Real.exp (x ^ 2) := by
  have hs := neumann_sandwich h.1.le
  rwa [h.2, div_mul_cancel₀ _ (Real.sqrt_pos.mpr Real.pi_pos).ne'] at hs

theorem Neumann.rate_bounds {S x : ℝ} (h : Neumann S x) :
    Real.exp (-(S / 2)) ≤ 2 * x ^ 2 / S ∧ 2 * x ^ 2 / S ≤ 1 := by
  have hs : 0 < S := (mul_pos (by norm_num) (pow_pos h.1 2)).trans_le h.bounds.1
  refine ⟨(le_div_iff₀ hs).mpr ?_, (div_le_one hs).mpr h.bounds.1⟩
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  exact h.bounds.2.trans (by
    rw [mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [h.bounds.1])) (by positivity))

theorem neumann_limit {ι : Type*} {l : Filter ι} {S x : ι → ℝ}
    (hs : Tendsto S l (𝓝 0)) (h : ∀ᶠ i in l, Neumann (S i) (x i)) :
    Tendsto (fun i => 2 * x i ^ 2 / S i) l (𝓝 1) := by
  have hl : Tendsto (fun i => Real.exp (-(S i / 2))) l (𝓝 1) := by
    simpa using (hs.div_const 2).neg.rexp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    (h.mono fun _ hi => hi.rate_bounds.1) (h.mono fun _ hi => hi.rate_bounds.2)

theorem neumann_rate (p : Params) {x t : ℝ} (h : Neumann p.Ste x)
    (ht : t ∈ Ioc 0 p.T) (front : p.H = 2 * x * Real.sqrt (p.α * t)) :
    p.rate t = 2 * x ^ 2 / p.Ste := by
  have hx := h.1
  have ha := p.αpos
  have hs := p.Stepos
  have hp := ht.1
  rw [rate_eq_Fo p ht.1]
  unfold Params.Fo
  rw [front, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp

end Neumann

section Attainment

variable {X : Type*} [MeasurableSpace X] {p : Params} {F : Flow X} {x : ℝ}

theorem neumann_unique {S x y : ℝ} (hx : Neumann S x) (hy : Neumann S y) : x = y := by
  have hm : StrictMonoOn (fun z => z * Real.exp (z ^ 2) * erf z) (Ioi 0) := by
    intro a ha b _ hab
    change 0 < a at ha
    have ha' : 0 < erf a :=
      mul_pos (by positivity) ((mul_pos ha (Real.exp_pos _)).trans_le (gaussian_bounds ha.le).1)
    have he : erf a ≤ erf b := by
      have hc : Continuous (fun r : ℝ => Real.exp (-(r ^ 2))) := by fun_prop
      exact mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_interval le_rfl ha.le hab.le
          (ae_of_all _ fun _ => (Real.exp_pos _).le) (hc.intervalIntegrable _ _)) (by positivity)
    have hx' := Real.exp_le_exp.mpr (pow_le_pow_left₀ ha.le hab.le 2)
    exact mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right hab (Real.exp_pos _)) ha' |>.trans_le
        (mul_le_mul (mul_le_mul_of_nonneg_left hx' (ha.trans hab).le) he ha'.le
          (mul_pos (ha.trans hab) (Real.exp_pos _)).le)
  exact hm.injOn hx.1 hy.1 (hx.2.trans hy.2.symm)

/-- Existence of a finite hitting time, rather than a crossing at a
prescribed instant, suffices to identify the rate on a Neumann profile. -/
theorem neumann_attainment (h : Neumann p.Ste x) (N : NeumannFront p F x)
    (hit : (F.melt p).Nonempty) :
    F.meltTime p = some (p.H ^ 2 / (4 * x ^ 2 * p.α)) ∧ F.Nu p = 2 * x ^ 2 / p.Ste := by
  let t₀ := p.H ^ 2 / (4 * x ^ 2 * p.α)
  let front (s : ℝ) := 2 * x * Real.sqrt (p.α * s)
  have hx := h.1
  have ha := p.αpos
  have hh := p.Hpos
  have hp : 0 < t₀ := by unfold t₀; positivity
  have he : p.H = front t₀ := by
    have hs : front t₀ ^ 2 = p.H ^ 2 := by
      unfold front
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      unfold t₀
      field_simp
      norm_num
    exact (sq_eq_sq₀ hh.le (show 0 ≤ front t₀ by unfold front; positivity)).mp hs.symm
  have hl : ∀ s ∈ F.melt p, t₀ ≤ s := by
    intro s hs
    by_contra! hlt
    have hsf : front s < front t₀ :=
      mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (mul_nonneg ha.le hs.1.1)
        (mul_lt_mul_of_pos_left hlt ha)) (by positivity)
    rw [← he] at hsf
    exact hsf.ne' ((N s hs.1 hsf.le).mp hs.2)
  obtain ⟨s, hsm⟩ := hit
  have ht : t₀ ∈ Ioc 0 p.T := ⟨hp, (hl _ hsm).trans hsm.1.2⟩
  have ht' := Ioc_subset_Icc_self ht
  have least : IsLeast (F.melt p) t₀ := ⟨⟨ht', (N _ ht' he.ge).mpr he⟩, fun _ => hl _⟩
  have htime : F.meltTime p = some t₀ := by
    classical
    simp only [Flow.meltTime, ite_eq_left (show (F.melt p).Nonempty from ⟨s,hsm⟩), least.csInf_eq]
  exact ⟨htime, by simpa [Flow.Nu, htime] using neumann_rate p h ht he⟩

theorem neumann_saturation {ι : Type*} {l : Filter ι} {a : ι → Params}
    {f : ι → Flow X} {root : ι → ℝ} (hS : Tendsto (fun i => (a i).Ste) l (𝓝 0))
    (sol : ∀ᶠ i in l, Neumann (a i).Ste (root i) ∧ NeumannFront (a i) (f i) (root i) ∧
      ((f i).melt (a i)).Nonempty) :
    Tendsto (fun i => (f i).Nu (a i)) l (𝓝 1) := by
  refine (neumann_limit (x := root) hS (sol.mono fun _ h => h.1)).congr' ?_
  exact sol.mono fun _ h => (neumann_attainment h.1 h.2.1 h.2.2).2.symm

end Attainment

section Example

namespace InitialExample

theorem profile (z : ℝ) : layer z ∈ Icc 0 1 ∧ (0 < layer z → layer z = 1) := by
  unfold layer
  split <;> norm_num

theorem seed_integral (v : ℝ → ℝ) :
    (∫ x, v x.2 * data.h params (0,x) ∂data.space params.H) =
      ∫ z in (0 : ℝ)..(3 / 8), v z * 2 := by
  have he : (fun x : Point Unit => v x.2 * data.h params (0,x)) =
      fun x => ({z : ℝ | z ≤ 3 / 8}.indicator (fun z => v z * 2)) x.2 := by
    ext x
    by_cases h : x.2 ≤ 3 / 8 <;> simp [data, Flow.h, Params.enthalpy, params, layer, h, indicator]
    ring_nf
    simp
  rw [he, integral_fun_snd (fun z => {r : ℝ | r ≤ 3 / 8}.indicator (fun r => v r * 2) z)]
  have ha : data.area.real univ = 1 := by simp [data, measureReal_def]
  rw [ha, one_smul, ← intervalIntegral.integral_of_le params.Hpos.le]
  exact intervalIntegral.integral_indicator (show (3 / 8 : ℝ) ∈ Icc 0 params.H by
    norm_num [params])

theorem seed_fraction : data.eta params = 3 / 4 := by
  have h := seed_integral (fun _ => 1)
  simp only [one_mul, intervalIntegral.integral_const, smul_eq_mul] at h
  unfold Flow.eta Flow.initial
  rw [h]
  norm_num [params, Params.EL]

theorem seed_moment : data.muTop params = 39 / 32 := by
  unfold Flow.muTop Flow.topInitial
  rw [seed_integral (fun z => params.H - z), intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub intervalIntegrable_const
      ((show Continuous (fun z : ℝ => z) from continuous_id).intervalIntegrable _ _),
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  norm_num [params, Params.EL]

theorem eta_lt_one_insufficient : data.eta params < 1 ∧ 1 < data.muTop params := by
  rw [seed_fraction, seed_moment]
  norm_num

end InitialExample

end Example

section Main

variable {X : Type*} [MeasurableSpace X] {p : Params} {F : Flow X} {wall : Wall}

/-- The graph condition is needed for the liquid-fraction interpretation
of the threshold. All estimates work directly with the enthalpy threshold. -/
theorem melt_iff_liquid {θ χ : ℝ} (hθ : 0 ≤ θ) (hχ : χ ≤ 1)
    (graph : 0 < θ → χ = 1) : p.ρ * p.L ≤ p.enthalpy θ χ ↔ χ = 1 := by
  constructor
  · intro h
    rcases hθ.eq_or_lt with h0 | hp
    · simp only [Params.enthalpy, ← h0, mul_zero, zero_add] at h
      exact hχ.antisymm ((mul_le_mul_iff_right₀ (mul_pos p.ρpos p.Lpos)).mp
        (by simpa using h))
    · exact graph hp
  · rintro rfl
    simp only [Params.enthalpy, mul_one]
    exact le_add_of_nonneg_left (mul_nonneg (mul_pos p.ρpos p.cppos).le hθ)

theorem rb_stefan_bottom (W : Weak p F .bottom) (C : TimeTrace p F)
    (G : GaussGreen p F) (I : Incomp p F) : BottomConclusions p F where
  time_floor _ := rb_tmelt W C G I
  nu := (rb_nu W C G I).trans_eq (ceiling_formula _ _ _ _)
  visc_all _ := rb_visc_all W G
  visc_ae := rb_visc_all_ae W G
  visc_melt _ ht := rb_visc_budget W C G (Ioc_subset_Icc_self (rb_tmelt W C G I ht).1)
  breakthrough _ ht := rb_top W G (Ioc_subset_Icc_self ht)
  breakthrough_time _ ht := rb_top_time W C G (Ioc_subset_Icc_self ht)

theorem rb_stefan_top (W : Weak p F .top) (C : TimeTrace p F)
    (G : GaussGreen p F) : TopConclusions p F where
  budget _ := rb_topheat W G
  budget_ae := rb_topheat_ae W G
  initial_moment := muTop_range W
  ratio h := ⟨tildeK_nonneg p, tildeK_eq p (p.Ra_pos_iff.mp h)⟩
  nu := rb_top_nu W C G
  quiescent h := rb_top_nu_rest W C G (quiescent_K W h).1

/-- The three parts, with the sharp incompressible estimate used only for bottom heating. -/
theorem rb_stefan (W : Weak p F wall) (C : TimeTrace p F) (G : GaussGreen p F) :
    match wall with
    | .bottom => Incomp p F → BottomConclusions p F
    | .top => TopConclusions p F := by
  cases wall with
  | bottom => exact rb_stefan_bottom W C G
  | top => exact rb_stefan_top W C G

end Main

end Melting.Convection
