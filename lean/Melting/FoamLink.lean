-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions
public import Melting.Foam
public import Melting.Gradient
public import Melting.Convection

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Real RealInnerProductSpace Topology

namespace Melting.FoamLink
open Foam

/-!
# The foam bounds from derivatives on a product slab

See `thm_darcy`. The scalar fields are representatives on (time, horizontal
point, physical height). The vertical Sobolev data are absolutely continuous
line representatives, their a.e. derivatives, and the driven trace. We
integrate these representatives to obtain the horizontal trace and prove
both layer inequalities, including the derivative on the *same* layer.

The velocity Jacobian is supplied only for positive Brinkman viscosity.
The external spatial results used here are the two mixed integration by
parts identities and the normal trace (outside theorem 3). We use only the
L² sections and indicator pairings of the canonical trace (outside theorem 1).
-/

section Definitions

variable {Y : Type*}


variable {X : Type*} [MeasurableSpace X]

namespace Slab
variable (F : Slab X)

/-- Precisely the two mixed identities, required only at positive viscosity. -/
def DensityIBP : Prop := 0 < F.p.Λ →
  ∀ᵐ s ∂segment F.T, MixedIBP F.vol (F.spatialD s)

end Slab
end Definitions


section Gradient

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
  {D : Jacobian Y} {u v : Y → ℝ}

omit [MeasurableSpace Y] in
theorem frobenius_sq (D : Jacobian Y) (x : Y) : frobenius D x ^ 2 = sumSq D x := by
  unfold frobenius sumSq
  exact Real.sq_sqrt (by positivity)

theorem sumSq_integrable (h : ∀ i j, MemLp (D i j) 2 μ) :
    Integrable (sumSq D) μ := by
  unfold sumSq
  repeat' first | exact (h _ _).integrable_sq | apply Integrable.fun_add

theorem frobenius_L2 (h : ∀ i j, MemLp (D i j) 2 μ) :
    MemLp (frobenius D) 2 μ := by
  have hi := sumSq_integrable h
  have hm : AEStronglyMeasurable (frobenius D) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hm).mpr
  simp only [frobenius_sq]
  exact hi

theorem integral_frobenius_sq (h : ∀ i j, MemLp (D i j) 2 μ) :
    (∫ x, frobenius D x ^ 2 ∂μ) =
      (∫ x, D 0 0 x ^ 2 ∂μ) + (∫ x, D 0 1 x ^ 2 ∂μ) + (∫ x, D 0 2 x ^ 2 ∂μ) +
      (∫ x, D 1 0 x ^ 2 ∂μ) + (∫ x, D 1 1 x ^ 2 ∂μ) + (∫ x, D 1 2 x ^ 2 ∂μ) +
      (∫ x, D 2 0 x ^ 2 ∂μ) + (∫ x, D 2 1 x ^ 2 ∂μ) + (∫ x, D 2 2 x ^ 2 ∂μ) := by
  have hi (i j) := (h i j).integrable_sq
  have h₂ := (hi 0 0).fun_add (hi 0 1)
  have h₃ := h₂.fun_add (hi 0 2)
  have h₄ := h₃.fun_add (hi 1 0)
  have h₅ := h₄.fun_add (hi 1 1)
  have h₆ := h₅.fun_add (hi 1 2)
  have h₇ := h₆.fun_add (hi 2 0)
  have h₈ := h₇.fun_add (hi 2 1)
  simp only [frobenius_sq, sumSq]
  rw [integral_add h₈ (hi 2 2), integral_add h₇ (hi 2 1), integral_add h₆ (hi 2 0),
    integral_add h₅ (hi 1 2), integral_add h₄ (hi 1 1), integral_add h₃ (hi 1 0),
    integral_add h₂ (hi 0 2), integral_add (hi 0 0) (hi 0 1)]

theorem inner_L2 (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    ⟪hu.toLp u, hv.toLp v⟫ = ∫ x, u x * v x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hx hy
  rw [Real.inner_apply, hx, hy]

theorem norm_L2_sq (hu : MemLp u 2 μ) :
    ‖hu.toLp u‖ ^ 2 = ∫ x, u x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_L2]
  simp only [sq]

/-- Lemma incomp on one spatial section, directly from the nine derivatives,
a.e. divergence and the two mixed integral identities. -/
theorem vertical_gradient (h : ∀ i j, MemLp (D i j) 2 μ)
    (div : ∀ᵐ x ∂μ, D 0 0 x + D 1 1 x + D 2 2 x = 0) (ibp : MixedIBP μ D) :
    Real.sqrt (∫ x, D 2 2 x ^ 2 ∂μ) ≤
      1 / 2 * Real.sqrt (∫ x, frobenius D x ^ 2 ∂μ) := by
  let b (i j) := (h i j).toLp (D i j)
  have hd : b 0 0 + b 1 1 + b 2 2 = 0 := by
    unfold b
    rw [← MemLp.toLp_add, ← MemLp.toLp_add]
    exact (MemLp.toLp_congr _ (MemLp.zero ..) div).trans (MemLp.toLp_zero _)
  have hh : ⟪b 0 0, b 1 1⟫ = ⟪b 0 1, b 1 0⟫ := by
    simp only [b, inner_L2]
    exact ibp.horizontal
  have hv : ⟪b 2 2, b 0 0 + b 1 1⟫ = ⟪b 2 0, b 0 2⟫ + ⟪b 2 1, b 1 2⟫ := by
    unfold b
    rw [← MemLp.toLp_add, inner_L2, inner_L2, inner_L2]
    exact ibp.vertical.trans
      (integral_add ((h 2 0).integrable_mul (h 0 2)) ((h 2 1).integrable_mul (h 1 2)))
  have hg := Gradient.vertical_gradient (b 0 0) (b 0 1) (b 0 2) (b 1 0) (b 1 1)
    (b 1 2) (b 2 0) (b 2 1) (b 2 2) hd hh hv
  rw [integral_frobenius_sq h, ← norm_L2_sq (h 2 2), Real.sqrt_sq (norm_nonneg _)]
  simpa only [b, norm_L2_sq] using hg

end Gradient


section Layers

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {H d : ℝ}

theorem segment_eq (H : ℝ) : segment H = Convection.seg H :=
  restrict_Ioc_eq_restrict_Icc.symm

theorem segment_mono (hd : d ≤ H) : segment d ≤ segment H :=
  Measure.restrict_mono_set _ (Icc_subset_Icc le_rfl hd)

/-- The line version of FTC supplies the primitive used in the sharp inequality. -/
theorem Line.primitive {u v : ℝ → ℝ} (h : Line H u v) : Convection.Primitive H u v := by
  intro z hz
  have hs : uIcc 0 z ⊆ uIcc 0 H := by
    rw [uIcc_of_le hz.1, uIcc_of_le (hz.1.trans hz.2)]
    exact Icc_subset_Icc le_rfl hz.2
  rw [← (h.1.mono hs).integral_deriv_eq_sub, intervalIntegral.integral_of_le hz.1,
    intervalIntegral.integral_of_le hz.1]
  apply integral_congr_ae
  have hm : Convection.seg z ≤ segment H := (segment_eq z).symm.le.trans (segment_mono hz.2)
  filter_upwards [ae_mono hm h.2] with r hr
  exact hr.deriv

/-- Sharp mixed-boundary inequality on a product layer. No enlargement
of the derivative integral to the full slab is needed. -/
theorem wirtinger_product [IsFiniteMeasure μ] (hd : d ∈ Ioc 0 H)
    {u v : Point X → ℝ}
    (hu : Integrable (fun q => u q ^ 2) (μ.prod (segment d)))
    (hv : Integrable (fun q => v q ^ 2) (μ.prod (segment d)))
    (hi : Integrable v (μ.prod (segment d)))
    (h : ∀ᵐ x ∂μ,
      Convection.Primitive H (fun z => u (x,z)) (fun z => v (x,z)) ∧ u (x,0) = 0) :
    π * Real.sqrt (∫ q, u q ^ 2 ∂μ.prod (segment d)) ≤
      2 * d * Real.sqrt (∫ q, v q ^ 2 ∂μ.prod (segment d)) := by
  have hb : (∫ q, u q ^ 2 ∂μ.prod (segment d)) ≤
      (2 * d / π) ^ 2 * ∫ q, v q ^ 2 ∂μ.prod (segment d) := by
    apply Convection.integrated_bound hu hv
    filter_upwards [h, hi.prod_right_ae, hv.prod_right_ae] with x hx hx₁ hx₂
    rw [segment_eq] at hx₁ hx₂ ⊢
    exact Convection.wirtinger d hd.1 (fun z => u (x,z)) (fun z => v (x,z))
      (fun z hz => hx.1 z ⟨hz.1, hz.2.trans hd.2⟩) hx.2 hx₁ hx₂
  have hs := Real.sqrt_le_sqrt hb
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg
    (mul_nonneg zero_le_two hd.1.le) Real.pi_pos.le), div_mul_eq_mul_div] at hs
  exact (le_div_iff₀' Real.pi_pos).mp hs

theorem section_L2 {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {u : X × Y → ℝ}
    (h : MemLp u 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y => u (x,y)) 2 ν := by
  filter_upwards [(h.integrable (by norm_num)).prod_right_ae, h.integrable_sq.prod_right_ae]
    with x hi hs
  exact (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr hs

end Layers


namespace Slab

variable {X : Type*} [MeasurableSpace X] (F : Slab X)
  {wall d : ℝ}

/-! ## The slab and its actual layers -/

theorem z_eq : F.flow.z =ᵐ[F.vol] Prod.snd := by
  have h : ∀ᵐ x ∂F.vol, x.2 ∈ Icc 0 F.p.H :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [h] with x hx
  exact (congrArg (fun r => min r F.p.H) (max_eq_left hx.1)).trans (min_eq_left hx.2)

theorem height (x : Point X) : F.flow.z x ∈ Icc 0 F.p.H :=
  ⟨le_min (le_max_right _ _) F.p.H_pos.le, min_le_right _ _⟩

theorem geometry : Measure.map F.flow.z F.vol = ENNReal.ofReal F.p.A • segment F.p.H := by
  rw [Measure.map_congr F.z_eq, vol, Measure.map_snd_prod, ← F.mass,
    Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem restrict_height (S : Set ℝ) :
    F.vol.restrict (F.flow.z ⁻¹' S) = F.area.prod ((segment F.p.H).restrict S) := by
  have he : F.flow.z ⁻¹' S =ᵐ[F.vol] (univ ×ˢ S) := by
    filter_upwards [F.z_eq] with x hx
    simp only [mem_preimage, hx, mem_prod, mem_univ, true_and]
  rw [Measure.restrict_congr_set he, ← Measure.prod_restrict, Measure.restrict_univ]

theorem layer (hd : d ≤ 1) :
    F.flow.vol.restrict (F.flow.layer d) = F.area.prod (segment (d * F.p.H)) := by
  change F.vol.restrict (F.flow.z ⁻¹' Iic (d * F.p.H)) = _
  rw [F.restrict_height, segment, Measure.restrict_restrict measurableSet_Iic,
    show Iic (d * F.p.H) ∩ Icc 0 F.p.H = Icc 0 (d * F.p.H) from F.flow.clip_height hd]

theorem layer_one : F.flow.vol.restrict (F.flow.layer 1) = F.vol := by
  rw [F.layer le_rfl, one_mul]

theorem Q_one (t : ℝ) : F.flow.Q t 1 = F.cyl t := by
  rw [Flow.Q, F.layer_one]

theorem darcy_placeholders (h : F.p.Λ = 0) :
    F.D = 0 ∧ F.flow.wz = 0 ∧ F.flow.gradU = 0 := by
  have hz : F.D = 0 := dite_eq_right (not_lt.mpr h.le)
  refine ⟨hz, ?_, ?_⟩
  · change F.D 2 2 = 0
    rw [hz]; rfl
  · change frobenius F.D = 0
    rw [hz]
    funext x
    simp [frobenius, sumSq]

variable {F}

theorem H3.D_L2 (W : F.H3 wall) : ∀ i j, MemLp (F.D i j) 2 (F.cyl F.T) := by
  rcases F.p.Λ_nn.eq_or_lt with he | hp
  · rw [(F.darcy_placeholders he.symm).1]
    exact fun _ _ => MemLp.zero ..
  · exact (W.brinkman hp).L2

/-- Passing to spatial L² sections and applying the two density identities. -/
theorem incomp (W : F.H3 wall) (B : F.DensityIBP) (hp : 0 < F.p.Λ) :
    ∀ᵐ s ∂segment F.T, F.flow.spatialNorm F.flow.wz s 1 ≤
      1 / 2 * F.flow.spatialNorm F.flow.gradU s 1 := by
  have hmem : ∀ᵐ s ∂segment F.T, ∀ i j, MemLp (F.spatialD s i j) 2 F.vol :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => section_L2 (W.D_L2 i j)
  filter_upwards [hmem, Measure.ae_ae_of_ae_prod (W.brinkman hp).div_free, B hp]
    with s hs hdiv hibp
  rw [Flow.spatialNorm, Flow.spatialNorm, F.layer_one]
  exact vertical_gradient hs hdiv hibp

/-- Apply the sharp one-dimensional inequality at almost every time,
for the physical layer thickness dH. -/
theorem wirtinger_layer (hd : d ∈ Ioc (0 : ℝ) 1) {u v : Field X}
    (hu : MemLp u 2 (F.cyl F.T)) (hv : MemLp v 2 (F.cyl F.T))
    (h : ∀ᵐ s ∂segment F.T, ∀ᵐ x ∂F.area,
      Convection.Primitive F.p.H (fun z => u (s,x,z)) (fun z => v (s,x,z)) ∧ u (s,x,0) = 0) :
    ∀ᵐ s ∂segment F.T, π * F.flow.spatialNorm u s d ≤
      2 * (d * F.p.H) * F.flow.spatialNorm v s d := by
  have hd' : d * F.p.H ∈ Ioc 0 F.p.H :=
    ⟨mul_pos hd.1 F.p.H_pos, mul_le_of_le_one_left F.p.H_pos.le hd.2⟩
  have hm : F.area.prod (segment (d * F.p.H)) ≤ F.vol :=
    Measure.prod_mono le_rfl (segment_mono hd'.2)
  filter_upwards [section_L2 hu, section_L2 hv, h] with s hsu hsv hs
  rw [Flow.spatialNorm, Flow.spatialNorm, F.layer hd.2]
  exact wirtinger_product hd' (u := fun x => u (s,x)) (v := fun x => v (s,x))
    (hsu.integrable_sq.mono_measure hm) (hsv.integrable_sq.mono_measure hm)
    ((hsv.integrable (by norm_num)).mono_measure hm) hs

theorem wirtinger_temp (W : F.H3 wall) (hw : wall = 0) (d : ℝ) (hd : d ∈ Ioc (0 : ℝ) 1) :
    ∀ᵐ s ∂segment F.T, π * F.flow.spatialNorm (fun x => F.θ x - F.p.Δ) s d ≤
      2 * (d * F.p.H) * F.flow.spatialNorm F.θz s d := by
  apply wirtinger_layer hd (W.temp_L2.sub (memLp_const _)) W.θz_L2
  filter_upwards [W.temperature] with s hs
  filter_upwards [hs] with x hx
  refine ⟨fun z hz => ?_, sub_eq_zero.mpr (by simpa only [hw, zero_mul] using hx.2)⟩
  rw [← hx.1.primitive z hz]
  exact sub_sub_sub_cancel_right _ _ _

theorem wirtinger_vel (W : F.H3 wall) (hp : 0 < F.p.Λ) (d : ℝ) (hd : d ∈ Ioc (0 : ℝ) 1) :
    ∀ᵐ s ∂segment F.T, π * F.flow.spatialNorm F.w s d ≤
      2 * (d * F.p.H) * F.flow.spatialNorm F.flow.wz s d := by
  apply wirtinger_layer hd W.w_L2 (W.D_L2 2 2)
  filter_upwards [(W.brinkman hp).no_slip] with s hs
  filter_upwards [hs] with x hx
  exact ⟨hx.1.primitive, hx.2⟩


/-! ## Weak formulation and normal trace -/

theorem H3.wall_trace (W : F.H3 wall) :
    ∀ᵐ s ∂segment F.T, F.flow.sliceθ s (wall * F.p.H) = F.p.A * F.p.Δ := by
  filter_upwards [W.temperature] with s hs
  change (∫ x, F.θ (s,x,wall * F.p.H) ∂F.area) = _
  rw [integral_congr_ae (g := fun _ => F.p.Δ) (hs.mono fun _ h => h.2),
    integral_const, smul_eq_mul, F.mass]

theorem H3.weak (W : F.H3 wall) : Weak F.flow wall := by
  have he (t : ℝ) : ∀ᵐ q ∂F.cyl t, F.flow.z q.2 = q.2.2 :=
    Measure.quasiMeasurePreserving_snd.ae F.z_eq
  refine {
    T_pos := W.T_pos
    finite := show IsFiniteMeasure F.vol by infer_instance
    height := F.height
    z_meas := show Measurable (fun x : Point X => min (max x.2 0) F.p.H) by fun_prop
    geometry := F.geometry
    initial := W.initial
    enthalpy := by rw [F.Q_one]; exact W.enthalpy
    η_lt := W.η_lt
    temp := by rw [F.Q_one]; exact W.temp
    velocity := by rw [F.Q_one]; exact W.velocity
    vertical := by rw [F.Q_one]; exact W.vertical
    temp_L2 := by rw [F.Q_one]; exact W.temp_L2
    w_L2 := by rw [F.Q_one]; exact W.w_L2
    speed_L2 := by rw [F.Q_one]; exact W.speed_L2
    cubic_L3 := by rw [F.Q_one]; exact W.cubic_L3
    temp_grad_L2 := by rw [F.Q_one]; exact W.temp_grad_L2
    vel_grad_L2 := by rw [F.Q_one]; exact frobenius_L2 W.D_L2
    wz_L2 := by rw [F.Q_one]; exact W.D_L2 2 2
    θz_L2 := by rw [F.Q_one]; exact W.θz_L2
    wall_trace := W.wall_trace
    heat := ?_
    dissipation := ?_
    kinetic := ?_ }
  · intro t ht ψ g htest hwall
    rw [F.Q_one]
    -- Remove the off-support clipping from each test function.
    refine Eq.trans ?_ ((W.heat t ht ψ g htest hwall).trans ?_)
    · refine congrArg₂ (· - ·) (integral_congr_ae ?_) (integral_congr_ae ?_)
      · filter_upwards [F.z_eq] with x hx
        rw [hx]; rfl
      · filter_upwards [he t] with x hx
        rw [hx]; rfl
    · refine congrArg Neg.neg (integral_congr_ae ?_)
      filter_upwards [he t] with x hx
      rw [hx]; rfl
  · simp only [Flow.energy, F.Q_one]
    exact W.dissipation
  · simp only [Flow.drag, Flow.energy, Flow.cubic, Flow.work, F.Q_one]
    exact W.kinetic

/-- From the horizontal normal trace to the unweighted and weighted
vertical flux identity for any Lipschitz test. -/
theorem normal_trace (W : F.H3 wall) (G : F.GaussGreen) (ψ g : ℝ → ℝ)
    (hg : VerticalTest ψ g) : ∀ᵐ s ∂segment F.T,
    (∫ x, F.w (s,x) * g (F.flow.z x) ∂F.vol) = 0 := by
  obtain ⟨⟨K, hK⟩, hm, hd⟩ := hg
  have hb : ∀ᵐ z ∂segment F.p.H, ‖g z‖ ≤ (K : ℝ) :=
    ae_restrict_of_ae (hd.mono fun _ h => h.le_of_lipschitz hK)
  filter_upwards [G, (W.w_L2.integrable (by norm_num)).prod_right_ae] with s hs hi
  have hi' : Integrable (fun x : Point X => F.w (s,x) * g x.2) F.vol :=
    hi.mul_bdd (hm.comp measurable_snd).aestronglyMeasurable
      (Measure.quasiMeasurePreserving_snd.ae hb)
  calc
    _ = ∫ x, F.w (s,x) * g x.2 ∂F.vol := integral_congr_ae (F.z_eq.mono fun x hx => by rw [hx])
    _ = 0 := by
      rw [integral_prod_symm _ hi']
      apply integral_eq_zero_of_ae
      filter_upwards [hs] with z hz
      rw [integral_mul_const, hz, zero_mul]; rfl

theorem projects {v : Point X → ℝ} (hv : Integrable v F.vol) :
    F.flow.projects v (fun z => ∫ x, v (x,z) ∂F.area) := by
  intro S _
  change (∫ x, v x ∂F.vol.restrict (F.flow.z ⁻¹' S)) = _
  rw [F.restrict_height]
  exact integral_prod_symm _ (hv.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))


/-! ## Horizontal temperature integrals from the same line data -/

/-- Integrate the line FTC from the driven wall. In particular we need
no extra measurability assumption on the traces at individual heights. -/
theorem slice_eq (W : F.H3 wall) (hw : wall ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ s ∂segment F.T, ∀ z ∈ Icc 0 F.p.H,
      F.flow.sliceθ s z = (∫ q, F.θz (s,q) ∂F.area.prod (segment z)) +
        (F.p.A * F.p.Δ - ∫ q, F.θz (s,q) ∂F.area.prod (segment (wall * F.p.H))) := by
  have hw' : wall * F.p.H ∈ Icc 0 F.p.H :=
    ⟨mul_nonneg hw.1 F.p.H_pos.le, mul_le_of_le_one_left F.p.H_pos.le hw.2⟩
  filter_upwards [W.temperature, (W.θz_L2.integrable (by norm_num)).prod_right_ae]
    with s hs hi z hz
  have hsub (r : ℝ) (hr : r ≤ F.p.H) :
      Integrable (fun q => F.θz (s,q)) (F.area.prod (segment r)) :=
    hi.mono_measure (Measure.prod_mono le_rfl (segment_mono hr))
  have iz := hsub z hz.2
  have iw := hsub _ hw'.2
  change (∫ x, F.θ (s,x,z) ∂F.area) = _
  have hconst : F.p.A * F.p.Δ = ∫ _ : X, F.p.Δ ∂F.area := by
    rw [integral_const, smul_eq_mul, F.mass]
  have iw' : Integrable (fun x =>
      F.p.Δ - ∫ y, F.θz (s,x,y) ∂segment (wall * F.p.H)) F.area :=
    (integrable_const _).sub iw.integral_prod_left
  rw [integral_prod _ iz, integral_prod _ iw, hconst,
    ← integral_sub (integrable_const _) iw.integral_prod_left,
    ← integral_add iz.integral_prod_left iw']
  apply integral_congr_ae
  filter_upwards [hs] with x hx
  have he (r : ℝ) (hr : r ∈ Icc 0 F.p.H) :
      (∫ y, F.θz (s,x,y) ∂segment r) = F.θ (s,x,r) - F.θ (s,x,0) := by
    rw [segment_eq, hx.1.primitive r hr, intervalIntegral.integral_of_le hr.1]
  rw [he z hz, he _ hw', hx.2]
  ring

theorem slice_meas (W : F.H3 wall) (hw : wall ∈ Icc (0 : ℝ) 1) (z : ℝ)
    (hz : z ∈ Icc 0 F.p.H) :
    AEStronglyMeasurable (fun s => F.flow.sliceθ s z) (segment F.T) := by
  have hm (r : ℝ) (hr : r ≤ F.p.H) :
      AEStronglyMeasurable (fun s => ∫ q, F.θz (s,q) ∂F.area.prod (segment r)) (segment F.T) :=
    ((W.θz_L2.integrable (by norm_num)).mono_measure (Measure.prod_mono le_rfl
      (Measure.prod_mono le_rfl (segment_mono hr)))).integral_prod_left.aestronglyMeasurable
  exact ((hm z hz.2).add (aestronglyMeasurable_const.sub
    (hm _ (mul_le_of_le_one_left F.p.H_pos.le hw.2)))).congr
    ((slice_eq W hw).mono fun s hs => (hs z hz).symm)

/-- FTC and differentiation of the horizontal primitive, including absolute
continuity up to both faces. -/
theorem slice_line (W : F.H3 wall) (hw : wall ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ s ∂segment F.T, Line F.p.H (F.flow.sliceθ s)
      (fun r => ∫ x, F.θz (s,x,r) ∂F.area) := by
  filter_upwards [slice_eq W hw, (W.θz_L2.integrable (by norm_num)).prod_right_ae]
    with s hs hi
  let v (r : ℝ) := ∫ x, F.θz (s,x,r) ∂F.area
  let C := F.p.A * F.p.Δ - ∫ q, F.θz (s,q) ∂F.area.prod (segment (wall * F.p.H))
  have hv : IntervalIntegrable v volume 0 F.p.H :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le F.p.H_pos.le).mpr hi.integral_prod_right
  have he : EqOn (F.flow.sliceθ s) (fun z => (∫ r in 0..z, v r) + C) (uIcc 0 F.p.H) := by
    rw [uIcc_of_le F.p.H_pos.le]
    intro z hz
    have iz : Integrable (fun q => F.θz (s,q)) (F.area.prod (segment z)) :=
      hi.mono_measure (Measure.prod_mono le_rfl (segment_mono hz.2))
    dsimp only
    rw [hs z hz, integral_prod_symm _ iz, intervalIntegral.integral_of_le hz.1,
      segment_eq z]
  constructor
  · have hac : AbsolutelyContinuousOnInterval (fun _ => C) 0 F.p.H :=
      (LipschitzWith.const C).lipschitzOnWith.absolutelyContinuousOnInterval
    exact ((hv.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).add hac).congr he.symm
  · have hI : ∀ᵐ z ∂segment F.p.H, z ∈ Ioo 0 F.p.H := by
      rw [segment, ← restrict_Ioo_eq_restrict_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hI, ae_restrict_of_ae hv.ae_hasDerivAt_integral] with z hz hd
    have hn : uIcc 0 F.p.H ∈ 𝓝 z := by
      rw [uIcc_of_le F.p.H_pos.le]
      exact Icc_mem_nhds hz.1 hz.2
    apply ((hd (mem_of_mem_nhds hn) 0 left_mem_uIcc).add_const C).congr_of_eventuallyEq
    filter_upwards [hn] with y hy
    exact he hy

theorem gradient_slices (W : F.H3 wall) (hw : wall ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ s ∂segment F.T,
      F.flow.projects (fun x => F.θz (s,x)) (deriv (F.flow.sliceθ s)) := by
  filter_upwards [slice_line W hw, (W.θz_L2.integrable (by norm_num)).prod_right_ae]
    with s hs hi S hS
  refine (projects (F := F) hi S hS).trans (integral_congr_ae ?_)
  exact ae_restrict_of_ae (hs.2.mono fun _ hd => hd.deriv.symm)


/-- All the analytic inputs for the abstract slab theorem. In particular
neither a layer estimate nor a projected temperature derivative is assumed. -/
theorem analysisInputs (W : F.H3 wall) (hw : wall ∈ Icc (0 : ℝ) 1)
    (T : F.TimeTrace) (G : F.GaussGreen) (B : F.DensityIBP) :
    AnalysisInputs F.flow wall where
  weak_cont := T.weak_cont
  section_L2 := T.section_L2
  slice_meas := slice_meas W hw
  slice_ac := (slice_line W hw).mono fun _ h => h.1
  temperature_slices := (W.temp_L2.integrable (by norm_num)).prod_right_ae.mono
    fun _ h => projects h
  gradient_slices := gradient_slices W hw
  normal_trace := normal_trace W G
  wirtinger_temp := wirtinger_temp W
  wirtinger_vel := wirtinger_vel W
  incomp := incomp W B

theorem densityIBP_darcy (h : F.p.Λ = 0) : F.DensityIBP :=
  fun hp => False.elim (hp.ne h.symm)

end Slab

section Theorem

variable {X : Type*} [MeasurableSpace X]

/-- Theorem 3 on the product slab. The two implications use the
corresponding driven wall. Only the canonical time trace, impermeable
normal trace and mixed IBP are separated from the physical data. -/
theorem thm_darcy (F : Slab X) (T : F.TimeTrace) (G : F.GaussGreen) (B : F.DensityIBP) :
    (F.H3 0 →
      ((F.flow.Nu : EReal) ≤ F.p.ceilingB F.flow.η ∧ F.p.ceilingB F.flow.η < ⊤) ∧
      (F.p.Ra = 0 → F.p.kinetic = 0 → F.flow.Nu ≤ 1 / (1 - F.flow.η) ^ 2) ∧
      (F.p.Λ = 0 → F.flow.Nu ≤ F.p.darcyRoot F.flow.η ∧
        F.p.darcyRoot F.flow.η ≤ F.p.darcyAffine F.flow.η) ∧
      (F.flow.Nu : EReal) ≤ F.p.ceilingA F.flow.η ∧
      (F.flow.Nu : EReal) ≤ min (F.p.ceilingA F.flow.η) (F.p.ceilingB F.flow.η) ∧
      (0 < F.p.Λ → F.flow.Nu ≤ F.p.brinkman F.flow.η)) ∧
    (F.H3 1 → F.p.K₀ = 0 → F.flow.topMoment < 1 →
      F.flow.Nu ≤ 1 / (1 - F.flow.topMoment)) := by
  have h := Foam.thm_darcy F.flow
  exact ⟨fun W => h.1 W.weak (Slab.analysisInputs W ⟨le_rfl, zero_le_one⟩ T G B),
    fun W => h.2 W.weak (Slab.analysisInputs W ⟨zero_le_one, le_rfl⟩ T G B)⟩

/-- The Darcy linear ceiling with no velocity derivative or density theorem
input. This includes the case of nonzero initial kinetic energy. -/
theorem darcy_zero_viscosity (F : Slab X) (h : F.p.Λ = 0)
    (W : F.H3 0) (T : F.TimeTrace) (G : F.GaussGreen) :
    F.flow.Nu ≤ F.p.darcyRoot F.flow.η ∧ F.p.darcyRoot F.flow.η ≤ F.p.darcyAffine F.flow.η :=
  ((thm_darcy F T G (Slab.densityIBP_darcy h)).1 W).2.2.1 h

/-- Top heating with the dimensional initial kinetic energy and initial rest. -/
theorem top_rest (F : Slab X) (W : F.H3 1) (T : F.TimeTrace) (G : F.GaussGreen)
    (B : F.DensityIBP) (u₀ : Point X → ℝ)
    (hK : F.p.K₀ = F.p.ρ / (2 * F.p.ε) * (∫ x, u₀ x ^ 2 ∂F.vol))
    (rest : ∀ᵐ x ∂F.vol, u₀ x = 0) (hm : F.flow.topMoment < 1) :
    F.flow.Nu ≤ 1 / (1 - F.flow.topMoment) :=
  Foam.dbf_top_rest W.weak (Slab.analysisInputs W ⟨zero_le_one, le_rfl⟩ T G B) u₀ hK rest hm

end Theorem


section Example

/-- Unit-height slab, unit area, temperature (1-z)² and wall temperature 1.
This tests both normalization and the derivative on a nonconstant profile.
It is a spatial example, with no claim of solving a time evolution. -/
theorem example_parabolic {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] :
    (∫ q, (q.2 ^ 2 - 2 * q.2) ^ 2 ∂μ.prod (segment 1)) = (8 : ℝ) / 15 ∧
    (∫ q, (2 * q.2 - 2) ^ 2 ∂μ.prod (segment 1)) = (4 : ℝ) / 3 ∧
    π ^ 2 ≤ 10 := by
  let u (z : ℝ) := z ^ 2 - 2 * z
  let v (z : ℝ) := 2 * z - 2
  have hu : Continuous (fun z => u z ^ 2) := by unfold u; fun_prop
  have hv : Continuous (fun z => v z ^ 2) := by unfold v; fun_prop
  have hv' : Continuous v := by unfold v; fun_prop
  have line : Line 1 u v := by
    refine ⟨ContDiffOn.absolutelyContinuousOnInterval (by unfold u; fun_prop), ?_⟩
    filter_upwards with z
    convert! ((hasDerivAt_id' z).pow 2).sub ((hasDerivAt_id' z).const_mul 2) using 1
    simp [v]
  have integral (f : ℝ → ℝ) :
      (∫ q, f q.2 ∂μ.prod (segment 1)) = ∫ z in (0 : ℝ)..1, f z := by
    rw [integral_fun_snd, intervalIntegral.integral_of_le zero_le_one, segment_eq]
    simp [Measure.real, Convection.seg]
  have iu : (∫ q, u q.2 ^ 2 ∂μ.prod (segment 1)) = 8 / 15 := by
    rw [integral (fun z => u z ^ 2), intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => x ^ 5 / 5 - x ^ 4 + 4 * x ^ 3 / 3) _ (hu.intervalIntegrable 0 1)]
    · norm_num
    · intro x _
      have hx := hasDerivAt_id' x
      convert! (((hx.pow 5).div_const 5).sub (hx.pow 4)).add
        (((hx.pow 3).const_mul 4).div_const 3) using 1
      unfold u
      ring
  have iv : (∫ q, v q.2 ^ 2 ∂μ.prod (segment 1)) = 4 / 3 := by
    rw [integral (fun z => v z ^ 2), intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => 4 * x ^ 3 / 3 - 4 * x ^ 2 + 4 * x) _ (hv.intervalIntegrable 0 1)]
    · norm_num
    · intro x _
      have hx := hasDerivAt_id' x
      convert! ((((hx.pow 3).const_mul 4).div_const 3).sub
        ((hx.pow 2).const_mul 4)).add (hx.const_mul 4) using 1
      unfold v
      ring
  have hi {f : ℝ → ℝ} (hf : Continuous f) : Integrable f (segment 1) :=
    hf.continuousOn.integrableOn_Icc
  have he := wirtinger_product (μ := μ) (u := fun q => u q.2) (v := fun q => v q.2)
    (show (1 : ℝ) ∈ Ioc 0 1 from ⟨zero_lt_one, le_rfl⟩)
    ((hi hu).comp_snd μ) ((hi hv).comp_snd μ) ((hi hv').comp_snd μ)
    (ae_of_all _ fun _ => ⟨line.primitive, by simp [u]⟩)
  rw [iu, iv] at he
  have hs := pow_le_pow_left₀ (mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _)) he 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8 / 15),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4 / 3)] at hs
  exact ⟨iu, iv, by linarith only [hs]⟩

end Example

end Melting.FoamLink
