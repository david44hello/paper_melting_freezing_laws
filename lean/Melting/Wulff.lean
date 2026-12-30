-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace Melting.Wulff

/-!
# Theorem 5 of melting_freezing_laws_v1, thm:dendrite

The combined conclusion is `dendrite`. Its inputs describe the phase
fields, surface motion, initial limits and elliptic tests.

The spatial measures are input data for the smooth evolution before topology
change. They represent domain volume, wall area, interface area and contact length.
Temperature fields are expressed relative to the constant wall temperature.
Phase true is solid. The normal on the interface points out of the solid.
The complement in the volume measure represents liquid up to a null interface.

The analytic inputs are phasewise Green formulas, the mixed elliptic
weak solve, Reynolds transport and the moving-boundary Wulff first
variation. The specific instances
are stated in `Flow.Green`, `Flow.Transport`, `Flow.FixedTest` and
`Flow.Elliptic`. `Flow.Laws` gives the local equations and pointwise tensor
inequalities. `Flow.Regular` lists the needed smoothness consequences and
initial limits. Constructing these measures, traces, identities and solution
operators from a geometric regularity class is outside this formulation.
The example verifies the evolution hypotheses on a stationary critical
sphere and parametrizes the elliptic evaluation by any such solver.
-/

namespace Flow
variable (u : Flow)

def dissipation (t : ℝ) := u.bulk t / u.melt + u.kinCoeff * u.speedSq t
def pairing (ψ : Test u.μ) (t : ℝ) := ⟪u.enthalpy t, ψ.val⟫
def work (ψ : Test u.μ) (t : ℝ) := ∫ x, u.cross ψ t x ∂u.μ
def areaBound (m : ℝ) :=
  m⁻¹ * (u.surface 0 + u.excess 0 + u.latent * |u.subcool| / u.melt * u.μ.real univ +
    |u.wallCost| * u.wall.real univ)

end Flow

open scoped NNReal

/-- Unit sphere surface measure in the ambient three-dimensional space. -/
def unitFace : Measure X :=
  (volume : Measure X).toSphere.map (Subtype.val : Metric.sphere (0 : X) 1 → X)

/-- Stationary critical sphere in a concentric vessel of radius two.
The parameters are Tm = 4, Tw = 2, latent heat 4 and surface tension 1.
The unit sphere has weighted curvature 2. The wall area is the pushforward
of four times the unit sphere area by the dilation of ratio two. -/
def criticalSphere (b : ℝ≥0) : Flow where
  stop := 1
  stop_pos := zero_lt_one
  cap := 1
  cap_pos := zero_lt_one
  latent := 4
  latent_pos := by norm_num
  melt := 4
  melt_pos := by norm_num
  subcool := 2
  beta := b
  beta_nn := b.coe_nonneg
  wallCost := 0
  μ := volume.restrict (Metric.ball 0 2)
  finite := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  solid := fun _ => Metric.ball 0 1
  measurable := fun _ => measurableSet_ball
  wall := (4 : ℝ≥0) • unitFace.map (fun x => (2 : ℝ) • x)
  wallFinite := by unfold unitFace; infer_instance
  wet := fun _ => ∅
  driven := univ
  wallNormal := fun x => (2 : ℝ)⁻¹ • x
  face := fun _ => unitFace
  faceFinite := by intro; unfold unitFace; infer_instance
  line := fun _ => 0
  n := fun _ x => x
  conormal := fun _ _ => 0
  wallConormal := fun _ _ => 0
  speed := fun _ _ => 0
  contactSpeed := fun _ _ => 0
  gamma := fun v => ‖v‖
  xi := fun _ => id
  temp := fun _ _ _ => 0
  theta := fun _ => 0
  tensor := fun _ _ => LinearMap.id
  major := fun _ => LinearMap.id

/-! ## Theorems -/

namespace Flow

variable {u : Flow} {t : ℝ}

theorem vol_eq (u : Flow) (t : ℝ) : u.vol t = ‖u.chi t‖ ^ 2 := by
  let := u.finite
  rw [← real_inner_self_eq_norm_sq]
  rw [vol, chi, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, inter_self]

theorem sensible_split (u : Flow) :
    u.sensible = fun t => u.heatPart true t + u.heatPart false t := by
  funext t
  simp only [heatPart, region, ite_true, Bool.false_eq_true, ite_false, ← mul_add]
  rw [integral_add_compl (u.measurable t) (L2.integrable_inner (𝕜 := ℝ) _ _)]
  rw [sensible, ← real_inner_self_eq_norm_sq, L2.inner_def]

theorem pairing_split (u : Flow) (ψ : Test u.μ) :
    u.pairing ψ = fun t => u.testPart ψ true t + u.testPart ψ false t -
      u.latent * ∫ x in u.solid t, ψ.val x ∂u.μ := by
  funext t
  simp only [testPart, region, ite_true, Bool.false_eq_true, ite_false, ← mul_add]
  rw [integral_add_compl (u.measurable t) (L2.integrable_inner (𝕜 := ℝ) _ _)]
  rw [pairing, enthalpy, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    chi, L2.inner_indicatorConstLp_one, L2.inner_def]

/-- Sum the Green identities after using the bulk heat equations. The
external flux terms vanish by the two different wall conditions. -/
theorem two_phase_ibp (h : u.Laws) (ht : t ∈ u.times)
    (f : X → ℝ) (g : X → X) (tr w : Bool → X → ℝ)
    (hg : ∀ s, u.Green s t f g (tr s) (w s))
    (hz : ∀ s, ∀ᵐ x ∂u.wall.restrict (u.wallPart s t), x ∈ u.driven → w s x = 0)
    (hm : tr true =ᵐ[u.face t] tr false)
    (hi : Integrable (fun x => ⟪g x, u.K t x (u.grad t x)⟫) u.μ) :
    (∫ x in u.region true t, f x * u.rate true t x ∂u.μ) +
    (∫ x in u.region false t, f x * u.rate false t x ∂u.μ) +
    (∫ x, ⟪g x, u.K t x (u.grad t x)⟫ ∂u.μ) =
    ∫ x, tr true x * (u.latent * u.speed t x) ∂u.face t := by
  have each (s : Bool) :
      (∫ x in u.region s t, f x * u.rate s t x ∂u.μ) +
      (∫ x in u.region s t, ⟪g x, u.K t x (u.grad t x)⟫ ∂u.μ) =
      orientation s * (∫ x, tr s x * u.normalFlux s t x ∂u.face t) := by
    have eqn : (∫ x in u.region s t, f x * u.rate s t x ∂u.μ) =
        ∫ x in u.region s t, f x * divergence (u.flux s t) x ∂u.μ := by
      apply integral_congr_ae
      filter_upwards [h.heatEquation t ht s] with x hx
      rw [hx]
    have wallZero : (∫ x in u.wallPart s t, w s x * u.wallFlux s t x ∂u.wall) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hz s, h.neumann t ht s] with x hd hn
      by_cases hx : x ∈ u.driven
      · simp [hd hx]
      · simp [hn hx]
    rw [eqn, (hg s).identity, wallZero, add_zero]
  have jump : (∫ x, tr true x * (u.latent * u.speed t x) ∂u.face t) =
      (∫ x, tr true x * u.normalFlux true t x ∂u.face t) -
      (∫ x, tr false x * u.normalFlux false t x ∂u.face t) := by
    rw [← integral_sub (hg true).faceInt (hg false).faceInt]
    apply integral_congr_ae
    filter_upwards [hm, h.stefan t ht] with x hx hj
    rw [← hj, hx, mul_sub]
  rw [jump, ← integral_add_compl (u.measurable t) hi]
  have hs := each true
  have hl := each false
  simp only [orientation, region, Bool.false_eq_true, ite_true, ite_false] at hs hl ⊢
  linarith only [hs, hl]

/-- Gibbs–Thomson substitution into the remaining interface flux. -/
theorem interface_work (h : u.Evolution) (ht : t ∈ u.times) :
    (∫ x, u.temp true t x * (u.latent * u.speed t x) ∂u.face t) =
    u.latent * u.subcool * u.sweep t - u.melt * u.curvatureWork t -
    u.latent * u.beta * u.speedSq t := by
  unfold sweep curvatureWork speedSq
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((h.speedInt t ht).const_mul _) ((h.curvInt t ht).const_mul _),
    ← integral_sub (((h.speedInt t ht).const_mul _).sub' ((h.curvInt t ht).const_mul _))
      ((h.squareInt t ht).const_mul _)]
  apply integral_congr_ae
  filter_upwards [h.gibbsThomson t ht] with x hx
  rw [hx]
  have := u.latent_pos
  field_simp

/-- Step 1. Equal capacities and matching traces remove the moving-interface
term in the sum of the two heat transports. -/
theorem sensible_deriv (h : u.Evolution) (ht : t ∈ u.times) :
    HasDerivWithinAt u.sensible
      (u.latent * u.subcool * u.sweep t - u.melt * u.curvatureWork t -
        u.latent * u.beta * u.speedSq t - u.bulk t) u.times t := by
  have jump :
      (∫ x, u.cap / 2 * u.temp true t x ^ 2 * u.speed t x ∂u.face t) =
      (∫ x, u.cap / 2 * u.temp false t x ^ 2 * u.speed t x ∂u.face t) := by
    apply integral_congr_ae
    filter_upwards [h.matching t ht] with x hx
    rw [hx]
  have ibp := two_phase_ibp h.toLaws ht (u.theta t) (u.grad t)
    (fun s => u.temp s t) (fun s => u.temp s t) (h.heatGreen t ht)
    (h.dirichlet t ht) (h.matching t ht) (h.powerInt t ht)
  rw [interface_work h ht] at ibp
  rw [u.sensible_split]
  apply ((h.heat t ht true).add (h.heat t ht false)).congr_deriv
  rw [jump]
  simp only [orientation, ite_true, Bool.false_eq_true, ite_false, bulk, power]
  linarith only [ibp]

/-- Step 2. The Herring–Young work on the contact curve is exactly
opposite to the rate of change of the wall contribution. -/
theorem surface_deriv (h : u.Evolution) (ht : t ∈ u.times) :
    HasDerivWithinAt u.surface (u.curvatureWork t) u.times t := by
  have cancel :
      (∫ x, ⟪u.lineForce t x, u.contactSpeed t x • u.wallConormal t x⟫ ∂u.line t) =
        -u.wallCost * ∫ x, u.contactSpeed t x ∂u.line t := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [h.young t ht] with x hx
    rw [real_inner_smul_right, hx, mul_comm]
  apply ((h.firstVariation t ht).add ((h.wall t ht).const_mul u.wallCost)).congr_deriv
  rw [cancel]
  ring

theorem free_deriv (h : u.Evolution) (ht : t ∈ u.times) :
    HasDerivWithinAt u.free (-u.dissipation t) u.times t := by
  apply (((surface_deriv h ht).add ((sensible_deriv h ht).div_const u.melt)).sub
    ((h.volume t ht).const_mul u.drive)).congr_deriv
  unfold drive dissipation kinCoeff
  have := u.melt_pos
  field_simp
  ring

/-- The distributional Stefan equation evaluated on a fixed test. The
interface flux is cancelled by transport of the solid indicator. -/
theorem pairing_deriv (h : u.Evolution) {ψ : Test u.μ} (p : u.FixedTest ψ)
    (ht : t ∈ u.times) :
    HasDerivWithinAt (u.pairing ψ) (-u.work ψ t) u.times t := by
  have jump :
      (∫ x, u.cap * u.temp true t x * ψ.trace t x * u.speed t x ∂u.face t) =
      (∫ x, u.cap * u.temp false t x * ψ.trace t x * u.speed t x ∂u.face t) := by
    apply integral_congr_ae
    filter_upwards [h.matching t ht] with x hx
    rw [hx]
  have ibp := two_phase_ibp h.toLaws ht ψ.val ψ.grad
    (fun _ => ψ.trace t) (fun _ => ψ.wall) (p.green t ht)
    (p.traceZero t ht) (EventuallyEq.refl _ _) (p.crossInt t ht)
  have face :
      (∫ x, ψ.trace t x * (u.latent * u.speed t x) ∂u.face t) =
      u.latent * ∫ x, ψ.trace t x * u.speed t x ∂u.face t := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ (fun _ => mul_left_comm _ _ _)
  rw [face] at ibp
  rw [u.pairing_split]
  apply (((p.reynolds t ht true).add (p.reynolds t ht false)).sub
    ((p.indicator t ht).const_mul u.latent)).congr_deriv
  rw [jump]
  simp only [orientation, ite_true, Bool.false_eq_true, ite_false, work, cross]
  linarith only [ibp]

theorem vol_limit (h : u.Regular) : Tendsto u.vol (𝓝[>] 0) (𝓝 (u.vol 0)) := by
  rw [show u.vol = fun r => ‖u.chi r‖ ^ 2 from funext u.vol_eq]
  exact h.chiLimit.norm.pow 2

theorem excess_limit (h : u.Regular) : Tendsto u.excess (𝓝[>] 0) (𝓝 (u.excess 0)) := by
  exact (tendsto_const_nhds.mul (h.thetaLimit.norm.pow 2)).div_const u.melt

theorem enthalpy_limit (h : u.Regular) :
    Tendsto u.enthalpy (𝓝[>] 0) (𝓝 (u.enthalpy 0)) := by
  exact (tendsto_const_nhds.smul h.thetaLimit).sub (tendsto_const_nhds.smul h.chiLimit)

theorem free_limit (h : u.Regular) : Tendsto u.free (𝓝[>] 0) (𝓝 (u.free 0)) :=
  (h.surfaceLimit.add (excess_limit h)).sub (tendsto_const_nhds.mul (vol_limit h))

theorem closed_cont {f : ℝ → ℝ} {d : ℝ → ℝ}
    (lim : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (der : ∀ r ∈ u.times, HasDerivWithinAt f (d r) u.times r) :
    ContinuousOn f (Icc 0 u.stop) := by
  intro r hr
  rcases hr.1.eq_or_lt with he|hp
  · subst r
    exact (continuousWithinAt_Ioi_iff_Ici.mp lim).mono Icc_subset_Ici_self
  · apply (continuousWithinAt_inter (Ioi_mem_nhds hp)).mp
    exact (der r ⟨hp, hr.2⟩).continuousWithinAt.mono (fun _ hx => ⟨hx.2, hx.1.2⟩)

theorem free_cont (h : u.Evolution) : ContinuousOn u.free (Icc 0 u.stop) :=
  closed_cont (d := fun r => -u.dissipation r) (free_limit h.toRegular)
    (fun _ hr => free_deriv h hr)

theorem vol_cont (h : u.Evolution) : ContinuousOn u.vol (Icc 0 u.stop) :=
  closed_cont (vol_limit h.toRegular) h.volume

theorem pairing_cont (h : u.Evolution) {ψ : Test u.μ} (p : u.FixedTest ψ) :
    ContinuousOn (u.pairing ψ) (Icc 0 u.stop) := by
  apply closed_cont (d := fun r => -u.work ψ r) _ (fun _ hr => pairing_deriv h p hr)
  exact (enthalpy_limit h.toRegular).inner tendsto_const_nhds

theorem bulk_nonneg (h : u.Laws) (t : ℝ) : 0 ≤ u.bulk t := by
  apply integral_nonneg_of_ae
  filter_upwards [h.positive true, h.positive false] with x hs hl
  unfold power K
  cases u.phase t x
  · exact hl _
  · exact hs _

theorem speedSq_nonneg (u : Flow) (t : ℝ) : 0 ≤ u.speedSq t :=
  integral_nonneg fun _ => sq_nonneg _

theorem kinCoeff_nonneg (u : Flow) : 0 ≤ u.kinCoeff :=
  div_nonneg (mul_nonneg u.latent_pos.le u.beta_nn) u.melt_pos.le

theorem dissipation_nonneg (h : u.Laws) (t : ℝ) : 0 ≤ u.dissipation t :=
  add_nonneg (div_nonneg (bulk_nonneg h t) u.melt_pos.le)
    (mul_nonneg u.kinCoeff_nonneg (u.speedSq_nonneg t))

theorem free_antitone (h : u.Evolution) : AntitoneOn u.free (Icc 0 u.stop) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (free_cont h)
  · rw [interior_Icc]
    exact fun r hr => (free_deriv h ⟨hr.1, hr.2.le⟩).differentiableWithinAt.mono
      Ioo_subset_Ioc_self
  · rw [interior_Icc]
    intro r hr
    rw [((free_deriv h ⟨hr.1, hr.2.le⟩).hasDerivAt (Ioc_mem_nhds hr.1 hr.2)).deriv]
    exact neg_nonpos.mpr (dissipation_nonneg h.toLaws r)

/-- A nonnegative derivative with a continuous primitive on the closed
interval is integrable even if it blows up at zero. -/
theorem total_dissipation (h : u.Evolution) (ht : t ∈ Icc 0 u.stop) :
    IntervalIntegrable u.dissipation volume 0 t ∧
      (∫ r in (0 : ℝ)..t, u.dissipation r) = u.free 0 - u.free t := by
  have c : ContinuousOn (fun r => -u.free r) (Icc 0 t) :=
    (free_cont h).neg.mono (Icc_subset_Icc le_rfl ht.2)
  have d : ∀ r ∈ Ioo 0 t, HasDerivAt (fun x => -u.free x) (u.dissipation r) r := by
    intro r hr
    have hm : r < u.stop := hr.2.trans_le ht.2
    simpa only [neg_neg] using!
      ((free_deriv h ⟨hr.1, hm.le⟩).hasDerivAt (Ioc_mem_nhds hr.1 hm)).neg
  have i := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
    (intervalIntegral.integrableOn_deriv_of_nonneg c d
      (fun r _ => dissipation_nonneg h.toLaws r))
  refine ⟨i, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 c d i]
  ring

theorem finite_of_dominated {f g : ℝ → ℝ} (ht : t ∈ Icc 0 u.stop)
    (c : ContinuousOn f u.times) (hg : IntervalIntegrable g volume 0 t)
    (hf : ∀ r ∈ u.times, 0 ≤ f r) (hd : ∀ r ∈ u.times, f r ≤ g r) :
    IntervalIntegrable f volume 0 t := by
  have sub : Ioc 0 t ⊆ u.times := Ioc_subset_Ioc le_rfl ht.2
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
  apply hg.1.integrable.mono' ((c.mono sub).aestronglyMeasurable measurableSet_Ioc)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
  rw [Real.norm_of_nonneg (hf r (sub hr))]
  exact hd r (sub hr)

theorem bulk_finite (h : u.Evolution) (ht : t ∈ Icc 0 u.stop) :
    IntervalIntegrable u.bulk volume 0 t := by
  apply finite_of_dominated ht h.bulkCont
    ((total_dissipation h ht).1.const_mul u.melt) (fun r _ => bulk_nonneg h.toLaws r)
  intro r _
  have hm := u.melt_pos
  change u.bulk r ≤ u.melt * (u.bulk r / u.melt + u.kinCoeff * u.speedSq r)
  rw [mul_add, mul_div_cancel₀ _ hm.ne']
  exact le_add_of_nonneg_right (mul_nonneg hm.le
    (mul_nonneg u.kinCoeff_nonneg (u.speedSq_nonneg r)))

theorem kinetic_finite (h : u.Evolution) (ht : t ∈ Icc 0 u.stop) (hb : 0 < u.beta) :
    IntervalIntegrable u.speedSq volume 0 t := by
  apply finite_of_dominated ht h.speedSqCont
    ((total_dissipation h ht).1.div_const u.kinCoeff) (fun r _ => u.speedSq_nonneg r)
  intro r _
  have hk : 0 < u.kinCoeff := div_pos (mul_pos u.latent_pos hb) u.melt_pos
  rw [le_div_iff₀ hk, mul_comm, dissipation]
  exact le_add_of_nonneg_left (div_nonneg (bulk_nonneg h.toLaws r) u.melt_pos.le)

theorem kinetic_zero (u : Flow) (hz : u.beta = 0) (t : ℝ) : u.kinetic t = 0 :=
  ite_eq_left hz

theorem kinetic_pos_formula (u : Flow) (hb : 0 < u.beta) (t : ℝ) :
    u.kinetic t = u.kinCoeff * u.velocityIntegral t :=
  ite_eq_right hb.ne'

theorem kinetic_nonneg (u : Flow) (ht : 0 ≤ t) : 0 ≤ u.kinetic t := by
  rcases u.beta_nn.eq_or_lt with hz|hb
  · exact (u.kinetic_zero hz.symm t).ge
  rw [u.kinetic_pos_formula hb]
  exact mul_nonneg u.kinCoeff_nonneg
    (intervalIntegral.integral_nonneg_of_forall ht u.speedSq_nonneg)

/-- The zero-kinetics case is split before the time integral is expanded.
In particular no finite unweighted velocity integral at zero is needed. -/
theorem dissipation_split (h : u.Evolution) (ht : t ∈ Icc 0 u.stop) :
    (∫ r in (0 : ℝ)..t, u.dissipation r) = u.diffusion t / u.melt + u.kinetic t := by
  rcases u.beta_nn.eq_or_lt with hz|hb
  · simp only [dissipation, kinCoeff, u.kinetic_zero hz.symm, ← hz, mul_zero,
      zero_div, zero_mul, add_zero, intervalIntegral.integral_div, diffusion]
  · unfold dissipation
    rw [intervalIntegral.integral_add ((bulk_finite h ht).div_const _)
        ((kinetic_finite h ht hb).const_mul _),
      intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
      u.kinetic_pos_formula hb]
    rfl

/-- Theorem 5, Part 1, equation gt_balance, including t = 0. -/
theorem balance (h : u.Evolution) (ht : t ∈ Icc 0 u.stop) :
    u.surface t - u.surface 0 + u.excess t + u.diffusion t / u.melt + u.kinetic t =
      u.drive * u.gain t + u.excess 0 := by
  have eq := (total_dissipation h ht).2
  rw [dissipation_split h ht, free, free] at eq
  unfold gain
  linarith only [eq]

theorem excess_nonneg (u : Flow) (t : ℝ) : 0 ≤ u.excess t :=
  div_nonneg (mul_nonneg (half_pos u.cap_pos).le (sq_nonneg _)) u.melt_pos.le

theorem cold_start (u : Flow) (hz : u.theta 0 = 0) : u.excess 0 = 0 := by
  simp [excess, sensible, hz]

/-- Strict coercivity on the unit sphere follows from compactness. -/
theorem gamma_min (h : u.Regular) :
    ∃ m : ℝ, 0 < m ∧ (∀ v : X, ‖v‖ = 1 → m ≤ u.gamma v) ∧
      ∃ n : X, ‖n‖ = 1 ∧ u.gamma n = m := by
  obtain ⟨n, hn, hmin⟩ := (isCompact_sphere (0 : X) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) h.gammaContinuous
  have hn' : ‖n‖ = 1 := by simpa [Metric.mem_sphere] using hn
  refine ⟨u.gamma n, h.gammaPos n hn', ?_, n, hn', rfl⟩
  exact fun v hv => hmin (by simpa [Metric.mem_sphere] using hv : v ∈ Metric.sphere (0 : X) 1)

theorem area_nonneg (u : Flow) (t : ℝ) : 0 ≤ u.area t := measureReal_nonneg

theorem density_bound (h : u.Regular) (ht : t ∈ u.times) {m : ℝ}
    (hmin : ∀ v : X, ‖v‖ = 1 → m ≤ u.gamma v) :
    m * u.area t ≤ u.anisotropic t := by
  let _ := u.faceFinite t
  have hconst : (∫ _ : X, m ∂u.face t) = m * u.area t := by
    rw [integral_const, smul_eq_mul, mul_comm, area]
  rw [← hconst]
  apply integral_mono_ae (integrable_const _) (h.densityInt t ht)
  filter_upwards [h.normal t ht] with x hx
  exact hmin _ hx

theorem drive_bound (u : Flow) (t : ℝ) :
    u.drive * u.gain t ≤ u.latent * |u.subcool| / u.melt * u.μ.real univ := by
  let _ := u.finite
  have bound (r : ℝ) : u.vol r ≤ u.μ.real univ := measureReal_mono (subset_univ _)
  have nn (r : ℝ) : 0 ≤ u.vol r := measureReal_nonneg
  have size : |u.gain t| ≤ u.μ.real univ := by
    unfold gain
    exact abs_le.mpr ⟨by linarith only [nn t, bound 0], by linarith only [nn 0, bound t]⟩
  refine (le_abs_self _).trans ?_
  rw [abs_mul, drive, abs_div, abs_mul, abs_of_pos u.latent_pos, abs_of_pos u.melt_pos]
  exact mul_le_mul_of_nonneg_left size
    (div_nonneg (mul_nonneg u.latent_pos.le (abs_nonneg _)) u.melt_pos.le)

theorem wall_bound (u : Flow) (t : ℝ) :
    -(u.wallCost * u.wetted t) ≤ |u.wallCost| * u.wall.real univ := by
  let _ := u.wallFinite
  refine (neg_le_abs _).trans ?_
  rw [abs_mul, abs_of_nonneg (show 0 ≤ u.wetted t from measureReal_nonneg)]
  exact mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) (abs_nonneg _)

/-- The explicit bound in Step 2, allowing either sign of subcooling
or of the difference of wall energies. -/
theorem area_le (h : u.Evolution) (ht : t ∈ u.times) {m : ℝ} (hm : 0 < m)
    (hmin : ∀ v : X, ‖v‖ = 1 → m ≤ u.gamma v) :
    u.area t ≤ u.areaBound m := by
  have mono := free_antitone h ⟨le_rfl, u.stop_pos.le⟩ ⟨ht.1.le, ht.2⟩ ht.1.le
  have drv := u.drive_bound t
  rw [free, free, surface] at mono
  unfold gain at drv
  rw [areaBound, inv_mul_eq_div, le_div_iff₀ hm]
  linarith only [mono, drv, density_bound h.toRegular ht hmin, u.excess_nonneg t, u.wall_bound t]

theorem area_bounded (h : u.Evolution) :
    BddAbove (u.area '' u.times) := by
  obtain ⟨m, hm, hmin, _⟩ := gamma_min h.toRegular
  refine ⟨u.areaBound m, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact area_le h ht hm hmin

theorem area_sup_le (h : u.Evolution) {m : ℝ} (hm : 0 < m)
    (hmin : ∀ v : X, ‖v‖ = 1 → m ≤ u.gamma v) :
    sSup (u.area '' u.times) ≤ u.areaBound m := by
  refine csSup_le ?_ ?_
  · exact ⟨u.area u.stop, u.stop, ⟨u.stop_pos, le_rfl⟩, rfl⟩
  rintro _ ⟨t, ht, rfl⟩
  exact area_le h ht hm hmin

theorem area_finite (h : u.Evolution) (ht : t ∈ Icc 0 u.stop) :
    IntervalIntegrable u.area volume 0 t := by
  obtain ⟨m, hm, hmin, _⟩ := gamma_min h.toRegular
  exact finite_of_dominated ht h.areaCont (intervalIntegrable_const (c := u.areaBound m))
    (fun r _ => u.area_nonneg r) (fun _ hr => area_le h hr hm hmin)

/-! ## Time and space Cauchy–Schwarz -/

/-- Integrate all the scalar quadratic inequalities, then take the
discriminant. This also handles a zero factor. No bound on F' at a is used. -/
theorem integrated_cs {a b : ℝ} {F P D E : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn F (Icc a b)) (hd : ∀ r ∈ Ioo a b, HasDerivAt F (P r) r)
    (hi : IntervalIntegrable D volume a b) (hj : IntervalIntegrable E volume a b)
    (hq : ∀ r ∈ Ioo a b, ∀ q : ℝ, 2 * q * P r ≤ D r + q ^ 2 * E r) :
    IntervalIntegrable P volume a b ∧ (∫ r in a..b, P r) = F b - F a ∧
    (F b - F a) ^ 2 ≤ (∫ r in a..b, E r) * ∫ r in a..b, D r := by
  have ip : IntervalIntegrable P volume a b := by
    have meas : AEStronglyMeasurable P (volume.restrict (Ioo a b)) := by
      apply (aestronglyMeasurable_deriv F _).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact (hd r hr).deriv
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    have isum := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp (hi.add hj)
    apply isum.integrable.mono' meas
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    simp only [Real.norm_eq_abs]
    have h₁ := hq r hr 1
    have h₂ := hq r hr (-1)
    exact abs_le.mpr ⟨by linarith only [h₁, h₂], by linarith only [h₁, h₂]⟩
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hd ip
  refine ⟨ip, ftc, ?_⟩
  have quad (q : ℝ) : 0 ≤ (∫ r in a..b, E r) * (q * q) +
      (-2 * (F b - F a)) * q + ∫ r in a..b, D r := by
    have hint : IntervalIntegrable (fun r => D r + q ^ 2 * E r) volume a b :=
      hi.add (hj.const_mul _)
    have hb := intervalIntegral.integral_mono_on_of_le_Ioo hab
      (ip.const_mul (2 * q)) hint (fun r hr => hq r hr q)
    rw [intervalIntegral.integral_add hi (hj.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ftc] at hb
    linarith only [hb]
  have disc := discrim_le_zero quad
  unfold discrim at disc
  linarith only [disc]

/-- Square completion for a tensor which can depend on the point and phase. -/
theorem tensor_square (K M : Tensor) (a b : X)
    (pos : ∀ v, 0 ≤ ⟪v, K v⟫)
    (symm : ∀ v w, ⟪v, K w⟫ = ⟪w, K v⟫)
    (dom : ∀ v, ⟪v, K v⟫ ≤ ⟪v, M v⟫) (q : ℝ) :
    (-2 * q) * ⟪b, K a⟫ ≤ ⟪a, K a⟫ + q ^ 2 * ⟪b, M b⟫ := by
  have hp := pos (a + q • b)
  rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    symm a b] at hp
  linarith only [hp, mul_le_mul_of_nonneg_left (dom b) (sq_nonneg q)]

theorem form_nonneg (h : u.Laws) (ψ : Test u.μ) : 0 ≤ u.form ψ ψ := by
  apply integral_nonneg_of_ae
  filter_upwards [h.positive true, h.dominates true] with x pos dom
  exact (pos _).trans (dom _)

theorem negNorm_sq (h : u.Laws) (e : u.Elliptic) (f : H u.μ) :
    u.negNorm e f ^ 2 = u.form (e.solve f) (e.solve f) :=
  Real.sq_sqrt (form_nonneg h _)

theorem work_bound (h : u.Evolution) {ψ : Test u.μ} (p : u.FixedTest ψ)
    (ht : t ∈ u.times) (q : ℝ) :
    2 * q * (-u.work ψ t) ≤ u.bulk t + q ^ 2 * u.form ψ ψ := by
  rw [mul_neg, ← neg_mul, ← neg_mul, work, bulk, form,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add (h.powerInt t ht) (p.majorInt.const_mul _)]
  apply integral_mono_ae ((p.crossInt t ht).const_mul _)
    ((h.powerInt t ht).add (p.majorInt.const_mul _))
  filter_upwards [h.positive true, h.positive false, h.symmetric true, h.symmetric false,
    h.dominates true, h.dominates false] with x ps pl ss sl ds dl
  simp only [Pi.add_apply]
  unfold cross power K
  cases u.phase t x
  · exact tensor_square _ _ _ _ pl sl dl _
  · exact tensor_square _ _ _ _ ps ss ds _

theorem speed_bound (h : u.Regular) (ht : t ∈ u.times) (q : ℝ) :
    2 * q * u.sweep t ≤ u.speedSq t + q ^ 2 * u.area t := by
  let _ := u.faceFinite t
  have ha : q ^ 2 * u.area t = ∫ _ : X, q ^ 2 ∂u.face t := by
    rw [integral_const, smul_eq_mul, mul_comm, area]
  rw [ha, sweep, speedSq, ← integral_const_mul,
    ← integral_add (h.squareInt t ht) (integrable_const _)]
  apply integral_mono_ae ((h.speedInt t ht).const_mul _)
    ((h.squareInt t ht).add (integrable_const _))
  exact ae_of_all _ fun x => by
    simp only [Pi.add_apply]
    linarith only [sq_nonneg (u.speed t x - q)]

/-- Endpoint convergence of genuine integrals, after integrability
has been proved. -/
theorem cutoff_limit {f : ℝ → ℝ} (ht : 0 < t) (hi : IntervalIntegrable f volume 0 t) :
    Tendsto (fun a => ∫ r in a..t, f r) (𝓝[>] 0) (𝓝 (∫ r in (0 : ℝ)..t, f r)) := by
  have c := intervalIntegral.continuousOn_primitive_interval_left
    ((intervalIntegrable_iff' (f := f)).mp hi)
  rw [uIcc_of_le ht.le] at c
  rw [← nhdsWithin_Ioc_eq_nhdsGT ht]
  exact (c _ ⟨le_rfl, ht.le⟩).mono Ioc_subset_Icc_self

theorem diffusion_limit (h : u.Evolution) (ht : t ∈ u.times) :
    Tendsto (fun a => ∫ r in a..t, u.bulk r) (𝓝[>] 0) (𝓝 (u.diffusion t)) :=
  cutoff_limit ht.1 (bulk_finite h ⟨ht.1.le, ht.2⟩)

theorem velocity_limit (h : u.Evolution) (ht : t ∈ u.times) (hb : 0 < u.beta) :
    Tendsto (fun a => ∫ r in a..t, u.speedSq r) (𝓝[>] 0) (𝓝 (u.velocityIntegral t)) :=
  cutoff_limit ht.1 (kinetic_finite h ⟨ht.1.le, ht.2⟩ hb)

theorem area_limit (h : u.Evolution) (ht : t ∈ u.times) :
    Tendsto (fun a => ∫ r in a..t, u.area r) (𝓝[>] 0) (𝓝 (u.areaIntegral t)) :=
  cutoff_limit ht.1 (area_finite h ⟨ht.1.le, ht.2⟩)

/-- The fixed-test estimate holds on every positive-time truncation and
also directly down to zero by continuity of the L² pairing there. -/
theorem pairing_cs (h : u.Evolution) {ψ : Test u.μ} (p : u.FixedTest ψ)
    {a : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ u.stop) :
    IntervalIntegrable (u.work ψ) volume a t ∧
    -(∫ r in a..t, u.work ψ r) = ⟪u.enthalpy t - u.enthalpy a, ψ.val⟫ ∧
    ⟪u.enthalpy t - u.enthalpy a, ψ.val⟫ ^ 2 ≤
      (t - a) * u.form ψ ψ * ∫ r in a..t, u.bulk r := by
  have hi := (bulk_finite h ⟨ha.trans hat, ht⟩).mono_set'
    (show uIoc a t ⊆ uIoc 0 t by
      rw [uIoc_of_le hat, uIoc_of_le (ha.trans hat)]
      exact Ioc_subset_Ioc ha le_rfl)
  have inTime : ∀ r ∈ Ioo a t, r ∈ u.times :=
    fun _ hr => ⟨ha.trans_lt hr.1, hr.2.le.trans ht⟩
  have cs := integrated_cs (F := u.pairing ψ) (P := fun r => -u.work ψ r) hat
    ((pairing_cont h p).mono (Icc_subset_Icc ha ht))
    (fun r hr => (pairing_deriv h p (inTime r hr)).hasDerivAt
      (Ioc_mem_nhds (inTime r hr).1 (hr.2.trans_le ht)))
    hi (intervalIntegrable_const (c := u.form ψ ψ))
    (fun r hr => work_bound h p (inTime r hr))
  rw [intervalIntegral.integral_const, smul_eq_mul] at cs
  rw [inner_sub_left]
  rw [intervalIntegral.integral_neg] at cs
  refine ⟨?_, cs.2.1, cs.2.2⟩
  simpa only [Pi.neg_def, neg_neg] using! cs.1.neg

theorem potential_flux (h : u.Evolution) (e : u.Elliptic)
    {a : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ u.stop) :
    (∫ r in a..t, u.work (e.solve (u.enthalpy t - u.enthalpy a)) r) ^ 2 =
      u.negNorm e (u.enthalpy t - u.enthalpy a) ^ 4 := by
  let f := u.enthalpy t - u.enthalpy a
  have id := (pairing_cs h (e.tests _ (e.mem f)) ha hat ht).2.1
  rw [← e.variational f _ (e.mem f), ← negNorm_sq h.toLaws] at id
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ← id, neg_sq]

theorem potential_cs (h : u.Evolution) (e : u.Elliptic)
    {a : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ u.stop) :
    u.negNorm e (u.enthalpy t - u.enthalpy a) ^ 4 ≤
      (t - a) * u.negNorm e (u.enthalpy t - u.enthalpy a) ^ 2 *
        ∫ r in a..t, u.bulk r := by
  let f := u.enthalpy t - u.enthalpy a
  have cs := (pairing_cs h (e.tests _ (e.mem f)) ha hat ht).2.2
  rw [← e.variational f _ (e.mem f)] at cs
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, negNorm_sq h.toLaws]
  exact cs

/-- Theorem 5, Step 3, with the zero-norm case included. -/
theorem diffusion_lower_on (h : u.Evolution) (e : u.Elliptic)
    {a : ℝ} (ha : 0 ≤ a) (hat : a < t) (ht : t ≤ u.stop) :
    u.negNorm e (u.enthalpy t - u.enthalpy a) ^ 2 / (t - a) ≤
      ∫ r in a..t, u.bulk r := by
  have cs := potential_cs h e ha hat.le ht
  rw [div_le_iff₀ (sub_pos.mpr hat)]
  rcases (sq_nonneg (u.negNorm e (u.enthalpy t - u.enthalpy a))).eq_or_lt with hz|hp
  · rw [← hz]
    exact mul_nonneg (intervalIntegral.integral_nonneg_of_forall hat.le
      (bulk_nonneg h.toLaws)) (sub_nonneg.mpr hat.le)
  apply le_of_mul_le_mul_left _ hp
  linarith only [cs]

theorem diffusion_lower (h : u.Evolution) (e : u.Elliptic) (ht : t ∈ u.times) :
    u.negNorm e (u.deltaH t) ^ 2 / t ≤ u.diffusion t := by
  simpa only [sub_zero] using! diffusion_lower_on h e (a := 0) le_rfl ht.1 ht.2

theorem correction_le (h : u.Evolution) (e : u.Elliptic) (ht : t ∈ u.times) :
    u.correction e t ≤ u.diffusion t / u.melt := by
  have lb := div_le_div_of_nonneg_right (diffusion_lower h e ht) u.melt_pos.le
  unfold correction
  convert lb using 1
  ring

theorem correction_nonneg (u : Flow) (e : u.Elliptic) (ht : 0 < t) :
    0 ≤ u.correction e t :=
  mul_nonneg (one_div_nonneg.mpr (mul_pos u.melt_pos ht).le) (sq_nonneg _)

/-- General surface-energy ceiling, equation gt_tight. -/
theorem tight (h : u.Evolution) (e : u.Elliptic) (ht : t ∈ u.times) :
    u.surface t - u.surface 0 ≤ u.drive * u.gain t + u.excess 0 -
      u.correction e t - u.kinetic t := by
  linarith only [balance h ⟨ht.1.le, ht.2⟩, u.excess_nonneg t, correction_le h e ht]

/-- An interval with finite squared speed, including any positive-time
truncation in the nonkinetic case. -/
theorem swept_cs (h : u.Evolution) {a : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ u.stop)
    (hi : IntervalIntegrable u.speedSq volume a t) :
    IntervalIntegrable u.sweep volume a t ∧
    (∫ r in a..t, u.sweep r) = u.vol t - u.vol a ∧
    (u.vol t - u.vol a) ^ 2 ≤
      (∫ r in a..t, u.area r) * ∫ r in a..t, u.speedSq r := by
  have hj := (area_finite h ⟨ha.trans hat, ht⟩).mono_set'
    (show uIoc a t ⊆ uIoc 0 t by
      rw [uIoc_of_le hat, uIoc_of_le (ha.trans hat)]
      exact Ioc_subset_Ioc ha le_rfl)
  have inTime : ∀ r ∈ Ioo a t, r ∈ u.times :=
    fun _ hr => ⟨ha.trans_lt hr.1, hr.2.le.trans ht⟩
  exact integrated_cs hat ((vol_cont h).mono (Icc_subset_Icc ha ht))
    (fun r hr => (h.volume r (inTime r hr)).hasDerivAt
      (Ioc_mem_nhds (inTime r hr).1 (hr.2.trans_le ht))) hi hj
    (fun r hr => speed_bound h.toRegular (inTime r hr))

/-- The endpoint sweep identity as an improper limit for both kinetic regimes.
No time-integrability of the unweighted squared speed at zero is used. -/
theorem sweep_limit (h : u.Evolution) (ht : t ∈ u.times) :
    Tendsto (fun a => ∫ r in a..t, u.sweep r) (𝓝[>] 0) (𝓝 (u.gain t)) := by
  apply (tendsto_const_nhds.sub (vol_limit h.toRegular)).congr'
  filter_upwards [Ioc_mem_nhdsGT ht.1] with a ha
  have hi : IntervalIntegrable u.speedSq volume a t :=
    ContinuousOn.intervalIntegrable_of_Icc ha.2
      (h.speedSqCont.mono fun r hr => ⟨ha.1.trans_le hr.1, hr.2.trans ht.2⟩)
  exact (swept_cs h ha.1.le ha.2 ht.2 hi).2.1.symm

/-- Equation gt_kin_cs. Both factors have separately proved integrability. -/
theorem kinetic_cs (h : u.Evolution) (ht : t ∈ u.times) (hb : 0 < u.beta) :
    u.gain t ^ 2 ≤ u.areaIntegral t * u.velocityIntegral t :=
  (swept_cs h le_rfl ht.1.le ht.2 (kinetic_finite h ⟨ht.1.le, ht.2⟩ hb)).2.2

theorem areaIntegral_nonneg (u : Flow) (ht : 0 ≤ t) : 0 ≤ u.areaIntegral t :=
  intervalIntegral.integral_nonneg_of_forall ht u.area_nonneg

/-- The signed gain is zero if there was zero area-time. This proof
uses only local velocity-square integrability, even when beta is zero. -/
theorem gain_zero_of_no_area (h : u.Evolution) (ht : t ∈ u.times)
    (hz : u.areaIntegral t = 0) : u.gain t = 0 := by
  have eq : u.vol =ᶠ[𝓝[>] (0 : ℝ)] fun _ => u.vol t := by
    filter_upwards [Ioc_mem_nhdsGT ht.1] with a ha
    have hi : IntervalIntegrable u.speedSq volume a t :=
      ContinuousOn.intervalIntegrable_of_Icc ha.2
        (h.speedSqCont.mono fun r hr => ⟨ha.1.trans_le hr.1, hr.2.trans ht.2⟩)
    have bound : (∫ r in a..t, u.area r) ≤ u.areaIntegral t :=
      intervalIntegral.integral_mono_interval ha.1.le ha.2 le_rfl
        (ae_of_all _ u.area_nonneg) (area_finite h ⟨ht.1.le, ht.2⟩)
    have z := le_antisymm (bound.trans hz.le)
      (intervalIntegral.integral_nonneg_of_forall ha.2 u.area_nonneg)
    have cs := (swept_cs h ha.1.le ha.2 ht.2 hi).2.2
    rw [z, zero_mul] at cs
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm cs (sq_nonneg _)))).symm
  exact sub_eq_zero.mpr
    (tendsto_nhds_unique (vol_limit h.toRegular) (tendsto_const_nhds.congr' eq.symm)).symm

theorem areaIntegral_pos (h : u.Evolution) (ht : t ∈ u.times) (hv : u.gain t ≠ 0) :
    0 < u.areaIntegral t :=
  (u.areaIntegral_nonneg ht.1.le).lt_of_ne
    (fun hz => hv (gain_zero_of_no_area h ht hz.symm))

theorem meanSpeed_pos (h : u.Evolution) (ht : t ∈ u.times) (hv : 0 < u.gain t) :
    0 < u.meanSpeed t :=
  div_pos hv (areaIntegral_pos h ht hv.ne')

/-- The bound is signed, with no growth hypothesis. At beta = 0 both
sides vanish and the proof has no velocity-integrability premise. -/
theorem kinetic_lower (h : u.Evolution) (ht : t ∈ u.times) (ha : 0 < u.areaIntegral t) :
    u.kinCoeff * u.gain t * u.meanSpeed t ≤ u.kinetic t := by
  rcases u.beta_nn.eq_or_lt with hz|hb
  · simp [u.kinetic_zero hz.symm, kinCoeff, ← hz]
  rw [u.kinetic_pos_formula hb, mul_assoc, meanSpeed, ← mul_div_assoc, ← sq]
  apply mul_le_mul_of_nonneg_left _ u.kinCoeff_nonneg
  rw [div_le_iff₀ ha, mul_comm (u.velocityIntegral t)]
  exact kinetic_cs h ht hb

/-- Explicit signed correction, retaining the entire diffusive term. -/
theorem mean_tight (h : u.Evolution) (e : u.Elliptic) (ht : t ∈ u.times)
    (ha : 0 < u.areaIntegral t) :
    u.surface t - u.surface 0 ≤ u.latent / u.melt * u.gain t *
      (u.subcool - u.beta * u.meanSpeed t) + u.excess 0 - u.correction e t := by
  have a := tight h e ht
  have b := kinetic_lower h ht ha
  unfold drive at a
  unfold kinCoeff at b
  simp only [div_eq_mul_inv] at a b ⊢
  linarith only [a, b]

/-- Translate the isotropic Wulff density and absence of wetted wall
into the conditions used to turn surface energy into area. -/
theorem interior_isotropic (h : u.Regular) {σ : ℝ} (hs : 0 < σ)
    (iso : ∀ v, u.gamma v = σ * ‖v‖)
    (unit0 : ∀ᵐ x ∂u.face 0, ‖u.n 0 x‖ = 1)
    (dry : ∀ t ∈ Icc 0 u.stop, u.wetted t = 0) : u.InteriorIsotropic σ := by
  refine ⟨hs, ?_, dry⟩
  intro r hr
  have unit : ∀ᵐ x ∂u.face r, ‖u.n r x‖ = 1 := by
    rcases hr.1.eq_or_lt with he|hp
    · exact he ▸ unit0
    exact h.normal r ⟨hp, hr.2⟩
  filter_upwards [unit] with x hx
  rw [density, iso, hx, mul_one]

theorem isotropic_surface {σ : ℝ} (i : u.InteriorIsotropic σ) (ht : t ∈ Icc 0 u.stop) :
    u.surface t = σ * u.area t := by
  have c : u.anisotropic t = ∫ _ : X, σ ∂u.face t :=
    integral_congr_ae (i.density t ht)
  rw [surface, c, integral_const, smul_eq_mul, i.noWall t ht, mul_zero, add_zero, area,
    mul_comm]

theorem radius_pos {σ : ℝ} (i : u.InteriorIsotropic σ) (hd : 0 < u.subcool) :
    0 < u.radius σ :=
  div_pos (mul_pos (mul_pos zero_lt_two i.positive) u.melt_pos)
    (mul_pos u.latent_pos hd)

/-- Equation gt_area with both explicit subtractions and the critical
radius defined using the positive subcooling. -/
theorem specific_area (h : u.Evolution) (e : u.Elliptic) (ht : t ∈ u.times)
    {σ : ℝ} (i : u.InteriorIsotropic σ) (_hd : 0 < u.subcool) (hv : 0 < u.gain t) :
    (u.area t - u.area 0) / u.gain t ≤
      2 / u.radius σ + u.excess 0 / (σ * u.gain t) -
      1 / (σ * u.melt * t * u.gain t) * u.negNorm e (u.deltaH t) ^ 2 -
      u.latent * u.beta / (σ * u.melt) * u.meanSpeed t := by
  have b := mean_tight h e ht (areaIntegral_pos h ht hv.ne')
  rw [isotropic_surface i ⟨ht.1.le, ht.2⟩,
    isotropic_surface i ⟨le_rfl, u.stop_pos.le⟩, ← mul_sub] at b
  have hs := i.positive
  have hm := u.melt_pos
  have hl := u.latent_pos
  have ht' := ht.1
  have z := div_le_div_of_nonneg_right b (mul_pos hs hv).le
  rw [mul_div_mul_left _ _ hs.ne'] at z
  refine z.trans_eq ?_
  unfold radius correction
  field_simp
  ring

theorem specific_area_cold_start (h : u.Evolution) (e : u.Elliptic) (ht : t ∈ u.times)
    {σ : ℝ} (i : u.InteriorIsotropic σ) (hd : 0 < u.subcool) (hv : 0 < u.gain t)
    (hz : u.theta 0 = 0) :
    (u.area t - u.area 0) / u.gain t ≤ 2 / u.radius σ := by
  have b := specific_area h e ht i hd hv
  rw [u.cold_start hz, zero_div, add_zero] at b
  have hs := i.positive
  have hm := u.melt_pos
  have hl := u.latent_pos
  have ht' := ht.1
  have hb := u.beta_nn
  have hm' := meanSpeed_pos h ht hv
  exact b.trans ((sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity)))

/-! ## Theorem 5, Part 3. Endpoint suppression -/

theorem suppression_zero (h : u.Evolution) (e : u.Elliptic) (ht : t ∈ u.times)
    (hz : u.beta = 0) (condition : u.drive * u.gain t + u.excess 0 ≤ u.correction e t) :
    u.surface t ≤ u.surface 0 := by
  linarith only [tight h e ht, u.kinetic_zero hz t, condition]

theorem suppression_positive (h : u.Evolution) (e : u.Elliptic) (ht : t ∈ u.times)
    (_hb : 0 < u.beta) (ha : 0 < u.areaIntegral t)
    (condition : u.latent / u.melt * u.gain t * (u.subcool - u.beta * u.meanSpeed t) +
      u.excess 0 ≤ u.correction e t) :
    u.surface t ≤ u.surface 0 := by
  linarith only [mean_tight h e ht ha, condition]

theorem rapid_solidification (h : u.Evolution) (e : u.Elliptic) (ht : t ∈ u.times)
    (hb : 0 < u.beta) (hz : u.excess 0 = 0) (hv : 0 < u.gain t)
    (fast : u.subcool / u.beta ≤ u.meanSpeed t) :
    u.surface t ≤ u.surface 0 := by
  apply suppression_positive h e ht hb (areaIntegral_pos h ht hv.ne')
  rw [div_le_iff₀ hb, mul_comm] at fast
  rw [hz, add_zero]
  exact (mul_nonpos_of_nonneg_of_nonpos
    (mul_pos (div_pos u.latent_pos u.melt_pos) hv).le (sub_nonpos.mpr fast)).trans
    (u.correction_nonneg e ht.1)

theorem coarsening (h : u.Evolution) (e : u.Elliptic) (ht : t ∈ u.times)
    (hv : u.gain t = 0) (hz : u.excess 0 = 0) :
    u.surface t ≤ u.surface 0 - u.correction e t ∧
    u.surface 0 - u.correction e t ≤ u.surface 0 := by
  have b := tight h e ht
  rw [hv, hz, mul_zero] at b
  exact ⟨by linarith only [b, u.kinetic_nonneg ht.1.le],
    sub_le_self _ (u.correction_nonneg e ht.1)⟩

theorem strict_coarsening (h : u.Evolution) (e : u.Elliptic) (ht : t ∈ u.times)
    (hv : u.gain t = 0) (hz : u.excess 0 = 0) (hn : 0 < u.negNorm e (u.deltaH t)) :
    u.surface t < u.surface 0 := by
  have pos : 0 < u.correction e t :=
    mul_pos (one_div_pos.mpr (mul_pos u.melt_pos ht.1)) (sq_pos_of_pos hn)
  exact (coarsening h e ht hv hz).1.trans_lt (sub_lt_self _ pos)

/-! ## Interpretation and continuity of the negative norm -/

theorem form_symm (h : u.Laws) (ψ φ : Test u.μ) : u.form ψ φ = u.form φ ψ := by
  apply integral_congr_ae
  filter_upwards [h.majorSymm] with x hx
  exact hx _ _

theorem solve_symm (h : u.Laws) (e : u.Elliptic) (f g : H u.μ) :
    ⟪(e.solve f).val, g⟫ = ⟪f, (e.solve g).val⟫ := by
  rw [real_inner_comm, ← e.variational g _ (e.mem f), ← e.variational f _ (e.mem g)]
  exact form_symm h _ _

/-- Reciprocity for an everywhere-defined L² solution map proves
linearity and then continuity by Hellinger–Toeplitz. -/
theorem solve_continuous (h : u.Laws) (e : u.Elliptic) :
    Continuous (fun f => (e.solve f).val) := by
  let A : H u.μ →ₗ[ℝ] H u.μ := {
    toFun := fun f => (e.solve f).val
    map_add' := by
      intro f g
      apply ext_inner_right ℝ
      intro v
      rw [solve_symm h e, inner_add_left, inner_add_left, solve_symm h e, solve_symm h e]
    map_smul' := by
      intro c f
      apply ext_inner_right ℝ
      intro v
      simp only [RingHom.id_apply, solve_symm h e, real_inner_smul_left] }
  have hs : A.IsSymmetric := solve_symm h e
  exact hs.continuous

theorem negNorm_continuous (h : u.Laws) (e : u.Elliptic) :
    Continuous (u.negNorm e) := by
  have repr : u.negNorm e = fun f => Real.sqrt ⟪f, (e.solve f).val⟫ := by
    funext f
    rw [negNorm, e.variational f _ (e.mem f)]
  rw [repr]
  exact Real.continuous_sqrt.comp (continuous_id.inner (solve_continuous h e))

theorem negNorm_zero (u : Flow) (e : u.Elliptic) : u.negNorm e 0 = 0 := by
  rw [negNorm, e.variational 0 _ (e.mem 0), inner_zero_left, Real.sqrt_zero]

theorem negNorm_limit (h : u.Evolution) (e : u.Elliptic) (t : ℝ) :
    Tendsto (fun a => u.negNorm e (u.enthalpy t - u.enthalpy a))
      (𝓝[>] 0) (𝓝 (u.negNorm e (u.deltaH t))) :=
  ((negNorm_continuous h.toLaws e).tendsto (u.deltaH t)).comp
    (tendsto_const_nhds.sub (enthalpy_limit h.toRegular))

theorem negNorm_error_limit (h : u.Evolution) (e : u.Elliptic) (t : ℝ) :
    Tendsto (fun a => u.negNorm e (u.enthalpy t - u.enthalpy a - u.deltaH t))
      (𝓝[>] 0) (𝓝 0) := by
  have eq : u.enthalpy t - u.enthalpy 0 - u.deltaH t = 0 := sub_self _
  have c := (negNorm_continuous h.toLaws e).tendsto (u.enthalpy t - u.enthalpy 0 - u.deltaH t)
  have p := c.comp (((tendsto_const_nhds (x := u.enthalpy t)).sub
    (enthalpy_limit h.toRegular)).sub_const (u.deltaH t))
  rw [eq, u.negNorm_zero] at p
  exact p

/-- Polarization of the majorant energy. -/
theorem form_young (h : u.Laws) (e : u.Elliptic)
    {ψ φ : Test u.μ} (p : ψ ∈ e.V) (r : φ ∈ e.V) (q : ℝ) :
    2 * q * u.form ψ φ ≤ u.form ψ ψ + q ^ 2 * u.form φ φ := by
  have m := (e.tests _ p).majorInt
  have n := (e.tests _ r).majorInt
  have i := e.formInt _ p _ r
  unfold form
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add m (n.const_mul _)]
  apply integral_mono_ae (i.const_mul _) (m.add (n.const_mul _))
  filter_upwards [h.positive true, h.dominates true, h.majorSymm] with x hp hd hs
  simp only [Pi.add_apply]
  have bound := tensor_square (u.major x) (u.major x) (ψ.grad x) (φ.grad x)
    (fun v => (hp v).trans (hd v)) hs (fun _ => le_rfl) (-q)
  rw [hs (φ.grad x) (ψ.grad x)] at bound
  linarith only [bound]

theorem form_cs (h : u.Laws) (e : u.Elliptic)
    {ψ φ : Test u.μ} (p : ψ ∈ e.V) (r : φ ∈ e.V) :
    (u.form ψ φ) ^ 2 ≤ u.form ψ ψ * u.form φ φ := by
  have bound (q : ℝ) : 0 ≤ u.form φ φ * (q * q) + (-2 * u.form ψ φ) * q + u.form ψ ψ := by
    linarith only [form_young h e p r q]
  have disc := discrim_le_zero bound
  unfold discrim at disc
  linarith only [disc]

/-- The Dirichlet variational description of the square of the
H⁻¹ norm, with the maximizer supplied by the elliptic solve. -/
theorem negNorm_max (h : u.Laws) (e : u.Elliptic) (f : H u.μ) :
    IsGreatest ((fun ψ : Test u.μ => 2 * ⟪f, ψ.val⟫ - u.form ψ ψ) '' e.V)
      (u.negNorm e f ^ 2) := by
  rw [negNorm_sq h]
  constructor
  · refine ⟨e.solve f, e.mem f, ?_⟩
    dsimp only
    rw [e.variational f _ (e.mem f)]
    ring
  rintro _ ⟨φ, hφ, rfl⟩
  dsimp only
  rw [← e.variational f _ hφ]
  linarith only [form_young h e (e.mem f) hφ 1]

/-- The potential-energy definition gives precisely the best constant
in the H¹–H⁻¹ duality inequality on the specified mixed test space. -/
theorem negNorm_dual (h : u.Laws) (e : u.Elliptic) (f : H u.μ) :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ ψ ∈ e.V, |⟪f, ψ.val⟫| ≤ C * Real.sqrt (u.form ψ ψ)}
      (u.negNorm e f) := by
  have hn : 0 ≤ u.negNorm e f := Real.sqrt_nonneg _
  constructor
  · refine ⟨hn, ?_⟩
    intro ψ p
    rw [← e.variational f _ p, ← sq_le_sq₀ (abs_nonneg _)
      (mul_nonneg hn (Real.sqrt_nonneg _)), sq_abs, mul_pow, negNorm_sq h,
      Real.sq_sqrt (form_nonneg h _)]
    exact form_cs h e (e.mem f) p
  · rintro C ⟨hc, bound⟩
    rcases hn.eq_or_lt with hz | hp
    · exact hz ▸ hc
    have b := bound _ (e.mem f)
    rw [← e.variational f _ (e.mem f), abs_of_nonneg (form_nonneg h _)] at b
    apply le_of_mul_le_mul_right _ hp
    rw [← sq, negNorm_sq h]
    exact b

/-- Separation by the negative norm when the test values are dense
in L². This extra density premise is not needed for Theorem 5. -/
theorem negNorm_eq_zero_iff (h : u.Laws) (e : u.Elliptic)
    (dense : Dense (Test.val '' e.V)) (f : H u.μ) :
    u.negNorm e f = 0 ↔ f = 0 := by
  refine ⟨fun hz => ?_, fun hf => hf ▸ u.negNorm_zero e⟩
  have sub : Test.val '' e.V ⊆ {v : H u.μ | ⟪f, v⟫ = 0} := by
    rintro _ ⟨ψ, p, rfl⟩
    have b := (negNorm_dual h e f).1.2 ψ p
    rwa [hz, zero_mul, abs_nonpos_iff] at b
  have cl : IsClosed {v : H u.μ | ⟪f, v⟫ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have ff : ⟪f, f⟫ = 0 := closure_minimal sub cl (dense f)
  exact inner_self_eq_zero.mp ff

end Flow

namespace Sphere

variable (b : ℝ≥0)

theorem unitFace_normal : ∀ᵐ x ∂unitFace, ‖x‖ = 1 := by
  rw [unitFace, ae_map_iff measurable_subtypeVal.aemeasurable
    (measurableSet_eq_fun continuous_norm.measurable measurable_const)]
  exact ae_of_all _ fun x => by simp

theorem positive_area (t : ℝ) : 0 < (criticalSphere b).area t := by
  let _ : IsFiniteMeasure unitFace := by unfold unitFace; infer_instance
  let _ : NeZero unitFace :=
    ⟨(Measure.map_ne_zero_iff measurable_subtypeVal.aemeasurable).mpr
      (Measure.toSphere_ne_zero _)⟩
  exact measureReal_univ_pos (μ := unitFace)

theorem iso : (criticalSphere b).InteriorIsotropic 1 where
  positive := zero_lt_one
  density _ _ := unitFace_normal
  noWall := by intros; simp [Flow.wetted, criticalSphere]

theorem radius : (criticalSphere b).radius 1 = 1 := by
  norm_num [Flow.radius, criticalSphere]

theorem grad_zero (t : ℝ) (x : X) : (criticalSphere b).grad t x = 0 := by
  simp [Flow.grad, criticalSphere, gradient]

theorem flux_zero (s : Bool) (t : ℝ) : (criticalSphere b).flux s t = fun _ => 0 := by
  funext x
  simp [Flow.flux, criticalSphere, gradient]

theorem rate_zero (s : Bool) (t : ℝ) (x : X) : (criticalSphere b).rate s t x = 0 := by
  simp [Flow.rate, criticalSphere]

theorem green (s : Bool) (t : ℝ) (f : X → ℝ) (g : X → X) (tr w : X → ℝ) :
    (criticalSphere b).Green s t f g tr w := by
  constructor
  · simp [flux_zero, divergence]
  · simp [Flow.normalFlux, flux_zero]
  · simp [divergence, Flow.normalFlux, Flow.wallFlux, flux_zero, grad_zero]

theorem norm_gradient {x : X} (hx : ‖x‖ = 1) :
    gradient (fun v : X => ‖v‖) x = x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (by simp [hx])
  simp only [Real.sqrt_sq (norm_nonneg _), hx] at h
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  apply h.congr_fderiv
  ext y
  simp [two_smul]
  ring

/-- The identity extends the sphere's Cahn–Hoffman field. Its tangential
divergence is the ambient dimension minus the one normal direction. -/
theorem curvature (t : ℝ) (x : X) (hx : ‖x‖ = 1) : (criticalSphere b).kappa t x = 2 := by
  change divergence id x - ⟪x, fderiv ℝ id x x⟫ = 2
  unfold divergence
  rw [fderiv_id]
  change LinearMap.trace ℝ X LinearMap.id - ⟪x, x⟫ = 2
  rw [LinearMap.trace_id, real_inner_self_eq_norm_sq, hx]
  norm_num [X]

theorem laws : (criticalSphere b).Laws where
  representative := by
    intro t _ s
    exact ae_restrict_of_ae (Lp.coeFn_zero ℝ 2 (criticalSphere b).μ)
  heatEquation := by
    intro t _ s
    simp [rate_zero, flux_zero, divergence]
  dirichlet := by intros; simp [criticalSphere]
  neumann := by intros; simp [Flow.wallFlux, flux_zero]
  cahnHoffman := by
    intro t _
    change ∀ᵐ x ∂unitFace, x = gradient (fun v : X => ‖v‖) x ∧ DifferentiableAt ℝ id x
    filter_upwards [unitFace_normal] with x hx
    exact ⟨(norm_gradient hx).symm, differentiableAt_id⟩
  matching := by intros; exact EventuallyEq.rfl
  gibbsThomson := by
    intro t _
    have normal : ∀ᵐ x ∂(criticalSphere b).face t, ‖x‖ = 1 := unitFace_normal
    filter_upwards [normal] with x hx
    rw [curvature b t x hx]
    norm_num [criticalSphere]
  stefan := by intros; simp only [Flow.normalFlux, flux_zero]; simp [criticalSphere]
  young := by intros; simp [criticalSphere]
  positive := fun _ => ae_of_all _ fun _ _ => real_inner_self_nonneg
  symmetric := fun _ => ae_of_all _ fun _ _ _ => real_inner_comm _ _
  dominates := fun _ => ae_of_all _ fun _ _ => le_rfl
  majorSymm := ae_of_all _ fun _ _ _ => real_inner_comm _ _

theorem regular : (criticalSphere b).Regular where
  thetaLimit := tendsto_const_nhds
  chiLimit := tendsto_const_nhds
  surfaceLimit := tendsto_const_nhds
  normal _ _ := unitFace_normal
  gammaPos := by intro v hv; change 0 < ‖v‖; rw [hv]; exact zero_lt_one
  gammaContinuous := continuous_norm.continuousOn
  densityInt := by
    intro t _
    let _ : IsFiniteMeasure unitFace := by unfold unitFace; infer_instance
    exact (integrable_const (μ := unitFace) (1 : ℝ)).congr (unitFace_normal.mono fun _ hx => hx.symm)
  powerInt := by
    intro t _
    have hz : (criticalSphere b).power t = fun _ => 0 := by
      funext x
      simp [Flow.power, grad_zero]
    rw [hz]
    exact integrable_zero _ _ _
  speedInt := by intros; simp [criticalSphere]
  squareInt := by intros; simp [criticalSphere]
  curvInt := by intros; simp [criticalSphere]
  areaCont := continuousOn_const (c := (criticalSphere b).area 0)
  speedSqCont := continuousOn_const (c := (criticalSphere b).speedSq 0)
  bulkCont := by
    have hz : (criticalSphere b).bulk = fun _ => 0 := by
      funext t
      simp [Flow.bulk, Flow.power, grad_zero]
    rw [hz]
    exact continuousOn_const

theorem transport : (criticalSphere b).Transport where
  jumpInt := by intros; simp [criticalSphere]
  contactInt := by intros; simp [criticalSphere]
  heat := by
    intro t _ s
    simp only [rate_zero, mul_zero, integral_zero]
    simp only [criticalSphere, mul_zero, integral_zero, add_zero]
    exact hasDerivWithinAt_const t (criticalSphere b).times ((criticalSphere b).heatPart s 0)
  volume := by
    intro t _
    simp only [Flow.sweep, criticalSphere, integral_zero]
    exact hasDerivWithinAt_const t (criticalSphere b).times ((criticalSphere b).vol 0)
  wall := by
    intro t _
    simp only [criticalSphere, integral_zero]
    exact hasDerivWithinAt_const t (criticalSphere b).times ((criticalSphere b).wetted 0)
  firstVariation := by
    intro t _
    simp only [Flow.curvatureWork, criticalSphere, mul_zero, integral_zero, integral_zero_measure,
      add_zero]
    exact hasDerivWithinAt_const t (criticalSphere b).times ((criticalSphere b).anisotropic 0)

theorem evolution : (criticalSphere b).Evolution where
  toLaws := laws b
  toRegular := regular b
  toTransport := transport b
  heatGreen := fun t _ s => green b s t _ _ _ _

/-- The fixed-test analytic identities hold for this stationary example
for every test with finite gradient energy and vanishing wall trace. -/
theorem fixedTest (ψ : Test (criticalSphere b).μ)
    (hz : ∀ x, ψ.wall x = 0)
    (hi : Integrable (fun x => ⟪ψ.grad x, ψ.grad x⟫) (criticalSphere b).μ) :
    (criticalSphere b).FixedTest ψ where
  traceZero := by intros; simp [hz]
  crossInt := by
    intro t _
    have zero : (criticalSphere b).cross ψ t = fun _ => 0 := by
      funext x
      simp [Flow.cross, grad_zero]
    rw [zero]
    exact integrable_zero _ _ _
  majorInt := hi
  jumpInt := by intros; simp [criticalSphere]
  traceInt := by intros; simp [criticalSphere]
  green := fun t _ s => green b s t _ _ _ _
  reynolds := by
    intro t _ s
    simp only [rate_zero, mul_zero, integral_zero]
    simp only [criticalSphere, mul_zero, integral_zero, add_zero]
    exact hasDerivWithinAt_const t (criticalSphere b).times ((criticalSphere b).testPart ψ s 0)
  indicator := by
    intro t _
    have zero : (∫ x, ψ.trace t x * (criticalSphere b).speed t x ∂(criticalSphere b).face t) = 0 := by
      simp [criticalSphere]
    rw [zero]
    exact hasDerivWithinAt_const t (criticalSphere b).times
      (∫ x in (criticalSphere b).solid 0, ψ.val x ∂(criticalSphere b).μ)

/-- Nonempty stationary critical sphere. All transport, first variation,
and heat Green hypotheses have been verified above. -/
theorem stationary (t : ℝ) :
    (criticalSphere b).Evolution ∧ (criticalSphere b).InteriorIsotropic 1 ∧
    (criticalSphere b).radius 1 = 1 ∧ 0 < (criticalSphere b).area t ∧
    (criticalSphere b).gain t = 0 ∧ (criticalSphere b).excess 0 = 0 ∧
    (criticalSphere b).deltaH t = 0 ∧
    (criticalSphere b).surface t = (criticalSphere b).surface 0 :=
  ⟨evolution b, iso b, radius b, positive_area b t, sub_self _,
    (criticalSphere b).cold_start rfl, sub_self _, rfl⟩

/-- Equality in both coarsening inequalities for any mixed-boundary solver. -/
theorem equality (e : (criticalSphere b).Elliptic) (t : ℝ) :
    (criticalSphere b).surface t =
      (criticalSphere b).surface 0 - (criticalSphere b).correction e t ∧
    (criticalSphere b).surface 0 - (criticalSphere b).correction e t =
      (criticalSphere b).surface 0 := by
  have hh : (criticalSphere b).deltaH t = 0 := sub_self _
  rw [Flow.correction, hh, Flow.negNorm_zero, zero_pow two_ne_zero,
    mul_zero, sub_zero]
  exact ⟨rfl, rfl⟩

end Sphere
/-- Theorem 5 (thm:dendrite). The first block includes t = 0. The second
uses positive times, permits a signed volume change, and retains the
kinetic term only as specified by the branching definition of kinetic.
See also area_sup_le, diffusion_limit, area_limit, velocity_limit,
negNorm_error_limit and Sphere.equality. -/
theorem dendrite (u : Flow) (h : u.Evolution) (e : u.Elliptic)
    (_initial : Integrable (u.density 0) (u.face 0))
    (_wet : ∀ t ∈ Icc 0 u.stop, MeasurableSet (u.wet t))
    (_anisotropy : ∀ n, n ≠ 0 → DifferentiableAt ℝ u.gamma n)
    (_boundary : ∀ t ∈ u.times, ∀ s,
      (∀ᵐ x ∂u.face t, DifferentiableAt ℝ (u.temp s t) x) ∧
      (∀ᵐ x ∂u.wall.restrict (u.wallPart s t), DifferentiableAt ℝ (u.temp s t) x))
    (_line : ∀ t ∈ u.times, ∀ᵐ x ∂u.line t, ‖u.n t x‖ = 1)
    (_classical : ∀ t ∈ u.times, ∀ s, ∀ᵐ x ∂u.μ.restrict (u.region s t),
      DifferentiableAt ℝ (u.temp s t) x ∧ DifferentiableAt ℝ (u.flux s t) x ∧
      DifferentiableWithinAt ℝ (fun r => u.temp s r x) u.times t) :
    AntitoneOn u.free (Icc 0 u.stop) ∧
    BddAbove (u.area '' u.times) ∧
    (∀ t ∈ Icc 0 u.stop,
      u.surface t - u.surface 0 + u.excess t + u.diffusion t / u.melt + u.kinetic t =
        u.drive * u.gain t + u.excess 0 ∧
      IntervalIntegrable u.bulk volume 0 t ∧
      IntervalIntegrable u.area volume 0 t ∧
      (0 < u.beta → IntervalIntegrable u.speedSq volume 0 t) ∧
      (u.beta = 0 → u.kinetic t = 0)) ∧
    (∀ t ∈ u.times,
      u.surface t - u.surface 0 ≤
        u.drive * u.gain t + u.excess 0 - u.correction e t - u.kinetic t ∧
      (0 < u.beta → u.gain t ^ 2 ≤ u.areaIntegral t * u.velocityIntegral t) ∧
      (0 < u.areaIntegral t → u.kinCoeff * u.gain t * u.meanSpeed t ≤ u.kinetic t) ∧
      (0 < u.gain t → 0 < u.areaIntegral t ∧ 0 < u.meanSpeed t) ∧
      (∀ σ, u.InteriorIsotropic σ → 0 < u.subcool → 0 < u.gain t →
        (u.area t - u.area 0) / u.gain t ≤
          2 / u.radius σ + u.excess 0 / (σ * u.gain t) -
          1 / (σ * u.melt * t * u.gain t) * u.negNorm e (u.deltaH t) ^ 2 -
          u.latent * u.beta / (σ * u.melt) * u.meanSpeed t) ∧
      (u.beta = 0 → u.drive * u.gain t + u.excess 0 ≤ u.correction e t →
        u.surface t ≤ u.surface 0) ∧
      (0 < u.beta → 0 < u.areaIntegral t →
        u.latent / u.melt * u.gain t * (u.subcool - u.beta * u.meanSpeed t) +
          u.excess 0 ≤ u.correction e t → u.surface t ≤ u.surface 0) ∧
      (0 < u.beta → u.excess 0 = 0 → 0 < u.gain t →
        u.subcool / u.beta ≤ u.meanSpeed t → u.surface t ≤ u.surface 0) ∧
      (u.gain t = 0 → u.excess 0 = 0 →
        u.surface t ≤ u.surface 0 - u.correction e t ∧
        u.surface 0 - u.correction e t ≤ u.surface 0 ∧
        (0 < u.negNorm e (u.deltaH t) → u.surface t < u.surface 0))) := by
  refine ⟨Flow.free_antitone h, Flow.area_bounded h, ?_, ?_⟩
  · exact fun t ht => ⟨Flow.balance h ht, Flow.bulk_finite h ht, Flow.area_finite h ht,
      Flow.kinetic_finite h ht, fun hz => u.kinetic_zero hz t⟩
  · intro t ht
    refine ⟨Flow.tight h e ht, Flow.kinetic_cs h ht, Flow.kinetic_lower h ht,
      fun hv => ⟨Flow.areaIntegral_pos h ht hv.ne', Flow.meanSpeed_pos h ht hv⟩,
      fun _ => Flow.specific_area h e ht, Flow.suppression_zero h e ht,
      Flow.suppression_positive h e ht, Flow.rapid_solidification h e ht, ?_⟩
    intro hv hz
    have bound := Flow.coarsening h e ht hv hz
    exact ⟨bound.1, bound.2, Flow.strict_coarsening h e ht hv hz⟩

end Melting.Wulff
