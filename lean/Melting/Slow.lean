-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Asymptotics
open scoped Real

namespace Melting.Slow

/-! Theorem 4, sensible slab. Space is z/H and time is t/τdiff.
The temperature unit is q₀ H/k (signed). Each half starts at zero mean.
The second half is reflected in temperature about its starting mean, so both
halves have the same flux. All integrals are per unit area.

The estimates for arbitrary periodic solutions end at Slab.slow_sensible.
Slab.dual_unit_ball identifies the floor. The series construction then
gives Slab.theorem4 without analytic hypotheses. Slab.physical_theorem4
restores dimensional temperature, flux, enthalpy and dissipation. -/

def tail (e : ℝ) := Real.exp (-(π^2) * half e)

def moment (f : ℝ → ℝ) := ∫ x in (0:ℝ)..1, b x * f x

def cross (f : ℝ → ℝ) := ∫ x in (0:ℝ)..1, (x - 1) * f x

def transient (f : Flow) : Flow where
  u t x := f.u t x - t - b x
  v t x := f.v t x - (x - 1)
  a t x := f.a t x - 1
  j := f.j

def difference (f g : Flow) : Flow where
  u t x := f.u t x - g.u t x
  v t x := f.v t x - g.v t x
  a t x := f.a t x - g.a t x
  j t x := f.j t x - g.j t x

def interaction (L : ℝ) (f : Flow) := ∫ t in (0:ℝ)..L, cross ((transient f).v t)

def swingPrimitive (e : ℝ) (c : Cycle) (x : ℝ) :=
  2 * e * (∫ s in x..1, swing (half e) c s)

def leading (e x : ℝ) := (1-x) + 4*e*(∫ s in x..1, b s)

def N (e : ℝ) (c : Cycle) :=
  3 * e * (diss (half e) c.plus + diss (half e) c.minus)

def D (e : ℝ) (c : Cycle) := 12 * e^2 * dualSq (swing (half e) c)

def Slab.reference (p : Slab) (e : ℝ) := p.q^2 * p.H * p.period e / (3 * p.k)

/-- Squared dual norm in the variational formulation. A test function is
written in the unit coordinate x=z/H and vanishes at the driven wall. -/
def Slab.dualValues (p : Slab) (g : ℝ → ℝ) : Set ℝ :=
  {y | ∃ v : ℝ → ℝ, AbsolutelyContinuousOnInterval v 0 1 ∧ v 0 = 0 ∧
    IntervalIntegrable (fun x => deriv v x ^ 2) volume 0 1 ∧
    y = 2 * p.H * (∫ x in (0:ℝ)..1, v x * g x) - p.k / p.H * energy (deriv v)}

/-- Squared dual pairings on the physical unit ball, with test
functions expressed in x = z/H. -/
def Slab.unitPairings (p : Slab) (g : ℝ → ℝ) : Set ℝ :=
  {y | ∃ v : ℝ → ℝ, AbsolutelyContinuousOnInterval v 0 1 ∧ v 0 = 0 ∧
    IntervalIntegrable (fun x => deriv v x ^ 2) volume 0 1 ∧
    p.k / p.H * energy (deriv v) ≤ 1 ∧ y = (p.H * ∫ x in (0:ℝ)..1, v x * g x)^2}

/-- Local time t since a switch, physical position z. In the first half
(offset, σ) = (0, 1), in the second they are (half e, -1). -/
def Slab.temperature (p : Slab) (B offset σ : ℝ) (f : Flow) (t z : ℝ) :=
  B + p.q * p.H / p.k * (offset + σ * f.u (t / p.diff) (z / p.H))

def Slab.gradient (p : Slab) (σ : ℝ) (f : Flow) (t z : ℝ) :=
  σ * p.q / p.k * f.v (t / p.diff) (z / p.H)

/-- Dimensional heat equation and prescribed boundary fluxes. -/
def Slab.conducts (p : Slab) (e B offset σ : ℝ) (f : Flow) : Prop :=
  ∀ t ∈ Ioo 0 (p.period e / 2),
    -p.k * p.gradient σ f t 0 = σ * p.q ∧ p.gradient σ f t p.H = 0 ∧
    ∀ z ∈ Icc 0 p.H,
      HasDerivAt (p.temperature B offset σ f t) (p.gradient σ f t z) z ∧
      ∃ r : ℝ, HasDerivAt (fun s => p.temperature B offset σ f s z) r t ∧
        HasDerivAt (p.gradient σ f t) (p.C / p.k * r) z

def Slab.positiveCycle (p : Slab) (e B : ℝ) (c : Cycle) : Prop :=
  0 < B ∧ p.conducts e B 0 1 c.plus ∧ p.conducts e B (half e) (-1) c.minus ∧
  ∀ z ∈ Icc 0 p.H,
    p.temperature B 0 1 c.plus (p.period e / 2) z =
      p.temperature B (half e) (-1) c.minus 0 z ∧
    p.temperature B (half e) (-1) c.minus (p.period e / 2) z =
      p.temperature B 0 1 c.plus 0 z ∧
    ∀ t ∈ Icc 0 (p.period e / 2),
      0 < p.temperature B 0 1 c.plus t z ∧
      0 < p.temperature B (half e) (-1) c.minus t z

def Slab.legIntegral (p : Slab) (e σ : ℝ) (f : Flow) :=
  ∫ t in (0:ℝ)..(p.period e / 2), ∫ z in (0:ℝ)..p.H, p.k * p.gradient σ f t z ^ 2

def Slab.enthalpySwing (p : Slab) (e B : ℝ) (c : Cycle) (z : ℝ) :=
  p.C * p.temperature B 0 1 c.plus (p.period e / 2) z -
  p.C * p.temperature B 0 1 c.plus 0 z

def Slab.dimensionalRatio (p : Slab) (e B : ℝ) (c : Cycle) :=
  (p.legIntegral e 1 c.plus + p.legIntegral e (-1) c.minus) /
  (4 / p.period e * (1 / p.k *
    ∫ z in (0:ℝ)..p.H, (∫ y in z..p.H, p.enthalpySwing e B c y)^2))

/-! An explicit periodic solution. Time is clipped at zero only to
give a continuous extension of the initial trace. The n = 0 mode vanishes. -/

def majorant (δ : ℝ) (n : ℕ) := weight n * (2 / δ^2)

/-! Polynomial integrals and quotient lemma from the companion Sensible proof. -/

private theorem deriv_one_sub (x : ℝ) :
    HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
  have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)
  rw [zero_sub] at h
  exact h

private theorem integral_b (x : ℝ) :
    (∫ s in x..1, b s) = (1-x)^3/6 - (1-x)/6 := by
  have hc : Continuous b := by
    unfold b
    fun_prop
  have hd (t : ℝ) :
      HasDerivAt (fun s : ℝ => (1-s)/6 - (1-s)^3/6) (b t) t := by
    have h := deriv_one_sub t
    convert (h.div_const 6).sub ((h.pow 3).div_const 6) using 1;
      norm_num [b]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (hc.intervalIntegrable x 1)]
  ring

private theorem integral_b_sq :
    (∫ t in (0:ℝ)..1, b t ^ 2) = 1/45 := by
  have hc : Continuous (fun t : ℝ => b t ^ 2) := by
    unfold b
    fun_prop
  have hd (t : ℝ) :
      HasDerivAt
        (fun s : ℝ => (1-s)^3/18 - (1-s)^5/20 - (1-s)/36)
        (b t ^ 2) t := by
    have h := deriv_one_sub t
    convert (((h.pow 3).div_const 18).sub ((h.pow 5).div_const 20)).sub
      (h.div_const 36) using 1; norm_num [b]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (hc.intervalIntegrable 0 1)]
  norm_num

theorem integrals :
    (∫ t in (0:ℝ)..1, b t ^ 2) = 1/45 ∧
    ∀ e : ℝ, 3*(∫ x in (0:ℝ)..1, ((1-x) + 4*e*(∫ s in x..1, b s))^2) =
      1 - 8/15*e + 32/315*e^2 := by
  refine ⟨integral_b_sq, ?_⟩
  intro e
  simp_rw [integral_b]
  let a : ℝ := 1 - 2/3*e
  let c : ℝ := 2/3*e
  let g : ℝ → ℝ := fun x => ((1-x) + 4*e*((1-x)^3/6 - (1-x)/6))^2
  have hc : Continuous g := by
    unfold g
    fun_prop
  have hd (x : ℝ) :
      HasDerivAt
        (fun t : ℝ =>
          -(a^2*(1-t)^3/3 + 2*a*c*(1-t)^5/5 + c^2*(1-t)^7/7))
        (g x) x := by
    have h := deriv_one_sub x
    have h₃ := ((h.pow 3).const_mul (a^2)).div_const 3
    have h₅ := ((h.pow 5).const_mul (2*a*c)).div_const 5
    have h₇ := ((h.pow 7).const_mul (c^2)).div_const 7
    convert ((h₃.add h₅).add h₇).neg using 1;
      norm_num [g, a, c]; ring
  change 3 * (∫ x in (0:ℝ)..1, g x) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x) (hc.intervalIntegrable 0 1)]
  dsimp [a, c]
  ring

theorem slow {N D : ℝ → ℝ}
    (hn : (fun e => N e - (1 - 4/15*e)) =O[𝓝[>] (0:ℝ)] (fun e => e^2))
    (hd : (fun e => D e - (1 - 8/15*e)) =O[𝓝[>] (0:ℝ)] (fun e => e^2)) :
    (fun e => N e / D e - (1 + 4/15*e)) =O[𝓝[>] (0:ℝ)] (fun e => e^2) ∧
    Tendsto (fun e => N e / D e) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have he : Tendsto (fun e : ℝ => e) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsq : Tendsto (fun e : ℝ => e^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using he.pow 2
  have hlin (a : ℝ) :
      Tendsto (fun e : ℝ => 1 - a*e) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have h : Tendsto (fun e : ℝ => 1 - a*e) (𝓝[>] (0:ℝ))
        (𝓝 (1 - a*0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul he)
    simpa using h
  have hN : Tendsto N (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa using (hn.trans_tendsto hsq).add (hlin (4/15))
  have hD : Tendsto D (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa using (hd.trans_tendsto hsq).add (hlin (8/15))
  refine ⟨?_, ?_⟩
  · obtain ⟨Cn, hcn⟩ := isBigO_iff.mp hn
    obtain ⟨Cd, hcd⟩ := isBigO_iff.mp hd
    have hlo : ∀ᶠ e in 𝓝[>] (0:ℝ), 1/2 < D e :=
      hD.eventually (Ioi_mem_nhds (by norm_num : (1:ℝ)/2 < 1))
    have hsmall : ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Ioo (-1:ℝ) 1 :=
      he.eventually (Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0)
        (by norm_num : (0:ℝ) < 1))
    refine isBigO_iff.mpr ⟨2 * (Cn + 2*Cd + 32/225), ?_⟩
    filter_upwards [hcn, hcd, hlo, hsmall] with e hn' hd' hhalf he'
    simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg e)] at hn' hd' ⊢
    have hpos : 0 < D e := by linarith only [hhalf]
    have hcoef : |1 + 4/15*e| ≤ 2 := by
      apply abs_le.mpr
      constructor <;> linarith only [he'.1, he'.2]
    have hprod :
        |(1 + 4/15*e) * (D e - (1 - 8/15*e))| ≤ 2 * (Cd * e^2) := by
      rw [abs_mul]
      exact mul_le_mul hcoef hd' (abs_nonneg _) (by norm_num)
    have hres :
        |N e - (1 + 4/15*e) * D e| ≤
          (Cn + 2*Cd + 32/225) * e^2 := by
      rw [abs_le] at hn' hprod ⊢
      constructor <;>
        nlinarith only [hn'.1, hn'.2, hprod.1, hprod.2, sq_nonneg e]
    have hcancel :
        (N e / D e - (1 + 4/15*e)) * D e =
          N e - (1 + 4/15*e) * D e := by
      rw [sub_mul, div_mul_cancel₀ _ hpos.ne']
    rw [← hcancel, abs_mul, abs_of_pos hpos] at hres
    have hlower := mul_le_mul_of_nonneg_left hhalf.le
      (abs_nonneg (N e / D e - (1 + 4/15*e)))
    nlinarith only [hlower, hres]
  · have h := hN.div hD (by norm_num : (1:ℝ) ≠ 0)
    rw [div_one] at h
    exact h

/-! Sharp mean-zero Poincare inequality. Complete two squares using a
primitive F with zero boundary values and p = a tan(a (x - 1/2)).
Taking a ↑ π avoids all endpoint singularities. -/

theorem energy_nonneg (f : ℝ → ℝ) : 0 ≤ energy f :=
  intervalIntegral.integral_nonneg zero_le_one (fun x _ => sq_nonneg (f x))

private theorem gap_aux {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt f (g x) x)
    (hm : (∫ x in (0:ℝ)..1, f x) = 0) {a : ℝ} (ha : 0 < a) (hap : a < π) :
    a^2 * energy f ≤ energy g := by
  let F := fun x => ∫ y in (0:ℝ)..x, f y
  have dF (x : ℝ) : HasDerivAt F (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have cF : Continuous F := continuous_iff_continuousAt.mpr fun x => (dF x).continuousAt
  let p := fun x : ℝ => a * Real.tan (a * (x - 1/2))
  have dp (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : HasDerivAt p (a^2 + p x ^ 2) x := by
    have hcos : Real.cos (a * (x - 1/2)) ≠ 0 := by
      apply (Real.cos_pos_of_mem_Ioo _).ne'
      constructor <;> nlinarith [hx.1, hx.2]
    have htan := Real.hasDerivAt_tan hcos
    rw [one_div, ← Real.inv_one_add_tan_sq hcos, inv_inv] at htan
    convert (htan.comp x (((hasDerivAt_id' x).sub_const (1/2)).const_mul a)).const_mul a
      using 1
    dsimp [p]
    ring
  have cp : ContinuousOn p (Icc (0:ℝ) 1) :=
    fun x hx => (dp x hx).continuousAt.continuousWithinAt
  let Z := fun x => -(a^2) * (p x * F x ^ 2 + 2 * F x * f x)
  let d := fun x => -(a^2) * ((a^2 + p x ^ 2) * F x ^ 2 + p x * (2 * F x * f x) +
    (2 * f x * f x + 2 * F x * g x))
  have dZ (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : HasDerivAt Z (d x) x := by
    convert (((dp x hx).mul ((dF x).pow 2)).add
      (((dF x).const_mul 2).mul (hd x hx))).const_mul (-(a^2)) using 1
    dsimp [d]
    ring
  have cd : ContinuousOn d (Icc (0:ℝ) 1) := by unfold d; fun_prop
  have iD := cd.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have iF := ((hf.fun_pow 2).intervalIntegrable (μ := volume) 0 1).const_mul (a^2)
  have iG := (hg.fun_pow 2).intervalIntegrable (μ := volume) 0 1
  have hi := intervalIntegral.integral_mono_on zero_le_one iD (iG.sub iF)
    (fun x hx => by
      unfold d
      linarith only [sq_nonneg (a * (p x * F x + f x)), sq_nonneg (g x + a^2 * F x)])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => dZ x (by simpa using hx)) iD] at hi
  change Z 1 - Z 0 ≤ ∫ x in (0:ℝ)..1, g x ^ 2 - a^2 * f x ^ 2 at hi
  rw [intervalIntegral.integral_sub iG iF, intervalIntegral.integral_const_mul] at hi
  have z₀ : F 0 = 0 := by simp [F]
  have z₁ : F 1 = 0 := hm
  simpa [Z, z₀, z₁, sub_nonneg, energy] using hi

theorem poincare {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt f (g x) x)
    (hm : (∫ x in (0:ℝ)..1, f x) = 0) :
    π^2 * energy f ≤ energy g := by
  have ht : Tendsto (fun a : ℝ => a^2 * energy f) (𝓝[<] π) (𝓝 (π^2 * energy f)) :=
    ((continuous_id.pow 2).mul continuous_const).continuousWithinAt
  exact le_of_tendsto ht (by
    filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with a ha
    exact gap_aux hf hg hd hm ha.1 ha.2)

/-! Differentiation and energy estimates on one leg. -/

private theorem slice {F : ℝ → ℝ → ℝ}
    (h : ContinuousOn F.uncurry (Ioi 0 ×ˢ univ)) {t : ℝ} (ht : 0 < t) :
    Continuous (F t) :=
  h.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨ht, mem_univ _⟩)

private theorem time_integral {F A : ℝ → ℝ → ℝ} {L t : ℝ} (ht : t ∈ Ioo 0 L)
    (hc : ContinuousOn F.uncurry (Ioi 0 ×ˢ univ))
    (ha : ContinuousOn A.uncurry (Ioi 0 ×ˢ univ))
    (hd : ∀ s ∈ Ioo 0 L, ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt (fun r => F r x) (A s x) s) :
    HasDerivAt (fun r => ∫ x in (0:ℝ)..1, F r x) (∫ x in (0:ℝ)..1, A t x) t := by
  let K := Icc (t/2) ((t+L)/2)
  have hk : K ∈ 𝓝 t := Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
  have sub : K ⊆ Ioo 0 L := fun r hr => by
    dsimp [K] at hr
    constructor <;> linarith [hr.1, hr.2, ht.1, ht.2]
  have ck : IsCompact (K ×ˢ Icc (0:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hb⟩ := ck.exists_bound_of_continuousOn (ha.mono
    (fun _ hx => ⟨(sub hx.1).1, mem_univ _⟩))
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := A) (bound := fun _ => B) hk ?_
    ((slice hc ht.1).intervalIntegrable _ _) (slice ha ht.1).aestronglyMeasurable ?_
    intervalIntegrable_const ?_).2
  · filter_upwards [hk] with s hs
    exact (slice hc (sub hs).1).aestronglyMeasurable
  · exact Eventually.of_forall fun x hx s hs =>
      hb (s, x) ⟨hs, by simpa using uIoc_subset_uIcc hx⟩
  · exact Eventually.of_forall fun x hx s hs =>
      hd s (sub hs) x (by simpa using uIoc_subset_uIcc hx)

private theorem energy_deriv {F A : ℝ → ℝ → ℝ} {L t : ℝ} (ht : t ∈ Ioo 0 L)
    (hc : ContinuousOn F.uncurry (Ioi 0 ×ˢ univ))
    (ha : ContinuousOn A.uncurry (Ioi 0 ×ˢ univ))
    (hd : ∀ s ∈ Ioo 0 L, ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt (fun r => F r x) (A s x) s) :
    HasDerivAt (fun r => energy (F r)) (2 * ∫ x in (0:ℝ)..1, F t x * A t x) t := by
  rw [← intervalIntegral.integral_const_mul]
  apply time_integral (F := fun t x => F t x ^ 2) (A := fun t x => 2 * (F t x * A t x))
    ht (hc.fun_pow 2) ((continuousOn_const (c := (2:ℝ))).fun_mul (hc.fun_mul ha))
  intro s hs x hx
  convert (hd s hs x hx).pow 2 using 1
  norm_num
  ring

private theorem b_deriv (x : ℝ) : HasDerivAt b (x-1) x := by
  unfold b
  convert (((deriv_one_sub x).pow 2).div_const 2).sub_const (1/6) using 1; norm_num; ring

private theorem b_cont : Continuous b :=
  continuous_iff_continuousAt.mpr fun x => (b_deriv x).continuousAt

private theorem b_mean : (∫ x in (0:ℝ)..1, b x) = 0 := by
  rw [integral_b]
  norm_num

variable {L σ : ℝ} {f : Flow}

theorem Heat.remainder (h : Heat L 1 f) : Heat L 0 (transient f) where
  cu := (h.cu.sub continuous_fst).sub (b_cont.comp continuous_snd)
  cv := h.cv.sub (continuous_snd.sub continuous_const).continuousOn
  ca := h.ca.sub continuousOn_const
  cj := h.cj
  dx t ht x hx := ((h.dx t ht x hx).sub_const t).sub (b_deriv x)
  dt t ht x hx := ((h.dt t ht x hx).sub (hasDerivAt_id' t)).sub_const (b x)
  pde t ht x hx := (h.pde t ht x hx).sub ((hasDerivAt_id' x).sub_const 1)
  dtx t ht x hx := (h.dtx t ht x hx).sub_const 1
  dxt t ht x hx := (h.dxt t ht x hx).sub_const (x-1)
  wall t ht := by simp [transient, h.wall t ht]
  back t ht := by simp [transient, h.back t ht]

theorem Heat.sliceU (h : Heat L σ f) (t : ℝ) : Continuous (f.u t) :=
  h.cu.comp (continuous_const.prodMk continuous_id)

theorem Heat.contE (h : Heat L σ f) : Continuous (fun t => energy (f.u t)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t x => f.u t x ^ 2) (h.cu.fun_pow 2) _ _

theorem Heat.mean_law (h : Heat L σ f) {t : ℝ} (ht : t ∈ Icc 0 L) :
    (∫ x in (0:ℝ)..1, f.u t x) = (∫ x in (0:ℝ)..1, f.u 0 x) + t * σ := by
  have hd (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivAt (fun r => ∫ x in (0:ℝ)..1, f.u r x) σ s := by
    have hs' : s ∈ Ioo 0 L := ⟨hs.1, hs.2.trans_le ht.2⟩
    have d := time_integral hs' h.cu.continuousOn h.ca h.dt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => h.pde s hs' x (by simpa using hx))
      ((slice h.ca hs.1).intervalIntegrable _ _), h.wall s hs', h.back s hs',
      zero_sub, neg_neg] at d
    exact d
  have hc := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) h.cu 0 1
  have a := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hc.continuousOn
    (f' := fun _ => σ) hd intervalIntegrable_const
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at a
  linarith

theorem Heat.energy_law (h : Heat L 0 f) {t : ℝ} (ht : t ∈ Ioo 0 L) :
    HasDerivAt (fun r => energy (f.u r)) (-2 * energy (f.v t)) t := by
  have d := energy_deriv ht h.cu.continuousOn h.ca h.dt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x hx => h.dx t (Ioo_subset_Ioc_self ht) x (by simpa using hx))
    (fun x hx => h.pde t ht x (by simpa using hx))
    ((slice h.cv ht.1).intervalIntegrable _ _) ((slice h.ca ht.1).intervalIntegrable _ _),
    h.wall t ht, h.back t ht] at d
  simpa [energy, sq] using d

theorem Heat.gradient_law (h : Heat L 0 f) {t : ℝ} (ht : t ∈ Ioo 0 L) :
    HasDerivAt (fun r => energy (f.v r)) (-2 * energy (f.a t)) t := by
  have d := energy_deriv ht h.cv h.cj h.dxt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x hx => h.pde t ht x (by simpa using hx))
    (fun x hx => h.dtx t ht x (by simpa using hx))
    ((slice h.ca ht.1).intervalIntegrable _ _) ((slice h.cj ht.1).intervalIntegrable _ _),
    h.wall t ht, h.back t ht] at d
  simpa [energy, sq] using d

theorem Heat.moment_law (h : Heat L 0 f) {t : ℝ} (ht : t ∈ Ioo 0 L) :
    HasDerivAt (fun r => moment (f.u r)) (-cross (f.v t)) t := by
  have cb : ContinuousOn (fun p : ℝ × ℝ => b p.2) (Ioi 0 ×ˢ univ) :=
    (b_cont.comp continuous_snd).continuousOn
  have d := time_integral (F := fun s x => b x * f.u s x)
    (A := fun s x => b x * f.a s x) ht (cb.mul h.cu.continuousOn) (cb.mul h.ca)
    (fun s hs x hx => (h.dt s hs x hx).const_mul (b x))
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (u' := fun x => x-1)
    (fun x _ => b_deriv x) (fun x hx => h.pde t ht x (by simpa using hx))
    ((continuous_id.sub continuous_const).intervalIntegrable _ _)
    ((slice h.ca ht.1).intervalIntegrable _ _), h.wall t ht, h.back t ht] at d
  simpa [moment, cross] using d

private theorem norm_one_sq {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ x in (0:ℝ)..1, |g x|)^2 ≤ energy g := by
  let A := ∫ x in (0:ℝ)..1, |g x|
  have hi := intervalIntegral.integral_mono_on zero_le_one
    ((hg.abs.intervalIntegrable (μ := volume) 0 1).const_mul (2 * A))
    (((hg.fun_pow 2).intervalIntegrable 0 1).add (intervalIntegrable_const (c := A^2)))
    (fun x _ => by
      change 2 * A * |g x| ≤ g x ^ 2 + A^2
      nlinarith [sq_abs (g x), sq_nonneg (|g x| - A)])
  change (∫ x in (0:ℝ)..1, 2 * A * |g x|) ≤ ∫ x in (0:ℝ)..1, g x ^ 2 + A^2 at hi
  rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((hg.fun_pow 2).intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, one_smul] at hi
  dsimp [A, energy] at *
  linarith

theorem mean_zero_bound {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hd : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt u (v x) x)
    (hm : (∫ x in (0:ℝ)..1, u x) = 0) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    u x ^ 2 ≤ energy v := by
  let F := fun y => ∫ z in (0:ℝ)..y, u z
  have dF (y : ℝ) : HasDerivAt F (u y) y :=
    intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable _ _)
      hu.aestronglyMeasurable.stronglyMeasurableAtFilter hu.continuousAt
  have cF : Continuous F := continuous_iff_continuousAt.mpr fun y => (dF y).continuousAt
  obtain ⟨y, hy, h0⟩ := exists_hasDerivAt_eq_zero zero_lt_one cF.continuousOn
    (by simp [F, hm]) (fun y _ => dF y)
  have sub : uIcc y x ⊆ uIcc (0:ℝ) 1 :=
    uIcc_subset_uIcc (by simpa using Ioo_subset_Icc_self hy) (by simpa using hx)
  have hle := (intervalIntegral.norm_integral_le_abs_integral_norm
    (f := v) (μ := volume) (a := y) (b := x)).trans
    (intervalIntegral.abs_integral_mono_interval (uIoc_subset_uIoc_of_uIcc_subset_uIcc sub)
      (Eventually.of_forall fun _ => norm_nonneg _) (hv.norm.intervalIntegrable _ _))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z hz => hd z (by simpa using sub hz)) (hv.intervalIntegrable _ _), h0, sub_zero] at hle
  simp only [Real.norm_eq_abs] at hle
  exact (sq_le_sq.mpr (by simpa using hle)).trans (norm_one_sq hv)

private theorem decrease {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn F (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∃ d, HasDerivAt F d t ∧ d ≤ 0) : F b ≤ F a := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hc _ _ (left_mem_Icc.mpr hab)
    (right_mem_Icc.mpr hab) hab
  · rw [interior_Icc]
    intro t ht
    obtain ⟨d, h, _⟩ := hd t ht
    exact h.differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    obtain ⟨d, h, hd'⟩ := hd t ht
    rwa [h.deriv]

theorem Heat.decay (h : Heat L 0 f) (hm : (∫ x in (0:ℝ)..1, f.u 0 x) = 0)
    {r : ℝ} (hr : r ∈ Icc 0 L) :
    energy (f.u r) ≤ Real.exp (-(π^2) * r)^2 * energy (f.u 0) := by
  let F := fun t => Real.exp (2 * π^2 * t) * energy (f.u t)
  have hc : Continuous F := (by fun_prop : Continuous (fun t => Real.exp (2 * π^2 * t))).mul h.contE
  have hi : F r ≤ F 0 := by
    apply decrease hr.1 hc.continuousOn
    intro t ht
    have ht' : t ∈ Ioo 0 L := ⟨ht.1, ht.2.trans_le hr.2⟩
    have hmean : (∫ x in (0:ℝ)..1, f.u t x) = 0 := by
      rw [h.mean_law (Ioo_subset_Icc_self ht'), hm, mul_zero, add_zero]
    have hp := poincare (h.sliceU t) (slice h.cv ht.1) (h.dx t (Ioo_subset_Ioc_self ht')) hmean
    refine ⟨_, ((((hasDerivAt_id' t).const_mul (2 * π^2)).exp).mul (h.energy_law ht')), ?_⟩
    linarith only [mul_le_mul_of_nonneg_left hp (Real.exp_pos (2 * π^2 * t)).le]
  unfold F at hi
  rw [mul_zero, Real.exp_zero, one_mul] at hi
  rw [sq, ← Real.exp_add, show -(π^2) * r + -(π^2) * r = -(2 * π^2 * r) by ring,
    Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact hi

theorem Heat.smooth (h : Heat L 0 f) {s : ℝ} (hs : 0 < s) (hsL : s ≤ L) :
    energy (f.u L) + 2 * (L-s) * energy (f.v L) ≤ energy (f.u s) := by
  have hg : ContinuousOn (fun t => energy (f.v t)) (Icc s L) := by
    have cv : Continuous (fun p : ℝ × ℝ => f.v (max s p.1) p.2) :=
      h.cv.comp_continuous ((continuous_const.max continuous_fst).prodMk continuous_snd)
        (fun _ => ⟨hs.trans_le (le_max_left _ _), mem_univ _⟩)
    have c := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun t x => f.v (max s t) x ^ 2) (cv.fun_pow 2) 0 1
    exact c.continuousOn.congr (fun t ht => by dsimp [energy]; rw [max_eq_right ht.1])
  let F := fun t => energy (f.u t) + 2 * (t-s) * energy (f.v t)
  have hc : ContinuousOn F (Icc s L) := h.contE.continuousOn.add
    ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).mul hg)
  have hi : F L ≤ F s := by
    apply decrease hsL hc
    intro t ht
    have ht' : t ∈ Ioo 0 L := ⟨hs.trans ht.1, ht.2⟩
    refine ⟨_, (h.energy_law ht').add ((((hasDerivAt_id' t).sub_const s).const_mul 2).mul
      (h.gradient_law ht')), ?_⟩
    linarith only [mul_nonneg (sub_nonneg.mpr ht.1.le) (energy_nonneg (f.a t))]
  simpa [F] using hi

theorem Heat.endpoint_bound (h : Heat L 0 f) (hm : (∫ x in (0:ℝ)..1, f.u 0 x) = 0)
    (hL : 1 < L) (hE : energy (f.u 0) ≤ 1) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |f.u L x| ≤ Real.exp (π^2) * Real.exp (-(π^2) * L) := by
  have hL' : 0 < L := zero_lt_one.trans hL
  have hmean : (∫ x in (0:ℝ)..1, f.u L x) = 0 := by
    rw [h.mean_law (right_mem_Icc.mpr hL'.le), hm, mul_zero, add_zero]
  have hpt := mean_zero_bound (h.sliceU L) (slice h.cv hL')
    (h.dx L (right_mem_Ioc.mpr hL')) hmean hx
  have hs := h.smooth (sub_pos.mpr hL) (sub_le_self L zero_le_one)
  have he := h.decay hm ⟨(sub_pos.mpr hL).le, sub_le_self L zero_le_one⟩
  rw [← Real.exp_add, show π^2 + -(π^2)*L = -(π^2)*(L-1) by ring]
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [sq_abs]
  linarith only [hpt, hs, he, energy_nonneg (f.u L), energy_nonneg (f.v L),
    mul_le_mul_of_nonneg_left hE (sq_nonneg (Real.exp (-(π^2)*(L-1))))]

/-! Time integration up to the switch. Positivity of squared-gradient
power gives automatic integrability even with incompatible initial data. -/

private theorem integrate_power {F P : ℝ → ℝ} (hL : 0 ≤ L) (hc : Continuous F)
    (hd : ∀ t ∈ Ioo 0 L, HasDerivAt F (P t) t) (hp : ∀ t, 0 ≤ P t) :
    IntervalIntegrable P volume 0 L ∧ (∫ t in (0:ℝ)..L, P t) = F L - F 0 := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mpr
    (intervalIntegral.integrableOn_deriv_of_nonneg hc.continuousOn hd (fun t _ => hp t))
  exact ⟨hi, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL hc.continuousOn hd hi⟩

theorem Heat.diss_law (h : Heat L 0 f) (hL : 0 ≤ L) :
    IntervalIntegrable (fun t => energy (f.v t)) volume 0 L ∧
    diss L f = (energy (f.u 0) - energy (f.u L)) / 2 := by
  have hd (t : ℝ) (ht : t ∈ Ioo 0 L) :
      HasDerivAt (fun s => -(energy (f.u s)) / 2) (energy (f.v t)) t := by
    convert (h.energy_law ht).neg.div_const 2 using 1
    ring
  obtain ⟨hi, he⟩ := integrate_power hL (h.contE.fun_neg.div_const 2) hd (fun _ => energy_nonneg _)
  refine ⟨hi, ?_⟩
  rw [diss, he]
  ring

private theorem base_power : (∫ x in (0:ℝ)..1, (x - 1)^2) = 1/3 := by
  have d (x : ℝ) : HasDerivAt (fun t => (t-1)^3 / 3) ((x-1)^2) x := by
    convert (((hasDerivAt_id' x).sub_const 1).pow 3).div_const 3 using 1
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
    ((by fun_prop : Continuous (fun x : ℝ => (x - 1)^2)).intervalIntegrable _ _)]
  norm_num

private theorem split_power {v : ℝ → ℝ} (hv : Continuous v) :
    energy v = 1/3 + 2 * cross (fun x => v x - (x-1)) +
      energy (fun x => v x - (x-1)) := by
  let g := fun x => v x - (x-1)
  have i₁ : IntervalIntegrable (fun x : ℝ => (x-1)^2) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have i₂ : IntervalIntegrable (fun x : ℝ => 2 * ((x-1) * g x)) volume 0 1 :=
    Continuous.intervalIntegrable (by unfold g; fun_prop) _ _
  have i₃ : IntervalIntegrable (fun x => g x ^ 2) volume 0 1 :=
    Continuous.intervalIntegrable (by unfold g; fun_prop) _ _
  have h : (fun x => v x ^ 2) =
      (fun x => (x-1)^2 + 2 * ((x-1) * g x) + g x ^ 2) := by
    funext x
    unfold g
    ring
  unfold energy cross
  rw [h, intervalIntegral.integral_add (i₁.add i₂) i₃, intervalIntegral.integral_add i₁ i₂,
    intervalIntegral.integral_const_mul, base_power]

theorem Heat.physical_diss (h : Heat L 1 f) (hL : 0 ≤ L) :
    IntervalIntegrable (fun t => energy (f.v t)) volume 0 L ∧
    diss L f = L / 3 + 2 * (moment ((transient f).u 0) - moment ((transient f).u L)) +
      (energy ((transient f).u 0) - energy ((transient f).u L)) / 2 := by
  let w := transient f
  have hw : Heat L 0 w := h.remainder
  have cm : Continuous (fun s => moment (w.u s)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s x => b x * w.u s x) ((b_cont.comp continuous_snd).fun_mul hw.cu) _ _
  let F := fun s => s/3 - 2 * moment (w.u s) - energy (w.u s)/2
  have cF : Continuous F := ((continuous_id.div_const 3).sub (continuous_const.mul cm)).sub
    (hw.contE.div_const 2)
  have hd (t : ℝ) (ht : t ∈ Ioo 0 L) : HasDerivAt F (energy (f.v t)) t := by
    convert (((hasDerivAt_id' t).div_const 3).sub ((hw.moment_law ht).const_mul 2)).sub
      ((hw.energy_law ht).div_const 2) using 1
    rw [split_power (slice h.cv ht.1)]
    change 1/3 + 2 * cross (w.v t) + energy (w.v t) =
      1/3 - 2 * -cross (w.v t) - -2 * energy (w.v t) / 2
    ring
  obtain ⟨hi, he⟩ := integrate_power hL cF hd (fun _ => energy_nonneg _)
  refine ⟨hi, ?_⟩
  rw [diss, he]
  unfold F w
  ring

theorem Heat.subtract {g : Flow} (hf : Heat L σ f) (hg : Heat L σ g) :
    Heat L 0 (difference f g) where
  cu := hf.cu.fun_sub hg.cu
  cv := hf.cv.fun_sub hg.cv
  ca := hf.ca.fun_sub hg.ca
  cj := hf.cj.fun_sub hg.cj
  dx t ht x hx := (hf.dx t ht x hx).sub (hg.dx t ht x hx)
  dt t ht x hx := (hf.dt t ht x hx).sub (hg.dt t ht x hx)
  pde t ht x hx := (hf.pde t ht x hx).sub (hg.pde t ht x hx)
  dtx t ht x hx := (hf.dtx t ht x hx).sub (hg.dtx t ht x hx)
  dxt t ht x hx := (hf.dxt t ht x hx).sub (hg.dxt t ht x hx)
  wall t ht := by simp [difference, hf.wall t ht, hg.wall t ht]
  back t ht := by simp [difference, hf.back t ht, hg.back t ht]

private theorem energy_congr {g k : ℝ → ℝ} (h : EqOn g k (Icc (0:ℝ) 1)) :
    energy g = energy k :=
  intervalIntegral.integral_congr fun _ hx => congrArg (fun y : ℝ => y^2) (h (by simpa using hx))

private theorem periodic_zero (h : Heat L 0 f) (hL : 0 < L)
    (hm : (∫ x in (0:ℝ)..1, f.u 0 x) = 0)
    (hp : EqOn (f.u L) (f.u 0) (Icc (0:ℝ) 1))
    {t x : ℝ} (ht : t ∈ Icc 0 L) (hx : x ∈ Icc (0:ℝ) 1) : f.u t x = 0 := by
  have d := h.decay hm (right_mem_Icc.mpr hL.le)
  rw [energy_congr hp] at d
  have he : Real.exp (-(π^2) * L)^2 < 1 := by
    rw [sq, ← Real.exp_add, Real.exp_lt_one_iff]
    have := mul_neg_of_neg_of_pos (neg_neg_of_pos (pow_pos Real.pi_pos 2)) hL
    exact add_neg this this
  have z : energy (f.u 0) = 0 := by
    by_contra hn
    have hp0 := lt_of_le_of_ne (energy_nonneg (f.u 0)) (Ne.symm hn)
    exact (not_lt_of_ge d) (by simpa using mul_lt_mul_of_pos_right he hp0)
  have ht' := h.decay hm ht
  rw [z, mul_zero] at ht'
  by_contra hne
  exact (not_lt_of_ge ht') (intervalIntegral.integral_pos zero_lt_one
    ((h.sliceU t).fun_pow 2).continuousOn (fun y _ => sq_nonneg _)
    ⟨x, hx, sq_pos_of_ne_zero hne⟩)

variable {c : Cycle}

theorem Periodic.other_mean (h : Periodic L c) (hL : 0 ≤ L) :
    (∫ x in (0:ℝ)..1, c.minus.u 0 x) = 0 := by
  have hm := h.up.mean_law (right_mem_Icc.mpr hL)
  have hi : (∫ x in (0:ℝ)..1, c.plus.u L x) =
      (∫ x in (0:ℝ)..1, L - c.minus.u 0 x) :=
    intervalIntegral.integral_congr fun x hx => h.mid x (by simpa using hx)
  rw [hm, h.mean, intervalIntegral.integral_sub intervalIntegrable_const
    ((h.down.sliceU 0).intervalIntegrable _ _), intervalIntegral.integral_const,
    sub_zero, one_smul] at hi
  linarith

/-- The sign-reversed second leg agrees with the first, including both
traces. This follows from decay of the periodic difference. -/
theorem Periodic.symmetry (h : Periodic L c) (hL : 0 < L)
    {t x : ℝ} (ht : t ∈ Icc 0 L) (hx : x ∈ Icc (0:ℝ) 1) :
    c.plus.u t x = c.minus.u t x := by
  apply sub_eq_zero.mp
  refine periodic_zero (h.up.subtract h.down) hL ?_ ?_ ht hx
  · simp only [difference]
    rw [intervalIntegral.integral_sub ((h.up.sliceU 0).intervalIntegrable _ _)
      ((h.down.sliceU 0).intervalIntegrable _ _), h.mean, h.other_mean hL.le, sub_zero]
  · intro y hy
    dsimp [difference]
    rw [h.mid y hy, h.endpt y hy]
    ring

theorem Periodic.equal_diss (h : Periodic L c) (hL : 0 < L) :
    diss L c.minus = diss L c.plus := by
  have ha (t : ℝ) (ht : t ∈ Icc 0 L) :
      EqOn ((transient c.minus).u t) ((transient c.plus).u t) (Icc (0:ℝ) 1) := by
    intro x hx
    simp [transient, h.symmetry hL ht hx]
  have hb (t : ℝ) (ht : t ∈ Icc 0 L) :
      moment ((transient c.minus).u t) = moment ((transient c.plus).u t) :=
    intervalIntegral.integral_congr fun x hx => congrArg (b x * ·) (ha t ht (by simpa using hx))
  have h₀ := left_mem_Icc.mpr hL.le
  have h₁ := right_mem_Icc.mpr hL.le
  rw [(h.down.physical_diss hL.le).2, (h.up.physical_diss hL.le).2, hb 0 h₀, hb L h₁,
    energy_congr (ha 0 h₀), energy_congr (ha L h₁)]

theorem Periodic.zero_mean (h : Periodic L c) :
    (∫ x in (0:ℝ)..1, (transient c.plus).u 0 x) = 0 := by
  simp only [transient, sub_zero]
  rw [intervalIntegral.integral_sub ((h.up.sliceU 0).intervalIntegrable _ _)
    (b_cont.intervalIntegrable _ _), h.mean, b_mean, sub_zero]

theorem Periodic.switch (h : Periodic L c) (hL : 0 < L) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (transient c.plus).u 0 x = -2 * b x - (transient c.plus).u L x := by
  simp only [transient]
  rw [h.endpt x hx, h.symmetry hL (right_mem_Icc.mpr hL.le) hx]
  ring

theorem Periodic.swing_eq (h : Periodic L c) (hL : 0 < L) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    swing L c x = L + 2 * b x + 2 * (transient c.plus).u L x := by
  have hs := h.switch hL hx
  simp only [transient] at hs
  unfold swing transient
  dsimp
  linarith

theorem Heat.cross_law (h : Heat L 1 f) (hL : 0 ≤ L) :
    interaction L f = moment ((transient f).u 0) - moment ((transient f).u L) := by
  let w := transient f
  have hw : Heat L 0 w := h.remainder
  have h₁ := (h.physical_diss hL).1
  have h₂ := (hw.diss_law hL).1
  have hi : IntervalIntegrable (fun t => cross (w.v t)) volume 0 L := by
    refine (((h₁.sub (intervalIntegrable_const (c := (1:ℝ)/3))).sub h₂).div_const 2).congr_uIoo ?_
    intro s hs
    rw [uIoo_of_le hL] at hs
    have hf : energy (f.v s) = 1/3 + 2 * cross (w.v s) + energy (w.v s) :=
      split_power (slice h.cv hs.1)
    change (energy (f.v s) - 1/3 - energy (w.v s))/2 = cross (w.v s)
    rw [hf]
    ring
  have cm : Continuous (fun s => moment (w.u s)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s x => b x * w.u s x) ((b_cont.comp continuous_snd).fun_mul hw.cu) _ _
  have hd (t : ℝ) (ht : t ∈ Ioo 0 L) :
      HasDerivAt (fun s => -moment (w.u s)) (cross (w.v t)) t := by
    simpa using (hw.moment_law ht).fun_neg
  change (∫ t in (0:ℝ)..L, cross (w.v t)) = moment (w.u 0) - moment (w.u L)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL cm.fun_neg.continuousOn hd hi]
  ring

theorem Periodic.switch_integrals (h : Periodic L c) (hL : 0 < L) :
    let w := transient c.plus
    energy (w.u 0) = 4/45 + 4 * moment (w.u L) + energy (w.u L) ∧
    moment (w.u 0) = -2/45 - moment (w.u L) := by
  let w := transient c.plus
  have hc : Continuous (w.u L) := h.up.remainder.sliceU L
  have ib := (b_cont.fun_pow 2).intervalIntegrable (μ := volume) 0 1
  have im := (b_cont.fun_mul hc).intervalIntegrable (μ := volume) 0 1
  have ie := (hc.fun_pow 2).intervalIntegrable (μ := volume) 0 1
  constructor
  · have eq : energy (w.u 0) =
        ∫ x in (0:ℝ)..1, 4 * b x ^ 2 + 4 * (b x * w.u L x) + w.u L x ^ 2 := by
      apply intervalIntegral.integral_congr
      intro x hx
      change w.u 0 x ^ 2 = _
      have sw : w.u 0 x = -2 * b x - w.u L x := h.switch hL (by simpa using hx)
      rw [sw]
      ring
    change energy (w.u 0) = 4/45 + 4 * moment (w.u L) + energy (w.u L)
    rw [eq, intervalIntegral.integral_add ((ib.const_mul 4).add (im.const_mul 4)) ie,
      intervalIntegral.integral_add (ib.const_mul 4) (im.const_mul 4),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_b_sq]
    unfold energy moment
    ring
  · have eq : moment (w.u 0) =
        ∫ x in (0:ℝ)..1, -2 * b x ^ 2 - b x * w.u L x := by
      apply intervalIntegral.integral_congr
      intro x hx
      change b x * w.u 0 x = _
      have sw : w.u 0 x = -2 * b x - w.u L x := h.switch hL (by simpa using hx)
      rw [sw]
      ring
    change moment (w.u 0) = -2/45 - moment (w.u L)
    rw [eq, intervalIntegral.integral_sub (ib.const_mul (-2)) im,
      intervalIntegral.integral_const_mul, integral_b_sq]
    unfold moment
    ring

/-- Exact terms before passing to the slow limit. -/
theorem Periodic.exact_dissipation (h : Periodic L c) (hL : 0 < L) :
    let w := transient c.plus
    diss L w = 2/45 + 2 * moment (w.u L) ∧
    interaction L c.plus = -2/45 - 2 * moment (w.u L) ∧
    diss L c.plus = L/3 - 2/45 - 2 * moment (w.u L) := by
  obtain ⟨he, hm⟩ := h.switch_integrals hL
  dsimp only
  rw [(h.up.remainder.diss_law hL.le).2, h.up.cross_law hL.le,
    (h.up.physical_diss hL.le).2, he, hm]
  exact ⟨by ring, by ring, by ring⟩

private theorem exp_estimate (hL : 0 < L) :
    Real.exp (-(π^2) * L) ≤ 1 / (1 + L) := by
  rw [neg_mul, Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  have hp : 1 ≤ π^2 := by nlinarith [Real.pi_gt_three]
  linarith [Real.add_one_le_exp (π^2 * L), mul_le_mul_of_nonneg_right hp hL.le]

theorem Periodic.initial_bound (h : Periodic L c) (hL : 1 < L) :
    energy ((transient c.plus).u 0) ≤ 1 := by
  let w := transient c.plus
  have hw : Heat L 0 w := h.up.remainder
  have hp := zero_lt_one.trans hL
  have hd := hw.decay h.zero_mean (right_mem_Icc.mpr hp.le)
  have hq : Real.exp (-(π^2) * L) ≤ 1/2 :=
    (exp_estimate hp).trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hs := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.exp_pos _).le hq 2) (energy_nonneg (w.u 0))
  have ib := ((b_cont.fun_pow 2).intervalIntegrable (μ := volume) 0 1).const_mul 8
  have ie := (((hw.sliceU L).fun_pow 2).intervalIntegrable (μ := volume) 0 1).const_mul 2
  have hi := intervalIntegral.integral_mono_on zero_le_one
    (((hw.sliceU 0).fun_pow 2).intervalIntegrable _ _) (ib.add ie)
    (fun x hx => by
      have sw : w.u 0 x = -2 * b x - w.u L x := h.switch hp hx
      change w.u 0 x ^ 2 ≤ 8 * b x ^ 2 + 2 * w.u L x ^ 2
      rw [sw]
      nlinarith only [sq_nonneg (2 * b x - w.u L x)])
  change energy (w.u 0) ≤ ∫ x in (0:ℝ)..1, 8 * b x ^ 2 + 2 * w.u L x ^ 2 at hi
  rw [intervalIntegral.integral_add ib ie, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_b_sq] at hi
  change energy (w.u 0) ≤ 8 * (1/45) + 2 * energy (w.u L) at hi
  change energy (w.u 0) ≤ 1
  linarith only [hi, hd, hs]

theorem Periodic.terminal_bound (h : Periodic L c) (hL : 1 < L)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |(transient c.plus).u L x| ≤ Real.exp (π^2) * Real.exp (-(π^2) * L) :=
  h.up.remainder.endpoint_bound h.zero_mean hL (h.initial_bound hL) hx

/-! Bounds for the normalized observables. The integrated bounds only
use L² decay. The uniform estimate above also controls the switch itself. -/

private theorem b_bound {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : |b x| ≤ 1 := by
  unfold b
  rw [abs_le]
  constructor <;> nlinarith [hx.1, hx.2]

private theorem tail_bound {g : ℝ → ℝ} (hg : Continuous g) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) :
    |∫ s in x..1, g s| ≤ ∫ s in (0:ℝ)..1, |g s| :=
  (intervalIntegral.abs_integral_le_integral_abs hx.2).trans
    (intervalIntegral.integral_mono_interval hx.1 hx.2 le_rfl
      (Eventually.of_forall fun _ => abs_nonneg _) (hg.abs.intervalIntegrable _ _))

theorem Periodic.l1_bound (h : Periodic L c) (hL : 1 < L) :
    (∫ x in (0:ℝ)..1, |(transient c.plus).u L x|) ≤ Real.exp (-(π^2) * L) := by
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  exact (norm_one_sq (h.up.remainder.sliceU L)).trans
    ((h.up.remainder.decay h.zero_mean (right_mem_Icc.mpr (zero_lt_one.trans hL).le)).trans
      (mul_le_of_le_one_right (sq_nonneg _) (h.initial_bound hL)))

theorem Periodic.moment_bound (h : Periodic L c) (hL : 1 < L) :
    |moment ((transient c.plus).u L)| ≤ Real.exp (-(π^2) * L) := by
  have hw := h.up.remainder.sliceU L
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    ((intervalIntegral.integral_mono_on zero_le_one
      ((b_cont.fun_mul hw).abs.intervalIntegrable _ _) (hw.abs.intervalIntegrable _ _) ?_).trans
        (h.l1_bound hL))
  intro x hx
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (b_bound hx)

theorem Periodic.switch_bounds (h : Periodic L c) (hL : 1 < L) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) :
    |(transient c.plus).u 0 x + 2 * b x| ≤ Real.exp (π^2) * Real.exp (-(π^2) * L) ∧
    |swing L c x - (L + 2 * b x)| ≤ 2 * Real.exp (π^2) * Real.exp (-(π^2) * L) := by
  have hp := zero_lt_one.trans hL
  have hb := h.terminal_bound hL hx
  rw [h.switch hp hx, h.swing_eq hp hx, add_sub_cancel_left,
    show -2 * b x - (transient c.plus).u L x + 2 * b x = -(transient c.plus).u L x by ring,
    abs_neg, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), mul_assoc]
  exact ⟨hb, mul_le_mul_of_nonneg_left hb (by norm_num)⟩

variable {e : ℝ}

theorem half_gt_one (he : e ∈ Ioo (0:ℝ) (1/2)) : 1 < half e := by
  unfold half
  rw [lt_div_iff₀ (by linarith [he.1])]
  linarith [he.2]

theorem half_scale (he : 0 < e) : 2 * e * half e = 1 := by
  unfold half
  field_simp

theorem tail_le (he : 0 < e) : tail e ≤ 2 * e := by
  have hp : 0 < half e := by unfold half; positivity
  refine (exp_estimate hp).trans ?_
  rw [div_le_iff₀ (by positivity)]
  linarith [half_scale he]

theorem Periodic.numerator_bound (h : Periodic (half e) c) (he : e ∈ Ioo (0:ℝ) (1/2)) :
    |N e c - (1 - 4/15 * e)| ≤ 12 * e * tail e := by
  have hl := half_gt_one he
  have hp := zero_lt_one.trans hl
  let m := moment ((transient c.plus).u (half e))
  have eq : N e c - (1 - 4/15*e) = -(12*e) * m := by
    unfold N
    rw [h.equal_diss hp, (h.exact_dissipation hp).2.2]
    unfold m
    linarith only [half_scale he.1]
  rw [eq, abs_mul, abs_neg, abs_of_pos (show 0 < 12 * e by linarith [he.1])]
  exact mul_le_mul_of_nonneg_left (h.moment_bound hl) (by linarith [he.1])

private theorem continuous_tail {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun x : ℝ => ∫ s in x..1, f s) := by
  simp_rw [intervalIntegral.integral_symm 1 _]
  exact (intervalIntegral.differentiable_integral_of_continuous hf).continuous.fun_neg

private theorem leading_bound (he : e ∈ Ioo (0:ℝ) (1/2)) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |leading e x| ≤ 3 := by
  have hb : |∫ s in x..1, b s| ≤ 1 := by
    have hi := intervalIntegral.integral_mono_on zero_le_one
      (b_cont.abs.intervalIntegrable (μ := volume) _ _) (intervalIntegrable_const (c := (1:ℝ)))
      (fun y hy => b_bound hy)
    rw [intervalIntegral.integral_const, sub_zero, one_smul] at hi
    exact (tail_bound b_cont hx).trans hi
  unfold leading
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (sub_nonneg.mpr hx.2), abs_mul, abs_of_pos (by linarith [he.1] : 0 < 4*e)]
  linarith only [hx.1, he.2, mul_le_mul_of_nonneg_left hb (by linarith [he.1] : 0 ≤ 4*e)]

theorem Periodic.primitive_eq (h : Periodic (half e) c) (he : 0 < e) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) :
    swingPrimitive e c x = leading e x +
      4*e*(∫ s in x..1, (transient c.plus).u (half e) s) := by
  have hp : 0 < half e := by unfold half; positivity
  have ib := (b_cont.intervalIntegrable (μ := volume) x 1).const_mul 2
  have iw := ((h.up.remainder.sliceU (half e)).intervalIntegrable (μ := volume) x 1).const_mul 2
  have eq : (∫ s in x..1, swing (half e) c s) =
      ∫ s in x..1, half e + 2 * b s + 2 * (transient c.plus).u (half e) s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hx.2] at hs
    exact h.swing_eq hp ⟨hx.1.trans hs.1, hs.2⟩
  unfold swingPrimitive leading
  rw [eq, intervalIntegral.integral_add (intervalIntegrable_const.add ib) iw,
    intervalIntegral.integral_add intervalIntegrable_const ib, intervalIntegral.integral_const,
    smul_eq_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  linarith only [congrArg (fun a => (1-x)*a) (half_scale he)]

theorem Periodic.primitive_bound (h : Periodic (half e) c) (he : e ∈ Ioo (0:ℝ) (1/2))
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |swingPrimitive e c x ^ 2 - leading e x ^ 2| ≤ 32 * e * tail e := by
  have h₀ : 0 < 4*e := by linarith [he.1]
  have hd : |swingPrimitive e c x - leading e x| ≤ 4 * e * tail e := by
    rw [h.primitive_eq he.1 hx, add_sub_cancel_left, abs_mul, abs_of_pos h₀]
    exact mul_le_mul_of_nonneg_left ((tail_bound (h.up.remainder.sliceU _) hx).trans
      (h.l1_bound (half_gt_one he))) h₀.le
  have ht : tail e ≤ 1 := by linarith [he.2, tail_le he.1]
  have hl := leading_bound he hx
  have hs : |swingPrimitive e c x + leading e x| ≤ 8 := by
    rw [abs_le] at hd hl ⊢
    have hb := mul_le_mul_of_nonneg_left ht h₀.le
    constructor <;> linarith [he.2]
  rw [sq_sub_sq, abs_mul]
  calc
    _ ≤ 8 * (4 * e * tail e) := mul_le_mul hs hd (abs_nonneg _) (by norm_num)
    _ = _ := by ring

theorem energy_scale (a : ℝ) (g : ℝ → ℝ) :
    energy (fun x => a * g x) = a^2 * energy g := by
  unfold energy
  simp_rw [mul_pow]
  rw [intervalIntegral.integral_const_mul]

theorem Periodic.denominator_bound (h : Periodic (half e) c) (he : e ∈ Ioo (0:ℝ) (1/2)) :
    |D e c - (1 - 8/15 * e + 32/315 * e^2)| ≤ 96 * e * tail e := by
  have hs : Continuous (swing (half e) c) :=
    (h.up.sliceU (half e)).fun_sub (h.up.sliceU 0)
  have cp : Continuous (swingPrimitive e c) :=
    continuous_const.fun_mul (continuous_tail hs)
  have cl : Continuous (leading e) :=
    (continuous_const.fun_sub continuous_id').fun_add
      (continuous_const.fun_mul (continuous_tail b_cont))
  have hp := (cp.fun_pow 2).intervalIntegrable (μ := volume) 0 1
  have hl := (cl.fun_pow 2).intervalIntegrable (μ := volume) 0 1
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x => swingPrimitive e c x^2 - leading e x^2) (a := 0) (b := 1)
    (C := 32 * e * tail e) (fun x hx => by
      rw [Real.norm_eq_abs]
      exact h.primitive_bound he (by simpa using (uIoc_subset_uIcc hx)))
  rw [Real.norm_eq_abs, intervalIntegral.integral_sub hp hl, sub_zero,
    abs_one, mul_one] at hi
  have hp' : D e c = 3 * energy (swingPrimitive e c) := by
    unfold D dualSq swingPrimitive
    rw [energy_scale]
    ring
  have hl' : 3 * energy (leading e) = 1 - 8/15 * e + 32/315 * e^2 := integrals.2 e
  change |energy (swingPrimitive e c) - energy (leading e)| ≤ _ at hi
  rw [hp', ← hl', ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
  linarith only [hi]

theorem Periodic.quadratic_bounds (h : Periodic (half e) c) (he : e ∈ Ioo (0:ℝ) (1/2)) :
    |N e c - (1 - 4/15 * e)| ≤ 24 * e^2 ∧
    |D e c - (1 - 8/15 * e)| ≤ 193 * e^2 := by
  have ht := mul_le_mul_of_nonneg_left (tail_le he.1) he.1.le
  have hn := h.numerator_bound he
  have hd := h.denominator_bound he
  constructor
  · linarith only [hn, ht]
  · rw [abs_le] at hd ⊢
    constructor <;> linarith only [hd.1, hd.2, ht, sq_nonneg e]

/-! Restore physical units. The scale in the floor is H³/k since its
inner integral carries one H and the square is integrated over z. -/

theorem Slab.diff_pos (p : Slab) : 0 < p.diff :=
  div_pos (mul_pos p.Cpos (pow_pos p.Hpos _)) p.kpos

theorem Slab.period_pos (p : Slab) (he : 0 < e) : 0 < p.period e := div_pos p.diff_pos he

theorem Slab.epsilon (p : Slab) (e : ℝ) : p.diff / p.period e = e := by
  unfold period
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ p.diff_pos.ne']

theorem Slab.reference_pos (p : Slab) (he : 0 < e) : 0 < p.reference e :=
  div_pos (mul_pos (mul_pos (sq_pos_of_ne_zero p.qne) p.Hpos) (p.period_pos he))
    (mul_pos (by norm_num) p.kpos)

theorem Slab.phi_scale (p : Slab) (he : 0 < e) (c : Cycle) :
    p.phi e c = p.reference e * N e c := by
  unfold phi reference period N
  have hk := p.kpos.ne'
  field_simp

theorem Slab.floor_scale (p : Slab) (he : 0 < e) (c : Cycle) :
    p.floor e c = p.reference e * D e c := by
  have hC := p.Cpos.ne'
  have hH := p.Hpos.ne'
  have hk := p.kpos.ne'
  unfold floor reference period diff D dualSq delta
  simp_rw [intervalIntegral.integral_const_mul]
  rw [energy_scale]
  field_simp
  ring

theorem Slab.ratio_eq (p : Slab) (he : 0 < e) (c : Cycle) :
    p.ratio e c = N e c / D e c := by
  rw [ratio, p.phi_scale he, p.floor_scale he, mul_div_mul_left _ _ (p.reference_pos he).ne']

theorem Slab.explicit_bounds (p : Slab) (h : Periodic (half e) c)
    (he : e ∈ Ioo (0:ℝ) (1/2)) :
    |p.phi e c / p.reference e - (1 - 4/15 * e)| ≤ 12 * e * tail e ∧
    |p.floor e c / p.reference e - (1 - 8/15 * e + 32/315 * e^2)| ≤ 96 * e * tail e := by
  rw [p.phi_scale he.1, p.floor_scale he.1, mul_div_cancel_left₀ _ (p.reference_pos he.1).ne',
    mul_div_cancel_left₀ _ (p.reference_pos he.1).ne']
  exact ⟨h.numerator_bound he, h.denominator_bound he⟩

theorem Slab.swing_bound (p : Slab) (h : Periodic (half e) c)
    (he : e ∈ Ioo (0:ℝ) (1/2)) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |p.delta e c x - (p.q * p.period e / (2*p.H) + 2*p.C*p.q*p.H/p.k * b x)| ≤
      |p.C * (p.q * p.H / p.k)| * (2 * Real.exp (π^2) * tail e) := by
  have eq : p.delta e c x - (p.q * p.period e / (2*p.H) + 2*p.C*p.q*p.H/p.k * b x) =
      p.C * (p.q * p.H / p.k) * (swing (half e) c x - (half e + 2 * b x)) := by
    unfold delta period half diff
    have hH := p.Hpos.ne'
    have hk := p.kpos.ne'
    have he' := he.1
    field_simp
  rw [eq, abs_mul]
  exact mul_le_mul_of_nonneg_left (h.switch_bounds (half_gt_one he) hx).2 (abs_nonneg _)

/-- Both paper expansions with a stronger, exponentially small error
after the quadratic term of the floor. -/
theorem Slab.expansions (p : Slab) {cycles : ℝ → Cycle}
    (h : ∀ᶠ e in 𝓝[>] (0:ℝ), Periodic (half e) (cycles e)) :
    (fun e => p.phi e (cycles e) / p.reference e - (1 - 4/15 * e))
      =O[𝓝[>] (0:ℝ)] tail ∧
    (fun e => p.floor e (cycles e) / p.reference e - (1 - 8/15 * e + 32/315 * e^2))
      =O[𝓝[>] (0:ℝ)] tail ∧
    (fun e => p.floor e (cycles e) / p.reference e - (1 - 8/15 * e))
      =O[𝓝[>] (0:ℝ)] (fun e => e^2) := by
  have hs : ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Ioo (0:ℝ) (1/2) := Ioo_mem_nhdsGT (by norm_num)
  refine ⟨isBigO_iff.mpr ⟨6, ?_⟩, isBigO_iff.mpr ⟨48, ?_⟩, isBigO_iff.mpr ⟨193, ?_⟩⟩
  · filter_upwards [h, hs] with e hc he
    have ht : 0 < tail e := Real.exp_pos _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht]
    exact (p.explicit_bounds hc he).1.trans
      (mul_le_mul_of_nonneg_right (by linarith [he.2]) ht.le)
  · filter_upwards [h, hs] with e hc he
    have ht : 0 < tail e := Real.exp_pos _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht]
    exact (p.explicit_bounds hc he).2.trans
      (mul_le_mul_of_nonneg_right (by linarith [he.2]) ht.le)
  · filter_upwards [h, hs] with e hc he
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg e),
      p.floor_scale he.1, mul_div_cancel_left₀ _ (p.reference_pos he.1).ne']
    exact (hc.quadratic_bounds he).2

theorem Slab.strict (p : Slab) (h : Periodic (half e) c) (he : e ∈ Ioo (0:ℝ) (1/1000)) :
    0 < p.floor e c ∧ 1 < p.ratio e c := by
  obtain ⟨hn, hd⟩ := h.quadratic_bounds ⟨he.1, by linarith [he.2]⟩
  rw [abs_le] at hn hd
  have he' : e^2 < e/1000 := by nlinarith [he.1, he.2]
  have hD : 0 < D e c := by linarith [hd.1, he.2]
  rw [p.floor_scale he.1, p.ratio_eq he.1, one_lt_div hD]
  exact ⟨mul_pos (p.reference_pos he.1) hD, by linarith [hn.1, hd.2, he.1]⟩

/-- Theorem 4 for every family of normalized classical periodic heat flows. -/
theorem Slab.slow_sensible (p : Slab) {cycles : ℝ → Cycle}
    (h : ∀ᶠ e in 𝓝[>] (0:ℝ), Periodic (half e) (cycles e)) :
    (fun e => p.ratio e (cycles e) - (1 + 4/15 * e))
      =O[𝓝[>] (0:ℝ)] (fun e => e^2) ∧
    Tendsto (fun e => p.ratio e (cycles e)) (𝓝[>] (0:ℝ)) (𝓝[>] 1) := by
  have hs : ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Ioo (0:ℝ) (1/2) := Ioo_mem_nhdsGT (by norm_num)
  have hn : (fun e => N e (cycles e) - (1 - 4/15 * e))
      =O[𝓝[>] (0:ℝ)] (fun e => e^2) := by
    refine isBigO_iff.mpr ⟨24, ?_⟩
    filter_upwards [h, hs] with e hc he
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg e)]
    exact (hc.quadratic_bounds he).1
  have hd : (fun e => D e (cycles e) - (1 - 8/15 * e))
      =O[𝓝[>] (0:ℝ)] (fun e => e^2) := by
    refine isBigO_iff.mpr ⟨193, ?_⟩
    filter_upwards [h, hs] with e hc he
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg e)]
    exact (hc.quadratic_bounds he).2
  obtain ⟨ho, ht⟩ := slow (N := fun e => N e (cycles e)) (D := fun e => D e (cycles e)) hn hd
  have eq : (fun e => N e (cycles e) / D e (cycles e)) =ᶠ[𝓝[>] (0:ℝ)]
      (fun e => p.ratio e (cycles e)) := by
    filter_upwards [hs] with e he
    exact (p.ratio_eq he.1 _).symm
  refine ⟨ho.congr' ?_ EventuallyEq.rfl, tendsto_nhdsWithin_iff.mpr ⟨ht.congr' eq, ?_⟩⟩
  · filter_upwards [eq] with e he
    exact congrArg (· - (1 + 4/15 * e)) he
  · filter_upwards [h, Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/1000)] with e hc he
    exact (p.strict hc he).2

/-! The dual norm is the variational supremum over one-dimensional H¹
tests with trace zero at the driven face. -/

private theorem tail_pairing {g v : ℝ → ℝ} (hg : Continuous g)
    (hv : AbsolutelyContinuousOnInterval v 0 1) (hv0 : v 0 = 0) :
    (∫ x in (0:ℝ)..1, v x * g x) = ∫ x in (0:ℝ)..1, deriv v x * (∫ y in x..1, g y) := by
  let F := fun x : ℝ => ∫ y in x..1, g y
  have hF : AbsolutelyContinuousOnInterval F 0 1 := by
    unfold F
    simp_rw [intervalIntegral.integral_symm 1 _]
    exact ((hg.intervalIntegrable (μ := volume) 0 1).absolutelyContinuousOnInterval_intervalIntegral
      (c := 1) (by simp)).neg
  have d : deriv F = fun x => -g x := by
    funext x
    exact (intervalIntegral.integral_hasDerivAt_left (hg.intervalIntegrable x 1)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).deriv
  have hh := hv.integral_mul_deriv_eq_deriv_mul hF
  have hb : F 1 = 0 := by simp [F]
  rw [d, hb, hv0] at hh
  simp only [mul_neg, intervalIntegral.integral_neg, mul_zero, zero_mul, sub_zero, zero_sub,
    neg_inj] at hh
  exact hh

theorem Slab.dual_max (p : Slab) {g : ℝ → ℝ} (hg : Continuous g) :
    IsGreatest (p.dualValues g) (p.H^3 / p.k * dualSq g) := by
  let F := fun x : ℝ => ∫ y in x..1, g y
  have hc : Continuous F := continuous_tail hg
  have hH := p.Hpos.ne'
  have hk := p.kpos.ne'
  constructor
  · let u := fun x => (p.H^2 / p.k) * F x
    let v := fun x => ∫ y in (0:ℝ)..x, u y
    have cu : Continuous u := continuous_const.fun_mul hc
    have cv : AbsolutelyContinuousOnInterval v 0 1 :=
      (cu.intervalIntegrable _ _).absolutelyContinuousOnInterval_intervalIntegral (by simp)
    have hv : v 0 = 0 := by simp [v]
    have dv : deriv v = u := by
      funext x
      exact (intervalIntegral.integral_hasDerivAt_right (cu.intervalIntegrable 0 x)
        cu.aestronglyMeasurable.stronglyMeasurableAtFilter cu.continuousAt).deriv
    refine ⟨v, cv, hv, dv.symm ▸ (cu.fun_pow 2).intervalIntegrable 0 1, ?_⟩
    rw [tail_pairing hg cv hv, dv]
    change p.H^3 / p.k * energy F =
      2 * p.H * (∫ x in (0:ℝ)..1, u x * F x) - p.k / p.H * energy u
    unfold u
    rw [energy_scale]
    simp_rw [mul_assoc (p.H^2 / p.k) (F _) (F _), ← sq]
    rw [intervalIntegral.integral_const_mul]
    unfold energy
    field_simp
    ring
  · rintro y ⟨v, hv, hv0, hi, rfl⟩
    rw [tail_pairing hg hv hv0]
    have ip := (hv.intervalIntegrable_deriv.mul_continuousOn hc.continuousOn).const_mul (2*p.H)
    have ig := ((hc.fun_pow 2).intervalIntegrable (μ := volume) 0 1).const_mul (p.H^3/p.k)
    have iv := hi.const_mul (p.k / p.H)
    have hq := intervalIntegral.integral_mono_on zero_le_one ip (ig.add iv) (fun x _ => by
      change 2 * p.H * (deriv v x * F x) ≤ p.H^3/p.k * F x^2 + p.k/p.H * deriv v x^2
      have hpos := p.Hpos
      have kpos := p.kpos
      field_simp
      nlinarith only [sq_nonneg (p.H^2 * F x - p.k * deriv v x)])
    change (∫ x in (0:ℝ)..1, 2*p.H * (deriv v x * F x)) ≤
      ∫ x in (0:ℝ)..1, p.H^3/p.k * F x^2 + p.k/p.H * deriv v x^2 at hq
    rw [intervalIntegral.integral_add ig iv, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hq
    exact sub_le_iff_le_add.mpr hq

theorem Slab.floor_variational (p : Slab) (h : Periodic (half e) c) :
    p.floor e c = 4 / p.period e * sSup (p.dualValues (p.delta e c)) := by
  have hc : Continuous (p.delta e c) := continuous_const.fun_mul
    ((h.up.sliceU (half e)).fun_sub (h.up.sliceU 0))
  rw [(p.dual_max hc).csSup_eq]
  rfl

private theorem scaled_test {v : ℝ → ℝ} (a : ℝ)
    (hi : IntervalIntegrable (fun x => deriv v x ^ 2) volume 0 1) :
    IntervalIntegrable (fun x => deriv (fun t => a * v t) x ^ 2) volume 0 1 := by
  simp_rw [deriv_const_mul_field, mul_pow]
  exact hi.const_mul _

private theorem Slab.scale_dual {v g : ℝ → ℝ} (p : Slab) (a : ℝ)
    (hv : AbsolutelyContinuousOnInterval v 0 1) (hv0 : v 0 = 0)
    (hi : IntervalIntegrable (fun x => deriv v x ^ 2) volume 0 1) :
    2*a * (p.H * ∫ x in (0:ℝ)..1, v x * g x) - a^2 * (p.k/p.H * energy (deriv v))
      ∈ p.dualValues g := by
  refine ⟨fun x => a * v x, hv.const_mul a, by simp [hv0], scaled_test a hi, ?_⟩
  simp_rw [deriv_const_mul_field', mul_assoc a (v _) (g _), intervalIntegral.integral_const_mul]
  rw [energy_scale]
  ring

private theorem Slab.scale_unit {v g : ℝ → ℝ} (p : Slab) (a : ℝ)
    (hv : AbsolutelyContinuousOnInterval v 0 1) (hv0 : v 0 = 0)
    (hi : IntervalIntegrable (fun x => deriv v x ^ 2) volume 0 1)
    (ha : a^2 * (p.k/p.H * energy (deriv v)) ≤ 1) :
    (a * (p.H * ∫ x in (0:ℝ)..1, v x * g x))^2 ∈ p.unitPairings g := by
  refine ⟨fun x => a * v x, hv.const_mul a, by simp [hv0], scaled_test a hi, ?_, ?_⟩
  · rw [deriv_const_mul_field', energy_scale, mul_left_comm]
    exact ha
  · simp_rw [mul_assoc a (v _) (g _), intervalIntegral.integral_const_mul]
    ring

/-- Direct norm characterization in addition to the variational formula. -/
theorem Slab.dual_unit_ball (p : Slab) {g : ℝ → ℝ} (hg : Continuous g) :
    IsGreatest (p.unitPairings g) (p.H^3 / p.k * dualSq g) := by
  let Z := p.H^3 / p.k * dualSq g
  have hm := p.dual_max hg
  have upper : ∀ y ∈ p.unitPairings g, y ≤ Z := by
    rintro _ ⟨v, hv, hv0, hi, hq, rfl⟩
    let a := p.H * ∫ x in (0:ℝ)..1, v x * g x
    have h := hm.2 (p.scale_dual (g := g) a hv hv0 hi)
    change 2*a*a - a^2 * (p.k/p.H * energy (deriv v)) ≤ Z at h
    change a^2 ≤ Z
    linarith only [h, mul_le_mul_of_nonneg_left hq (sq_nonneg a)]
  refine ⟨?_, fun y hy => upper _ hy⟩
  obtain ⟨v, hv, hv0, hi, he⟩ := hm.1
  let a := p.H * ∫ x in (0:ℝ)..1, v x * g x
  let d := p.k / p.H * energy (deriv v)
  have he' : Z = 2*a - d := by unfold Z a d; linarith only [he]
  have hd : 0 ≤ d := mul_nonneg (div_pos p.kpos p.Hpos).le (energy_nonneg _)
  change Z ∈ p.unitPairings g
  rcases hd.eq_or_lt with hz | hp
  · have h := hm.2 (p.scale_dual (g := g) 2 hv hv0 hi)
    change 2*2*a - 2^2*d ≤ Z at h
    have h0 := p.scale_unit (g := g) 0 hv hv0 hi (by simp)
    rw [zero_mul, zero_pow (by norm_num : 2 ≠ 0)] at h0
    have hz' : Z = 0 := by linarith only [he', h, hz, upper 0 h0]
    rwa [hz']
  · let k := (Real.sqrt d)⁻¹
    have hk : k^2 = d⁻¹ := by unfold k; rw [inv_pow, Real.sq_sqrt hp.le]
    have hu := p.scale_unit (g := g) k hv hv0 hi
      (by change k^2 * d ≤ 1; rw [hk, inv_mul_cancel₀ hp.ne'])
    change (k * a)^2 ∈ p.unitPairings g at hu
    have hl : Z ≤ (k * a)^2 := by
      rw [mul_pow, hk, ← div_eq_inv_mul, le_div_iff₀ hp, he']
      nlinarith only [sq_nonneg (a - d)]
    rwa [le_antisymm hl (upper _ hu)]

theorem Slab.floor_unit_ball (p : Slab) (h : Periodic (half e) c) :
    p.floor e c = 4 / p.period e * sSup (p.unitPairings (p.delta e c)) := by
  have hc : Continuous (p.delta e c) := continuous_const.fun_mul
    ((h.up.sliceU (half e)).fun_sub (h.up.sliceU 0))
  rw [(p.dual_unit_ball hc).csSup_eq]
  rfl

/-! Existence, independent of the preceding estimates. The Fourier
series is used only to construct an example, never to assume a decay law. -/

theorem weight_zero : weight 0 = 0 := by simp [weight]

private theorem weight_eq (n : ℕ) : weight n = (4 / π^2) * (1 / (n : ℝ)^2) := by
  by_cases hn : n = 0 <;> simp [weight, hn]

private theorem weight_nonneg (n : ℕ) : 0 ≤ weight n := by
  rw [weight_eq]
  positivity

private theorem weight_summable : Summable weight := by
  rw [show weight = fun n : ℕ => (4 / π^2) * (1 / (n : ℝ)^2) from funext weight_eq]
  exact hasSum_zeta_two.summable.mul_left (4 / π^2)

private theorem majorant_summable (δ : ℝ) : Summable (majorant δ) :=
  weight_summable.mul_right (2 / δ^2)

private theorem coefficient_bound (L : ℝ) (n : ℕ) : |coefficient L n| ≤ weight n := by
  unfold coefficient
  rw [abs_div, abs_neg, abs_of_nonneg (weight_nonneg _), abs_of_pos (by positivity)]
  exact div_le_self (weight_nonneg _) (le_add_of_nonneg_right (Real.exp_pos _).le)

private theorem mode_bound (L : ℝ) (n : ℕ) (t x : ℝ) : ‖(mode L n).u t x‖ ≤ weight n := by
  have ht : Real.exp (-(wave n)^2 * max t 0) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (le_max_right _ _))
  rw [Real.norm_eq_abs]
  dsimp [mode, amplitude]
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
    ((mul_le_of_le_one_right (abs_nonneg _) ht).trans (coefficient_bound L n))

private theorem modes_summable (L t x : ℝ) : Summable (fun n => (mode L n).u t x) :=
  .of_norm_bounded weight_summable (fun n => mode_bound L n t x)

/-- Fourier coefficients of the quadratic profile from the order-two
Bernoulli polynomial on [0,1/2]. -/
theorem profile_cosine {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    HasSum (fun n => -weight n * Real.cos (wave n * x)) (-2 * b x) := by
  have hx' : x/2 ∈ Icc (0:ℝ) 1 := by constructor <;> linarith [hx.1, hx.2]
  have h := (hasSum_one_div_nat_pow_mul_cos one_ne_zero hx').mul_left (-(4 / π^2))
  convert h using 1
  · funext n
    simp only [weight_eq, wave, mul_one]
    rw [show 2 * π * n * (x/2) = (n:ℝ) * π * x by ring]
    ring
  · norm_num [b, Polynomial.bernoulli, Finset.sum_range_succ, Polynomial.map_monomial,
      Polynomial.eval_monomial, bernoulli_two, bernoulli_one, Nat.factorial, Nat.choose]
    field_simp
    ring

theorem series_switch (hL : 0 < L) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (series L).u 0 x + (series L).u L x = -2 * b x := by
  change (∑' n, (mode L n).u 0 x) + (∑' n, (mode L n).u L x) = _
  rw [← Summable.tsum_add (modes_summable L 0 x) (modes_summable L L x)]
  refine Eq.trans (tsum_congr ?_) (profile_cosine hx).tsum_eq
  intro n
  simp only [mode, amplitude, coefficient, max_self, max_eq_left hL.le, mul_zero, Real.exp_zero,
    mul_one]
  field_simp
  ring

private theorem mode_power {δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ t)
    (n : ℕ) {d : ℕ} (hd : d ≤ 4) :
    |amplitude L n t * wave n ^ d| ≤ majorant δ n := by
  by_cases hn : n = 0
  · simp [hn, amplitude, coefficient, weight, majorant]
  have hω : 1 ≤ wave n := by
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    unfold wave
    nlinarith [Real.pi_gt_three]
  have ht' := hδ.trans_le ht
  have hω' : 0 < wave n := zero_lt_one.trans_le hω
  have hp : wave n ^ 4 * Real.exp (-(wave n)^2 * t) ≤ 2 / δ^2 := by
    have he := Real.pow_div_factorial_le_exp (wave n ^ 2 * δ)
      (mul_nonneg (sq_nonneg (wave n)) hδ.le) 2
    norm_num [Nat.factorial] at he
    have hbig := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (sq_nonneg (wave n)))
    rw [neg_mul, Real.exp_neg]
    field_simp
    linarith only [he, hbig]
  have hd' := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hω hd)
    (Real.exp_pos (-(wave n)^2 * t)).le).trans hp
  unfold amplitude majorant
  rw [max_eq_left ht'.le, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (pow_pos hω' _), mul_assoc, mul_comm (Real.exp _)]
  exact mul_le_mul (coefficient_bound L n) hd' (by positivity) (weight_nonneg _)

private theorem mode_bounds {δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ t)
    (L : ℝ) (n : ℕ) (x : ℝ) :
    ‖(mode L n).v t x‖ ≤ majorant δ n ∧
    ‖(mode L n).a t x‖ ≤ majorant δ n ∧
    ‖(mode L n).j t x‖ ≤ majorant δ n := by
  simp only [mode, Real.norm_eq_abs, abs_mul, abs_neg]
  have m (d : ℕ) (hd : d ≤ 4) :
      |amplitude L n t| * |wave n ^ d| ≤ majorant δ n := by
    rw [← abs_mul]
    exact mode_power hδ ht n hd
  refine ⟨?_, ?_, ?_⟩
  · apply (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans
    simpa using m 1 (by norm_num)
  · exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans (m 2 (by norm_num))
  · exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans (m 3 (by norm_num))

private theorem amp_deriv {t : ℝ} (ht : 0 < t) (n : ℕ) :
    HasDerivAt (amplitude L n) (-(amplitude L n t * wave n ^ 2)) t := by
  have h : HasDerivAt (fun r : ℝ => max r 0) 1 t :=
    (hasDerivAt_id' t).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds ht] with r hr
      exact max_eq_left (le_of_lt hr))
  unfold amplitude
  convert ((h.const_mul (-(wave n)^2)).exp.const_mul (coefficient L n)) using 1
  ring

private theorem mode_dx (L : ℝ) (n : ℕ) (t x : ℝ) :
    HasDerivAt ((mode L n).u t) ((mode L n).v t x) x := by
  dsimp [mode]
  convert (((hasDerivAt_id' x).const_mul (wave n)).cos.const_mul (amplitude L n t)) using 1
  ring

private theorem mode_pde (L : ℝ) (n : ℕ) (t x : ℝ) :
    HasDerivAt ((mode L n).v t) ((mode L n).a t x) x := by
  dsimp [mode]
  convert (((hasDerivAt_id' x).const_mul (wave n)).sin.const_mul (-(amplitude L n t * wave n)))
    using 1
  ring

private theorem mode_dtx (L : ℝ) (n : ℕ) (t x : ℝ) :
    HasDerivAt ((mode L n).a t) ((mode L n).j t x) x := by
  dsimp [mode]
  convert (((hasDerivAt_id' x).const_mul (wave n)).cos.const_mul (-(amplitude L n t * wave n^2)))
    using 1
  ring

private theorem mode_dt (L : ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => (mode L n).u s x) ((mode L n).a t x) t :=
  (amp_deriv ht n).mul_const (Real.cos (wave n * x))

private theorem mode_dxt (L : ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => (mode L n).v s x) ((mode L n).j t x) t := by
  dsimp [mode]
  convert (((amp_deriv (L := L) ht n).mul_const (wave n)).fun_neg.mul_const
    (Real.sin (wave n * x))) using 1
  ring

private theorem series_cont {F : ℕ → ℝ → ℝ → ℝ}
    (hc : ∀ n, Continuous (F n).uncurry)
    (hb : ∀ {δ t : ℝ}, 0 < δ → δ ≤ t → ∀ n x, ‖F n t x‖ ≤ majorant δ n) :
    ContinuousOn (fun p : ℝ × ℝ => ∑' n, F n p.1 p.2) (Ioi 0 ×ˢ univ) := by
  intro p hp
  have ht : 0 < p.1 := hp.1
  have hl : 0 < p.1 / 2 := half_pos ht
  have cs : ContinuousOn (fun p : ℝ × ℝ => ∑' n, F n p.1 p.2) (Ioi (p.1/2) ×ˢ univ) :=
    continuousOn_tsum (s := Ioi (p.1/2) ×ˢ (univ : Set ℝ))
      (f := fun n (q : ℝ × ℝ) => F n q.1 q.2) (fun n => (hc n).continuousOn)
      (majorant_summable (p.1/2)) (fun n q hq => hb hl (le_of_lt hq.1) n q.2)
  have hm : p ∈ Ioi (p.1/2) ×ˢ (univ : Set ℝ) := ⟨half_lt_self ht, mem_univ _⟩
  exact (cs.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hm)).continuousWithinAt

theorem series_heat (L : ℝ) : Heat L 0 (series L) where
  cu := continuous_tsum (f := fun n (p : ℝ × ℝ) => (mode L n).u p.1 p.2)
    (fun n => by dsimp [mode, amplitude]; fun_prop)
    weight_summable (fun n p => mode_bound L n p.1 p.2)
  cv := series_cont (F := fun n => (mode L n).v)
    (fun n => by simp only [mode, amplitude]; fun_prop)
    (fun hδ ht n x => (mode_bounds hδ ht L n x).1)
  ca := series_cont (F := fun n => (mode L n).a)
    (fun n => by simp only [mode, amplitude]; fun_prop)
    (fun hδ ht n x => (mode_bounds hδ ht L n x).2.1)
  cj := series_cont (F := fun n => (mode L n).j)
    (fun n => by simp only [mode, amplitude]; fun_prop)
    (fun hδ ht n x => (mode_bounds hδ ht L n x).2.2)
  dx t ht x _ := hasDerivAt_tsum (g := fun n => (mode L n).u t)
    (g' := fun n => (mode L n).v t) (majorant_summable t) (fun n y => mode_dx L n t y)
    (fun n y => (mode_bounds ht.1 le_rfl L n y).1) (modes_summable L t x) x
  dt t ht x _ := hasDerivAt_tsum_of_isPreconnected (g := fun n r => (mode L n).u r x)
    (g' := fun n r => (mode L n).a r x) (majorant_summable (t/2)) isOpen_Ioi isPreconnected_Ioi
    (fun n s hs => mode_dt L n ((half_pos ht.1).trans hs) x)
    (fun n s hs => (mode_bounds (half_pos ht.1) (le_of_lt hs) L n x).2.1)
    (half_lt_self ht.1) (modes_summable L t x) (half_lt_self ht.1)
  pde t ht x _ := hasDerivAt_tsum (g := fun n => (mode L n).v t)
    (g' := fun n => (mode L n).a t) (majorant_summable t) (fun n y => mode_pde L n t y)
    (fun n y => (mode_bounds ht.1 le_rfl L n y).2.1)
    (y₀ := x) (.of_norm_bounded (majorant_summable t)
      (fun n => (mode_bounds ht.1 le_rfl L n x).1)) x
  dtx t ht x _ := hasDerivAt_tsum (g := fun n => (mode L n).a t)
    (g' := fun n => (mode L n).j t) (majorant_summable t) (fun n y => mode_dtx L n t y)
    (fun n y => (mode_bounds ht.1 le_rfl L n y).2.2)
    (y₀ := x) (.of_norm_bounded (majorant_summable t)
      (fun n => (mode_bounds ht.1 le_rfl L n x).2.1)) x
  dxt t ht x _ := hasDerivAt_tsum_of_isPreconnected (g := fun n r => (mode L n).v r x)
    (g' := fun n r => (mode L n).j r x) (majorant_summable (t/2)) isOpen_Ioi isPreconnected_Ioi
    (fun n s hs => mode_dxt L n ((half_pos ht.1).trans hs) x)
    (fun n s hs => (mode_bounds (half_pos ht.1) (le_of_lt hs) L n x).2.2)
    (half_lt_self ht.1) (.of_norm_bounded (majorant_summable t)
      (fun n => (mode_bounds ht.1 le_rfl L n x).1)) (half_lt_self ht.1)
  wall t _ := by simp [series, mode]
  back t _ := by simp [series, mode, wave, Real.sin_nat_mul_pi]

theorem series_mean (hL : 0 < L) : (∫ x in (0:ℝ)..1, (series L).u 0 x) = 0 := by
  have h := series_heat L
  have he := h.mean_law (right_mem_Icc.mpr hL.le)
  have hs : (∫ x in (0:ℝ)..1, (series L).u 0 x + (series L).u L x) =
      (∫ x in (0:ℝ)..1, -2 * b x) :=
    intervalIntegral.integral_congr fun x hx => series_switch hL (by simpa using hx)
  rw [intervalIntegral.integral_add ((h.sliceU 0).intervalIntegrable _ _)
    ((h.sliceU L).intervalIntegrable _ _), intervalIntegral.integral_const_mul, b_mean] at hs
  linarith

theorem Heat.add_profile (h : Heat L 0 f) : Heat L 1 (driven f) where
  cu := (h.cu.add continuous_fst).add (b_cont.comp continuous_snd)
  cv := h.cv.add (continuous_snd.sub continuous_const).continuousOn
  ca := h.ca.add continuousOn_const
  cj := h.cj
  dx t ht x hx := ((h.dx t ht x hx).add_const t).add (b_deriv x)
  dt t ht x hx := ((h.dt t ht x hx).add (hasDerivAt_id' t)).add_const (b x)
  pde t ht x hx := (h.pde t ht x hx).add ((hasDerivAt_id' x).sub_const 1)
  dtx t ht x hx := (h.dtx t ht x hx).add_const 1
  dxt t ht x hx := (h.dxt t ht x hx).add_const (x-1)
  wall t ht := by simp [driven, h.wall t ht]
  back t ht := by simp [driven, h.back t ht]

theorem explicit_periodic (he : 0 < e) : Periodic (half e) (explicitCycle e) := by
  have hL : 0 < half e := by unfold half; positivity
  have hw := series_heat (half e)
  refine ⟨hw.add_profile, hw.add_profile, ?_, ?_, ?_⟩
  · simp only [explicitCycle, driven, add_zero]
    rw [intervalIntegral.integral_add ((hw.sliceU 0).intervalIntegrable _ _)
      (b_cont.intervalIntegrable _ _), series_mean hL, b_mean, add_zero]
  · intro x hx
    simp only [explicitCycle, driven]
    linarith only [series_switch hL hx]
  · intro x hx
    simp only [explicitCycle, driven]
    linarith only [series_switch hL hx]

theorem eventually_periodic :
    ∀ᶠ e in 𝓝[>] (0:ℝ), Periodic (half e) (explicitCycle e) := by
  filter_upwards [self_mem_nhdsWithin] with e he
  exact explicit_periodic he

/-- Both expansions for the constructed periodic slab, without analytic hypotheses. -/
theorem Slab.theorem4_expansions (p : Slab) :
    (fun e => p.phi e (explicitCycle e) / p.reference e - (1 - 4/15 * e))
      =O[𝓝[>] (0:ℝ)] tail ∧
    (fun e => p.floor e (explicitCycle e) / p.reference e - (1 - 8/15 * e))
      =O[𝓝[>] (0:ℝ)] (fun e => e^2) :=
  ⟨(p.expansions eventually_periodic).1, (p.expansions eventually_periodic).2.2⟩

/-- Theorem 4, slow sensible part. The parameter e is exactly τdiff / τc.
The right-sided target filter includes eventual strictness of the ratio. -/
theorem Slab.theorem4 (p : Slab) :
    (fun e => p.ratio e (explicitCycle e) - (1 + 4/15 * e))
      =O[𝓝[>] (0:ℝ)] (fun e => e^2) ∧
    Tendsto (fun e => p.ratio e (explicitCycle e)) (𝓝[>] (0:ℝ)) (𝓝[>] 1) :=
  p.slow_sensible eventually_periodic

theorem Slab.long_period (p : Slab) :
    (fun T => p.ratio (p.diff/T) (explicitCycle (p.diff/T)) - (1 + 4/15 * (p.diff/T)))
      =O[atTop] (fun T => (p.diff/T)^2) ∧
    Tendsto (fun T => p.ratio (p.diff/T) (explicitCycle (p.diff/T))) atTop (𝓝[>] 1) := by
  have ht : Tendsto (fun T => p.diff/T) atTop (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    exact div_pos p.diff_pos hT
  exact ⟨p.theorem4.1.comp_tendsto ht, p.theorem4.2.comp ht⟩

/-! Pull back the solution and observables to physical coordinates. -/

theorem Slab.half_period (p : Slab) (e : ℝ) : p.period e / 2 / p.diff = half e := by
  unfold period half
  rw [div_right_comm, div_right_comm p.diff e p.diff, div_self p.diff_pos.ne']
  ring

theorem Slab.conduction (p : Slab) (h : Heat (half e) 1 f) (B offset σ : ℝ) :
    p.conducts e B offset σ f := by
  intro t ht
  have hH := p.Hpos.ne'
  have hk := p.kpos.ne'
  have hC := p.Cpos.ne'
  have ht' : t / p.diff ∈ Ioo 0 (half e) := by
    rw [← p.half_period]
    exact ⟨div_pos ht.1 p.diff_pos, div_lt_div_of_pos_right ht.2 p.diff_pos⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [gradient, zero_div, h.wall _ ht']
    field_simp
  · rw [gradient, div_self hH, h.back _ ht', mul_zero]
  intro z hz
  have hz' : z / p.H ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hz.1 p.Hpos.le, (div_le_one p.Hpos).mpr hz.2⟩
  have dz := (hasDerivAt_id' z).div_const p.H
  have dt := (hasDerivAt_id' t).div_const p.diff
  have dx := (h.dx _ (Ioo_subset_Ioc_self ht') _ hz').comp z dz
  have du := (h.dt _ ht' _ hz').comp t dt
  have dv := (h.pde _ ht' _ hz').comp z dz
  constructor
  · unfold temperature gradient
    convert ((((dx.const_mul σ).const_add offset).const_mul (p.q * p.H / p.k)).const_add B)
      using 1
    · rfl
    field_simp
  · refine ⟨_, (((du.const_mul σ).const_add offset).const_mul
      (p.q * p.H / p.k)).const_add B, ?_⟩
    unfold gradient
    convert dv.const_mul (σ * p.q / p.k) using 1
    · rfl
    unfold diff
    field_simp

theorem Slab.positive_baseline (p : Slab) (h : Periodic (half e) c) :
    ∃ B, p.positiveCycle e B c := by
  let K := Icc 0 (p.period e / 2) ×ˢ Icc 0 p.H
  have hc (g : Flow) (hg : Heat (half e) 1 g) (offset σ : ℝ) :
      Continuous (p.temperature 0 offset σ g).uncurry := by
    have htemp : Continuous (fun q : ℝ × ℝ => g.u (q.1/p.diff) (q.2/p.H)) :=
      hg.cu.comp ((continuous_fst.div_const _).prodMk (continuous_snd.div_const _))
    change Continuous (fun q : ℝ × ℝ =>
      0 + p.q * p.H / p.k * (offset + σ * g.u (q.1/p.diff) (q.2/p.H)))
    exact continuous_const.add (continuous_const.mul
      (continuous_const.add (continuous_const.mul htemp)))
  have ck : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨A, ha⟩ := ck.exists_bound_of_continuousOn (hc _ h.up 0 1).continuousOn
  obtain ⟨D₀, hd⟩ := ck.exists_bound_of_continuousOn (hc _ h.down (half e) (-1)).continuousOn
  let B := 1 + |A| + |D₀|
  refine ⟨B, by unfold B; positivity, p.conduction h.up _ _ _, p.conduction h.down _ _ _, ?_⟩
  intro z hz
  have hz' : z / p.H ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hz.1 p.Hpos.le, (div_le_one p.Hpos).mpr hz.2⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold temperature
    rw [p.half_period, zero_div, h.mid _ hz']
    ring
  · unfold temperature
    rw [p.half_period, zero_div, h.endpt _ hz']
    ring
  intro t ht
  have ha' := neg_le_abs (p.temperature 0 0 1 c.plus t z)
  have hd' := neg_le_abs (p.temperature 0 (half e) (-1) c.minus t z)
  have ua := (ha (t,z) ⟨ht, hz⟩).trans (le_abs_self A)
  have ud := (hd (t,z) ⟨ht, hz⟩).trans (le_abs_self D₀)
  simp only [Real.norm_eq_abs, Function.uncurry, temperature, zero_add] at ua ud ha' hd'
  unfold temperature B
  constructor <;> linarith only [ua, ud, ha', hd', abs_nonneg A, abs_nonneg D₀]

theorem Slab.leg_integral (p : Slab) (e : ℝ) (f : Flow) (hs : σ^2 = 1) :
    p.legIntegral e σ f = p.q^2 * p.H / p.k * p.diff * diss (half e) f := by
  have hH := p.Hpos.ne'
  have hk := p.kpos.ne'
  have inner (t : ℝ) : (∫ z in (0:ℝ)..p.H, p.k * p.gradient σ f t z ^ 2) =
      p.q^2 * p.H / p.k * energy (f.v (t / p.diff)) := by
    unfold gradient
    simp_rw [mul_pow, div_pow, mul_pow, hs, one_mul, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_comp_div (fun x => f.v (t / p.diff) x ^ 2) hH, zero_div,
      div_self hH, smul_eq_mul]
    unfold energy
    field_simp
  unfold legIntegral
  simp_rw [inner]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun t => energy (f.v t)) p.diff_pos.ne',
    zero_div, p.half_period, smul_eq_mul, ← mul_assoc]
  rfl

theorem Slab.enthalpy_eq (p : Slab) (e B : ℝ) (c : Cycle) (z : ℝ) :
    p.enthalpySwing e B c z = p.delta e c (z/p.H) := by
  unfold enthalpySwing temperature delta swing
  rw [p.half_period, zero_div]
  ring

theorem Slab.dimensional_floor (p : Slab) (e B : ℝ) (c : Cycle) :
    4 / p.period e * (1 / p.k * ∫ z in (0:ℝ)..p.H, (∫ y in z..p.H, p.enthalpySwing e B c y)^2)
      = p.floor e c := by
  have hH := p.Hpos.ne'
  have inner (z : ℝ) : (∫ y in z..p.H, p.enthalpySwing e B c y) =
      p.H * ∫ y in (z/p.H)..1, p.delta e c y := by
    simp_rw [p.enthalpy_eq]
    rw [intervalIntegral.integral_comp_div (p.delta e c) hH, div_self hH, smul_eq_mul]
  simp_rw [inner, mul_pow]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun x => (∫ y in x..1, p.delta e c y)^2) hH, zero_div,
    div_self hH, smul_eq_mul]
  unfold floor dualSq energy
  ring

theorem Slab.dimensional_ratio_eq (p : Slab) (e B : ℝ) (c : Cycle) :
    p.dimensionalRatio e B c = p.ratio e c := by
  rw [dimensionalRatio, p.dimensional_floor, p.leg_integral e _ (by norm_num : (1:ℝ)^2 = 1),
    p.leg_integral e _ (by norm_num : (-1:ℝ)^2 = 1), ← mul_add]
  rfl

/-- Directly in dimensional integrals, with positive temperatures, two
flux signs, matching temperatures at both switches and no analytic input. -/
theorem Slab.physical_theorem4 (p : Slab) :
    ∃ B : ℝ → ℝ, (∀ e > 0, p.positiveCycle e (B e) (explicitCycle e)) ∧
    (fun e => p.dimensionalRatio e (B e) (explicitCycle e) - (1 + 4/15 * e))
      =O[𝓝[>] (0:ℝ)] (fun e => e^2) ∧
    Tendsto (fun e => p.dimensionalRatio e (B e) (explicitCycle e))
      (𝓝[>] (0:ℝ)) (𝓝[>] 1) := by
  have hx (e : ℝ) : ∃ B, 0 < e → p.positiveCycle e B (explicitCycle e) := by
    by_cases h : 0 < e
    · obtain ⟨B, hB⟩ := p.positive_baseline (explicit_periodic h)
      exact ⟨B, fun _ => hB⟩
    · exact ⟨1, fun he => (h he).elim⟩
  choose B hB using hx
  refine ⟨B, hB, ?_⟩
  simp_rw [p.dimensional_ratio_eq]
  exact p.theorem4

/-- Certified rounding of the sensible-slab value in the paper at e = 0.1. -/
theorem Slab.one_tenth (p : Slab) :
    1.027065 < p.ratio (1/10) (explicitCycle (1/10)) ∧
    p.ratio (1/10) (explicitCycle (1/10)) < 1.027075 := by
  have he : (1:ℝ)/10 ∈ Ioo (0:ℝ) (1/2) := by constructor <;> norm_num
  have hc := explicit_periodic he.1
  have hn := hc.numerator_bound he
  have hd := hc.denominator_bound he
  have ht : tail (1/10) ≤ 1 / 1000000000 := by
    have hex : (1000000000:ℝ) ≤ Real.exp (π^2 * half (1/10)) := by
      calc
        _ ≤ (2:ℝ)^45 := by norm_num
        _ ≤ Real.exp 1 ^ 45 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 45
        _ = Real.exp ((45:ℕ) * (1:ℝ)) := (Real.exp_natCast_mul _ _).symm
        _ ≤ _ := by
          rw [Real.exp_le_exp]
          norm_num [half]
          nlinarith [Real.pi_gt_three]
    unfold tail
    rw [neg_mul, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hex
  rw [abs_le] at hn hd
  have hp : 0 < D (1/10) (explicitCycle (1/10)) := by linarith only [hd.1, ht]
  rw [p.ratio_eq he.1, lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith only [hn.1, hn.2, hd.1, hd.2, ht]

end Melting.Slow
