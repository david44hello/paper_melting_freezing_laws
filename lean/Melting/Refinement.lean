-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Headline
public import Melting.Transition

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Slice
open Box Trial Profiles

/-- On disjoint rectangles inside A, copy the optimum at adjusted fraction f/b.
The uncovered part of the section contains only melting material. -/
def FinePlates (A : Set Plane) (r f ε : ℝ) (u : Body) : Prop :=
  ∃ (b : ℝ) (m : ℕ) (p q : Fin m → Plane),
    f < b ∧ b < 1 ∧ 1 - ε < b ∧
    (∀ i, (p i).1 < (q i).1 ∧ (q i).1 - (p i).1 < ε ∧
      (p i).2 < (q i).2 ∧ closure (rect (p i) (q i)) ⊆ A) ∧
    Pairwise (fun i j => Disjoint (rect (p i) (q i)) (rect (p j) (q j))) ∧
    volume.real (⋃ i, rect (p i) (q i)) = b * volume.real A ∧
    (∀ i, ∀ x ∈ rect (p i) (q i),
      u.metal x = copyCell (p i) (q i) (metal (profile r (f/b))) x) ∧
    ∀ x ∉ ⋃ i, rect (p i) (q i), u.metal x = fun _ => 0

theorem fine_approximation {r f ε : ℝ} {A : Set Plane}
    (ho : IsOpen A) (hb : Bornology.IsBounded A) (hn : A.Nonempty)
    (hr : 1 < r) (hf : 0 < f) (hf' : f < 1) (hε : 0 < ε) :
    ∃ u, fractionOf (Surface.area A) u = f ∧ FinePlates A r f ε u ∧
      resistance A (r-1) u < value r f + ε := by
  have hlim : Tendsto (fun b : ℝ => b) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hq : Tendsto (fun b : ℝ => f/b) (𝓝[<] 1) (𝓝 f) := by
    have h := (tendsto_const_nhds (x := f)).div hlim (by norm_num : (1:ℝ) ≠ 0)
    rw [div_one] at h
    exact h
  have hmain : Tendsto (fun b : ℝ => b * value r (f/b) + (1-b)/3)
      (𝓝[<] 1) (𝓝 (value r f)) := by
    simpa only [Function.comp_def,one_mul,sub_self,zero_div,add_zero] using
      (hlim.mul ((continuity hr hf).tendsto.comp hq)).add
        (((tendsto_const_nhds (x := (1:ℝ))).sub hlim).div_const 3)
  have hgood : ∀ᶠ b : ℝ in 𝓝[<] 1, f < b ∧ b < 1 ∧ 1-ε < b ∧
      b * value r (f/b) + (1-b)/3 < value r f + ε :=
    (hlim.eventually (lt_mem_nhds hf')).and
      ((show ∀ᶠ b : ℝ in 𝓝[<] 1, b < 1 from self_mem_nhdsWithin).and
        ((hlim.eventually (lt_mem_nhds (sub_lt_self _ hε))).and
          (hmain.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)))))
  obtain ⟨b,hfb,hb1,hnear,hw⟩ := hgood.exists
  have hb0 := hf.trans hfb
  have hp := div_pos hf hb0
  have hp' := (div_lt_one hb0).mpr hfb
  obtain ⟨V,_,hpV⟩ := optimal_plate hr hp.le hp'
  obtain ⟨ha,hv,_⟩ := diagram hr hp.le hp'
  have hcost : Continuous (fun δ : ℝ =>
      b * (value r (f/b) + errorBound (r-1) V * δ^2) + (1-b)/3) := by fun_prop
  have hval : b * (value r (f/b) + errorBound (r-1) V * (0:ℝ)^2) + (1-b)/3
      < value r f + ε := by simpa using hw
  obtain ⟨δ,hδ,hle,hfine⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
    (((eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds).and
      ((hcost.continuousWithinAt (x := 0) (s := Ioi 0)).eventually (gt_mem_nhds hval)))).exists
  obtain ⟨m,p,q,hpq,hdis,hvol⟩ := VolumeMatch.rectangles ho hb hn hb0 hb1 hδ
  have hdir : Restricted A (r-1) (resistance A (r-1)) (fun _ => True) := by
    simpa only [Restricted,Dirichlet,true_and] using (represents ho hb hn (sub_pos.mpr hr)).2
  obtain ⟨u,hm,he,hu,hu'⟩ := combine (p := p) (q := q) (δ := δ)
    hdir (sub_pos.mpr hr) ho hb (Normalize.volume_finite hb) hn
    (fun i => ⟨(hpq i).1,(hpq i).2.1.le,(hpq i).2.2.1,subset_closure.trans (hpq i).2.2.2⟩)
    hdis hvol hpV
  rw [ha.2.2, mul_div_cancel₀ _ hb0.ne'] at hm
  rw [hv] at he
  exact ⟨u,hm,⟨b,m,p,q,hfb,hb1,hnear,
    fun i => ⟨(hpq i).1,(hpq i).2.1.trans hle,(hpq i).2.2⟩,hdis,hvol,hu,hu'⟩,he.trans_lt hfine⟩

/-- The same sequence has exact metal volume, vanishing upper bounds on
cell width and uncovered relative area, and cost approaching the infimum. -/
theorem refining_plates {r f : ℝ} {A : Set Plane}
    (ho : IsOpen A) (hb : Bornology.IsBounded A) (hn : A.Nonempty)
    (hr : 1 < r) (hf : 0 < f) (hf' : f < 1) :
    ∃ u : ℕ → Body, (∀ n, fractionOf (Surface.area A) (u n) = f ∧
        FinePlates A r f ((n:ℝ)+1)⁻¹ (u n)) ∧
      Tendsto (fun n => resistance A (r-1) (u n)) atTop (𝓝 (value r f)) := by
  choose u h using fun n : ℕ =>
    fine_approximation ho hb hn hr hf hf' (show 0 < ((n:ℝ)+1)⁻¹ by positivity)
  have hlim : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
      (f := fun n : ℕ => (n:ℝ)) (g := fun n : ℕ => (n:ℝ)+1)
      (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
  let _ := (Surface.normalize ho hb hn).1
  have hlower := binary_lower hr hf.le hf' (represents ho hb hn (sub_pos.mpr hr)).1
  refine ⟨u,fun n => ⟨(h n).1,(h n).2.1⟩,?_⟩
  have hu := (tendsto_const_nhds (x := value r f)).add hlim
  rw [add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n => hlower _ (h n).1) (fun n => (h n).2.2.le)

/-- The alternative parameterization of the taper and cap regimes in the paper. -/
theorem effective_fraction {r f : ℝ} (hr : 2 < r) (hf : 0 < f) (hf' : f < 1) :
    let a := (1+(r-1)*f)/r
    a ∈ Ioo (1/r) 1 ∧
    (f < critical r ↔ a < 1/2) ∧
    (critical r ≤ f ↔ 1/2 ≤ a) ∧
    cap r f = 2*(1-a) ∧
    r/(r-1)^2 * (4/3) * (1-a)^3 = 4*(r-1)/(3*r^2)*(1-f)^3 := by
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hc : f < critical r ↔ (1+(r-1)*f)/r < 1/2 := by
    unfold critical
    rw [lt_div_iff₀ (by positivity), div_lt_iff₀ hr0]
    constructor <;> intro h <;> linarith
  refine ⟨⟨(div_lt_div_iff_of_pos_right hr0).mpr (lt_add_of_pos_right _
    (mul_pos hr1 hf)), (div_lt_one hr0).mpr ?_⟩, hc, (not_lt.symm.trans (not_congr hc)).trans not_lt, ?_, ?_⟩
  · nlinarith [mul_pos hr1 (sub_pos.mpr hf')]
  · unfold cap
    field_simp
    ring
  · field_simp
    ring

/-- The positive third-derivative jump is unbounded at the threshold. -/
theorem jump_limit :
    Tendsto (fun r : ℝ => 16*(r-1)^3/(r^3*(r-2))) (𝓝[>] 2) atTop := by
  have h : Tendsto (fun r : ℝ => r) (𝓝[>] 2) (𝓝 2) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : Tendsto (fun r : ℝ => r-2) (𝓝[>] 2) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [sub_self] using h.sub_const 2
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact sub_pos.mpr hr
  have hc : ContinuousAt (fun r : ℝ => 16*(r-1)^3 / r^3) 2 := by fun_prop (disch := norm_num)
  have hc' := hc.tendsto.comp h
  simp only [Function.comp_def] at hc'
  have hg := Tendsto.pos_mul_atTop (by norm_num) hc' (tendsto_inv_nhdsGT_zero.comp hp)
  simpa only [Function.comp_def, div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm] using hg

end Melting.Slice
