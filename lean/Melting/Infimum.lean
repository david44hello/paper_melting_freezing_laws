-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Tiling
public import Melting.Packed
public import Melting.Recovery
public import Melting.BranchContinuous

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Slice
open VolumeCost

open Trial

theorem adjusted {r f : ℝ} {A : Set Plane} (hA : IsOpen A) (hbd : Bornology.IsBounded A)
    (hn : A.Nonempty) (hr : 1 < r) (hf : 0 < f) (hf' : f < 1)
    {D : Body → ℝ} {tests : TestField → Prop} (hdir : Restricted A (r-1) D tests) :
    ∃ C : ℝ, ∀ b : ℝ, 0 < b → b < 1 → ∀ n : ℕ, 0 < n →
      ∃ u, fractionOf (Surface.area A) u = b*f ∧
        D u ≤ b*(value r f + C/(n:ℝ)^2) + (1-b)/3 := by
  obtain ⟨V,_,pr⟩ := optimal_plate hr hf.le hf'
  obtain ⟨ha,hv,_⟩ := diagram hr hf.le hf'
  have fin : volume A < ⊤ := (measure_mono (subset_closure : A ⊆ closure A)).trans_lt
    hbd.isCompact_closure.measure_lt_top
  refine ⟨errorBound (r-1) V,fun b hb hb' n hnum => ?_⟩
  have hδ : 0 < 1/(n:ℝ) := by positivity
  obtain ⟨m,p,q,hpq,hdis,hvol⟩ := VolumeMatch.rectangles hA hbd hn hb hb' hδ
  obtain ⟨u,hm,he,_⟩ := combine (p := p) (q := q) (δ := 1/(n:ℝ))
    hdir (sub_pos.mpr hr) hA hbd fin hn
    (fun i => ⟨(hpq i).1,(hpq i).2.1.le,(hpq i).2.2.1,subset_closure.trans (hpq i).2.2.2⟩)
    hdis hvol pr
  rw [ha.2.2] at hm
  rw [hv,div_pow,one_pow,← mul_div_assoc,mul_one] at he
  exact ⟨u,hm,he⟩

theorem continuity {r f : ℝ} (hr : 1 < r) (hf : 0 < f) : ContinuousAt (value r) f :=
  BranchContinuous.continuous hr hf

/-- The optimal cost on arbitrary nonempty bounded open cross-sections.
The cost D is normalized by the dimensional prefactor in the paper. -/
theorem restricted_infimum {r f : ℝ} {A : Set Plane}
    (hA : IsOpen A) (hbd : Bornology.IsBounded A) (hn : A.Nonempty)
    (hr : 1 < r) (hf : 0 < f) (hf' : f < 1)
    {D : Body → ℝ} (hD : Realized (Surface.area A) (r-1) D) {tests : TestField → Prop} (hdir : Restricted A (r-1) D tests) :
    IsGLB (D '' {u | fractionOf (Surface.area A) u = f}) (value r f) ∧
    Optimum (r-1) f (value r f) (profile r f) ∧
    (∃ u : ℕ → Body, (∀ n, fractionOf (Surface.area A) (u n) = f) ∧
      Tendsto (fun n => D (u n)) atTop (𝓝 (value r f))) ∧
    fractionOf (Surface.area A) (packed Plane f) = f ∧ D (packed Plane f) = (1-f)^3/3 ∧
    (D (packed Plane f) = value r f ↔ r ≤ 2) ∧
    (2 < r → ∀ u, fractionOf (Surface.area A) u = f → value r f < D u) ∧
    ((∃ u, fractionOf (Surface.area A) u = f ∧ D u < D (packed Plane f)) ↔ 2 < r) := by
  have _ := (Surface.normalize hA hbd hn).1
  have hC : ∀ t : ℝ, ∃ c : ℝ, 0 < t → t < 1 → ∀ b : ℝ, 0 < b → b < 1 →
      ∀ n : ℕ, 0 < n → ∃ u, fractionOf (Surface.area A) u = b*t ∧
        D u ≤ b*(value r t + c/(n:ℝ)^2) + (1-b)/3 := by
    intro t
    by_cases ht : 0 < t ∧ t < 1
    · obtain ⟨c,hc⟩ := adjusted hA hbd hn hr ht.1 ht.2 hdir
      exact ⟨c,fun _ _ => hc⟩
    exact ⟨0,fun h h' => (ht ⟨h,h'⟩).elim⟩
  choose C hC using hC
  have hlow := binary_lower hr hf.le hf' hD
  obtain ⟨hl,hs⟩ := Recovery.recovery D (fractionOf (Surface.area A)) (value r) C hf hf'
    (continuity hr hf) hlow (fun b p hb hb' hp hp' => hC p hp hp' b hb hb')
  obtain ⟨hm,he⟩ := flat_value (sub_pos.mpr hr) hf.le hf' hD
  refine ⟨hl,diagram hr hf.le hf',hs,hm,he,?_,fun h => binary_strict h hf hf' hD,?_⟩
  · rw [he]
    constructor
    · intro h
      exact le_of_not_gt (fun h' => ((threshold hr hf hf').mpr h').ne h.symm)
    intro h
    simp [value,h]
  rw [he,← threshold hr hf hf']
  constructor
  · rintro ⟨u,hu,he'⟩
    exact (hlow u hu).trans_lt he'
  intro h
  obtain ⟨u,hu,hlim⟩ := hs
  obtain ⟨n,hn'⟩ := (hlim.eventually (gt_mem_nhds h)).exists
  exact ⟨u n,hu n,hn'⟩

/-- Insulated lateral walls. Smooth tests vanish on the heated face. -/
theorem architectural_infimum {r f : ℝ} {A : Set Plane}
    (hA : IsOpen A) (hbd : Bornology.IsBounded A) (hn : A.Nonempty)
    (hr : 1 < r) (hf : 0 < f) (hf' : f < 1)
    {D : Body → ℝ} (hD : Realized (Surface.area A) (r-1) D) (hdir : Dirichlet A (r-1) D) :
    IsGLB (D '' {u | fractionOf (Surface.area A) u = f}) (value r f) ∧
    Optimum (r-1) f (value r f) (profile r f) ∧
    (∃ u : ℕ → Body, (∀ n, fractionOf (Surface.area A) (u n) = f) ∧
      Tendsto (fun n => D (u n)) atTop (𝓝 (value r f))) ∧
    fractionOf (Surface.area A) (packed Plane f) = f ∧ D (packed Plane f) = (1-f)^3/3 ∧
    (D (packed Plane f) = value r f ↔ r ≤ 2) ∧
    (2 < r → ∀ u, fractionOf (Surface.area A) u = f → value r f < D u) ∧
    ((∃ u, fractionOf (Surface.area A) u = f ∧ D u < D (packed Plane f)) ↔ 2 < r) := by
  apply restricted_infimum hA hbd hn hr hf hf' hD (tests := fun _ => True)
  simpa only [Restricted,Dirichlet,true_and] using hdir

/-- The same conclusions on a rectangular fundamental cell when the resistance
uses only horizontally periodic variations. The energy representation is for
the periodic space. No zero trace on a lateral seam is required. -/
theorem periodic_infimum {r f L B : ℝ} {A : Set Plane}
    (_cell : A = Ioo 0 L ×ˢ Ioo 0 B)
    (hA : IsOpen A) (hbd : Bornology.IsBounded A) (hn : A.Nonempty)
    (hr : 1 < r) (hf : 0 < f) (hf' : f < 1)
    {D : Body → ℝ} (hD : Realized (Surface.area A) (r-1) D) (hdir : Restricted A (r-1) D (PeriodicTest L B)) :
    IsGLB (D '' {u | fractionOf (Surface.area A) u = f}) (value r f) ∧
    Optimum (r-1) f (value r f) (profile r f) ∧
    (∃ u : ℕ → Body, (∀ n, fractionOf (Surface.area A) (u n) = f) ∧
      Tendsto (fun n => D (u n)) atTop (𝓝 (value r f))) ∧
    fractionOf (Surface.area A) (packed Plane f) = f ∧ D (packed Plane f) = (1-f)^3/3 ∧
    (D (packed Plane f) = value r f ↔ r ≤ 2) ∧
    (2 < r → ∀ u, fractionOf (Surface.area A) u = f → value r f < D u) ∧
    ((∃ u, fractionOf (Surface.area A) u = f ∧ D u < D (packed Plane f)) ↔ 2 < r) := by
  exact restricted_infimum hA hbd hn hr hf hf' hD hdir

end Melting.Slice
