-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions
public import Melting.Architecture
public import Melting.Box
public import Melting.CellEnergy
public import Melting.PatchSum
public import Melting.Patchwork
public import Melting.Surface
public import Melting.VolumeMatch

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Slice
open VolumeCost

open Box Trial
/-- A restricted smooth class allows periodic lateral data. -/
def Restricted (A : Set Plane) (d : ℝ) (D : Body → ℝ) (choose : TestField → Prop) : Prop :=
  ∀ u, IsLUB {L | ∃ ψ, Test A d u ψ ∧ choose ψ ∧
    L = (∫ s in A, gain d u.metal ψ s) - (∫ s in A, yEnergy d u ψ s)}
      (volume.real A * D u)

def PeriodicTest (L B : ℝ) (ψ : TestField) : Prop :=
  ∀ x y z : ℝ, ψ y (x+L,z) = ψ y (x,z) ∧ ψ (y+B) (x,z) = ψ y (x,z)

variable {A : Set Plane} {d : ℝ} {u : Body} {ψ : TestField}

theorem collar (ht : Test A d u ψ) {s : Plane} (hs : s ∈ A)
    (hu : u.metal s = fun _ => 0) : gain d u.metal ψ s ≤ 1/3 := by
  let f := fun z => ψ s.2 (s.1,z)
  have hcd : ContDiff ℝ 1 f := ((ht.slices s.2).of_le (by decide : (1:WithTop ℕ∞) ≤ 2)).comp
    (contDiff_const.prodMk contDiff_id)
  have hac : AbsolutelyContinuousOnInterval f 0 1 :=
    hcd.contDiffOn.absolutelyContinuousOnInterval
  have hdz : deriv f = fun z => Z (ψ s.2) (s.1,z) := by
    funext z
    have hψ := ((ht.slices s.2).differentiable (by decide) (s.1,z)).hasFDerivAt
    exact (hψ.comp_hasDerivAt z
      ((hasDerivAt_const z s.1).prodMk (hasDerivAt_id' z))).deriv
  have hi : IntervalIntegrable (fun t => deriv f t ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,hdz]
    exact ht.lineZ s hs
  have h := CollarDual.pure f hac (ht.bottom s hs) hi
  rw [hdz,← axis_integral,← axis_integral] at h
  unfold gain
  simp only [hu,sub_zero,mul_zero,add_zero,one_mul]
  rw [integral_add (ht.lineX s hs) (ht.lineZ s hs)]
  have hp : 0 ≤ ∫ z, (X (ψ s.2) (s.1,z))^2 ∂axis :=
    integral_nonneg fun _ => sq_nonneg _
  exact (sub_le_sub_left (le_add_of_nonneg_left hp) _).trans h

theorem rectangle_estimate {a : ℝ → ℝ} {V δ : ℝ} (ha : Profile d a V)
    (ht : Test A d u ψ) {p q : Plane} (hx : p.1 < q.1) (hy : p.2 < q.2)
    (hs : rect p q ⊆ A) (hw : q.1-p.1 ≤ δ)
    (he : ∀ s ∈ rect p q, u.metal s = copyCell p q (metal a) s) :
    (∫ s in rect p q, gain d u.metal ψ s) ≤
      volume.real (rect p q) * (J d a + errorBound d V * δ^2) := by
  have heq : EqOn (gain d u.metal ψ) (gain d (copyCell p q (metal a)) ψ) (rect p q) := by
    intro s h
    unfold gain
    rw [he s h]
  have hm : MeasurableSet (rect p q) := measurableSet_Ioo.prod measurableSet_Ioo
  rw [setIntegral_congr_fun hm heq]
  apply rectangle_gain hx hy ha.binary ht.slices (fun s h => ht.bottom s (hs h))
  · exact (integrableOn_congr_fun heq hm).mp (ht.total.mono_set hs)
  intro v hv h0
  have hpos := sub_pos.mpr hx
  exact (cell_upper ha hpos v hv h0).trans (by
    gcongr
    unfold errorBound
    positivity)

theorem combine {D : Body → ℝ} {tests : TestField → Prop} (hD : Restricted A d D tests) (hd : 0 < d)
    (hA : IsOpen A) (hbounded : Bornology.IsBounded A) (hfin : volume A < ⊤) (hn : A.Nonempty)
    {m : ℕ} {p q : Fin m → Plane} {b δ : ℝ}
    (hR : ∀ i, (p i).1 < (q i).1 ∧ (q i).1-(p i).1 ≤ δ ∧
      (p i).2 < (q i).2 ∧ rect (p i) (q i) ⊆ A)
    (hdis : Pairwise (fun i j => Disjoint (rect (p i) (q i)) (rect (p j) (q j))))
    (hb : volume.real (⋃ i, rect (p i) (q i)) = b*volume.real A)
    {a : ℝ → ℝ} {V : ℝ} (ha : Profile d a V) :
    ∃ w : Body, fractionOf (Surface.area A) w = b*(∫ z in (0:ℝ)..1, a z) ∧
      D w ≤ b * (J d a + errorBound d V * δ^2) + (1-b)/3 ∧
      (∀ i, ∀ x ∈ rect (p i) (q i), w.metal x = copyCell (p i) (q i) (metal a) x) ∧
      (∀ x ∉ ⋃ i, rect (p i) (q i), w.metal x = fun _ => 0) := by
  let s := fun i => rect (p i) (q i)
  let v := fun i => copyCell (p i) (q i) (metal a)
  have hs : ∀ i, MeasurableSet (s i) := fun _ => measurableSet_Ioo.prod measurableSet_Ioo
  have hi : ∀ i, s i ⊆ A := fun i => (hR i).2.2.2
  have hm : ∀ i, Measurable (Function.uncurry (v i)) := by
    intro i
    exact ha.binary.1.comp (show Measurable (fun z : Plane × ℝ =>
      ((z.1.1 - (p i).1)/((q i).1-(p i).1),z.2)) by fun_prop)
  obtain ⟨U,hU,hu,hpart,hcollar⟩ := Patchwork.glue s hs hdis v hm
    (fun i x z => ha.binary.2 (_,z))
  let w : Body := ⟨U,hU,hu⟩
  have harea := ENNReal.toReal_pos (hA.measure_pos volume hn).ne' hfin.ne
  change 0 < volume.real A at harea
  obtain ⟨hmi,hmt⟩ := (Surface.normalize hA hbounded hn).2 U hU hu
  refine ⟨w,?_,?_,hpart,hcollar⟩
  · change (∫ z, U z.1 z.2 ∂((Surface.area A).prod axis)) = _
    rw [hmt]
    apply (div_eq_iff harea.ne').mpr
    rw [mul_comm _ (volume.real A)]
    apply PatchSum.assemble_mass hA.measurableSet hfin hs hdis hi hb _ hmi
    · intro i
      rw [← ha.mass,← rectangle_mass (hR i).1 (hR i).2.2.1 ha.binary]
      apply setIntegral_congr_fun (hs i)
      intro x hx
      change mass U x = mass (v i) x
      unfold mass
      rw [hpart i x hx]
    · intro x _ hx
      change mass U x = _
      simp [mass,hcollar x hx]
  · apply le_of_mul_le_mul_left _ harea
    apply (hD w).2
    rintro L ⟨test,z,_,rfl⟩
    have hy : 0 ≤ ∫ x in A, yEnergy d w test x := by
      apply integral_nonneg
      intro x
      apply integral_nonneg
      intro t
      have hp : 0 ≤ w.metal x t := by rcases w.binary x t with h|h <;> simp [h]
      positivity
    apply (sub_le_self _ hy).trans
    rw [show (1-b)/3 = (1-b)*(1/3) by ring]
    apply PatchSum.assemble hA.measurableSet hfin hs hdis hi hb _ z.total
    · intro i
      exact rectangle_estimate ha z (hR i).1 (hR i).2.2.1 (hi i) (hR i).2.1 (hpart i)
    · exact fun x hx hnot => collar z hx (hcollar x hnot)

end Melting.Slice
