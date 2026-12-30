-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Infimum
public import Melting.StraightGrid

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Slice
open VolumeCost

open Box Trial

theorem strip_mass {a : ℝ → ℝ} {d V : ℝ} (h : Profile d a V)
    {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1)
    {p q : Plane} (hx : p.1 < q.1) (hy : p.2 < q.2) :
    (∫ s in rect p q, copyCell p q (metal a) s z) = volume.real (rect p q) * a z := by
  let u := fun x : ℝ × ℝ => metal a (x.1,z)
  have hu : Binary u :=
    ⟨h.binary.1.comp (measurable_fst.prodMk measurable_const), fun _ => h.binary.2 _⟩
  have hi : Integrable u Trial.square := by
    refine Integrable.of_bound hu.1.aestronglyMeasurable 1 ?_
    filter_upwards with x
    rcases hu.2 x with h0|h0 <;> simp [h0]
  have hvol : (∫ t, u t ∂Trial.square) = a z := by
    rw [integral_prod u hi,← h.metal_slice hz]
    apply integral_congr_ae
    filter_upwards with x
    rw [axis_integral]
    simp [u,intervalIntegral.integral_const]
  rw [← hvol,← rectangle_mass hx hy hu]
  apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
  intro s _
  rw [mass,axis_integral]
  simp [u,copyCell,intervalIntegral.integral_const]

/-- On a rectangle of positive normalized dimensions L and B, n one-sided
plate cells cost at most the optimal profile value plus C (L/n)² in the
given restricted Dirichlet formulation.
The cell formula determines the design away from null vertical seams. -/
theorem tiled {r f L B : ℝ} (hr : 1 < r) (hf : 0 ≤ f) (hf' : f < 1)
    (hL : 0 < L) (hB : 0 < B) {D : Body → ℝ} {tests : TestField → Prop}
    (hD : Restricted (Ioo 0 L ×ˢ Ioo 0 B) (r-1) D tests) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      ∃ u, fractionOf (Surface.area (Ioo 0 L ×ˢ Ioo 0 B)) u = f ∧
        D u ≤ value r f + C*(L/n)^2 ∧
        (∀ i : Fin n, ∀ x ∈ Ioo ((i.val:ℝ)*(L/n)) (((i.val:ℝ)+1)*(L/n)),
          ∀ y ∈ Ioo (0:ℝ) B, ∀ z, u.metal (x,y) z =
            if (x - (i.val:ℝ)*(L/n))/(L/n) < profile r f z then 1 else 0) ∧
        ∀ z ∈ Icc (0:ℝ) 1,
          slices (Surface.area (Ioo 0 L ×ˢ Ioo 0 B)) u z = profile r f z := by
  let A := Ioo (0:ℝ) L ×ˢ Ioo (0:ℝ) B
  have ho : IsOpen A := isOpen_Ioo.prod isOpen_Ioo
  have hbd : Bornology.IsBounded A := by
    have hc : IsCompact (Icc (0:ℝ) L ×ˢ Icc (0:ℝ) B) := isCompact_Icc.prod isCompact_Icc
    exact hc.isBounded.subset (fun _ h => ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩)
  have hn : A.Nonempty := (nonempty_Ioo.mpr hL).prod (nonempty_Ioo.mpr hB)
  have hfin : volume A < ⊤ := (measure_mono (subset_closure : A ⊆ closure A)).trans_lt
    hbd.isCompact_closure.measure_lt_top
  have hpos := ENNReal.toReal_pos (ho.measure_pos volume hn).ne' hfin.ne
  obtain ⟨V,_,ha⟩ := optimal_plate hr hf hf'
  obtain ⟨had,hv,_⟩ := diagram hr hf hf'
  refine ⟨errorBound (r-1) V, by unfold errorBound; positivity,fun n hn' => ?_⟩
  let p := fun i : Fin n => ((i.val:ℝ)*(L/n),(0:ℝ))
  let q := fun i : Fin n => (((i.val:ℝ)+1)*(L/n),B)
  obtain ⟨hi,hdis,hvol⟩ := StraightGrid.grid hL hB hn'
  have hw : 0 < L/(n:ℝ) := by positivity
  have he (i : Fin n) : (q i).1-(p i).1 = L/n := by dsimp [p,q]; ring
  have hx (i : Fin n) : (p i).1 < (q i).1 := sub_pos.mp (by rw [he]; exact hw)
  obtain ⟨u,hm,hval,hpart,hout⟩ :=
    combine (p := p) (q := q) (δ := L/n) (b := 1) hD (sub_pos.mpr hr) ho hbd hfin hn
      (fun i => ⟨hx i,(he i).le,hB,hi i⟩) hdis (by rw [one_mul]; exact hvol) ha
  refine ⟨u,by simpa [had.2.2] using hm,by simpa [hv] using hval,?_,?_⟩
  · intro i x hix y hy z
    rw [hpart i (x,y) ⟨hix,hy⟩]
    unfold copyCell
    rw [he]
    rfl
  · intro z hz
    have hmz : IntegrableOn (fun s => u.metal s z) A := by
      let _ : IsFiniteMeasure (volume.restrict A) := ⟨by simpa using hfin⟩
      have hme : Measurable (fun s => u.metal s z) :=
        u.measurable.comp (measurable_id.prodMk measurable_const)
      refine Integrable.of_bound hme.aestronglyMeasurable 1 ?_
      filter_upwards with s
      rcases u.binary s z with h0|h0 <;> simp [h0]
    have heq := PatchSum.assemble_mass (s := fun i => rect (p i) (q i)) (b := 1)
      ho.measurableSet hfin (fun _ => measurableSet_Ioo.prod measurableSet_Ioo)
      hdis hi (by rw [one_mul]; exact hvol) _ hmz (profile r f z) (by
        intro i
        rw [← strip_mass ha hz (hx i) (show (p i).2 < (q i).2 from hB)]
        apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
        exact fun s hs => congrFun (hpart i s hs) z) (by
        intro x _ h
        exact congrFun (hout x h) z)
    change (∫ s, u.metal s z ∂((volume A)⁻¹ • (volume.restrict A))) = _
    rw [integral_smul_measure, ENNReal.toReal_inv,smul_eq_mul,heq,one_mul]
    exact inv_mul_cancel_left₀ hpos.ne' _

end Melting.Slice
