-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.VolumeMatch

abbrev Plane := ℝ × ℝ
def Rect (p q : Plane) := Ioo p.1 q.1 ×ˢ Ioo p.2 q.2

private def mesh (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private lemma mesh_pos (n : ℕ) : 0 < mesh n := by
  unfold mesh
  positivity

private def cellIndex (d x : ℝ) : ℤ := ⌊x / d⌋

private def address (d : ℝ) (x : Plane) : ℤ × ℤ :=
  (cellIndex d x.1, cellIndex d x.2)

private def corner (d : ℝ) (k : ℤ × ℤ) : Plane :=
  ((k.1 : ℝ) * d, (k.2 : ℝ) * d)

private def tile (d : ℝ) (k : ℤ × ℤ) : Set Plane :=
  Ico (corner d k).1 ((corner d k).1 + d) ×ˢ
    Ico (corner d k).2 ((corner d k).2 + d)

private def closedTile (d : ℝ) (k : ℤ × ℤ) : Set Plane :=
  Icc (corner d k).1 ((corner d k).1 + d) ×ˢ
    Icc (corner d k).2 ((corner d k).2 + d)

private lemma cellIndex_eq_iff {d : ℝ} (hd : 0 < d) (x : ℝ) (k : ℤ) :
    cellIndex d x = k ↔ x ∈ Ico ((k : ℝ) * d) ((k : ℝ) * d + d) := by
  simp only [cellIndex, Int.floor_eq_iff, le_div_iff₀ hd, div_lt_iff₀ hd,
    add_mul, one_mul, mem_Ico]

private lemma mem_tile_iff {d : ℝ} (hd : 0 < d) (x : Plane) (k : ℤ × ℤ) :
    x ∈ tile d k ↔ address d x = k := by
  rcases k with ⟨i, j⟩
  simp only [tile, corner, mem_prod, address, Prod.mk.injEq, cellIndex_eq_iff hd]

private lemma tile_subset_closedTile (d : ℝ) (k : ℤ × ℤ) :
    tile d k ⊆ closedTile d k := by
  intro x hx
  exact ⟨⟨hx.1.1, hx.1.2.le⟩, ⟨hx.2.1, hx.2.2.le⟩⟩

private lemma closedTile_isClosed (d : ℝ) (k : ℤ × ℤ) :
    IsClosed (closedTile d k) := by
  exact isClosed_Icc.prod isClosed_Icc

private lemma tile_measurable (d : ℝ) (k : ℤ × ℤ) :
    MeasurableSet (tile d k) := by
  exact measurableSet_Ico.prod measurableSet_Ico

private lemma tiles_disjoint {ι : Type*} {d : ℝ} (hd : 0 < d)
    {f : ι → ℤ × ℤ} (hf : Function.Injective f) :
    Pairwise (fun i j => Disjoint (tile d (f i)) (tile d (f j))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  have hi := (mem_tile_iff hd x (f i)).mp hxi
  have hj := (mem_tile_iff hd x (f j)).mp hxj
  exact hij (hf (hi.symm.trans hj))

private def coordIndices (d : ℝ) (n : ℕ) : Finset ℤ :=
  Finset.Icc (cellIndex d (-(n : ℝ))) (cellIndex d (n : ℝ))

private lemma cellIndex_mem_coordIndices {d x : ℝ} {n : ℕ}
    (hd : 0 < d) (hx : |x| < (n : ℝ)) :
    cellIndex d x ∈ coordIndices d n := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hx
  unfold coordIndices cellIndex
  exact Finset.mem_Icc.mpr
    ⟨Int.floor_mono (div_le_div_of_nonneg_right hl.le hd.le),
      Int.floor_mono (div_le_div_of_nonneg_right hu.le hd.le)⟩

private def indices (A : Set Plane) (n : ℕ) : Finset (ℤ × ℤ) := by
  classical
  exact ((coordIndices (mesh n) n).product (coordIndices (mesh n) n)).filter
    (fun k => closedTile (mesh n) k ⊆ A)

private def grid (A : Set Plane) (n : ℕ) : Set Plane :=
  ⋃ k ∈ indices A n, tile (mesh n) k

private lemma indices_inside {A : Set Plane} {n : ℕ} {k : ℤ × ℤ}
    (hk : k ∈ indices A n) :
    closedTile (mesh n) k ⊆ A := by
  classical
  unfold indices at hk
  exact (Finset.mem_filter.mp hk).2

private lemma grid_subset (A : Set Plane) (n : ℕ) :
    grid A n ⊆ A := by
  intro x hx
  unfold grid at hx
  obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
  exact indices_inside hk (tile_subset_closedTile _ _ hxk)

private lemma coordinate_dist_lt {a d ε x y : ℝ}
    (hx : x ∈ Ico a (a + d)) (hy : y ∈ Icc a (a + d))
    (hd : d < ε) :
    dist y x < ε := by
  rw [Real.dist_eq, abs_lt]
  obtain ⟨hx₁, hx₂⟩ := hx
  obtain ⟨hy₁, hy₂⟩ := hy
  constructor <;> linarith

private lemma closedTile_subset_ball {d ε : ℝ} {x : Plane} {k : ℤ × ℤ}
    (hx : x ∈ tile d k) (hd : d < ε) :
    closedTile d k ⊆ Metric.ball x ε := by
  intro y hy
  rw [Metric.mem_ball]
  change max (dist y.1 x.1) (dist y.2 x.2) < ε
  exact max_lt_iff.mpr
    ⟨coordinate_dist_lt hx.1 hy.1 hd, coordinate_dist_lt hx.2 hy.2 hd⟩

private lemma eventually_mem_grid {A : Set Plane} (ha : IsOpen A)
    {x : Plane} (hx : x ∈ A) :
    ∀ᶠ n : ℕ in atTop, x ∈ grid A n := by
  classical
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ha x hx
  have hlim : Tendsto mesh atTop (𝓝 0) := by
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hsmall : ∀ᶠ n : ℕ in atTop, mesh n < ε :=
    hlim.eventually (Iio_mem_nhds hε)
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have h₁ : ∀ᶠ n : ℕ in atTop, |x.1| < (n : ℝ) :=
    hnat.eventually (eventually_gt_atTop _)
  have h₂ : ∀ᶠ n : ℕ in atTop, |x.2| < (n : ℝ) :=
    hnat.eventually (eventually_gt_atTop _)
  filter_upwards [hsmall, h₁, h₂] with n hn hn₁ hn₂
  have hd := mesh_pos n
  let k := address (mesh n) x
  have hxk : x ∈ tile (mesh n) k :=
    (mem_tile_iff hd x k).mpr rfl
  have hk : k ∈ indices A n := by
    unfold indices
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact cellIndex_mem_coordIndices hd hn₁
    · exact cellIndex_mem_coordIndices hd hn₂
    · exact (closedTile_subset_ball hxk hn).trans hball
  unfold grid
  exact mem_iUnion₂.mpr ⟨k, hk, hxk⟩

private lemma exists_large_grid {A : Set Plane} (ha : IsOpen A)
    (hfin : volume A < ⊤) {t : ℝ} (ht : 0 < t)
    (hlt : t < volume.real A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, t < volume.real (grid A n) ∧ mesh n < δ := by
  have hta : ENNReal.ofReal t < volume A := by
    by_contra! hle
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal ht.le] at h
    exact hlt.not_ge h
  let U : ℕ → Set Plane := fun n => ⋂ m ≥ n, grid A m
  have hmono : Monotone U := by
    intro i j hij x hx
    change x ∈ ⋂ m ≥ i, grid A m at hx
    change x ∈ ⋂ m ≥ j, grid A m
    exact mem_iInter₂.mpr fun m hjm =>
      mem_iInter₂.mp hx m (hij.trans hjm)
  have hcover : A ⊆ ⋃ n, U n := by
    intro x hx
    obtain ⟨n, hn⟩ := eventually_atTop.mp (eventually_mem_grid ha hx)
    refine mem_iUnion.mpr ⟨n, ?_⟩
    change x ∈ ⋂ m ≥ n, grid A m
    exact mem_iInter₂.mpr hn
  have hu : ENNReal.ofReal t < volume (⋃ n, U n) :=
    hta.trans_le (measure_mono hcover)
  have hlim : Tendsto (fun n => volume (U n)) atTop
      (𝓝 (volume (⋃ n, U n))) :=
    tendsto_measure_iUnion_atTop hmono
  have hev : ∀ᶠ n in atTop, ENNReal.ofReal t < volume (U n) :=
    hlim.eventually (Ioi_mem_nhds hu)
  have hlim' : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n, hn, hs⟩ := (hev.and (hlim'.eventually (Iio_mem_nhds hδ))).exists
  have hsub : U n ⊆ grid A n := by
    intro x hx
    change x ∈ ⋂ m ≥ n, grid A m at hx
    exact mem_iInter₂.mp hx n le_rfl
  have hg : ENNReal.ofReal t < volume (grid A n) :=
    hn.trans_le (measure_mono hsub)
  have hgf : volume (grid A n) ≠ ⊤ :=
    ((measure_mono (grid_subset A n)).trans_lt hfin).ne
  refine ⟨n, ?_, hs⟩
  change t < (volume (grid A n)).toReal
  by_contra! hle
  have h := ENNReal.ofReal_le_ofReal hle
  rw [ENNReal.ofReal_toReal hgf] at h
  exact hg.not_ge h

private lemma enumerate_grid (A : Set Plane) (m : ℕ) :
    ∃ (n : ℕ) (f : Fin n → ℤ × ℤ),
      Function.Injective f ∧
      (∀ i, closedTile (mesh m) (f i) ⊆ A) ∧
      grid A m = ⋃ i, tile (mesh m) (f i) := by
  classical
  let s := indices A m
  let n := Fintype.card ↥s
  let e : Fin n ≃ ↥s := (Fintype.equivFin ↥s).symm
  let f : Fin n → ℤ × ℤ := fun i => (e i).val
  refine ⟨n, f, ?_, ?_, ?_⟩
  · intro i j h
    exact e.injective (Subtype.ext h)
  · intro i
    exact indices_inside (e i).property
  · unfold grid
    ext x
    constructor
    · intro hx
      obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
      obtain ⟨i, hi⟩ := e.surjective ⟨k, hk⟩
      refine mem_iUnion.mpr ⟨i, ?_⟩
      change x ∈ tile (mesh m) (e i).val
      rw [hi]
      exact hxk
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨f i, (e i).property, hi⟩

private lemma volume_tile (d : ℝ) (k : ℤ × ℤ) :
    volume (tile d k) = ENNReal.ofReal d * ENNReal.ofReal d := by
  change ((volume : Measure ℝ).prod (volume : Measure ℝ))
    (Ico (corner d k).1 ((corner d k).1 + d) ×ˢ
      Ico (corner d k).2 ((corner d k).2 + d)) = _
  simp only [Measure.prod_prod, Real.volume_Ico, add_sub_cancel_left]

private lemma volume_rect (p : Plane) (w d : ℝ) :
    volume (Rect p (p.1 + w, p.2 + d)) =
      ENNReal.ofReal w * ENNReal.ofReal d := by
  change ((volume : Measure ℝ).prod (volume : Measure ℝ))
    (Ioo p.1 (p.1 + w) ×ˢ Ioo p.2 (p.2 + d)) = _
  simp only [Measure.prod_prod, Real.volume_Ioo, add_sub_cancel_left]

private lemma real_iUnion_const {n : ℕ} {s : Fin n → Set Plane}
    {w d : ℝ} (hw : 0 < w) (hd : 0 < d)
    (hm : ∀ i, MeasurableSet (s i))
    (hdis : Pairwise (fun i j => Disjoint (s i) (s j)))
    (hv : ∀ i, volume (s i) = ENNReal.ofReal w * ENNReal.ofReal d) :
    volume.real (⋃ i, s i) = (n : ℝ) * (w * d) := by
  change (volume (⋃ i, s i)).toReal = _
  rw [measure_iUnion hdis hm, tsum_fintype]
  simp only [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hw.le, ENNReal.toReal_ofReal hd.le]

private lemma shrink_tiles {A : Set Plane} {n : ℕ} {d t : ℝ}
    (hd : 0 < d) (ht : 0 < t)
    (f : Fin n → ℤ × ℤ) (hf : Function.Injective f)
    (hinside : ∀ i, closedTile d (f i) ⊆ A)
    (hlt : t < volume.real (⋃ i, tile d (f i))) :
    ∃ (p q : Fin n → Plane),
      (∀ i, (p i).1 < (q i).1 ∧ (q i).1-(p i).1 < d ∧ (p i).2 < (q i).2 ∧
        closure (Rect (p i) (q i)) ⊆ A) ∧
      Pairwise (fun i j => Disjoint (Rect (p i) (q i)) (Rect (p j) (q j))) ∧
      volume.real (⋃ i, Rect (p i) (q i)) = t := by
  have hdis := tiles_disjoint hd hf
  have hvol : volume.real (⋃ i, tile d (f i)) = (n : ℝ) * (d * d) := by
    exact real_iUnion_const hd hd (fun i => tile_measurable d (f i))
      hdis (fun i => volume_tile d (f i))
  rw [hvol] at hlt
  have hlt' : t < d * ((n : ℝ) * d) := by
    calc
      t < (n : ℝ) * (d * d) := hlt
      _ = d * ((n : ℝ) * d) := by ring
  have hden : 0 < (n : ℝ) * d := by
    by_contra! h
    exact (ht.trans hlt').not_ge (mul_nonpos_of_nonneg_of_nonpos hd.le h)
  let w := t / ((n : ℝ) * d)
  have hw : 0 < w := div_pos ht hden
  have hwd : w < d := (div_lt_iff₀ hden).mpr hlt'
  let p : Fin n → Plane := fun i => corner d (f i)
  let q : Fin n → Plane := fun i => ((p i).1 + w, (p i).2 + d)
  have hsub : ∀ i, Rect (p i) (q i) ⊆ tile d (f i) := by
    intro i x hx
    have hx₁ : x.1 < (p i).1 + w := hx.1.2
    have hx₁' : x.1 < (p i).1 + d := by linarith
    exact ⟨⟨hx.1.1.le, hx₁'⟩, ⟨hx.2.1.le, hx.2.2⟩⟩
  have hdis' : Pairwise
      (fun i j => Disjoint (Rect (p i) (q i)) (Rect (p j) (q j))) := by
    intro i j hij
    exact (hdis hij).mono (hsub i) (hsub j)
  refine ⟨p, q, ?_, hdis', ?_⟩
  · intro i
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (p i).1 < (p i).1 + w
      exact lt_add_of_pos_right _ hw
    · change (p i).1+w-(p i).1 < d
      linarith only [hwd]
    · change (p i).2 < (p i).2 + d
      exact lt_add_of_pos_right _ hd
    · have hs : Rect (p i) (q i) ⊆ closedTile d (f i) :=
        (hsub i).trans (tile_subset_closedTile d (f i))
      exact (closure_minimal hs (closedTile_isClosed d (f i))).trans (hinside i)
  · calc
      volume.real (⋃ i, Rect (p i) (q i)) = (n : ℝ) * (w * d) := by
        refine real_iUnion_const hw hd ?_ hdis' ?_
        · intro i
          exact measurableSet_Ioo.prod measurableSet_Ioo
        · intro i
          exact volume_rect (p i) w d
      _ = w * ((n : ℝ) * d) := by ring
      _ = t := div_mul_cancel₀ _ hden.ne'

theorem rectangles {A : Set Plane} (ha : IsOpen A) (hA : Bornology.IsBounded A)
    (hn : A.Nonempty) {b δ : ℝ} (hb : 0 < b) (hb' : b < 1) (hδ : 0 < δ) :
    ∃ (n : ℕ) (p q : Fin n → Plane),
      (∀ i, (p i).1 < (q i).1 ∧ (q i).1-(p i).1 < δ ∧ (p i).2 < (q i).2 ∧ closure (Rect (p i) (q i)) ⊆ A) ∧
      Pairwise (fun i j => Disjoint (Rect (p i) (q i)) (Rect (p j) (q j))) ∧
      volume.real (⋃ i, Rect (p i) (q i)) = b * volume.real A := by
  have hfin : volume A < ⊤ := by
    exact (measure_mono (subset_closure : A ⊆ closure A)).trans_lt
      hA.isCompact_closure.measure_lt_top
  have hpos : 0 < volume A := ha.measure_pos volume hn
  have hreal : 0 < volume.real A :=
    ENNReal.toReal_pos hpos.ne' hfin.ne
  have ht : 0 < b * volume.real A := mul_pos hb hreal
  have hlt : b * volume.real A < volume.real A := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hb' hreal
  obtain ⟨m, hm, hmδ⟩ := exists_large_grid ha hfin ht hlt hδ
  obtain ⟨n, f, hf, hinside, hgrid⟩ := enumerate_grid A m
  rw [hgrid] at hm
  obtain ⟨p, q, hpq, hdis, hvol⟩ :=
    shrink_tiles (mesh_pos m) ht f hf hinside hm
  exact ⟨n,p,q,fun i => ⟨(hpq i).1,(hpq i).2.1.trans hmδ,(hpq i).2.2⟩,hdis,hvol⟩

end Melting.VolumeMatch
