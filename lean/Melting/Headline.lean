-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions
public import Melting.Rectangular
public import Melting.Concrete

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Slice
open VolumeCost

theorem represents {A : Set Plane} (hA : IsOpen A) (hbd : Bornology.IsBounded A)
    (hn : A.Nonempty) {d : ℝ} (hd : 0 < d) :
    Realized (Surface.area A) d (resistance A d) ∧ Dirichlet A d (resistance A d) := by
  obtain ⟨D,hR,hD⟩ := Concrete.exists_resistance hA hbd hn hd
  have hp : 0 < volume.real A :=
    ENNReal.toReal_pos (hA.measure_pos volume hn).ne'
      ((measure_mono (subset_closure : A ⊆ closure A)).trans_lt
        hbd.isCompact_closure.measure_lt_top).ne
  have he : resistance A d = D := by
    funext u
    let gains : Set ℝ := {L | ∃ ψ, Test A d u ψ ∧
      L = (∫ s in A, Box.gain d u.metal ψ s) - (∫ s in A, yEnergy d u ψ s)}
    have h : IsLUB gains (volume.real A * D u) := hD u
    change sSup gains / volume.real A = D u
    rw [h.sSup_eq, mul_comm, mul_div_cancel_right₀ _ hp.ne']
  exact he.symm ▸ And.intro hR hD

/-- The normalized three-dimensional Dirichlet cost dominates the slice integral. -/
theorem exact_floor {A : Set Plane} (hA : IsOpen A) (hbd : Bornology.IsBounded A)
    (hn : A.Nonempty) {r : ℝ} (hr : 1 < r) (u : Body) :
    J (r-1) (slices (Surface.area A) u) ≤ resistance A (r-1) u := by
  let _ := (Surface.normalize hA hbd hn).1
  obtain ⟨V,ng,ip,U,⟨model⟩,he⟩ := (represents hA hbd hn (sub_pos.mpr hr)).1 u
  rw [he]
  exact slice_bound (sub_pos.mpr hr) model

/-- The paper's binary architecture theorem with the resistance given by a
supremum of actual three-dimensional tests. -/
theorem exact_design {r f : ℝ} {A : Set Plane}
    (hA : IsOpen A) (hbd : Bornology.IsBounded A) (hn : A.Nonempty)
    (hr : 1 < r) (hf : 0 < f) (hf' : f < 1) :
    let D := resistance A (r-1)
    IsGLB (D '' {u | fractionOf (Surface.area A) u = f}) (value r f) ∧
    Optimum (r-1) f (value r f) (profile r f) ∧
    (∃ u : ℕ → Body, (∀ n, fractionOf (Surface.area A) (u n) = f) ∧
      Tendsto (fun n => D (u n)) atTop (𝓝 (value r f))) ∧
    fractionOf (Surface.area A) (packed Plane f) = f ∧ D (packed Plane f) = (1-f)^3/3 ∧
    (D (packed Plane f) = value r f ↔ r ≤ 2) ∧
    (2 < r → ∀ u, fractionOf (Surface.area A) u = f → value r f < D u) ∧
    ((∃ u, fractionOf (Surface.area A) u = f ∧ D u < D (packed Plane f)) ↔ 2 < r) := by
  obtain ⟨hR,hD⟩ := represents hA hbd hn (sub_pos.mpr hr)
  exact architectural_infimum hA hbd hn hr hf hf' hR hD

/-- Each cell contains a plate of the prescribed width at each height.
Null vertical seams have no effect on the fraction or energy. -/
theorem plates {r f L B : ℝ} (hr : 1 < r) (hf : 0 ≤ f) (hf' : f < 1)
    (hL : 0 < L) (hB : 0 < B) :
    let A := Ioo (0:ℝ) L ×ˢ Ioo (0:ℝ) B
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      ∃ u, fractionOf (Surface.area A) u = f ∧
        resistance A (r-1) u ≤ value r f + C*(L/n)^2 ∧
        (∀ i : Fin n, ∀ x ∈ Ioo ((i.val:ℝ)*(L/n)) (((i.val:ℝ)+1)*(L/n)),
          ∀ y ∈ Ioo (0:ℝ) B, ∀ z, u.metal (x,y) z =
            if (x - (i.val:ℝ)*(L/n))/(L/n) < profile r f z then 1 else 0) ∧
        ∀ z ∈ Icc (0:ℝ) 1, slices (Surface.area A) u z = profile r f z := by
  let A := Ioo (0:ℝ) L ×ˢ Ioo (0:ℝ) B
  have ho : IsOpen A := isOpen_Ioo.prod isOpen_Ioo
  have hb : Bornology.IsBounded A := by
    have hc : IsCompact (Icc (0:ℝ) L ×ˢ Icc (0:ℝ) B) := isCompact_Icc.prod isCompact_Icc
    exact hc.isBounded.subset (fun _ h => ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩)
  have hn : A.Nonempty := (nonempty_Ioo.mpr hL).prod (nonempty_Ioo.mpr hB)
  have hD := (represents ho hb hn (sub_pos.mpr hr)).2
  apply tiled hr hf hf' hL hB (tests := fun _ => True)
  simpa only [Restricted,Dirichlet,true_and] using hD

end Melting.Slice
