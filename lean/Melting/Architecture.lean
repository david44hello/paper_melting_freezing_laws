-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions
public import Melting.Mixed
public import Melting.Slab
public import Melting.FlowMean
public import Melting.Fiber

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Slice
open VolumeCost

open scoped RealInnerProductSpace
open FlowMean
variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem design_admissible (μ : Measure X) [IsProbabilityMeasure μ] (u : Design X) :
    Admissible (fractionOf μ u) (slices μ u) := by
  obtain ⟨hi,hb,hm,_⟩ := slice_admissible μ u.metal u.measurable u.binary
  exact ⟨hi,Eventually.of_forall (fun t _ => hb t),hm⟩

variable {μ : Measure X} [IsProbabilityMeasure μ] {d : ℝ} {u : Design X} {U : V}

def slopeOf (μ : Measure X) (d : ℝ) (u : Design X) :=
  Slab.slope d (slices μ u) (flow (slices μ u))

theorem floor_identity (hd : 0 < d) (A : Realization μ d u U) :
    Good d (slices μ u) (slopeOf μ d u) ∧
    ‖U‖^2 = J d (slices μ u) + ‖U - A.lift (slopeOf μ d u)‖^2 := by
  obtain ⟨hi,hb,hm⟩ := design_admissible μ u
  obtain ⟨hx,_,h1,hx',hi'⟩ := flow_facts hd hi hb hm
  obtain ⟨hg,hg',he⟩ := Slab.restricted_test hd _ _ hi hx h1 (by
    filter_upwards [hb,hx'] with t ht hh h using ⟨(ht h).1,hh h⟩) hi'
  have hg0 : Good d (slices μ u) (slopeOf μ d u) := ⟨hg,hg'⟩
  refine ⟨hg0,?_⟩
  change Slab.trial d (slices μ u) (slopeOf μ d u) = J d (slices μ u) at he
  rw [Slab.trial,← A.source _ hg0,← A.energy _ hg0] at he
  rw [norm_sub_sq_real]
  linarith only [he]

theorem slice_bound (hd : 0 < d) (A : Realization μ d u U) :
    J d (slices μ u) ≤ ‖U‖^2 := by
  rw [(floor_identity hd A).2]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem strict_binary {r f : ℝ} (hr : 2 < r) (hf : 0 < f) (hf' : f < 1)
    (hvol : fractionOf μ u = f) (A : Realization μ (r-1) u U) :
    value r f < ‖U‖^2 := by
  have hd : 0 < r-1 := by linarith
  have had : Admissible f (slices μ u) := hvol ▸ design_admissible μ u
  have hl := ((diagram (by linarith : 1 < r) hf.le hf').2.2 _ had).1
  have hu := slice_bound hd A
  apply lt_of_le_of_ne (hl.trans hu)
  intro he
  have heq := le_antisymm (hu.trans he.ge) hl
  obtain ⟨b,c,hb,hb',hc,hq⟩ := mixed hr hf hf' had heq
  obtain ⟨hg,hid⟩ := floor_identity hd A
  have heU : U = A.lift (slopeOf μ (r-1) u) := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linarith only [he,heq,hid]
  have hfib := A.separates _ _ A.square_column (A.square_flux _ hg) (by
    intro ψ
    rw [← A.weak,← A.vertical _ hg]
    exact congrArg (fun v : V => ⟪v,ψ⟫) heU)
  obtain ⟨x,hx⟩ := hfib.exists
  have hi := (slice_admissible μ u.metal u.measurable u.binary).2.2.2 x
  have hrange : ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 → u.metal x t ∈ Icc (0:ℝ) 1 := by
    filter_upwards with t _
    rcases u.binary x t with h|h <;> simp [h]
  obtain ⟨hac,_,_,hder,_⟩ := flow_facts hd hi hrange rfl
  have hsub : Ioo (0:ℝ) b ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo le_rfl hb'
  apply Fiber.no_binary_fiber (by linarith : 1 < r-1) hb hc (u.metal x) (flow (u.metal x))
  · apply hac.continuousOn.mono
    rw [uIcc_of_le zero_le_one]
    exact hsub.trans Ioo_subset_Icc_self
  filter_upwards [hx,hq,hder] with t hxt hqt hdt ht
  refine ⟨u.binary x t,hdt (hsub ht),?_⟩
  exact (hxt (hsub ht)).trans (congrArg (fun v => (1+(r-1)*u.metal x t)*v) (hqt ht))

end Melting.Slice
