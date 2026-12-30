-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.ExampleRB
public import Melting.SobolevFlow

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff
namespace Melting.VelocityWitness
open Convection ExampleRB SobolevFlow

/-! The quiescent Neumann profiles satisfy the Sobolev velocity hypotheses
on the unit cube. The horizontal coordinates are periodic and the vertical
coordinate runs between the two plates. -/

/-- Separate coordinate 2 as the height and pair coordinates 0 and 1. -/
def chart : Periodic.Point ≃ᵐ Point Plane :=
  ((MeasurableEquiv.piFinSuccAbove (n := 2) (fun _ => ℝ) 2).trans
    MeasurableEquiv.prodComm).trans
      (MeasurableEquiv.finTwoArrow.prodCongr (MeasurableEquiv.refl ℝ))

theorem chart_apply (x : Periodic.Point) : chart x = ((x 0, x 1), x 2) := rfl

/-- Each omitted lower endpoint has Lebesgue measure zero. -/
theorem unit_cell : Periodic.cell 1 = Measure.pi (fun _ : Fin 3 => seg 1) := by
  rw [Periodic.cell, volume_pi, ← Set.pi_univ_Icc, Measure.restrict_pi_pi]
  simp only [Pi.zero_apply, Pi.one_apply, seg, restrict_Ioc_eq_restrict_Icc]

theorem map_cell :
    Measure.map chart (Periodic.cell 1) = ((seg 1).prod (seg 1)).prod (seg 1) := by
  rw [unit_cell]
  have split := measurePreserving_piFinSuccAbove (n := 2) (α := fun _ => ℝ)
    (fun _ => seg 1) 2
  have pair := (measurePreserving_finTwoArrow (seg 1)).prod (MeasurePreserving.id (seg 1))
  exact (pair.comp (Measure.measurePreserving_swap.comp split)).map_eq

/-- The zero velocity and all three derivatives have smooth zero representatives. -/
theorem zero_h1 (L : Periodic.Point) : Periodic.H1 L 0 0 := by
  apply Periodic.Classical.h1
  refine ⟨fun _ => 0, ⟨contDiff_const, fun _ _ _ => rfl, fun _ _ => rfl⟩,
    Lp.coeFn_zero _ _ _, fun i => ?_⟩
  filter_upwards [Lp.coeFn_zero ℝ 2 (Periodic.cell L)] with x hx
  exact hx.trans (by simp [Periodic.D])

theorem spatial_zero (a : Profile) :
    SpatialJacobian (a.flow.space a.params.H) (0 : FoamLink.Jacobian (Point Plane)) := by
  refine Or.inr ⟨1, chart, 0, 0, fun _ => zero_lt_one, map_cell, fun _ => zero_h1 1, ?_⟩
  filter_upwards [Lp.coeFn_zero ℝ 2 (Periodic.cell 1)] with x hx
  exact fun _ _ => hx.symm

theorem solenoidal (a : Profile) : Solenoidal a.params a.flow := by
  refine ae_of_all _ fun s => ⟨0, spatial_zero a, fun _ _ => MemLp.zero .., ?_⟩
  exact ae_of_all _ fun x => by simp [Profile.flow, FoamLink.sumSq]

/-- Smooth vertical divergence tests in the form used by the Sobolev theorem. -/
def SmoothNoFlux (p : Params) (F : Flow Plane) : Prop :=
  ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v → ∀ᵐ t ∂seg p.T,
    (∫ x, F.u (t,x) * deriv v x.2 ∂F.space p.H) = 0

theorem smooth_no_flux (p : Params) (F : Flow Plane) (hu : F.u = 0) : SmoothNoFlux p F :=
  fun _ _ => ae_of_all _ fun _ => by simp [hu]

/-- For each positive Stefan number the same material admits both wall choices.
Both solutions reach complete melt at time one. The two estimates follow
directly from the smooth tests and the bottom velocity certificate. -/
theorem rb_joint_witness {S : ℝ} (hS : 0 < S) :
    ∃ a : Profile, a.params.Ste = S ∧ 0 < a.params.Ra ∧ a.params.K = 0 ∧
      a.flow.eta a.params = 0 ∧ a.upper.eta a.params = 0 ∧ a.upper.muTop a.params = 0 ∧
      Weak a.params a.flow .bottom ∧ TimeTrace a.params a.flow ∧
      SmoothNoFlux a.params a.flow ∧ Solenoidal a.params a.flow ∧
      Weak a.params a.upper .top ∧ TimeTrace a.params a.upper ∧
      SmoothNoFlux a.params a.upper ∧
      Neumann S a.x ∧ NeumannFront a.params a.flow a.x ∧ NeumannFront a.params a.upper a.x ∧
      a.flow.meltTime a.params = some 1 ∧ a.upper.meltTime a.params = some 1 ∧
      a.flow.Nu a.params = 2 * a.x ^ 2 / S ∧ a.upper.Nu a.params = 2 * a.x ^ 2 / S ∧
      BottomConclusions a.params a.flow ∧ TopConclusions a.params a.upper := by
  obtain ⟨a, ha⟩ := Profile.for_stefan hS
  subst S
  have hb := smooth_no_flux a.params a.flow rfl
  have ht := smooth_no_flux a.params a.upper rfl
  have hs := solenoidal a
  exact ⟨a, rfl, a.params.Ra_pos_iff.mpr zero_lt_one, rfl,
    a.eta_zero, a.upper_eta, a.upper_moment,
    a.weak, a.canonical, hb, hs, a.upper_weak, a.upper_canonical, ht,
    a.neumann, a.front, a.upper_front, a.attainment.1, a.upper_attainment.1,
    a.attainment.2, a.upper_attainment.2,
    SobolevFlow.rb_stefan a.weak a.canonical hb (fun _ => hs),
    SobolevFlow.rb_stefan a.upper_weak a.upper_canonical ht (by intro h; cases h)⟩

end Melting.VelocityWitness
