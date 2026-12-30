-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions
public import Melting.Connections
public import Melting.SlabFlux
public import Melting.PeriodicIBP
public import Melting.GradientIBP

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped RealInnerProductSpace ContDiff
namespace Melting.SobolevFlow
open FoamLink

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]

private theorem transfer {μ : Measure Y} {ν : Measure Z} {D : Jacobian Y}
    {e : Z ≃ᵐ Y} {G : Fin 3 → Fin 3 → Lp ℝ 2 ν}
    (hm : Measure.map e ν = μ) (h : ∀ᵐ x ∂ν, ∀ i j, D i j (e x) = G i j x)
    (a : ⟪G 0 0, G 1 1⟫ = ⟪G 0 1, G 1 0⟫)
    (b : ⟪G 2 2, G 0 0 + G 1 1⟫ = ⟪G 2 0, G 0 2⟫ + ⟪G 2 1, G 1 2⟫) :
    MixedIBP μ D := by
  have shift (g : Y → ℝ) : (∫ y, g y ∂μ) = ∫ x, g (e x) ∂ν := by
    rw [← hm, e.measurableEmbedding.integral_map]
  have ip (v w : Lp ℝ 2 ν) : ⟪v,w⟫ = ∫ x, v x * w x ∂ν := by
    rw [MeasureTheory.L2.inner_def]
    simp only [Real.inner_apply]
  have product (i j k l : Fin 3) :
      (∫ y, D i j y * D k l y ∂μ) = ⟪G i j, G k l⟫ := by
    rw [shift, ip]
    apply integral_congr_ae
    filter_upwards [h] with x hx
    rw [hx, hx]
  refine ⟨by rw [product, product, a], ?_⟩
  rw [shift, shift]
  have hi (v w : Lp ℝ 2 ν) : Integrable (fun x => v x * w x) ν :=
    (Lp.memLp v).integrable_mul (Lp.memLp w)
  calc
    _ = ⟪G 2 2, G 0 0 + G 1 1⟫ := by
      rw [ip]
      apply integral_congr_ae
      filter_upwards [h,Lp.coeFn_add (G 0 0) (G 1 1)] with x hx hadd
      rw [hadd, Pi.add_apply, hx, hx, hx]
    _ = _ := by
      rw [b, ip, ip, ← integral_add (hi (G 2 0) (G 0 2)) (hi (G 2 1) (G 1 2))]
      apply integral_congr_ae
      filter_upwards [h] with x hx
      rw [hx, hx, hx, hx]

theorem SpatialJacobian.ibp {μ : Measure Y} {D : Jacobian Y}
    (h : SpatialJacobian μ D) : MixedIBP μ D := by
  rcases h with ⟨Ω,e,u,G,hm,hu,hg⟩ | ⟨L,e,u,G,hL,hm,hu,hg⟩
  · exact transfer hm hg hu.mixed_ibp.1 hu.mixed_ibp.2
  · exact transfer hm hg (Periodic.mixed_ibp hL hu).1 (Periodic.mixed_ibp hL hu).2

variable {X : Type*} [MeasurableSpace X]

section Bottom
open Convection

theorem incomp {p : Params} {F : Flow X} (h : Solenoidal p F) : Incomp p F := by
  filter_upwards [h] with s hs
  obtain ⟨D, hD, hm, hd⟩ := hs
  have est := FoamLink.vertical_gradient hm (hd.mono fun _ h => h.1) hD.ibp
  have he := pow_le_pow_left₀ (Real.sqrt_nonneg _) est 2
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at he
  rw [integral_congr_ae (hd.mono fun x h => congrArg (fun z : ℝ => z^2) h.2.1),
    integral_congr_ae (hd.mono fun x h => h.2.2.trans (frobenius_sq D x).symm)]
  exact he

/-- Both heating orientations from the projected balance, energy and trace
data, smooth divergence tests and, only at the bottom, the Sobolev velocity
derivatives. The first breakthrough inequality becomes strict for positive
viscous dissipation under the time-bound hypotheses. -/
theorem rb_stefan {p : Params} {F : Flow X} {wall : Wall}
    (W : Weak p F wall) (T : TimeTrace p F)
    (div : ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v → ∀ᵐ t ∂seg p.T,
      (∫ x, F.u (t,x) * deriv v x.2 ∂F.space p.H) = 0)
    (velocity : wall = .bottom → Solenoidal p F) :
    match wall with
    | .bottom => BottomConclusions p F
    | .top => TopConclusions p F := by
  have r := Convection.rb_stefan W T (Connections.gaussGreen_of_smooth W.u_int div)
  cases wall with
  | top => exact r
  | bottom => exact r (incomp (velocity rfl))

end Bottom

theorem density (F : Slab X)
    (velocity : 0 < F.p.Λ → ∀ᵐ t ∂segment F.T, SpatialJacobian F.vol (F.spatialD t)) :
    F.DensityIBP :=
  fun hp => (velocity hp).mono fun _ h => h.ibp

/-- Both porous-flow ceilings from the product-slab data, time trace,
smooth divergence tests and spatial H¹ derivatives at positive viscosity.
The top rate estimate also needs zero initial kinetic energy and an initial
top moment below one. -/
theorem thm_darcy (F : Slab X) (T : F.TimeTrace)
    (div : ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v → ∀ᵐ t ∂segment F.T,
      (∫ x, F.w (t,x) * deriv v x.2 ∂F.vol) = 0)
    (velocity : 0 < F.p.Λ → ∀ᵐ t ∂segment F.T, SpatialJacobian F.vol (F.spatialD t)) :
    (F.H3 0 →
      ((F.flow.Nu : EReal) ≤ F.p.ceilingB F.flow.η ∧ F.p.ceilingB F.flow.η < ⊤) ∧
      (F.p.Ra = 0 → F.p.kinetic = 0 → F.flow.Nu ≤ 1 / (1 - F.flow.η) ^ 2) ∧
      (F.p.Λ = 0 → F.flow.Nu ≤ F.p.darcyRoot F.flow.η ∧
        F.p.darcyRoot F.flow.η ≤ F.p.darcyAffine F.flow.η) ∧
      (F.flow.Nu : EReal) ≤ F.p.ceilingA F.flow.η ∧
      (F.flow.Nu : EReal) ≤ min (F.p.ceilingA F.flow.η) (F.p.ceilingB F.flow.η) ∧
      (0 < F.p.Λ → F.flow.Nu ≤ F.p.brinkman F.flow.η)) ∧
    (F.H3 1 → F.p.K₀ = 0 → F.flow.topMoment < 1 →
      F.flow.Nu ≤ 1 / (1 - F.flow.topMoment)) := by
  exact ⟨fun W => (FoamLink.thm_darcy F T (Slab.gaussGreen_smooth W div) (density F velocity)).1 W,
    fun W => (FoamLink.thm_darcy F T (Slab.gaussGreen_smooth W div) (density F velocity)).2 W⟩

end Melting.SobolevFlow
end
