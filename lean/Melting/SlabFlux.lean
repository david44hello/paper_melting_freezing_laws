-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.FoamLink
public import Melting.Connections

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ContDiff

namespace Melting.FoamLink.Slab

/-- Smooth vertical tests of the no-flux divergence equation give zero horizontal
flux at almost every height. The exceptional times may depend on the test. -/
theorem gaussGreen_smooth {X : Type*} [MeasurableSpace X] {F : Slab X} {wall : ℝ}
    (W : F.H3 wall)
    (div : ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v → ∀ᵐ t ∂segment F.T,
      (∫ x, F.w (t,x) * deriv v x.2 ∂F.vol) = 0) : F.GaussGreen := by
  -- The slice argument uses only T, H, the horizontal measure and the vertical velocity.
  let p : Convection.Params :=
    { ρ := F.p.ρ, cp := F.p.cp, L := F.p.L, k := F.p.k, μ := F.p.μ
      A := F.p.A, H := F.p.H, D := F.p.Δ, T := F.T, b := F.p.gb, K := F.p.K₀
      ρpos := F.p.ρ_pos, cppos := F.p.cp_pos, Lpos := F.p.L_pos
      kpos := F.p.k_pos, μpos := F.p.μ_pos, Apos := F.p.A_pos
      Hpos := F.p.H_pos, Dpos := F.p.Δ_pos, Tpos := W.T_pos
      bnn := F.p.gb_nn, Knn := F.p.K₀_nn }
  let U : Convection.Flow X :=
    { area := F.area, finite := F.finite
      θ := F.θ, χ := 0, u := F.w, speed := F.speed
      θgrad := F.gradθ, ugrad := 0, θz := F.θz, uz := 0 }
  have hw : Integrable F.w (F.cyl F.T) := W.w_L2.integrable (by norm_num)
  simp only [GaussGreen, cyl, vol, segment_eq] at hw div ⊢
  exact Connections.gaussGreen_of_smooth (p := p) (F := U) hw div

end Melting.FoamLink.Slab
