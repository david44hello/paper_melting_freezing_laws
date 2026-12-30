-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Diagram
public import Melting.Smooth
public import Melting.JetGlue
public import Melting.TransitionJet
public import Melting.Limits
public import Melting.Contrast

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Slice
open VolumeCost

open Profiles

theorem phase_transition {r : ℝ} (hr : 2 < r) :
    cut r (critical r) = 1 ∧ cap r (critical r) = 1 ∧
    ContDiffAt ℝ 2 (value r) (critical r) ∧
    deriv (value r) (critical r) = -(1/(r-1)) ∧
    deriv (deriv (value r)) (critical r) = 4/r ∧
    ∃ left right : ℝ,
      HasDerivWithinAt (deriv (deriv (value r))) left (Iic (critical r)) (critical r) ∧
      HasDerivWithinAt (deriv (deriv (value r))) right (Ici (critical r)) (critical r) ∧
      right - left = 16*(r-1)^3/(r^3*(r-2)) ∧ 0 < right-left := by
  let d := r-1
  have hd : 1 < d := by unfold d; linarith
  have hd0 : 0 < d := by linarith
  have hd' : d-1 = r-2 := by unfold d; ring
  have hd'' : d+1 = r := by unfold d; ring
  have he : critical r = JetGlue.p d := by
    unfold critical JetGlue.p
    rw [hd']
  have hp : 0 < JetGlue.p d := div_pos (by linarith) (by positivity)
  have hc : ∀ x, cut r x = JetGlue.b d x := by
    intro x
    unfold cut JetGlue.b
    rw [hd']
  obtain ⟨hz,hl,h1,h2,h3⟩ := JetGlue.transition hd
  obtain ⟨_,_,hval,_,hh1,_,hh2,_⟩ := TransitionJet.jets hd
  have hlh : JetGlue.L d (JetGlue.p d) = TransitionJet.high d (JetGlue.p d) := by
    unfold JetGlue.L
    rw [hz]
    exact hval
  have hhi : ContDiffAt ℝ 3 (TransitionJet.high d) (JetGlue.p d) := by
    unfold TransitionJet.high
    fun_prop
  obtain ⟨hsm,hg1,hg2,hleft,hright⟩ := Smooth.c2 hl hhi hlh
    (h1.trans hh1.symm) (h2.trans hh2.symm)
  have hv : value r =ᶠ[𝓝 (JetGlue.p d)]
      Smooth.paste (JetGlue.p d) (JetGlue.L d) (TransitionJet.high d) := by
    filter_upwards [lt_mem_nhds hp] with x hx
    simp only [value,not_le.mpr hr,hx.ne',or_self,ite_false,he,Smooth.paste,hc]
    unfold TransitionJet.high
    rw [hd'']
    rfl
  have hcap : cap r (critical r) = 1 := by
    have hr0 : 0 < r := by linarith
    have hr1 : 0 < r-1 := by linarith
    unfold cap critical
    field_simp
    ring
  refine ⟨by rw [hc,he,hz],hcap,?_⟩
  rw [he]
  refine ⟨hsm.congr_of_eventuallyEq hv, hv.deriv_eq.trans (hg1.trans hh1),
    hv.deriv.deriv_eq.trans (hg2.trans (hh2.trans (by rw [hd'']))),_,_,
    hleft.congr_of_eventuallyEq (hv.deriv.deriv.filter_mono nhdsWithin_le_nhds) hv.deriv.deriv.eq_of_nhds,
    hright.congr_of_eventuallyEq (hv.deriv.deriv.filter_mono nhdsWithin_le_nhds) hv.deriv.deriv.eq_of_nhds,?_⟩
  rw [TransitionJet.high_third,h3]
  have hdiff : -6*(4*d/(3*(d+1)^2)) - (4-12*d^2)/(d+1)^2/(JetGlue.p d*(d+1))
      = 16*(r-1)^3/(r^3*(r-2)) := by
    rw [← hd',← show d = r-1 from rfl,← hd'']
    unfold JetGlue.p
    have hdm : 0 < d-1 := by linarith
    field_simp
    ring
  rw [hdiff]
  have h0 : 0 < r-2 := by linarith
  have h' : 0 < r-1 := by linarith
  have hr0 : 0 < r := by linarith
  exact ⟨rfl,by positivity⟩

theorem contrast {f : ℝ} (hf : 0 < f) (hf' : f < 1/2) :
    Tendsto (fun r => cut r f) atTop (𝓝 1) ∧
    Tendsto (fun r => r * value r f) atTop (𝓝 ((3-4*f)/(12*f))) ∧
    ∀ t ∈ Ico (0:ℝ) 1, Tendsto (fun r => profile r f t) atTop
      (𝓝 (1/2 * (1-((1-2*f)/(1-2*f*t))^2))) := by
  have hev : ∀ᶠ r : ℝ in atTop, value r f = Limits.J r f ∧ profile r f = Limits.a r f := by
    have hden : 0 < 1-2*f := by linarith
    filter_upwards [eventually_gt_atTop (2:ℝ),eventually_gt_atTop ((2-2*f)/(1-2*f))] with r hr ht
    have hd : 0 < r-1 := by linarith
    have hc : f < critical r := by
      apply (lt_div_iff₀ (by positivity : 0 < 2*(r-1))).mpr
      linarith only [(div_lt_iff₀ hden).mp ht]
    simp only [value, profile, not_le.mpr hr,hf.ne',or_self,ite_false,ite_eq_left hc]
    have hsub : r-1-1 = r-2 := by ring
    constructor
    · unfold taperValue
      rw [hsub]
      rfl
    · funext t
      unfold tapered join Taper.metal
      rw [hsub,show cut r f+(r-1)*(1-cut r f) = r-1-(r-2)*cut r f by ring]
      rfl
  obtain ⟨hz,hj,ha⟩ := Limits.contrast_limit hf hf'
  refine ⟨hz,hj.congr' ?_,fun t ht => (ha t ht).congr' ?_⟩
  · filter_upwards [hev] with r h using congrArg (fun y => r*y) h.1.symm
  · filter_upwards [hev] with r h using congrFun h.2.symm t

end Melting.Slice
