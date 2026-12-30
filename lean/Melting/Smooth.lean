-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Smooth

def paste (p : ℝ) (l r : ℝ → ℝ) (x : ℝ) := if x < p then l x else r x

private lemma paste_left (l r : ℝ → ℝ) {p x : ℝ} (h : x < p) :
    paste p l r =ᶠ[𝓝 x] l := by
  filter_upwards [Iio_mem_nhds h] with y hy
  exact ite_eq_left (mem_Iio.mp hy)

private lemma paste_right (l r : ℝ → ℝ) {p x : ℝ} (h : p < x) :
    paste p l r =ᶠ[𝓝 x] r := by
  filter_upwards [Ioi_mem_nhds h] with y hy
  exact ite_eq_right (not_lt.mpr (mem_Ioi.mp hy).le)

private lemma tendsto_paste {p a : ℝ} {l r : ℝ → ℝ} {F : Filter ℝ}
    (hl : Tendsto l F (𝓝 a)) (hr : Tendsto r F (𝓝 a)) :
    Tendsto (paste p l r) F (𝓝 a) := by
  intro s hs
  have hls : l ⁻¹' s ∈ F := hl hs
  have hrs : r ⁻¹' s ∈ F := hr hs
  change (paste p l r) ⁻¹' s ∈ F
  refine mem_of_superset (inter_mem hls hrs) ?_
  intro x hx
  change paste p l r x ∈ s
  unfold paste
  split
  · exact hx.1
  · exact hx.2

private lemma hasDerivAt_paste {p a : ℝ} {l r : ℝ → ℝ}
    (hl : HasDerivAt l a p) (hr : HasDerivAt r a p)
    (h0 : l p = r p) :
    HasDerivAt (paste p l r) a p := by
  have hs : slope (paste p l r) p =
      paste p (slope l p) (slope r p) := by
    funext x
    by_cases hx : x < p <;> simp [slope, paste, hx, h0]
  rw [hasDerivAt_iff_tendsto_slope, hs]
  exact tendsto_paste (hasDerivAt_iff_tendsto_slope.mp hl)
    (hasDerivAt_iff_tendsto_slope.mp hr)

private lemma differentiableAt_paste_ne {p x : ℝ} {l r : ℝ → ℝ}
    (hx : x ≠ p) (hl : DifferentiableAt ℝ l x)
    (hr : DifferentiableAt ℝ r x) :
    DifferentiableAt ℝ (paste p l r) x := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact (hl.hasDerivAt.congr_of_eventuallyEq
      (paste_left l r h)).differentiableAt
  · exact (hr.hasDerivAt.congr_of_eventuallyEq
      (paste_right l r h)).differentiableAt

private lemma paste_step {p : ℝ} {l r : ℝ → ℝ}
    (hl : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ l x)
    (hr : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ r x)
    (h0 : l p = r p) (h1 : deriv l p = deriv r p) :
    (∀ᶠ x in 𝓝 p, DifferentiableAt ℝ (paste p l r) x) ∧
    deriv (paste p l r) = paste p (deriv l) (deriv r) := by
  have hdl : HasDerivAt l (deriv r p) p := by
    rw [← h1]
    exact hl.self_of_nhds.hasDerivAt
  have hd := hasDerivAt_paste hdl hr.self_of_nhds.hasDerivAt h0
  constructor
  · filter_upwards [hl, hr] with x hxl hxr
    by_cases hx : x = p
    · subst x
      exact hd.differentiableAt
    · exact differentiableAt_paste_ne hx hxl hxr
  · funext x
    rcases lt_trichotomy x p with hx | hx | hx
    · rw [(paste_left l r hx).deriv_eq]
      simp [paste, hx]
    · subst x
      rw [hd.deriv]
      simp [paste]
    · rw [(paste_right l r hx).deriv_eq]
      simp [paste, not_lt.mpr hx.le]

private lemma contDiffAt_zero_paste {p : ℝ} {l r : ℝ → ℝ}
    (hl : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ l x)
    (hr : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ r x)
    (h0 : l p = r p) :
    ContDiffAt ℝ 0 (paste p l r) p := by
  have hc : ∀ᶠ x in 𝓝 p, ContinuousAt (paste p l r) x := by
    filter_upwards [hl, hr] with x hxl hxr
    by_cases hx : x = p
    · subst x
      have ht : Tendsto l (𝓝 p) (𝓝 (r p)) := by
        rw [← h0]
        exact hxl.continuousAt
      change Tendsto (paste p l r) (𝓝 p) (𝓝 (paste p l r p))
      rw [show paste p l r p = r p by simp [paste]]
      exact tendsto_paste ht hxr.continuousAt
    · exact (differentiableAt_paste_ne hx hxl hxr).continuousAt
  have hcd : ContDiffOn ℝ 0 (paste p l r)
      {x | ContinuousAt (paste p l r) x} := by
    apply contDiffOn_zero.mpr
    intro x hx
    exact ContinuousAt.continuousWithinAt hx
  exact hcd.contDiffAt hc

private lemma contDiffAt_fderiv_iff_deriv (n : ℕ) {f : ℝ → ℝ} {p : ℝ} :
    ContDiffAt ℝ n (fderiv ℝ f) p ↔ ContDiffAt ℝ n (deriv f) p := by
  constructor
  · intro h
    change ContDiffAt ℝ n (fun y => fderiv ℝ f y 1) p
    exact h.clm_apply (show ContDiffAt ℝ n (fun _ : ℝ => (1 : ℝ)) p
      from contDiffAt_const)
  · intro h
    have he : fderiv ℝ f = fun y => deriv f y • (1 : ℝ →L[ℝ] ℝ) := by
      funext y
      apply ContinuousLinearMap.ext
      intro z
      change fderiv ℝ f y z = fderiv ℝ f y 1 * z
      rw [mul_comm]
      simpa only [smul_eq_mul, mul_one] using
        (map_smul (fderiv ℝ f y) z (1 : ℝ))
    rw [he]
    exact h.smul (show ContDiffAt ℝ n
      (fun _ : ℝ => (1 : ℝ →L[ℝ] ℝ)) p from contDiffAt_const)

private lemma contDiffAt_step (n : ℕ) {f : ℝ → ℝ} {p : ℝ} :
    ContDiffAt ℝ (↑n + 1) f p ↔
    (∀ᶠ x in 𝓝 p, DifferentiableAt ℝ f x) ∧
    ContDiffAt ℝ n (deriv f) p := by
  rw [← contDiffAt_fderiv_iff_deriv n]
  constructor
  · intro h
    refine ⟨?_, h.fderiv_right le_rfl⟩
    obtain ⟨_, ⟨s, hs, hg⟩, _⟩ := (contDiffAt_succ_iff_hasFDerivAt (n := n)).mp h
    filter_upwards [hs] with x hx
    exact (hg x hx).differentiableAt
  · rintro ⟨hd, hc⟩
    apply (contDiffAt_succ_iff_hasFDerivAt (n := n)).mpr
    refine ⟨fderiv ℝ f, ⟨{x | DifferentiableAt ℝ f x}, hd, ?_⟩, hc⟩
    exact fun _ hx => DifferentiableAt.hasFDerivAt hx

theorem c2 {p : ℝ} {l r : ℝ → ℝ}
    (hl : ContDiffAt ℝ 3 l p) (hr : ContDiffAt ℝ 3 r p)
    (h0 : l p = r p) (h1 : deriv l p = deriv r p)
    (h2 : deriv (deriv l) p = deriv (deriv r) p) :
    ContDiffAt ℝ 2 (paste p l r) p ∧ deriv (paste p l r) p = deriv r p ∧
    deriv (deriv (paste p l r)) p = deriv (deriv r) p ∧
    HasDerivWithinAt (deriv (deriv (paste p l r))) (deriv (deriv (deriv l)) p) (Iic p) p ∧
    HasDerivWithinAt (deriv (deriv (paste p l r))) (deriv (deriv (deriv r)) p) (Ici p) p := by
  obtain ⟨dl, cl1⟩ := (contDiffAt_step 2).mp hl
  obtain ⟨dr, cr1⟩ := (contDiffAt_step 2).mp hr
  obtain ⟨dl1, cl2⟩ := (contDiffAt_step 1).mp cl1
  obtain ⟨dr1, cr2⟩ := (contDiffAt_step 1).mp cr1
  obtain ⟨dl2, _⟩ := (contDiffAt_step 0).mp cl2
  obtain ⟨dr2, _⟩ := (contDiffAt_step 0).mp cr2
  obtain ⟨df, e0⟩ := paste_step dl dr h0 h1
  obtain ⟨df1, e1⟩ := paste_step dl1 dr1 h1 h2
  have hc : ContDiffAt ℝ 2 (paste p l r) p := by
    apply (contDiffAt_step 1).mpr
    refine ⟨df, ?_⟩
    rw [e0]
    apply (contDiffAt_step 0).mpr
    refine ⟨df1, ?_⟩
    rw [e1]
    exact contDiffAt_zero_paste dl2 dr2 h2
  refine ⟨hc, ?_, ?_, ?_, ?_⟩
  · rw [e0]
    simp [paste]
  · rw [e0, e1]
    simp [paste]
  · rw [e0, e1]
    refine dl2.self_of_nhds.hasDerivAt.hasDerivWithinAt.congr ?_ ?_
    · intro x hx
      rcases lt_or_eq_of_le (mem_Iic.mp hx) with h | h
      · exact ite_eq_left h
      · subst x
        simp [paste, h2]
    · simp [paste, h2]
  · rw [e0, e1]
    refine dr2.self_of_nhds.hasDerivAt.hasDerivWithinAt.congr ?_ ?_
    · intro x hx
      exact ite_eq_right (not_lt.mpr (mem_Ici.mp hx))
    · simp [paste]

end Melting.Smooth
