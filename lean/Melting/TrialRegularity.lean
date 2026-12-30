-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions
public import Melting.TrialBase

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal
namespace Melting.Trial

variable {d V : ℝ} {a b : ℝ → ℝ}

/-- An AC continuation of the profile from the region of nonzero tail
suffices. In particular it may be constant beyond a metal-cap jump. -/
theorem Profile.of_extension (hd : 0 < d) (ha : Measurable a)
    (hr : ∀ z ∈ Icc (0:ℝ) 1, a z ∈ Icc (0:ℝ) 1)
    (hreg : ∀ᵐ z ∂axis, DifferentiableAt ℝ a z ∧ |deriv a z| ≤ V)
    (hb : AbsolutelyContinuousOnInterval b 0 1) (hpos : ∀ z ∈ Icc (0:ℝ) 1, 0 ≤ b z)
    (he : ∀ z ∈ Icc (0:ℝ) 1, tail a z ≠ 0 → a z = b z) :
    Profile d a V := by
  refine ⟨hd, ha, hr, hreg, ?_⟩
  have hinv : LipschitzOnWith 1 (fun t : ℝ ↦ t⁻¹) (Ici 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have hx' : 0 < x := zero_lt_one.trans_le hx
    have hy' : 0 < y := zero_lt_one.trans_le hy
    rw [dist_inv_inv₀ hx'.ne' hy'.ne', Real.norm_of_nonneg hx'.le,
      Real.norm_of_nonneg hy'.le, NNReal.coe_one, one_mul]
    exact div_le_self dist_nonneg (one_le_mul_of_one_le_of_one_le hx hy)
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ (1:ℝ)) 0 1 :=
    (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
  have hmap : MapsTo (fun z ↦ 1 + d * b z) (uIcc (0:ℝ) 1) (Ici 1) := by
    rw [uIcc_of_le zero_le_one]
    exact fun z hz ↦ le_add_of_nonneg_right (mul_nonneg hd.le (hpos z hz))
  have hi := hinv.comp_absolutelyContinuousOnInterval hmap (hc.add (hb.const_mul d))
  apply ((tail_ac_of_range ha hr).fun_mul hi).congr
  intro z hz
  rw [uIcc_of_le zero_le_one] at hz
  change tail a z * (1 + d * b z)⁻¹ = q d a z
  by_cases hz' : tail a z = 0
  · simp [q, hz']
  · rw [q, he z hz hz', div_eq_mul_inv]

theorem Profile.of_ac (hd : 0 < d) (ha : Measurable a)
    (hr : ∀ z ∈ Icc (0:ℝ) 1, a z ∈ Icc (0:ℝ) 1)
    (hac : AbsolutelyContinuousOnInterval a 0 1)
    (hv : ∀ᵐ z ∂axis, |deriv a z| ≤ V) : Profile d a V := by
  refine of_extension hd ha hr ?_ hac (fun z hz ↦ (hr z hz).1) (fun _ _ _ ↦ rfl)
  filter_upwards [axis_mem, ae_restrict_of_ae hac.ae_differentiableAt, hv] with z hz hd' hv'
  exact ⟨hd' (by simpa [uIcc_of_le zero_le_one] using hz), hv'⟩

private theorem ac_lipschitz {f : ℝ → ℝ} {C : ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 1) (hh : ∀ᵐ z ∂axis, |deriv f z| ≤ C) :
    LipschitzOnWith C.toNNReal f (Icc (0:ℝ) 1) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have hu : uIcc y x ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]
    exact uIcc_subset_Icc hy hx
  rw [Real.dist_eq, Real.dist_eq, ← (hf.mono hu).integral_deriv_eq_sub, ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hh] with t ht
  intro ht'
  rw [Real.norm_eq_abs]
  exact (ht ⟨lt_of_le_of_lt (le_min hy.1 hx.1) ht'.1,
    ht'.2.trans (max_le hy.2 hx.2)⟩).trans (Real.le_coe_toNNReal _)

theorem Profile.q_lipschitz (h : Profile d a V) :
    LipschitzOnWith (1+d*V).toNNReal (q d a) (Icc (0:ℝ) 1) :=
  ac_lipschitz h.ac h.q_bound

theorem Profile.tail_lipschitz (h : Profile d a V) :
    LipschitzOnWith 1 (tail a) (Icc (0:ℝ) 1) := by
  have hb : ∀ᵐ z ∂axis, |deriv (tail a) z| ≤ 1 := by
    filter_upwards [axis_mem, h.tail_deriv] with z hz ht
    rw [ht.deriv, abs_of_nonpos (sub_nonpos.mpr (h.range z hz).2), neg_sub]
    exact sub_le_self _ (h.range z hz).1
  simpa using ac_lipschitz h.tail_ac hb

/-- Joint Lipschitz regularity, including the interface and the cap.
The stream is the minimum of two Lipschitz expressions on the closed cell. -/
theorem Profile.stream_lipschitz (h : Profile d a V) :
    ∃ K : ℝ≥0, LipschitzOnWith K (stream d a) (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := by
  let S := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  have hconv : Convex ℝ S := (convex_Icc _ _).prod (convex_Icc _ _)
  have hcomp : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hz : MapsTo Prod.snd S (Icc (0:ℝ) 1) := fun _ hp ↦ hp.2
  have hq := h.q_lipschitz.comp LipschitzWith.prod_snd.lipschitzOnWith hz
  have ht := h.tail_lipschitz.comp LipschitzWith.prod_snd.lipschitzOnWith hz
  have hp := LipschitzWith.prod_fst.lipschitzOnWith.prodMk hq
  have hm : MapsTo (fun p : ℝ × ℝ ↦ (p.1, q d a p.2)) S S :=
    fun _ h' ↦ ⟨h'.1, h.q_range h'.2⟩
  have h₁ : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (1+d)*p.1*p.2) := by fun_prop
  have h₂ : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (p.1-1)*p.2) := by fun_prop
  obtain ⟨_, hL⟩ := h₁.contDiffOn.exists_lipschitzOnWith (by decide) hconv hcomp
  obtain ⟨_, hR⟩ := h₂.contDiffOn.exists_lipschitzOnWith (by decide) hconv hcomp
  have hi := lipschitzWith_min.comp_lipschitzOnWith
    ((hL.comp hp hm).prodMk ((hR.comp hp hm).add ht))
  have he : EqOn (stream d a)
      (fun p ↦ min ((1+d)*p.1*q d a p.2) ((p.1-1)*q d a p.2 + tail a p.2)) S := by
    intro p hs
    simp only [stream, ← h.balance hs.2]
    have hn := mul_nonneg (h.q_range hs.2).1 h.pos.le
    rw [mul_add, ← mul_assoc, mul_min_of_nonneg _ _ hn, ← min_add_add_left]
    congr 1 <;> ring
  have transfer {K : ℝ≥0} {f g : Field} (hg : LipschitzOnWith K g S) (heq : EqOn f g S) :
      LipschitzOnWith K f S := by
    intro x hx y hy
    rw [heq hx, heq hy]
    exact hg hx hy
  exact ⟨_, transfer hi he⟩

end Melting.Trial
