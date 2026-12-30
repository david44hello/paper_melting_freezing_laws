-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Fiber

private lemma exists_good_point {s : Set ℝ} (hs : IsOpen s) (hne : s.Nonempty)
    {p : ℝ → Prop} (hp : ∀ᵐ x : ℝ, p x) : ∃ x ∈ s, p x := by
  by_contra hn
  have hsub : s ⊆ {x | ¬ p x} := by
    intro x hx hpx
    exact hn ⟨x, hx, hpx⟩
  have hz : volume s = 0 := measure_mono_null hsub (ae_iff.mp hp)
  exact (hs.measure_pos volume hne).ne' hz

private lemma continuous_zero_of_ae {s : Set ℝ} (hs : IsOpen s)
    {f : ℝ → ℝ} (hf : ContinuousOn f s)
    (hae : ∀ᵐ x : ℝ, x ∈ s → f x = 0) :
    ∀ x ∈ s, f x = 0 := by
  intro x hx
  by_contra h
  have hcx : ContinuousAt f x := hf.continuousAt (hs.mem_nhds hx)
  have hm : ({0} : Set ℝ)ᶜ ∈ 𝓝 (f x) :=
    isClosed_singleton.isOpen_compl.mem_nhds h
  have hpre : f ⁻¹' ({0} : Set ℝ)ᶜ ∈ 𝓝 x := hcx hm
  obtain ⟨v, hv, hvo, hxv⟩ :=
    mem_nhds_iff.mp (inter_mem (hs.mem_nhds hx) hpre)
  obtain ⟨z, hz, hgood⟩ := exists_good_point hvo ⟨x, hxv⟩ hae
  have hnz : f z ≠ 0 := (hv hz).2
  exact hnz (hgood (hv hz).1)

theorem no_binary_fiber {d c b : ℝ} (hd : 1 < d) (hb : 0 < b) (hc : b ≤ c)
    (u y : ℝ → ℝ) (hy : ContinuousOn y (Ioo 0 b))
    (hu : ∀ᵐ t : ℝ, t ∈ Ioo 0 b →
      (u t = 0 ∨ u t = 1) ∧ HasDerivAt y (u t-1) t ∧
      y t = (1+d*u t)*((c-t)/d)) : False := by
  have hd0 : 0 < d := by linarith
  let g : ℝ → ℝ := fun x => (c - x) / d
  let F : ℝ → ℝ := fun x => (y x - g x) * (y x - (1 + d) * g x)
  have hg : Continuous g := by
    unfold g
    fun_prop
  have hkg : Continuous (fun x => (1 + d) * g x) :=
    continuous_const.mul hg
  have hF : ContinuousOn F (Ioo 0 b) :=
    (hy.sub hg.continuousOn).mul (hy.sub hkg.continuousOn)
  have hae : ∀ᵐ x : ℝ, x ∈ Ioo 0 b → F x = 0 := by
    filter_upwards [hu] with x hx
    intro hxI
    obtain ⟨hux, _, hex⟩ := hx hxI
    change y x = (1 + d * u x) * g x at hex
    change (y x - g x) * (y x - (1 + d) * g x) = 0
    rcases hux with hux | hux <;> rw [hex, hux] <;> ring
  have hvan : ∀ x ∈ Ioo 0 b, F x = 0 :=
    continuous_zero_of_ae isOpen_Ioo hF hae
  have hne : (Ioo (0 : ℝ) b).Nonempty := by
    obtain ⟨z, hz, hzb⟩ := exists_between hb
    exact ⟨z, hz, hzb⟩
  obtain ⟨t, ht, hgood⟩ := exists_good_point isOpen_Ioo hne hu
  obtain ⟨hut, hyt, he⟩ := hgood ht
  change y t = (1 + d * u t) * g t at he
  have hgt : 0 < g t :=
    div_pos (sub_pos.mpr (lt_of_lt_of_le ht.2 hc)) hd0
  have hsep : g t < (1 + d) * g t := by
    nlinarith [mul_pos hd0 hgt]
  have hgd : HasDerivAt g (-1 / d) t := by
    have h := ((hasDerivAt_const t c).sub (hasDerivAt_id' t)).div_const d
    simp only [Pi.sub_apply, zero_sub] at h
    exact h
  have hfd := (hyt.sub hgd).mul (hyt.sub (hgd.const_mul (1 + d)))
  have hlocal : F =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    exact hvan x hx
  have hzero : HasDerivAt F 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hlocal
  have hder := hfd.unique hzero
  rcases hut with hut | hut
  · have he0 : y t = g t := by simpa [hut] using he
    have hsl : -1 < -1 / d := (lt_div_iff₀ hd0).2 (by linarith)
    simp only [Pi.sub_apply, hut, he0, sub_self, zero_mul, add_zero] at hder
    rcases mul_eq_zero.mp hder with h | h <;> linarith only [h, hsl, hsep]
  · have he1 : y t = (1 + d) * g t := by simpa [hut] using he
    have hsl : (1 + d) * (-1 / d) < 0 :=
      mul_neg_of_pos_of_neg (by linarith)
        (div_neg_of_neg_of_pos (by norm_num) hd0)
    simp only [Pi.sub_apply, hut, he1, sub_self, mul_zero, zero_add] at hder
    rcases mul_eq_zero.mp hder with h | h <;> linarith only [h, hsl, hsep]

end Melting.Fiber
