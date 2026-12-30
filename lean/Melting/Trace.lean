-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Melting.Definitions
public import Melting.WeakTrace
public import Melting.TraceSpace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Melting.Trace
open TraceSpace

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [IsFiniteMeasure μ] in
theorem unique {T : ℝ} (hT : 0 < T) {i : H μ →L[ℝ] E} (hi : Function.Injective i)
    {raw h k : ℝ → H μ} (hh : Rep T i raw h) (hk : Rep T i raw k) :
    EqOn h k (Icc 0 T) := by
  let s := {t | t ∈ Icc 0 T ∧ i (h t) = i (k t)}
  have hs : IsClosed s := by
    have hcont : ContinuousOn (fun t => i (h t) - i (k t)) (Icc 0 T) := hh.2.1.sub hk.2.1
    have hset : s = Icc (0:ℝ) T ∩ (fun t => i (h t) - i (k t)) ⁻¹' {(0:E)} := by
      ext t
      simp [s,sub_eq_zero]
    rw [hset]
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have he : ∀ᵐ t : ℝ, t ∈ Ioo 0 T → t ∈ s := by
    filter_upwards [hh.1,hk.1] with t ht ht' hm
    exact ⟨Ioo_subset_Icc_self hm,congrArg i ((ht hm).trans (ht' hm).symm)⟩
  have hsub : Ioo 0 T ⊆ s := by
    intro t ht
    by_contra hn
    have hpos := (isOpen_Ioo.inter hs.isOpen_compl).measure_pos volume ⟨t,ht,hn⟩
    apply hpos.ne'
    refine measure_mono_null ?_ (ae_iff.mp he)
    intro y hy
    change ¬ (y ∈ Ioo 0 T → y ∈ s)
    exact fun hgood => hy.2 (hgood hy.1)
  have hcl := closure_minimal hsub hs
  rw [closure_Ioo hT.ne] at hcl
  exact fun _ ht => hi (hcl ht).2

/-- The existence premise is the output of the Sobolev time embedding
and the weak-continuity lemma of Lions–Magenes and Temam. -/
theorem canonical {T : ℝ} (hT : 0 < T) (i : H μ →L[ℝ] E) (hi : Function.Injective i)
    (raw : ℝ → H μ) (temam : ∃ h, Rep T i raw h) :
    ∃ h, Rep T i raw h ∧ (∀ k, Rep T i raw k → EqOn h k (Icc 0 T)) ∧
      (∀ a b : H μ, (∀ᵐ t : ℝ, t ∈ Ioo 0 T →
        sectionLE a (raw t) ∧ sectionLE (raw t) b) →
        ∀ t ∈ Icc 0 T, sectionLE a (h t) ∧ sectionLE (h t) b) ∧
      (∀ g : H μ, IsClosed {t | t ∈ Icc 0 T ∧ sectionLE g (h t)}) ∧
      (∀ g : H μ, ¬ sectionLE g (h 0) → (∃ t ∈ Icc 0 T, sectionLE g (h t)) →
        ∃ m, 0 < m ∧ IsLeast {t | t ∈ Icc 0 T ∧ sectionLE g (h t)} m) := by
  obtain ⟨h, hh⟩ := temam
  obtain ⟨hc,hb,hm⟩ := WeakTrace.trace hT (pairing μ) h (fun w => hh.2.2 w.val)
  have eq : WeakTrace.above (pairing μ) = sectionLE (μ := μ) := by
    funext u v
    exact propext (dual_order μ u v)
  rw [eq] at hc hb hm
  refine ⟨h,hh,fun _ hk => unique hT hi hh hk,?_,hc,hm⟩
  intro a b he
  apply hb
  filter_upwards [he,hh.1] with t ht hrt ht'
  rw [hrt ht']
  exact ht ht'

end Melting.Trace
