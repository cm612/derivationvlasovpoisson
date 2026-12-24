module
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

/-! Real lemma: last time a continuous function is at level `β` before it drops below `α < β`. -/

@[expose] public section
namespace ThermalChaos.StopProofs
open Set Metric

theorem last_exit (f : ℝ → ℝ) {t β α : ℝ} (ht0 : 0 ≤ t) (hf : ContinuousOn f (Icc 0 t))
    (h0 : β ≤ f 0) (ht : f t ≤ α) (hαβ : α < β) :
    ∃ s₁ : ℝ, 0 ≤ s₁ ∧ s₁ ≤ t ∧ f s₁ = β ∧ ∀ u ∈ Icc s₁ t, f u ≤ β := by
  set S : Set ℝ := Icc 0 t ∩ f ⁻¹' Ici β with hS
  have hSc : IsClosed S := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have h0S : (0:ℝ) ∈ S := ⟨⟨le_refl 0, ht0⟩, h0⟩
  have hbdd : BddAbove S := ⟨t, fun u hu => hu.1.2⟩
  have hcpt : IsCompact S := IsCompact.of_isClosed_subset isCompact_Icc hSc (fun u hu => hu.1)
  have hmem : sSup S ∈ S := IsCompact.sSup_mem hcpt ⟨0, h0S⟩
  have hle : ∀ u ∈ S, u ≤ sSup S := fun u hu => le_csSup hbdd hu
  obtain ⟨⟨hs0, hst⟩, hβs⟩ := hmem
  have hβs' : β ≤ f (sSup S) := hβs
  have hlt : sSup S < t := by
    rcases lt_or_eq_of_le hst with h | h
    · exact h
    · exfalso
      have : β ≤ f t := by rw [← h]; exact hβs'
      linarith
  have hle_β : f (sSup S) ≤ β := by
    by_contra hc
    push Not at hc
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 (hf (sSup S) ⟨hs0, hst⟩)
      (f (sSup S) - β) (by linarith)
    set u := min (sSup S + δ / 2) t with hu
    have hu1 : sSup S < u := lt_min (by linarith) hlt
    have hu2 : u ≤ t := min_le_right _ _
    have hu0 : 0 ≤ u := by linarith
    have hu3 : u ∈ Icc 0 t := ⟨hu0, hu2⟩
    have hu4 : dist u (sSup S) < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      have := min_le_left (sSup S + δ / 2) t
      linarith
    have hb := hball hu3 hu4
    rw [Real.dist_eq] at hb
    have hfu : β < f u := by linarith [(abs_lt.1 hb).1]
    have huS : u ∈ S := ⟨⟨hu3.1, hu3.2⟩, hfu.le⟩
    linarith [hle u huS]
  have hgt : ∀ u, sSup S < u → u ≤ t → f u < β := by
    intro u h1 h2
    by_contra hc
    push Not at hc
    have hu : u ∈ S := ⟨⟨by linarith [hs0], h2⟩, hc⟩
    linarith [hle u hu]
  refine ⟨sSup S, hs0, hst, le_antisymm hle_β hβs', fun u hu => ?_⟩
  rcases eq_or_lt_of_le hu.1 with h | h
  · rw [← h]; exact hle_β
  · exact (hgt u h hu.2).le

theorem last_exit_strict (f : ℝ → ℝ) {t β : ℝ} (ht0 : 0 ≤ t) (hf : ContinuousOn f (Icc 0 t))
    (h0 : f 0 ≤ β) (ht : β < f t) :
    ∃ s₁, 0 ≤ s₁ ∧ s₁ < t ∧ f s₁ ≤ β ∧ ∀ u ∈ Ioc s₁ t, β < f u := by
  set S := Icc 0 t ∩ f ⁻¹' Iic β with hSdef
  have hcl : IsClosed S := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hcpt : IsCompact S := isCompact_Icc.of_isClosed_subset hcl inter_subset_left
  have hne : S.Nonempty := ⟨0, ⟨left_mem_Icc.2 ht0, h0⟩⟩
  have hmem : sSup S ∈ S := hcpt.sSup_mem hne
  have hle : ∀ u ∈ S, u ≤ sSup S := fun u hu => le_csSup hcpt.bddAbove hu
  obtain ⟨⟨hs₀, hst⟩, hfs⟩ := hmem
  have hfs' : f (sSup S) ≤ β := hfs
  have hlt : sSup S < t := by
    rcases eq_or_lt_of_le hst with h | h
    · exfalso
      rw [h] at hfs'
      exact absurd ht (not_lt.2 hfs')
    · exact h
  refine ⟨sSup S, hs₀, hlt, hfs', fun u hu => ?_⟩
  by_contra hcon
  push_neg at hcon
  have hu_mem : u ∈ S := ⟨⟨hs₀.trans hu.1.le, hu.2⟩, hcon⟩
  exact absurd (hle u hu_mem) (not_le.2 hu.1)

end ThermalChaos.StopProofs
