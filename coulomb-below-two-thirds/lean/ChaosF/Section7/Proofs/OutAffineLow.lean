module

public import ChaosF.Section7.Proofs.OutAffineSegment
public import Mathlib.Analysis.Convex.Jensen

/-! # One chord for the low sublevel region -/

@[expose] public section

namespace ChaosF.Proofs

open Set S7

/-- The low sublevel region of a convex control function is an interval. A
free-flight approximation on that region can be replaced by its endpoint chord. -/
theorem out_affine_low (x v : ℝ → Pos) {a b D : ℝ} (hab : a ≤ b) (hD : 0 ≤ D)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt x (v t) (Icc a b) t)
    (hv : ContinuousOn v (Icc a b)) (y w : Pos)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Icc a b)) (hc : ConvexOn ℝ (Icc a b) f)
    (h : ∀ t ∈ Icc a b, f t ≤ D → ‖x t - (y + (t - a) • w)‖ ≤ 3 * D) :
    ∃ S : Finset Seg, S.card ≤ 1 ∧
      (∀ t ∈ Icc a b, f t ≤ D → ∃ σ ∈ S, σ.Near (6 * D) t (x t)) ∧
      ∀ σ ∈ S, σ.lo ∈ Icc a b ∧ σ.hi ∈ Icc a b ∧ ∃ t ∈ Icc a b, ‖σ.v‖ ≤ ‖v t‖ := by
  classical
  let K := Icc a b ∩ f ⁻¹' Iic D
  by_cases hK : K.Nonempty
  · have hcompact : IsCompact K := isCompact_Icc.of_isClosed_subset
      (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
    let l := sInf K
    let r := sSup K
    have hl := hcompact.isLeast_sInf hK
    have hr := hcompact.isGreatest_sSup hK
    have hlI : l ∈ Icc a b := hl.1.1
    have hrI : r ∈ Icc a b := hr.1.1
    have hlD : f l ≤ D := hl.1.2
    have hrD : f r ≤ D := hr.1.2
    have hlr : l ≤ r := hl.2 hr.1
    have hsub : Icc l r ⊆ Icc a b := Icc_subset_Icc hlI.1 hrI.2
    have hlow (t : ℝ) (ht : t ∈ Icc l r) : f t ≤ D :=
      (hc.le_max_of_mem_Icc hlI hrI ht).trans (max_le hlD hrD)
    have hap (t : ℝ) (ht : t ∈ Icc l r) :
        ‖x t - ((y + (l - a) • w) + (t - l) • w)‖ ≤ 3 * D := by
      rw [add_assoc, ← add_smul, show (l - a) + (t - l) = t - a by ring]
      exact h t (hsub ht) (hlow t ht)
    obtain ⟨σ, hσl, hσr, hσ, t₀, ht₀, hspeed⟩ :=
      out_affine_segment x v l r (3 * D) hlr (by positivity)
        (fun t ht => (hd t (hsub ht)).mono hsub) (hv.mono hsub) (y + (l - a) • w) w hap
    refine ⟨{σ}, by simp, ?_, ?_⟩
    · intro t ht htD
      have htK : t ∈ K := ⟨ht, htD⟩
      have hn := hσ t ⟨hl.2 htK, hr.2 htK⟩
      rw [show 2 * (3 * D) = 6 * D by ring] at hn
      exact ⟨σ, Finset.mem_singleton_self _, hn⟩
    · intro σ' hσ'
      obtain rfl := Finset.mem_singleton.mp hσ'
      exact ⟨hσl.symm ▸ hlI, hσr.symm ▸ hrI, t₀, hsub ht₀, hspeed⟩
  · refine ⟨∅, by simp, ?_, by simp⟩
    intro t ht htD
    exact (hK ⟨t, ht, htD⟩).elim

end ChaosF.Proofs
