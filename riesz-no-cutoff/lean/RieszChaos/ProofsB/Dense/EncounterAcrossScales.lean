module

public import RieszChaos.ProofsB.InfoGram.EncounterRadii
public import RieszChaos.ProofsB.InfoGram.EncounterDisjoint

/-! # Sum the exact entry lower bounds across radii -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set

/-- Concrete finite-grid version of the across-scale Frobenius bound. -/
theorem dense_encounter_aggregate_cross {T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData 2 T f) (C : Finset Phase) (side : Phase→Bool) {m : ℕ}
    {t L c K u : ℝ} (ht : 0 < t) (hc : 0 ≤ c) (hK : 0 < K) {J : ℕ}
    (hJ : Real.log m/(4*Real.log 16) ≤ J)
    (hr : ∀ j < J, (16:ℝ)^j*(K/m) ∈ Icc (K/m) (u*t))
    (U : ℝ → Set (Phase × Phase))
    (hscale : ∀ r ∈ Icc (K/m) (u*t), c*L^2*t ≤
      ∑ q ∈ tbCountSet C (U r) m, (tbEntry D m t q.1 q.2)^2)
    (hGeom : ∀ r ∈ Icc (K/m) (u*t), ∀ p ∈ U r, ∃ σ ∈ Icc 0 t,
      ∀ q : Phase × Phase, dist p.1 q.1 ≤ 1/(m:ℝ) → dist p.2 q.2 ≤ 1/(m:ℝ) →
        (∀ s ∈ Icc 0 t, (r+|s-σ|)/4 ≤ ‖(D.Φ s 0 q.1).1-(D.Φ s 0 q.2).1‖) ∧
        ‖(D.Φ σ 0 q.1).1-(D.Φ σ 0 q.2).1‖ ≤ 2*r)
    (hCross : ∀ r ∈ Icc (K/m) (u*t), ∀ q ∈ tbCountSet C (U r) m, side q.1≠side q.2)
    (hm : 1 ≤ m) :
    c/(4*Real.log 16)*L^2*t*Real.log m ≤
      ∑ q ∈ (C ×ˢ C).filter (fun p => side p.1≠side p.2), (tbEntry D m t q.1 q.2)^2 := by
  classical
  let R (j : ℕ) : ℝ := (16:ℝ)^j*(K/m)
  let S (j : ℕ) := tbCountSet C (U (R j)) m
  let w (q : Phase × Phase) := (tbEntry D m t q.1 q.2)^2
  have hmR : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hK' : 0 < K/(m:ℝ) := by positivity
  have hDj {j k : ℕ} (hjk : j < k) (hk : k < J) : Disjoint (S j) (S k) := by
    have hmul : (16:ℝ)^(j+1) ≤ (16:ℝ)^k :=
      pow_le_pow_right₀ (by norm_num) hjk
    have hcmp : 16*R j ≤ R k := by
      have H := mul_le_mul_of_nonneg_right hmul hK'.le
      dsimp [R]
      rw [pow_succ] at H
      nlinarith
    have hp : 0 < R j := by dsimp [R]; positivity
    apply infoGram_encounter_disjoint D C (show 8*R j < R k by linarith)
    · intro p hp
      obtain ⟨σ,hσ,H⟩ := hGeom _ (hr j (hjk.trans hk)) p hp
      exact ⟨σ,hσ,fun q ha hb => (H q ha hb).2⟩
    · intro p hp
      obtain ⟨σ,hσ,H⟩ := hGeom _ (hr k hk) p hp
      exact ⟨σ,fun q ha hb => (H q ha hb).1⟩
  have hd : (↑(Finset.range J) : Set ℕ).PairwiseDisjoint S := by
    intro j hj k hk hjk
    have hj' := Finset.mem_range.mp (show j ∈ Finset.range J from hj)
    have hk' := Finset.mem_range.mp (show k ∈ Finset.range J from hk)
    rcases lt_or_gt_of_ne hjk with h | h
    · exact hDj h hk'
    · exact (hDj h hj').symm
  have hsub : (Finset.range J).biUnion S ⊆ (C ×ˢ C).filter (fun p => side p.1≠side p.2) := by
    intro q hq
    obtain ⟨j,hjr,hj⟩ := Finset.mem_biUnion.mp hq
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,
      hCross _ (hr j (Finset.mem_range.mp hjr)) _ hj⟩
  calc
    _ ≤ (J:ℝ)*(c*L^2*t) := by
      have h := mul_le_mul_of_nonneg_right hJ (show 0 ≤ c*L^2*t by positivity)
      convert h using 1 <;> ring
    _ ≤ ∑ j ∈ Finset.range J, ∑ q ∈ S j, w q := by
      simpa using Finset.sum_le_sum
        (fun j hj => hscale (R j) (hr j (Finset.mem_range.mp hj)))
    _ = ∑ q ∈ (Finset.range J).biUnion S, w q := (Finset.sum_biUnion hd).symm
    _ ≤ ∑ q ∈ (C ×ˢ C).filter (fun p => side p.1≠side p.2), w q := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => sq_nonneg _)

end RieszChaos.ProofsB
