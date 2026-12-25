module

public import ChaosF.Section9.Proofs.LngCTargetAtt

/-! # Impulse bounds at a prior attainment time -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set

theorem lngC_target_prior {N : ℕ} (hN : 2 ≤ N) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    {D : Block N} (hD : Physical D T pad f) {H : Entries N} (hh : IsHistory D H)
    {i : Fin N} {x v : ℝ} (hv : v ∈ Icc 0 D.tf) (he : v ≤ entry D H i)
    (ha : att D H (sc x N) i < v) :
    att D H (sc x N) i ∈ Icc 0 (min v (entry D H i)) ∧
      tot D H (att D H (sc x N) i) i = sc x N := by
  let S := {D.tf + 1} ∪ {u | u ∈ Icc 0 D.tf ∧ sc x N ≤ tot D H u i}
  have hne : S.Nonempty := ⟨D.tf + 1, Or.inl rfl⟩
  have hex : ∃ u ∈ S, u < v := by
    by_contra! hnone
    exact ha.not_ge (le_csInf hne hnone)
  obtain ⟨u, hu, huv⟩ := hex
  have hnot : u ∉ ({D.tf + 1} : Set ℝ) := by
    intro heq
    rw [mem_singleton_iff.mp heq] at huv
    linarith only [huv, hv.2]
  obtain ⟨huI, hhit⟩ := hu.resolve_left hnot
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨hau, heq⟩ :=
    lngC_target_att hN hD hh huI (Real.rpow_pos_of_pos hn x) i hhit
  exact ⟨⟨hau.1, hau.2.trans (min_le_min huv.le le_rfl)⟩, heq⟩

theorem lngC_target_prior_reg {N : ℕ} {D : Block N} {H : Entries N} {i : Fin N}
    {x c₁ c₂ : ℝ} (hc₁ : sc (-c₁) N ≤ 1 / 8) (hc₂ : sc (-c₂) N ≤ 1 / 8)
    (ha : att D H (sc x N) i ≤ D.tf)
    (h₁ : partI D H (stopD D H) (sc (xVp x) N / logScale N) (min D.tf (att D H (sc x N) i)) i ≤
      sc (-c₁) N * sc x N)
    (h₂ : partI D H (fun _ => D.tf + 1) (sc (xVp x) N / logScale N) (att D H (sc x N) i) i -
        partI D H (stopD D H) (sc (xVp x) N / logScale N) (att D H (sc x N) i) i ≤
      sc (-c₂) N * sc x N) :
    partI D H (fun _ => D.tf + 1) (sc (xVp x) N / logScale N) (att D H (sc x N) i) i ≤ sc x N / 4 := by
  rw [min_eq_right ha] at h₁
  have hx : 0 ≤ sc x N := Real.rpow_nonneg (Nat.cast_nonneg N) x
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_right hc₁ hx, mul_le_mul_of_nonneg_right hc₂ hx]

end ChaosF.Proofs
