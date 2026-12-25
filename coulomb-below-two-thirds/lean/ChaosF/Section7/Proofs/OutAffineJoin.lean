module

public import ChaosF.Section7.Proofs.OutAffineSystem
public import ChaosF.Section7.Proofs.OutAffineLow

/-! # Joining the low and high parts of an affine cover -/

@[expose] public section

namespace ChaosF.Proofs

open Set S7

/-- The low region contributes at most one segment and each high interval
contributes its given cover. -/
theorem out_affine_join (x v : ℝ → Pos) {a b D d B A R T : ℝ} (f : ℝ → ℝ)
    (hB : 0 ≤ B) (hD : 6 * D ≤ R) (hd : d ≤ R) (hT : 1 + A * B ≤ T)
    (hlo : ∃ S : Finset Seg, S.card ≤ 1 ∧
      (∀ t ∈ Icc a b, f t ≤ D → ∃ σ ∈ S, σ.Near (6 * D) t (x t)) ∧
      ∀ σ ∈ S, σ.lo ∈ Icc a b ∧ σ.hi ∈ Icc a b ∧ ∃ t ∈ Icc a b, ‖σ.v‖ ≤ ‖v t‖)
    (I : Finset (ℝ × ℝ)) (hi : (I.card : ℝ) ≤ A)
    (hcov : ∀ t ∈ Icc a b, D ≤ f t → ∃ z ∈ I, t ∈ Icc z.1 z.2)
    (hp : ∀ z ∈ I, a ≤ z.1 ∧ z.2 ≤ b ∧ out_affine_Cover x v z.1 z.2 d B) :
    out_affine_Cover x v a b R T := by
  classical
  obtain ⟨L, hL, hLcov, hLloc⟩ := hlo
  have hp' (z : ℝ × ℝ) (hz : z ∈ I) :
      ∃ S : Finset Seg, (S.card : ℝ) ≤ B ∧
        (∀ t ∈ Icc z.1 z.2, ∃ σ ∈ S, σ.Near d t (x t)) ∧
        ∀ σ ∈ S, σ.lo ∈ Icc z.1 z.2 ∧ σ.hi ∈ Icc z.1 z.2 ∧
          ∃ t ∈ Icc z.1 z.2, ‖σ.v‖ ≤ ‖v t‖ :=
    (hp z hz).2.2
  choose! W hW hWcov hWloc using hp'
  let U := I.biUnion W
  have hUcard : (U.card : ℝ) ≤ (I.card : ℝ) * B := by
    calc
      _ ≤ ∑ z ∈ I, ((W z).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le (s := I) (t := W))
      _ ≤ ∑ _z ∈ I, B := Finset.sum_le_sum fun z hz => hW z hz
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  refine ⟨L ∪ U, ?_, ?_, ?_⟩
  · calc
      _ ≤ (L.card : ℝ) + (U.card : ℝ) := by exact_mod_cast Finset.card_union_le L U
      _ ≤ 1 + A * B := add_le_add (by exact_mod_cast hL)
        (hUcard.trans (mul_le_mul_of_nonneg_right hi hB))
      _ ≤ _ := hT
  · intro t ht
    rcases le_total (f t) D with htD | hDt
    · obtain ⟨σ, hσ, hn⟩ := hLcov t ht htD
      exact ⟨σ, Finset.mem_union.mpr (Or.inl hσ), hn.1, hn.2.trans hD⟩
    · obtain ⟨z, hz, htz⟩ := hcov t ht hDt
      obtain ⟨σ, hσ, hn⟩ := hWcov z hz t htz
      exact ⟨σ, Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨z, hz, hσ⟩)),
        hn.1, hn.2.trans hd⟩
  · intro σ hσ
    rcases Finset.mem_union.mp hσ with hσ | hσ
    · exact hLloc σ hσ
    · obtain ⟨z, hz, hσz⟩ := Finset.mem_biUnion.mp hσ
      obtain ⟨hza, hzb, _⟩ := hp z hz
      have hsub : Icc z.1 z.2 ⊆ Icc a b := Icc_subset_Icc hza hzb
      obtain ⟨hl, hr, t, ht, hvt⟩ := hWloc z hz σ hσz
      exact ⟨hsub hl, hsub hr, t, hsub ht, hvt⟩

end ChaosF.Proofs
