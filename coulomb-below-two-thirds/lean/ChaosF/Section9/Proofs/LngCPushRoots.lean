module

public import ChaosF.Section9.Proofs.LngALocal

/-! Close the exceptional push labels under their groups and collect auxiliary velocities. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block)
open S9 Classical
open scoped BigOperators

/-- Small exceptional sets yield a small group cover and a small admissible velocity set. -/
theorem lngC_push_roots {N : ℕ} (hN : 2 ≤ N) (P : Pm) (hm : 2 ≤ P.m) (D : Block N)
    (hO : Closed D D.O) (hsize : ∀ i, i ∉ D.O → (grp D i).card ≤ P.m₀)
    (hbox : ∀ i, ‖D.γ 0 i‖ ≤ (N : ℝ) ^ 2) (E W : Finset (Fin N)) (A : Finset Pos)
    (ha : ∀ v ∈ A, ‖v‖ ≤ (N : ℝ) ^ P.m) (θ k : ℝ) (hk : 0 ≤ k) (ht : 0 < θ)
    (he : (E.card : ℝ) ≤ θ / (4 * ((P.m₀ : ℝ) + 1)) * k) (hw : (W.card : ℝ) ≤ θ / 2 * k)
    (hc : Closed D W) (hA : (A.card : ℝ) ≤ θ / (4 * ((P.m₀ : ℝ) + 1)) * k) :
    ∃ (Ex : Finset (Fin N)) (Aux : Finset Pos), (Ex.card : ℝ) ≤ θ * k ∧ (Aux.card : ℝ) ≤ θ * k ∧
      (∀ v ∈ Aux, ‖v‖ ≤ (N : ℝ) ^ P.m) ∧ A ⊆ Aux ∧ (∀ j ∈ W, (D.γ 0 j).2 ∈ Aux) ∧
      ∀ i, i ∉ D.O → ∀ j ∈ grp D i, j ∈ E ∨ j ∈ W → grp D i ⊆ Ex := by
  let C := (E \ D.O).biUnion (grp D)
  let V := W.image (fun j => (D.γ 0 j).2)
  let d : ℝ := P.m₀
  let δ := θ / (4 * (d + 1))
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hden : 0 < 4 * (d + 1) := by positivity
  have hδ : δ ≤ θ / 4 := by
    dsimp only [δ]
    apply (div_le_iff₀ hden).2
    nlinarith only [mul_nonneg ht.le hd]
  have hdδ : d * δ ≤ θ / 4 := by
    dsimp only [δ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hden).2
    nlinarith only [ht]
  have hCnat : C.card ≤ P.m₀ * E.card := by
    calc
      C.card ≤ ∑ j ∈ E \ D.O, (grp D j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ E \ D.O, P.m₀ :=
        Finset.sum_le_sum fun j hj => hsize j (Finset.mem_sdiff.1 hj).2
      _ = P.m₀ * (E \ D.O).card := by rw [Finset.sum_const, Nat.nsmul_eq_mul, mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_card Finset.sdiff_subset)
  have hC : (C.card : ℝ) ≤ θ / 4 * k := by
    calc
      _ ≤ d * E.card := by dsimp only [d]; exact_mod_cast hCnat
      _ ≤ d * (δ * k) := mul_le_mul_of_nonneg_left he hd
      _ = (d * δ) * k := (mul_assoc ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hdδ hk
  have hV : (V.card : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast Finset.card_image_le
  refine ⟨W ∪ C, A ∪ V, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := add_le_add hw hC
    have h' : ((W ∪ C).card : ℝ) ≤ (W.card : ℝ) + C.card := by
      exact_mod_cast Finset.card_union_le W C
    linarith only [h, h', mul_nonneg ht.le hk]
  · have hA' : (A.card : ℝ) ≤ θ / 4 * k := hA.trans (mul_le_mul_of_nonneg_right hδ hk)
    have h := add_le_add hA' (hV.trans hw)
    have h' : ((A ∪ V).card : ℝ) ≤ (A.card : ℝ) + V.card := by
      exact_mod_cast Finset.card_union_le A V
    linarith only [h, h', mul_nonneg ht.le hk]
  · intro v hv
    rcases Finset.mem_union.1 hv with h | h
    · exact ha v h
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 h
      have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      exact (norm_snd_le (D.γ 0 j)).trans ((hbox j).trans (pow_le_pow_right₀ hN₁ hm))
  · exact Finset.subset_union_left
  · intro j hj
    exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, hj, rfl⟩)
  · intro i hi j hj hEj l hl
    have hlj : l ∈ grp D j := by simpa only [lngA_grp_eq D hj] using hl
    rcases hEj with hjE | hjW
    · have hjO : j ∉ D.O := fun h => hi (hO j h (lngA_mem_grp_symm D hj))
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_sdiff.2 ⟨hjE, hjO⟩, hlj⟩)
    · exact Finset.mem_union_left _ (hc j hjW hlj)

end ChaosF.Proofs
