module

public import ChaosF.Section7.Proofs.SignedIncidenceRows

@[expose] public section
namespace ChaosF.S7
open Set S6

/-- Incidence mask: only the receiver belongs to the retained list;
sources at unrestricted leaves are not removed. -/
noncomputable def signedReceiverMask {N : ℕ} (S : Finset (Fin N))
    (K : Fin N → Fin N → ℝ) (i j : Fin N) : ℝ := if i∈S ∧ i≠j then K i j else 0

theorem signed_masked_kernel_rows {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N)
    (A Λ : ℝ) (S : Finset (Fin N)) (hS : F.Coarse s Z A Λ S) (hΛ : 0 ≤ Λ)
    (K : Fin N → Fin N → ℝ) (hK₀ : ∀ i j, 0 ≤ K i j) (hK : ∀ i j, K i j ≤ F.bplus s Z i j) :
    (∀ i j, 0 ≤ signedReceiverMask S K i j) ∧
      (∀ i, ∑ j, signedReceiverMask S K i j ≤ Λ) ∧
      (∀ j, ∑ i, signedReceiverMask S K i j ≤ Λ) := by
  classical
  obtain ⟨hr,hc⟩ := signed_coarse_rowcol s Z A Λ S hS K hK
  constructor
  · intro i j
    unfold signedReceiverMask
    split_ifs
    · exact hK₀ _ _
    · exact le_rfl
  constructor
  · intro i
    by_cases hi : i∈S
    · unfold signedReceiverMask
      simp only [hi,true_and]
      rw [←Finset.sum_filter]
      have he : (Finset.univ.filter fun j => i≠j) = (Finset.univ.erase i) := by
        ext j
        simp [ne_comm]
      rw [he]
      exact hr i hi
    · simpa [signedReceiverMask,hi] using hΛ
  · intro j
    unfold signedReceiverMask
    rw [←Finset.sum_filter]
    have he : (Finset.univ.filter fun i => i∈S ∧ i≠j) = S.erase j := by
      ext i
      simp [and_comm]
    rw [he]
    exact hc j

theorem signed_suffix_mask_rows {F : Pred} {N : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf A Λ : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    (hw : Icc L.I.b L.T' ⊆ Icc F.α F.θ) (Zh : Config N) (S : Finset (Fin N))
    (hS : F.Coarse L.I.a Zh A Λ S) (hΛ : 0 ≤ Λ) (m : ℕ) (hm : 1 ≤ m) :
    let H := signedReceiverMask S (fun i j => Hw F L Zh i j^m)
    (∀ i j, 0 ≤ H i j) ∧ (∀ i, ∑ j, H i j ≤ Λ) ∧ (∀ j, ∑ i, H i j ≤ Λ) := by
  have hnon (i j) : 0 ≤ Hw F L Zh i j := by rw [signed_suffixH_eq]; exact signed_suffixH_nonneg _ _ _ _
  apply signed_masked_kernel_rows L.I.a Zh A Λ S hS hΛ _
    (fun i j => pow_nonneg (hnon i j) m)
  intro i j
  have hpow : (Hw F L Zh i j)^m ≤ Hw F L Zh i j := by
    simpa using pow_le_pow_of_le_one (hnon i j) (show Hw F L Zh i j ≤ 1 from min_le_left _ _) hm
  refine hpow.trans ?_
  exact (signed_suffix_le_full L P Bs T pad Cf cf h hw Zh i j).trans
    (signed_full_le_bplus _ (by have := h.two; omega) Zh i j)

end ChaosF.S7
