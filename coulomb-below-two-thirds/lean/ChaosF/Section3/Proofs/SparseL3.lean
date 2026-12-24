module

public import ChaosF.Section3.Proofs.SparseL2

/-! # Part F, Section 3: the chain for `sk_L`, cut-off times and the pointwise cover of the `u ≤ V` part -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

lemma sk_relSize_symm (H : ℝ) (z z' : Phase) : relSize H z z' = relSize H z' z := by
  unfold relSize
  rw [norm_sub_rev z.2, norm_sub_rev z.1]

lemma sk_mu_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ mu r := by
  unfold mu
  exact inv_nonneg.2 (by linarith)

lemma sk_mu_le_one {r : ℝ} (hr : 0 ≤ r) : mu r ≤ 1 := by
  unfold mu
  exact inv_le_one_of_one_le₀ (by linarith)

/-- The cut-off time of the centre `c'` at size `V'` dominates that of `c` at size `V` when `c'` is close to `c`. -/
lemma sk_T1_mono (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (tf V V' : ℝ) (c c' : Phase) (c₁ C₁ : ℝ) (m : ℕ) (hA : P.Admissible N c₁ C₁ m) (hN : 2 ≤ N)
    (hL : 3 ≤ logScale N ^ 2) (h0 : 0 ≤ tf) (htf : tf ≤ 2 * P.H) (hWr : 0 < P.Wr) (hH : 0 < P.H)
    (hR : 0 < P.R1 N) (hLV : logScale N ^ 2 * V + V' / 1000 ≤ logScale N ^ 2 * V') (hcc : ‖c - c'‖ ≤ V')
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t < st_T1 P A entry γ tf V c) :
    t < st_T1 P A entry γ tf V' c' := by
  obtain ⟨s, hs1, hs2⟩ := exists_between ht
  have hs0 : 0 ≤ s := le_trans ht0 hs1.le
  have hstf : s ≤ tf := (hs2.trans_le (st_T1_le P A entry γ tf V c h0)).le
  have hlevs : level P A entry γ s c ≤ logScale N ^ 2 * V :=
    st_T1_lt P A entry γ tf V c h0 hWr hH hR ⟨hs0, hs2⟩
  have hsl := sl_lip P A entry γ c₁ C₁ m hA hN hL s (by linarith [hs0, hstf, htf]) c c'
  have habs := (abs_sub_le_iff.1 hsl).2
  have hnd : ‖c - c'‖ / 1000 ≤ V' / 1000 := by linarith [hcc, div_le_div_of_nonneg_right hcc (by norm_num : (0:ℝ) ≤ 1000)]
  have hlev' : level P A entry γ s c' ≤ logScale N ^ 2 * V' := by
    linarith
  have hs' : s ≤ st_T1 P A entry γ tf V' c' := st_T1_ge P A entry γ tf V' c' h0 ⟨hs0, hstf⟩ hlev'
  exact lt_of_lt_of_le hs1 hs'

/-- The integrand of a triple sum of nonnegative terms is nonnegative. -/
lemma sk_Wf_nonneg (ζ : ℝ → ℝ) (ε : ℝ) (Z : Config N) (S : Finset (Fin N)) (M : ℝ → ℝ) (t : ℝ) (hε : 0 ≤ ε) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ l ∈ S.erase i,
      mu (‖(Z i).1 - (Z j).1‖ / ε) * Sparse.pairF ζ ε Z i l := by
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => ?_
  exact mul_nonneg (sk_mu_nonneg (div_nonneg (norm_nonneg _) hε)) (by unfold Sparse.pairF charge; exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (norm_nonneg _))

/-- Nesting of two triple-type sums over nested index sets. -/
lemma sk_nest (S S' : Finset (Fin N)) (B : Fin N → Finset (Fin N)) (M F : Fin N → Fin N → ℝ)
    (hM0 : ∀ i j, 0 ≤ M i j) (hF : ∀ i j, 0 ≤ F i j) (hSS' : S ⊆ S')
    (hB : ∀ i ∈ S, B i ⊆ S'.erase i) :
    ∑ i ∈ S, ∑ j ∈ S.erase i, M i j * ∑ l ∈ B i, F i l ≤
      ∑ i ∈ S', ∑ j ∈ S'.erase i, ∑ l ∈ S'.erase i, M i j * F i l := by
  have hnn : ∀ i j, 0 ≤ ∑ l ∈ S'.erase i, M i j * F i l :=
    fun i j => Finset.sum_nonneg fun l _ => mul_nonneg (hM0 i j) (hF i l)
  calc ∑ i ∈ S, ∑ j ∈ S.erase i, M i j * ∑ l ∈ B i, F i l
      ≤ ∑ i ∈ S, ∑ j ∈ S'.erase i, ∑ l ∈ S'.erase i, M i j * F i l := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hsub : S.erase i ⊆ S'.erase i := Finset.erase_subset_erase i hSS'
        calc ∑ j ∈ S.erase i, M i j * ∑ l ∈ B i, F i l
            ≤ ∑ j ∈ S.erase i, ∑ l ∈ S'.erase i, M i j * F i l :=
              Finset.sum_le_sum fun j _ => by
                rw [← Finset.mul_sum]
                exact mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum_of_subset_of_nonneg (hB i hi) fun l _ _ => hF i l) (hM0 i j)
          _ ≤ ∑ j ∈ S'.erase i, ∑ l ∈ S'.erase i, M i j * F i l :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hnn i j
    _ ≤ ∑ i ∈ S', ∑ j ∈ S'.erase i, ∑ l ∈ S'.erase i, M i j * F i l :=
        Finset.sum_le_sum_of_subset_of_nonneg hSS' fun i _ _ =>
          Finset.sum_nonneg fun j _ => hnn i j

end ChaosF.Proofs
