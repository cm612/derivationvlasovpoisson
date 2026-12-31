module

public import RieszChaos.ProofsB.SignCore.SgfTrial
public import RieszChaos.ProofsB.SignCore.SgcNormalize

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Filter Set

theorem sgf_switchS_nonneg (row : ScalesRow) (N : ℕ) (zi zk : Phase) :
    0 ≤ switchS row N zi zk := by
  unfold switchS
  split_ifs <;> norm_num

/-- The statement of `lemma_sign`, with the signed trial family `h` as an
additional first binder. The proof goes through the score trial
`sgf_trial`: the flows agree (`signProduct_congr_flow_fun`), the triple
multipliers are normalised by `A = K N^δ` (`sgc_product`, `sgc_unit`), and the
exponents are absorbed by `sgc_loss` with `δ = η / (r+1)`. -/
theorem sgf_lemma_sign' (h : ∀ D : CutTrial, cut_signed_at D)
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α)
    (χ : ℝ → ℝ) (hχ : SmoothCutoff χ)
    (r : ℕ) (hr : r ≤ 64) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧
      ∀ (n : ℕ), n₀ ≤ n →
      ∀ (flow : IndependentVlasovFlow α T f)
        (KΘ : ℝ → ℝ) (NΘ : ℝ → ℕ) (η : ℝ), 0 < η →
        ∃ (C : ℝ) (N₁ : ℕ), 0 ≤ C ∧
        ∀ N ≥ N₁, ∀ blocks : Fin r → SignBlock N,
          SignBlocksDisjoint blocks →
          (∀ e, (blocks e).valid) →
          (∀ e, ∀ η' > 0, NΘ η' ≤ N → ∀ zi zk : Phase,
            |SignBlock.multiplier (blocks e) zi zk| ≤
              KΘ η' * (N : ℝ) ^ η' *
                (if (blocks e).isTriple then switchS row N zi zk else 1)) →
          ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ u : Fin r → ℝ,
          (∀ e, u e ∈ Set.Icc (0 : ℝ) (signH row N)) →
            Integrable (signProduct row χ flow n blocks s u) (productLaw f s N) ∧
            |∫ Z : Config N, signProduct row χ flow n blocks s u Z
              ∂(productLaw f s N)| ≤
              C * (N : ℝ) ^ η * signM row N ^ signTripleCount blocks *
                (signRstar row N ^ (2 + (row.d : ℝ)) / signH row N) ^ r := by
  have hsig := h (sgf_trial hα hf row hrow hd χ hχ) r hr
  unfold cut_uniform at hsig
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hsig
  refine ⟨max n₀ 3, le_max_right _ _, fun n hn flow KΘ NΘ η hη => ?_⟩
  have hnn : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hrpos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  set δ : ℝ := η / ((r : ℝ) + 1) with hδdef
  have hδ : 0 < δ := div_pos hη hrpos
  have hdelta : δ * (r : ℝ) + δ = η := by
    rw [hδdef]
    field_simp
  obtain ⟨C₁, hC₁, hev⟩ := hn₀ n hnn δ hδ
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hev
  set K : ℝ := max (KΘ δ) 1 with hKdef
  have hK : 1 ≤ K := le_max_right _ _
  have hKΘ : KΘ δ ≤ K := le_max_left _ _
  refine ⟨K ^ r * C₁, max (max N₂ (NΘ δ)) 1,
    mul_nonneg (pow_nonneg (zero_le_one.trans hK) r) hC₁, fun N hN blocks hdis hv hmul s hs u hu => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN2 : N₂ ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNΘ : NΘ δ ≤ N :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le hN1R
  set A : ℝ := K * (N : ℝ) ^ δ with hAdef
  have hA : 0 < A := mul_pos (zero_lt_one.trans_le hK) (Real.rpow_pos_of_pos hNpos δ)
  have hsw : ∀ x : ℝ, 0 ≤ x → KΘ δ * (N : ℝ) ^ δ * x ≤ A * x := by
    intro x hx
    rw [hAdef]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKΘ (Real.rpow_nonneg hNpos.le δ)) hx
  have hmul' : ∀ e, ∀ z w : Phase,
      |SignBlock.multiplier (blocks e) z w| ≤
        A * (if (blocks e).isTriple then switchS row N z w else 1) := by
    intro e z w
    refine (hmul e δ hδ hNΘ z w).trans ?_
    split_ifs with ht
    · exact hsw _ (sgf_switchS_nonneg row N z w)
    · exact hsw 1 zero_le_one
  have hdis' : SignBlocksDisjoint (sgcNormalize A ∘ blocks) := by
    intro e1 e2 hne
    simp only [Function.comp_apply, sgc_indices]
    exact hdis hne
  have hv' : ∀ e, ((sgcNormalize A ∘ blocks) e).valid := fun e => sgc_valid A (hv e)
  have hm' : ∀ e, ∀ z w : Phase,
      |((sgcNormalize A ∘ blocks) e).multiplier z w| ≤
        if ((sgcNormalize A ∘ blocks) e).isTriple then switchS row N z w else 1 :=
    fun e z w => sgc_unit hA (hmul' e z w)
  have hP := hN₂ N hN2 s hs (sgcNormalize A ∘ blocks) hdis' hv' hm' u hu
  have hflow := signProduct_congr_flow_fun hf.toBaseProfile row hrow χ flow
    (sgf_trial hα hf row hrow hd χ hχ).flow n hN1 blocks hs u hu
  have hsp := hflow.trans (sgc_product hA row χ (sgf_trial hα hf row hrow hd χ hχ).flow n
    blocks s u)
  have hcut : ∀ Z : Config N,
      signProduct row χ (sgf_trial hα hf row hrow hd χ hχ).flow n
        (sgcNormalize A ∘ blocks) s u Z =
      ∏ e, cut_block_value (sgf_trial hα hf row hrow hd χ hχ) n
        ((sgcNormalize A ∘ blocks) e) s (u e) Z :=
    fun Z => sgf_prod_cut (sgf_trial hα hf row hrow hd χ hχ)
      (sgf_trial_isScore hα hf row hrow hd χ hχ) n hN1 hs _ u hu Z
  have hfun : signProduct row χ flow n blocks s u = fun Z =>
      A ^ signTripleCount blocks *
        ∏ e, cut_block_value (sgf_trial hα hf row hrow hd χ hχ) n
          ((sgcNormalize A ∘ blocks) e) s (u e) Z := by
    rw [hsp]
    funext Z
    rw [hcut Z]
  have hint : Integrable (signProduct row χ flow n blocks s u) (productLaw f s N) := by
    rw [hfun]
    exact hP.1.const_mul _
  have hRpos : 0 < signRstar row N := lengthScale_pos row.Rstar hN1
  have hHpos : 0 < signH row N := lengthScale_pos row.h hN1
  have hmpos : 0 ≤ signM row N := by
    unfold signM
    exact mul_nonneg (lengthScale_pos row.m hN1).le (sq_nonneg _)
  have hR0 : 0 ≤ (signRstar row N ^ (2 + (row.d : ℝ)) / signH row N) ^ r :=
    pow_nonneg (div_nonneg (Real.rpow_nonneg hRpos.le _) hHpos.le) r
  have hloss : (K * (N : ℝ) ^ δ) ^ signTripleCount blocks *
      (C₁ * (N : ℝ) ^ δ * (signRstar row N ^ (2 + (row.d : ℝ)) / signH row N) ^ r *
        signM row N ^ signTripleCount blocks) ≤
      K ^ r * C₁ * (N : ℝ) ^ η * signM row N ^ signTripleCount blocks *
        (signRstar row N ^ (2 + (row.d : ℝ)) / signH row N) ^ r :=
    sgc_loss hN1 (sgc_triples_le blocks) hK hC₁ (pow_nonneg hmpos _) hR0 hδ hdelta
  have hbound : |∫ Z : Config N, signProduct row χ flow n blocks s u Z ∂(productLaw f s N)| ≤
      K ^ r * C₁ * (N : ℝ) ^ η * signM row N ^ signTripleCount blocks *
        (signRstar row N ^ (2 + (row.d : ℝ)) / signH row N) ^ r := by
    have hfun' : (fun Z : Config N => signProduct row χ flow n blocks s u Z) =
        fun Z => A ^ signTripleCount blocks *
          ∏ e, cut_block_value (sgf_trial hα hf row hrow hd χ hχ) n
            ((sgcNormalize A ∘ blocks) e) s (u e) Z := hfun
    rw [hfun', integral_const_mul, abs_mul, abs_of_nonneg (pow_nonneg hA.le _)]
    have hI : |∫ Z : Config N, ∏ e, cut_block_value (sgf_trial hα hf row hrow hd χ hχ) n
          ((sgcNormalize A ∘ blocks) e) s (u e) Z ∂(productLaw f s N)| ≤
        C₁ * (N : ℝ) ^ δ * (signRstar row N ^ (2 + (row.d : ℝ)) / signH row N) ^ r *
          signM row N ^ signTripleCount blocks := by
      have h2 := hP.2
      rw [sgc_triples] at h2
      exact h2
    calc A ^ signTripleCount blocks *
          |∫ Z : Config N, ∏ e, cut_block_value (sgf_trial hα hf row hrow hd χ hχ) n
            ((sgcNormalize A ∘ blocks) e) s (u e) Z ∂(productLaw f s N)|
        ≤ A ^ signTripleCount blocks *
            (C₁ * (N : ℝ) ^ δ * (signRstar row N ^ (2 + (row.d : ℝ)) / signH row N) ^ r *
              signM row N ^ signTripleCount blocks) :=
          mul_le_mul_of_nonneg_left hI (pow_nonneg hA.le _)
      _ ≤ K ^ r * C₁ * (N : ℝ) ^ η * signM row N ^ signTripleCount blocks *
            (signRstar row N ^ (2 + (row.d : ℝ)) / signH row N) ^ r := hloss
  exact ⟨hint, hbound⟩

/-- Lemma 9 (`lemma_sign`) derived from the signed trial family: the statement
of `cut_sign_input`. -/
theorem sgf_lemma_sign (h : ∀ D : CutTrial, cut_signed_at D) : cut_sign_input := by
  unfold cut_sign_input
  intro α T f hα hf row hrow hd χ hχ r hr
  exact sgf_lemma_sign' h hα hf row hrow hd χ hχ r hr

end RieszChaos.ProofsB

