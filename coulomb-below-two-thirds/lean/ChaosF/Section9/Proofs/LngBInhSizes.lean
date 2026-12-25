module

public import ChaosF.Section9.Proofs.LngAInhCrowd
public import ChaosF.Section9.Proofs.LngAInhRegOne

/-! # Part F, Section 9: crowd bounds at the admissible sizes (L10058–10272) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block)
open S9

lemma lngB_inh_size_upper {N : ℕ} (hN : (2 : ℝ) ≤ N) (D : Block N) (hk : 0 < D.k)
    {c C : ℝ} (hc : 0 < c) {m : ℕ} (ha : (par D).Admissible N c C m)
    {V : ℝ} (hV : (par D).IsSize N V) : V ≤ 2 * (par D).Rmax N := by
  let Q := par D
  have hn : (1 : ℝ) ≤ N := by linarith
  have hν : 0 ≤ Q.ν := by change 0 ≤ 6 * eta; norm_num [eta]
  have hW : 0 ≤ Q.W := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hR : 0 ≤ Q.R0 N := (lp_R0_pos N hN D.β D.k hk).le
  have hsmall : (N : ℝ) ^ (-c) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith)
  have hRmax : Q.R0 N ≤ Q.Rmax N :=
    le_mul_of_one_le_left hR (Real.one_le_rpow hn hν)
  have hWr : Q.Wr ≤ Q.Rmax N := by
    calc
      _ ≤ (N : ℝ) ^ (-c) * Q.W := ha.Wr_W
      _ ≤ Q.W := mul_le_of_le_one_left hW hsmall
      _ ≤ (N : ℝ) ^ (2 * Q.ν) * Q.W :=
        le_mul_of_one_le_left hW (Real.one_le_rpow hn (by positivity))
      _ ≤ (N : ℝ) ^ (-c) * Q.R0 N := ha.W_R0
      _ ≤ Q.R0 N := mul_le_of_le_one_left hR hsmall
      _ ≤ _ := hRmax
  obtain ⟨l, rfl, hl⟩ := hV
  change (2 : ℝ) ^ l * Q.Wr ≤ 2 * Q.Rmax N
  cases l with
  | zero =>
    rw [pow_zero, one_mul]
    exact hWr.trans (le_mul_of_one_le_left (hR.trans hRmax) (by norm_num))
  | succ l =>
    rcases hl with h | h
    · exact (Nat.succ_ne_zero _ h).elim
    · simp only [Nat.succ_sub_one] at h
      calc
        _ = 2 * (2 ^ l * Q.Wr) := by rw [pow_succ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h.le (by norm_num)

theorem lngB_inh_sizes (P : Pm) (hC : 0 < P.C) (hr : 1 ≤ P.CR) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ D : Block N, BetaRange D.β →
      likelihoodScale N ≤ D.k → D.k ≤ P.CR * likelihoodScale N →
      ∀ V : ℝ, (par D).IsSize N V →
        P.Lc N * S3.markMean (par D) N V ≤ (par D).crowd N V ∧ 0 ≤ (par D).crowd N V := by
  obtain ⟨c, hc, m, N₁, hpar⟩ := long_params_proof P.CR hr
  obtain ⟨N₂, hcrowd⟩ := lngA_inh_crowd P hC hr
  refine ⟨max N₁ N₂, ?_⟩
  intro N hN' hN D hβ hk₁ hk₂ V hV
  have hn2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hn : (0 : ℝ) < N := by linarith
  have hk : 0 < D.k := (Real.rpow_pos_of_pos hn _ : 0 < likelihoodScale N).trans_le hk₁
  have ha := (hpar N ((le_max_left _ _).trans hN') hN D hβ hk₁ hk₂).1
  have hlow := lngA_inh_size_lower D V hV
  have hup := lngB_inh_size_upper hn2 D hk hc ha hV
  have hpos : 0 < V := (lp_sc_pos hn2 xr).trans_le hlow
  exact ⟨hcrowd N ((le_max_right _ _).trans hN') hN D hβ hk₁ hk₂ V hlow hup,
    (lp_crowd_pos N hn2 D.β D.k hk V hpos).le⟩

#print axioms lngB_inh_sizes

end ChaosF.Proofs
