module

public import ChaosF.Section9.Proofs.LngCModerateVelBin
public import ChaosF.Section9.Proofs.LngCModerateBins
public import ChaosF.Section3.Proofs.SparseCells

/-! # Counting moderate visits near a finite set of launch velocities -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block VisitTest sc live)
open S9 Set Classical

theorem lngC_mod_velocity (P : Pm) (hm : 2 ≤ P.m)
    (hκ : 0 < P.κ ∧ P.κ ≤ 1 / 1000000) (hC : 0 < P.C) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → P.CR ≤ (N : ℝ) ^ P.κ →
      ∀ D : Block N, BetaRange D.β → likelihoodScale N ≤ D.k → D.k ≤ P.CR * likelihoodScale N →
      VelVisit P D → ∀ D' : ℝ, 0 < D' → D' ≤ sc xD N →
      ∀ S : Finset ℝ, (S.card : ℝ) ≤ (N : ℝ) ^ P.κ → (∀ x, x ∈ S ↔ IsLvl N x) →
      ∀ L : ℝ → Finset VisitTest, (∀ x, IsLvl N x → FinalList P D D' x (L x)) →
      ∀ V : Finset Pos, (V.card : ℝ) ≤ 2 * D.k → (∀ v ∈ V, ‖v‖ ≤ (N : ℝ) ^ P.m) →
      ((live D.O fun i => ∃ x, IsLvl N x ∧
        (∃ v ∈ V, ‖(D.γ 0 i).2 - v‖ ≤ P.Lv N * sc (xVs x) N) ∧
        ∃ τ ∈ L x, ∃ u, Hits P D τ u i).card : ℝ) ≤ C * (D.k * (sc xD N / D')) := by
  obtain ⟨B, hB, hround⟩ := lngC_mod_bins
  refine ⟨(B.card + 1 : ℝ) * (6 * P.C), by positivity, ?_⟩
  intro N hN hCR D hβ hk₁ hk₂ hvel D' hD' hD'D S hs hS L hL V hV hnorm
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp := zero_lt_one.trans_le hn
  have hk : 0 ≤ D.k := (Real.rpow_nonneg hp.le _).trans hk₁
  let Q := sc xD N / D'
  have hQ : 1 ≤ Q := (le_div_iff₀ hD').mpr (by simpa using hD'D)
  have hkQ : D.k ≤ D.k * Q := le_mul_of_one_le_right hk hQ
  have ha : (N : ℝ) ^ (-(2 * P.κ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith [hκ.1])
  have hκ' : (N : ℝ) ^ P.κ * (N : ℝ) ^ (-(2 * P.κ)) ≤ 1 := by
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith [hκ.1])
  have hlog : likelihoodScale N / logScale N ≤ D.k * Q :=
    (div_le_self (Real.rpow_nonneg hp.le _) (st_logScale_one hN)).trans (hk₁.trans hkQ)
  choose A hOk hsub hcard hmass using
    lngC_mod_vel_bin hN P D hβ hk hk₂ hCR hκ D' hD' S hs hS L hL
  let F := fun b => live D.O fun i =>
    (∃ v ∈ V, ‖(D.γ 0 i).2 - v‖ ≤ P.Lv N * sc b N) ∧ ∃ τ ∈ A b, ∃ u, Hits P D τ u i
  have hcount (b : ℝ) (hb : b ∈ B) : ((F b).card : ℝ) ≤ 6 * P.C * (D.k * Q) := by
    have hm' : (2 : ℝ) ≤ P.m := by exact_mod_cast hm
    have hrange : sc b N ∈ Icc ((N : ℝ) ^ (-(P.m : ℝ))) 1 :=
      ⟨Real.rpow_le_rpow_of_exponent_le hn (by linarith [(hB b hb).1]),
       Real.rpow_le_one_of_one_le_of_nonpos hn (hB b hb).2⟩
    have hcap := hvel (A b) V (sc b N) (hOk b) hnorm hrange
    have hcard' := (hcard b).trans (mul_le_of_le_one_left (mul_nonneg hk (zero_le_one.trans hQ)) ha)
    have hV' : (V.card : ℝ) ≤ 2 * (D.k * Q) := by linarith
    have hmean : (N : ℝ) ^ P.κ * ((V.card : ℝ) * (N * ∑ τ ∈ A b, cost τ * sc b N ^ 3)) ≤
        2 * (D.k * Q) := by
      calc
        _ ≤ (N : ℝ) ^ P.κ * ((V.card : ℝ) * ((N : ℝ) ^ (-(2 * P.κ)) * Q)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmass b) (Nat.cast_nonneg _))
            (Real.rpow_nonneg hp.le _)
        _ = ((N : ℝ) ^ P.κ * (N : ℝ) ^ (-(2 * P.κ))) * ((V.card : ℝ) * Q) := by ring
        _ ≤ (V.card : ℝ) * Q := mul_le_of_le_one_left (by positivity) hκ'
        _ ≤ _ := by
          linarith [mul_le_mul_of_nonneg_right hV (zero_le_one.trans hQ)]
    refine hcap.trans ?_
    unfold cap
    have htotal := add_le_add (add_le_add (add_le_add hcard' hV') hlog) hmean
    linarith only [mul_le_mul_of_nonneg_left htotal hC.le]
  have hcover : (live D.O fun i => ∃ x, IsLvl N x ∧
      (∃ v ∈ V, ‖(D.γ 0 i).2 - v‖ ≤ P.Lv N * sc (xVs x) N) ∧
      ∃ τ ∈ L x, ∃ u, Hits P D τ u i) ⊆ B.biUnion F := by
    intro i hi
    obtain ⟨hiO, x, hx, ⟨v, hv, hdist⟩, τ, hτ, u, hu⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨b, hb, hbx, hb'⟩ := hround x hx.1
    have hdist' := hdist.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn hbx) (Real.rpow_nonneg hp.le _))
    refine Finset.mem_biUnion.mpr ⟨b, hb, ?_⟩
    simp only [F, live, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hiO, ⟨v, hv, hdist'⟩, τ, hsub b x hx hb' hτ, u, hu⟩
  have hsum : ((B.biUnion F).card : ℝ) ≤ ∑ b ∈ B, ((F b).card : ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le (s := B) (t := F))
  calc
    _ ≤ ((B.biUnion F).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hcover)
    _ ≤ ∑ b ∈ B, ((F b).card : ℝ) := hsum
    _ ≤ ∑ _b ∈ B, 6 * P.C * (D.k * Q) := Finset.sum_le_sum hcount
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      push_cast
      nlinarith only [mul_nonneg (show 0 ≤ 6 * P.C by positivity) (mul_nonneg hk (zero_le_one.trans hQ))]

end ChaosF.Proofs
