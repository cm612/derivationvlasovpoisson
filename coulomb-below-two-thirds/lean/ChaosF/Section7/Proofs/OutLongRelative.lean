module

public import ChaosF.Section4.Proofs.RatioBoundFinal
public import ChaosF.Section7.Proofs.PthScales

/-! # A uniform relative displacement bound on near pairs -/

@[expose] public section

namespace ChaosF.Proofs

open Set Finset
open scoped Classical

private lemma out_long_relative_row {N : ℕ} (hN : 2 ≤ N)
    (I : Step N) (hI : I.Scales) (E : Env) (back : Bool) (X : Config N) (S : Finset (Fin N))
    (Λ : ℝ) (hp : I.Prices E back Λ S X) (i j : Fin N)
    (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) (hn : I.near E back (X i) (X j))
    (W : Finset (Fin N)) (hW : W ⊆ (S.erase i).erase j) :
    (∑ k ∈ W.filter (fun k => I.pr E back (X i) (X k) ≤ I.d),
      I.h * I.pb E back (X i) (X k) / I.pr E back (X i) (X j)) ≤ Λ * powScale (-9000) N := by
  have hcard : ((W.filter (fun k => I.pr E back (X i) (X k) ≤ I.d)).card : ℝ) ≤ Λ := by
    refine le_trans ?_ (hp.degree i hi)
    exact_mod_cast Finset.card_le_card (fun k hk => by
      obtain ⟨hkW, hkpr⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨(mem_erase.mp (hW hkW)).2, hkpr.trans (ratio_d_le_near I hN hI)⟩)
  calc
    _ ≤ ∑ _k ∈ W.filter (fun k => I.pr E back (X i) (X k) ≤ I.d), powScale (-9000) N := by
      apply sum_le_sum
      intro k hk
      obtain ⟨hkW, hkpr⟩ := mem_filter.mp hk
      obtain ⟨hkj, hk'⟩ := mem_erase.mp (hW hkW)
      obtain ⟨hki, hkS⟩ := mem_erase.mp hk'
      exact hp.max₃ i hi j hj k hkS hij hki.symm hkj.symm hn hkpr
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by unfold powScale; positivity)

/-- The exterior amplitude, pair price, and neighbouring prices in the
ratio bound together give a relative error of at most \(N^{-10\eta}\). -/
theorem out_long_relative (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf Cl : ℝ) (ml m₁ : ℕ) :
    ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Scales → I.InTime T →
      ∀ Z : ℝ → Config N, E.Solution Z → ∀ (δ : ℝ) (S : Finset (Fin N)), δ ≤ I.d / 8 → I.IsContactList E Z δ (Cl * logScale N ^ ml) m₁ S → ∀ back,
        I.Prices E back (Cl * logScale N ^ ml) S (Z (I.from' back)) → ∀ a₁ : Fin N → ℝ,
          (∀ l ∈ S, ∀ t ∈ Icc I.a I.b, ‖∫ u in (I.from' back)..t, (t - u) • (∑ k ∈ Finset.univ.erase l, charge N • outForce χ E.ζ (E.ε N) I.d ((Z u l).1 - (Z u k).1) -
            ChaosF.E E.f u (I.ref E Z back u l).1)‖ ≤ I.h ^ 2 * a₁ l) →
          (∀ l ∈ S, ∀ k ∈ S, l ≠ k → I.near E back (Z (I.from' back) l) (Z (I.from' back) k) →
            I.h ^ 2 * (a₁ l + a₁ k) ≤ powScale (-30) N * I.pr E back (Z (I.from' back) l) (Z (I.from' back) k)) →
          ∀ i ∈ S, ∀ j ∈ S, i ≠ j → I.near E back (Z (I.from' back) i) (Z (I.from' back) j) →
          ∀ u ∈ Icc I.a I.b,
            ‖((Z u i).1 - (Z u j).1) - ((I.ref E Z back u i).1 - (I.ref E Z back u j).1)‖ ≤
              powScale (-10) N * max (E.ε N) ‖(I.ref E Z back u i).1 - (I.ref E Z back u j).1‖ := by
  classical
  obtain ⟨C, hC, m, Nr, hratio⟩ := ratio_bound_proof χ hχ T pad Cf cf Cl ml m₁
  obtain ⟨N₀, hsmall⟩ := pth_log_small (C * (2 + 2 * |Cl|)) (20 * eta) (m + ml) (by norm_num [eta])
  refine ⟨max Nr N₀, ?_⟩
  intro E hE hET N hN hN2 I hI ht Z hZ δ S hδ hlist back hp a₁ hExt hAmp i hi j hj hij hn u hu
  let X := Z (I.from' back)
  let p := powScale (-30) N
  let ν := powScale (-9000) N
  let L := logScale N
  let Λ := Cl * L ^ ml
  let r := I.pr E back (X i) (X j)
  let W := (S.erase i).erase j
  let ρ := max (E.ε N) ‖(I.ref E Z back u i).1 - (I.ref E Z back u j).1‖
  have hNreal : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith
  have hL : 1 ≤ L := by
    unfold L logScale RepulsiveChaos.logScale
    exact (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith [Real.exp_one_lt_d9])
  have hνp : ν ≤ p := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [eta])
  have hp0 : 0 ≤ p := by unfold p powScale; positivity
  have hΛ : 0 ≤ Λ := (Nat.cast_nonneg _).trans (hp.degree i hi)
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans (le_max_right _ _)
  have hr : 0 < r := (ratio_price_min I E hE (hET.symm ▸ ht) hN2 back (X i) (X j)).2.1
  have h₁ : I.h ^ 2 * (a₁ i + a₁ j) / r ≤ p :=
    (div_le_iff₀ hr).mpr (hAmp i hi j hj hij hn)
  have h₂ : I.pb E back (X i) (X j) / I.pu E back (X i) (X j) ≤ p :=
    (hp.max₂ i hi j hj hij hn).trans hνp
  have h₃ : (∑ l ∈ ({i, j} : Finset (Fin N)), ∑ k ∈ W.filter
      (fun k => I.pr E back (X l) (X k) ≤ I.d), I.h * I.pb E back (X l) (X k) / r) ≤ 2 * Λ * p := by
    have hSym := ratio_pr_symm I E back (X j) (X i)
    have hn' : I.near E back (X j) (X i) := by unfold Step.near; rw [hSym]; exact hn
    have hWi := out_long_relative_row hN2 I hI E back X S Λ hp i j hi hj hij hn W subset_rfl
    have hWj := out_long_relative_row hN2 I hI E back X S Λ hp j i hj hi hij.symm hn' W
      (by unfold W; rw [erase_right_comm])
    rw [hSym] at hWj
    rw [sum_pair hij]
    exact (add_le_add hWi hWj).trans ((by ring : Λ * ν + Λ * ν = 2 * Λ * ν).le.trans
      (mul_le_mul_of_nonneg_left hνp (by positivity)))
  have hΛ' : 2 + 2 * Λ ≤ (2 + 2 * |Cl|) * L ^ ml := by
    have hLpow : (1 : ℝ) ≤ L ^ ml := one_le_pow₀ hL
    have habs := mul_le_mul_of_nonneg_right (le_abs_self Cl) (pow_nonneg (by linarith : 0 ≤ L) ml)
    dsimp [Λ]
    nlinarith
  have hbudget : C * L ^ m * (((2 + 2 * |Cl|) * L ^ ml) * p) ≤ powScale (-10) N := by
    have h := (div_le_iff₀ (Real.rpow_pos_of_pos hNpos _)).mp (hsmall N ((le_max_right _ _).trans hN))
    have hlog : C * (2 + 2 * |Cl|) * L ^ (m + ml) ≤ (N : ℝ) ^ (20 * eta) := by
      dsimp only [L]
      exact h.trans (by linarith [Real.rpow_nonneg hNpos.le (20 * eta)])
    calc
      _ = (C * (2 + 2 * |Cl|) * L ^ (m + ml)) * p := by rw [pow_add]; ring
      _ ≤ (N : ℝ) ^ (20 * eta) * p := mul_le_mul_of_nonneg_right hlog hp0
      _ = _ := by unfold p powScale; rw [← Real.rpow_add hNpos]; congr 1; norm_num [eta]
  have hmain := hratio E hE hET N ((le_max_left _ _).trans hN) hN2 I hI ht Z hZ δ S hδ hlist back hp
      a₁ hExt hAmp i hi j hj hij hn u hu
  refine hmain.trans ?_
  change C * L ^ m * ρ * _ ≤ powScale (-10) N * ρ
  have hsum := add_le_add (add_le_add h₁ h₂) h₃
  have hcoef : 0 ≤ C * L ^ m := mul_nonneg hC.le (pow_nonneg (by linarith) _)
  calc
    _ ≤ C * L ^ m * ρ * ((2 + 2 * Λ) * p) :=
      mul_le_mul_of_nonneg_left (hsum.trans_eq (by ring)) (mul_nonneg hcoef hρ)
    _ = (C * L ^ m * ((2 + 2 * Λ) * p)) * ρ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hΛ' hp0) hcoef).trans hbudget) hρ

end ChaosF.Proofs
