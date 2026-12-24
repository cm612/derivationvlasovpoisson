module

public import ChaosF.Section3.Proofs.ForestGridOk
public import ChaosF.Section3.Proofs.OneList

/-! # Counting the grid types of the forest estimate (`fo_types`) -/

@[expose] public section

open MeasureTheory Set Finset Classical
open ChaosF S3 VisitTest
open scoped ENNReal

namespace ChaosF.Proofs

lemma fo_logScale (N : ℕ) : logScale N = Real.log (2 * (N : ℝ)) := rfl

/-- Subfamilies of at most `d` elements of a finite set of size `A` number at most `(2(A+1))^d`. -/
lemma fo_card_sub {α : Type*} [DecidableEq α] (s : Finset α) (d : ℕ) :
    (s.powerset.filter fun σ => σ.card ≤ d).card ≤ (2 * (s.card + 1)) ^ d := by
  have hsub : s.powerset.filter (fun σ => σ.card ≤ d) ⊆
      (Finset.range (d + 1)).biUnion (fun i => s.powersetCard i) := by
    intro σ hσ
    rw [Finset.mem_filter, Finset.mem_powerset] at hσ
    rw [Finset.mem_biUnion]
    exact ⟨σ.card, Finset.mem_range.2 (by omega), Finset.mem_powersetCard.2 ⟨hσ.1, rfl⟩⟩
  calc (s.powerset.filter fun σ => σ.card ≤ d).card
      ≤ ((Finset.range (d + 1)).biUnion (fun i => s.powersetCard i)).card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ Finset.range (d + 1), (s.powersetCard i).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ Finset.range (d + 1), (s.card + 1) ^ d := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.card_powersetCard]
        have hi' : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        calc s.card.choose i ≤ s.card ^ i := Nat.choose_le_pow _ _
          _ ≤ (s.card + 1) ^ i := Nat.pow_le_pow_left (by omega) _
          _ ≤ (s.card + 1) ^ d := Nat.pow_le_pow_right (by omega) hi'
    _ = (d + 1) * (s.card + 1) ^ d := by simp
    _ ≤ 2 ^ d * (s.card + 1) ^ d :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt Nat.lt_two_pow_self)
    _ = (2 * (s.card + 1)) ^ d := (mul_pow 2 _ d).symm

/-- The pairs (σ, V) of grid lists and grid velocity sets are at most `exp(C₂ k L)`. -/
theorem fo_types (m : ℕ) (K : ℝ) : ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ N : ℕ, 2 ≤ N → ∀ g U₂ k : ℝ, 0 ≤ k →
    (((fo_Gam N m g K U₂).powerset.filter (fun σ => (σ.card : ℝ) ≤ k)) ×ˢ
      ((fo_Vg N m).powerset.filter (fun V => (V.card : ℝ) ≤ 2 * k))).card ≤
      Real.exp (C₂ * k * logScale N) := by
  refine ⟨3 * (14 * m + 37), by positivity, fun N hN g U₂ k hk => ?_⟩
  obtain ⟨hA, hB⟩ := fo_card m N hN g K U₂
  have hk2 : (0 : ℝ) ≤ 2 * k := by linarith
  have hF1 : ((fo_Gam N m g K U₂).powerset.filter (fun σ => (σ.card : ℝ) ≤ k)) =
      (fo_Gam N m g K U₂).powerset.filter (fun σ => σ.card ≤ ⌊k⌋₊) :=
    Finset.filter_congr fun σ _ => (Nat.le_floor_iff hk).symm
  have hF2 : ((fo_Vg N m).powerset.filter (fun V => (V.card : ℝ) ≤ 2 * k)) =
      (fo_Vg N m).powerset.filter (fun V => V.card ≤ ⌊2 * k⌋₊) :=
    Finset.filter_congr fun V _ => (Nat.le_floor_iff hk2).symm
  rw [hF1, hF2, Finset.card_product]
  have h1 := fo_card_sub (fo_Gam N m g K U₂) ⌊k⌋₊
  have h2 := fo_card_sub (fo_Vg N m) ⌊2 * k⌋₊
  have hN2 : (2 : ℕ) ≤ 2 * N := by omega
  have hbound : ∀ A : ℕ, A ≤ (2 * N) ^ (14 * m + 35) → 2 * (A + 1) ≤ (2 * N) ^ (14 * m + 37) := by
    intro A hA'
    have hX1 : 1 ≤ (2 * N) ^ (14 * m + 35) := Nat.one_le_pow _ _ (by omega)
    have h4 : 4 ≤ (2 * N) ^ 2 := by nlinarith
    have e : (2 * N) ^ (14 * m + 37) = (2 * N) ^ 2 * (2 * N) ^ (14 * m + 35) := by
      rw [← pow_add]; congr 1; ring
    rw [e]
    calc 2 * (A + 1) ≤ 4 * (2 * N) ^ (14 * m + 35) := by omega
      _ ≤ (2 * N) ^ 2 * (2 * N) ^ (14 * m + 35) := Nat.mul_le_mul_right _ h4
  have hAQ := hbound _ hA
  have hBQ := hbound _ hB
  have hcard := Nat.mul_le_mul h1 h2
  have hfinN : (((fo_Gam N m g K U₂).powerset.filter (fun σ => σ.card ≤ ⌊k⌋₊)).card *
      ((fo_Vg N m).powerset.filter (fun V => V.card ≤ ⌊2 * k⌋₊)).card : ℕ) ≤
      ((2 * N) ^ (14 * m + 37)) ^ (⌊k⌋₊ + ⌊2 * k⌋₊) := by
    refine hcard.trans ?_
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hAQ _) (Nat.pow_le_pow_left hBQ _)
  have hQpos : (0 : ℝ) < ((2 * N : ℕ) : ℝ) ^ (14 * m + 37) := by
    have : (0 : ℝ) < ((2 * N : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * N)
    positivity
  have hfin : ((((fo_Gam N m g K U₂).powerset.filter (fun σ => σ.card ≤ ⌊k⌋₊)).card *
      ((fo_Vg N m).powerset.filter (fun V => V.card ≤ ⌊2 * k⌋₊)).card : ℕ) : ℝ) ≤
      (((2 * N) ^ (14 * m + 37) : ℕ) : ℝ) ^ (⌊k⌋₊ + ⌊2 * k⌋₊) := by
    have := (Nat.cast_le (α := ℝ)).2 hfinN
    push_cast at this ⊢
    exact this
  have hL : 0 ≤ logScale N := by
    rw [fo_logScale]
    apply Real.log_nonneg
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hexp : ((((2 * N) ^ (14 * m + 37) : ℕ) : ℝ)) ^ (⌊k⌋₊ + ⌊2 * k⌋₊) =
      Real.exp (((⌊k⌋₊ + ⌊2 * k⌋₊ : ℕ) : ℝ) * (14 * m + 37) * logScale N) := by
    have hpos : (0 : ℝ) < (((2 * N) ^ (14 * m + 37) : ℕ) : ℝ) := by
      have : 0 < (2 * N) ^ (14 * m + 37) := by positivity
      exact_mod_cast this
    rw [← Real.exp_log (pow_pos hpos _), Real.log_pow, fo_logScale]
    congr 1
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  rw [hexp] at hfin
  refine hfin.trans (Real.exp_le_exp.2 ?_)
  have hd : ((⌊k⌋₊ + ⌊2 * k⌋₊ : ℕ) : ℝ) ≤ 3 * k := by
    have h1' : (⌊k⌋₊ : ℝ) ≤ k := Nat.floor_le hk
    have h2' : (⌊2 * k⌋₊ : ℝ) ≤ 2 * k := Nat.floor_le hk2
    push_cast
    linarith
  have hc0 : (0 : ℝ) ≤ 14 * m + 37 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hd (mul_nonneg hc0 hL)]

/-- The list size with the factor `Λ₀ L^{m₁}` is at most `k` for large `N`. -/
theorem fo_small (m₁ : ℕ) (Λ₀ : ℝ) (hΛ : 0 ≤ Λ₀) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ β : ℝ, BetaRange β → ∀ g ∈ Icc cStar EStar, ∀ U₂ k : ℝ,
      sc (-(v2 g) * eP) N / 2 ≤ U₂ → 0 ≤ k →
      forestListSize β N k g U₂ (Λ₀ * logScale N ^ m₁) ≤ k := by
  set ε : ℝ := 1 / (200 * ((m₁ : ℝ) + 1)) with hε_def
  have hε : 0 < ε := by rw [hε_def]; positivity
  have hεm : ε * (m₁ : ℝ) ≤ 1 / 200 := by
    rw [hε_def, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨N₁, hN₁⟩ := fo_rpow_ge (4 * Λ₀ / ε ^ m₁) (1 / 200) (by norm_num)
  refine ⟨N₁ + 2, fun N hN hN2 β hβ g hg U₂ k hU hk => ?_⟩
  have hN1 : N₁ ≤ N := by omega
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN0 : (0 : ℝ) < N := by linarith
  set a : ℝ := (N : ℝ) ^ (1 / 200 : ℝ) with ha_def
  have ha : 0 < a := Real.rpow_pos_of_pos hN0 _
  have hB : 4 * Λ₀ / ε ^ m₁ ≤ a := hN₁ N hN1
  have hdec : (N : ℝ) ^ (-(1 / 100 : ℝ)) * (a * a) = 1 := by
    rw [ha_def, ← Real.rpow_add hN0, ← Real.rpow_add hN0]; norm_num
  have hg' : 0 ≤ (N : ℝ) ^ (-(1 / 100 : ℝ)) := Real.rpow_nonneg hN0.le _
  rw [fo_logScale]
  set L : ℝ := Real.log (2 * (N : ℝ)) with hL_def
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hL : L ≤ (2 * (N : ℝ)) ^ ε / ε := Real.log_le_rpow_div (by positivity) hε
  have hpowm : ((2 * (N : ℝ)) ^ ε) ^ m₁ = (2 * (N : ℝ)) ^ (ε * (m₁ : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  have hle1 : (2 * (N : ℝ)) ^ (ε * (m₁ : ℝ)) ≤ (2 * (N : ℝ)) ^ (1 / 200 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hεm
  have h2 : (2 : ℝ) ^ (1 / 200 : ℝ) ≤ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (1 / 200 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  have hpow : (2 * (N : ℝ)) ^ (1 / 200 : ℝ) ≤ 2 * a := by
    rw [Real.mul_rpow (by norm_num) hN0.le]
    exact mul_le_mul_of_nonneg_right h2 ha.le
  have hLm : L ^ m₁ ≤ 2 * a / ε ^ m₁ := by
    have h1 := pow_le_pow_left₀ hL0 hL m₁
    rw [div_pow, hpowm] at h1
    refine h1.trans ?_
    exact div_le_div_of_nonneg_right (hle1.trans hpow) (by positivity)
  have key : Λ₀ * L ^ m₁ * (2 * (N : ℝ) ^ (-(1 / 100 : ℝ))) ≤ 1 := by
    calc Λ₀ * L ^ m₁ * (2 * (N : ℝ) ^ (-(1 / 100 : ℝ)))
        ≤ Λ₀ * (2 * a / ε ^ m₁) * (2 * (N : ℝ) ^ (-(1 / 100 : ℝ))) := by gcongr
      _ = (4 * Λ₀ / ε ^ m₁) * (a * (N : ℝ) ^ (-(1 / 100 : ℝ))) := by ring
      _ ≤ a * (a * (N : ℝ) ^ (-(1 / 100 : ℝ))) := by
          exact mul_le_mul_of_nonneg_right hB (mul_nonneg ha.le hg')
      _ = (N : ℝ) ^ (-(1 / 100 : ℝ)) * (a * a) := by ring
      _ = 1 := hdec
  have hs := fo_size β hβ N (by omega) g hg U₂ k hU hk
  have hΛ' : 0 ≤ Λ₀ * L ^ m₁ := mul_nonneg hΛ (pow_nonneg hL0 _)
  calc forestListSize β N k g U₂ (Λ₀ * L ^ m₁)
      = (Λ₀ * L ^ m₁) * forestListSize β N k g U₂ 1 := by unfold forestListSize; ring
    _ ≤ (Λ₀ * L ^ m₁) * (2 * k * (N : ℝ) ^ (-(1 / 100 : ℝ))) :=
        mul_le_mul_of_nonneg_left hs hΛ'
    _ = k * (Λ₀ * L ^ m₁ * (2 * (N : ℝ) ^ (-(1 / 100 : ℝ)))) := by ring
    _ ≤ k * 1 := mul_le_mul_of_nonneg_left key hk
    _ = k := mul_one k

/-- Dyadic levels `l` with `2^l ≤ A` for `A ≤ N^m` form a Finset of size `log₂(N^m) + 1`. -/
theorem fo_pairs (m N : ℕ) (hN : 2 ≤ N) (A : ℝ) (hA : A ≤ (N : ℝ) ^ m) :
    ∃ 𝓁 : Finset ℕ, (∀ l : ℕ, (2 : ℝ) ^ l ≤ A → l ∈ 𝓁) ∧ 𝓁.card ≤ Nat.log 2 (N ^ m) + 1 := by
  refine ⟨Finset.range (Nat.log 2 (N ^ m) + 1), fun l hl => ?_, by simp⟩
  have hnat : 2 ^ l ≤ N ^ m := by
    have h : ((2 ^ l : ℕ) : ℝ) ≤ ((N ^ m : ℕ) : ℝ) := by
      push_cast; exact hl.trans hA
    exact_mod_cast h
  have hle : l ≤ Nat.log 2 (N ^ m) := Nat.le_log_of_pow_le (by norm_num) hnat
  exact Finset.mem_range.2 (Nat.lt_succ_of_le hle)

end ChaosF.Proofs
