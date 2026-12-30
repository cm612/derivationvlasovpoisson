module

public import ChaosF.Section7.Proofs.StgClauses
public import ChaosF.Section7.Proofs.ArrHatFinal
public import ChaosF.Section7.Proofs.ArrHatMksTriple
public import ChaosF.Section7.Proofs.ArrHatAdjProof
public import ChaosF.Section7.Proofs.TasmMore
public import ChaosF.Section7.Proofs.MktDeg
public import ChaosF.Section7.Proofs.MltSBudget

/-! # Strong edges, clause `third` (`w2_hat_strong_third_base`, TeX L7225-7300)

Triples `(i,j,l)` with `Fine(i,j)`, `l ∈ S₀` near `i`, `r = pr(i,l) ≥ R`, `r u ≤ B := Λ q τ / R`.
Then `r² ≤ h B`, and classes are dyadic in `r` only (speed at most `B/r`), so that the class bound is
`∝ h' r² (B/r)⁴ ≤ h' B⁴ / R²`.  The labels `l` outside `S` are handled by `mkt_removal`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set MeasureTheory Classical

set_option maxHeartbeats 800000 in
/-- Translated strong third edge with one deletion set. -/
theorem w2_hat_strong_third_base (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) :
    arr_hat_Base P Bs T pad Cf cf a χ fun F L Z y Λ Λ₁ c S₀ S => stg_third F L false Z y κ Λ Λ₁ c S₀ S := by
  have hκ0 : 0 < κ := by linarith
  intro Cl ml Ct mt C₀ m₀ hC₀
  obtain ⟨C, hC, m, N₁, hcl⟩ := arr_hat_mks_triple P Bs T pad Cf cf κ χ
    (arr_hat_class P hP Bs T pad Cf cf κ χ hχ hκ) (a+2) (by linarith) 4 14 1
  obtain ⟨Cj,hCj,mj,N₆,hAdj⟩ := arr_hat_adj P hP Bs T pad Cf cf κ χ hχ hκ (a+2) (by linarith)
  obtain ⟨N₂, hlev⟩ := tasm_level (10 * Cf)
  obtain ⟨N₃, hκρ⟩ := tasm_pow_le κ (-565751) (-501919) (by norm_num)
  obtain ⟨Ca, hCa⟩ : ∃ Ca : ℝ, Ca = |Ct| + 1 := ⟨_, rfl⟩
  obtain ⟨Cb, hCb⟩ : ∃ Cb : ℝ, Cb = |Cl| + 1 := ⟨_, rfl⟩
  have hCa1 : 1 ≤ Ca := by rw [hCa]; linarith [abs_nonneg Ct]
  have hCa0 : 0 < Ca := zero_lt_one.trans_le hCa1
  have hCb1 : 1 ≤ Cb := by rw [hCb]; linarith [abs_nonneg Cl]
  have hCb0 : 0 < Cb := zero_lt_one.trans_le hCb1
  obtain ⟨N₄, h4⟩ := Filter.eventually_atTop.1 (mlt_log_pow_le Ca hCa0 mt)
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = 14 * 90000 * 3 * C * Ca ^ 4 * (C₀ + 1) * Cb := ⟨_, rfl⟩
  have hK00 : 0 < K0 := by rw [hK0]; positivity
  obtain ⟨N₅, h5⟩ := Filter.eventually_atTop.1 (mlt_log_pow_le K0 hK00 (m + 1 + mt * 4 + m₀ + ml))
  let mU := max m mj
  refine ⟨2 * Cb * (C+Cj), 1 / 20, by positivity, by norm_num, mU + ml, N₁ + N₂ + N₃ + N₄ + N₅ + N₆ + 3,
    fun F N L hN hS hout => ?_⟩
  have hL := hout.1
  let back := false
  have h3 : 3 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast h3
  obtain ⟨hL1, hlogL, -⟩ := tasm_logScale N h3
  have hL0 : 0 ≤ logScale N := zero_le_one.trans hL1
  obtain ⟨hh'0, hhh, h8, hRh, hchτ⟩ := hlev F N L _ (by omega) hL
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hN0 _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hN0 _
  have hτ1 : scTau N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
  have hρ : κ * scRho N ≤ scRf N := hκρ N (by omega)
  have hq : charge N = (N : ℝ)⁻¹ := rfl
  have hq0 : 0 < charge N := by rw [hq]; positivity
  -- the level
  have hlevel : scH N ≤ L.I.h ∧ L.h' ≤ powScale 15295 N * L.I.h := by
    have hm (i j : ℤ) (hij : i ≤ j) : powScale i N ≤ powScale j N :=
      Real.rpow_le_rpow_of_exponent_le hN1 (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (by norm_num [eta]))
    rcases hL.level with ⟨hh, -, -, hh'⟩ | ⟨hh, -, -, hh'⟩
    · refine ⟨?_, ?_⟩
      · rw [hh]; exact hm (-260880) (-219583) (by norm_num)
      · rw [hh', hh]; exact le_rfl
    · refine ⟨hh.ge, ?_⟩
      rw [hh', hh]
      have h1 : 1 ≤ powScale 15295 N := Real.one_le_rpow hN1 (by norm_num [eta])
      exact le_mul_of_one_le_left (Real.rpow_nonneg hN0.le _) h1
  have hsH : 0 < scH N := Real.rpow_pos_of_pos hN0 _
  have hh0 : 0 < L.I.h := hsH.trans_le hlevel.1
  have hh1 : L.I.h ≤ 1 := by linarith
  -- the bound `B` on `r u`
  obtain ⟨Λ', hΛ'⟩ : ∃ Λ' : ℝ, Λ' = Ca * logScale N ^ mt := ⟨_, rfl⟩
  have hΛ'1 : 1 ≤ Λ' := by rw [hΛ']; exact one_le_mul_of_one_le_of_one_le hCa1 (one_le_pow₀ hL1)
  have hΛ'0 : 0 < Λ' := zero_lt_one.trans_le hΛ'1
  have hgg : 0 < gg N := by rw [stg_gg_eq N hN0]; positivity
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Λ' * (gg N * scRf N) := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  have hggR : gg N * scRf N = charge N * scTau N / scRf N := by
    unfold gg
    field_simp
  have hB1 : B ≤ 1 := by
    have h1 : Λ' ≤ (N : ℝ) ^ ((1 : ℝ) / 50) := hΛ' ▸ h4 N (by omega)
    have h2 : gg N * scRf N = (N : ℝ) ^ ((-1 : ℝ) + (-100194 : ℝ) * eta + (-1) * ((-501919 : ℝ) * eta)) := by
      rw [stg_gg_eq N hN0, stg_scRf_eq, ← Real.rpow_add hN0]
      congr 1
      ring
    rw [hB, h2]
    refine (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hN0.le _)).trans ?_
    rw [← Real.rpow_add hN0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
  have hRhB : scRf N ^ 2 ≤ L.h' * B := by
    have h1 : scH N * (gg N * scRf N) ≤ L.h' * B := by
      refine mul_le_mul (hlevel.1.trans hhh) ?_ (by positivity) hh'0.le
      rw [hB]
      exact le_mul_of_one_le_left (by positivity) hΛ'1
    refine le_trans ?_ h1
    have e1 : scH N * (gg N * scRf N) = (N : ℝ) ^ ((-260880 : ℝ) * eta +
        ((-1 : ℝ) + (-100194 : ℝ) * eta + (-1) * ((-501919 : ℝ) * eta))) := by
      rw [stg_scH_eq, stg_gg_eq N hN0, stg_scRf_eq, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
      congr 1
      ring
    rw [e1, stg_scRf_eq, stg_rpow_nat _ _ hN0.le 2]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [eta])
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (L.h' * B) := ⟨_, rfl⟩
  have hs2 : s ^ 2 = L.h' * B := by rw [hs, Real.sq_sqrt (mul_nonneg hh'0.le hB0.le)]
  have hs0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  have hRs : scRf N ≤ s := by
    rw [hs, ← Real.sqrt_sq hR.le]
    exact Real.sqrt_le_sqrt hRhB
  -- the classes
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈2 * (6 : ℝ) * Real.log N⌉₊ + 1 := ⟨_, rfl⟩
  have hKlog : (K : ℝ) ≤ 14 * Real.log N := by
    rw [hK]
    refine (tasm_dyadic_card N h3 6 (by norm_num)).trans_eq ?_
    norm_num
  have hKN : (K : ℝ) ≤ (N : ℝ) ^ 4 := by
    have h1 := Real.log_le_self hN0.le
    have h2 : (14 : ℝ) ≤ (N : ℝ) ^ 3 :=
      (show (14 : ℝ) ≤ 3 ^ 3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hN3 3)
    have h4 := mul_le_mul_of_nonneg_right h2 hN0.le
    have h5 : (N : ℝ) ^ 4 = (N : ℝ) ^ 3 * N := by ring
    linarith
  obtain ⟨rr, hrr⟩ : ∃ rr : Fin K → ℝ, rr = fun e : Fin K => min (scRf N * 2 ^ (e : ℕ)) s := ⟨_, rfl⟩
  have hrrR : ∀ e, scRf N ≤ rr e := fun e => by
    rw [hrr]
    exact le_min (le_mul_of_one_le_right hR.le (one_le_pow₀ (by norm_num))) hRs
  have hrr0 : ∀ e, 0 < rr e := fun e => hR.trans_le (hrrR e)
  have hrr2 : ∀ e, rr e ^ 2 ≤ L.h' * B := fun e => by
    rw [← hs2]
    exact pow_le_pow_left₀ (hrr0 e).le (by rw [hrr]; exact min_le_right _ _) 2
  have hab : L.I.a ≤ L.I.b := hL.order
  obtain ⟨t₁, ht1, ht2, hwin⟩ := tasm_window F L _ hL h8 hhh hS.ok.length hh'0
  have hTriple := hcl F N L (by omega) hS ⟨_, hout⟩ (Fin K) (by rw [Fintype.card_fin]; exact hKN) (by rw [Fintype.card_fin, pow_one]; exact hKlog)
    (fun _ => t₁) (fun _ => t₁ + 8 * L.h') (fun e => 3 * rr e) (fun e => B / rr e) (fun e => 5 * B / rr e)
    (fun e => by
      have hr0 := hrr0 e
      have hr2 := hrr2 e
      refine ⟨ht1, by linarith, ht2, by linarith, div_pos (by linarith) hr0, ?_, ?_⟩
      · rw [add_sub_cancel_left, mul_div_assoc', le_div_iff₀ hr0]
        have h1 := mul_nonneg hh'0.le hB0.le
        have e1 : 3 * rr e * rr e = 3 * rr e ^ 2 := by ring
        have e2 : 8 * L.h' * (5 * B) = 40 * (L.h' * B) := by ring
        rw [e1, e2]
        linarith
      · have hCf := hS.env.data.C_pos
        have h1 : 2 * (Cf * scTau N * rr e ^ 2) ≤ B := by
          have h2 := mul_le_mul_of_nonneg_left hr2 (mul_nonneg hCf.le hτ.le)
          have h4 := mul_le_mul_of_nonneg_right hchτ hB0.le
          have e1 : Cf * scTau N * (L.h' * B) = (10 * Cf * L.h' * scTau N * B) / 10 := by ring
          linarith
        have h2 : Cf * scTau N * (3 * rr e) ≤ 3 / 2 * B / rr e := by
          rw [le_div_iff₀ hr0]
          have e1 : Cf * scTau N * (3 * rr e) * rr e = 3 * (Cf * scTau N * rr e ^ 2) := by ring
          linarith
        have e2 : 5 * B / rr e = 2 * (B / rr e + 3 / 2 * B / rr e) := by ring
        linarith)
  have hp := (tut_log_le_p N (by omega)).2
  have hAdj' := hAdj F N L (by omega) hS ⟨_,hout⟩
  have he : a+1+1 = a+2 := by ring
  refine arr_hat_mono (arr_hat_inter (a := a+1) hp (he ▸ hTriple) (he ▸ hAdj')) ?_
  intro Zh ξ H
  let Z := shift Zh ξ
  let y := arr_hat_y F L χ Zh Z
  obtain ⟨O₁, hO₁, hcount⟩ := H.1
  obtain ⟨O₂, hO₂, hAdjZ⟩ := H.2
  let O := O₁ ∪ O₂
  have hp0 : 0 ≤ likelihoodScale N := zero_le_one.trans hp
  have hO : (O.card : ℝ) ≤ (C+Cj)*logScale N^mU*likelihoodScale N := by
    have hcard : (O.card : ℝ) ≤ (O₁.card : ℝ)+(O₂.card : ℝ) := by exact_mod_cast Finset.card_union_le O₁ O₂
    refine (hcard.trans (add_le_add hO₁ hO₂)).trans ?_
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ hp0
    rw [add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (le_max_left _ _)) hC.le)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (le_max_right _ _)) hCj.le)
  dsimp only
  intro S₀ hpr _
  -- removal of the third labels
  obtain ⟨Λ₀, hΛ₀⟩ : ∃ Λ₀ : ℝ, Λ₀ = |Cl| * logScale N ^ ml := ⟨_, rfl⟩
  have hΛ₀0 : 0 ≤ Λ₀ := by rw [hΛ₀]; exact mul_nonneg (abs_nonneg _) (pow_nonneg hL0 _)
  have hdeg0 : ∀ l ∈ S₀, (((S₀.erase l).filter fun i => L.I.near F.E back (Z l) (Z i)).card : ℝ) ≤ Λ₀ := by
    intro l hl
    refine (hpr.degree l hl).trans ?_
    rw [hΛ₀]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hL0 _)
  obtain ⟨O', hO', hrem⟩ := mkt_removal F L back Z S₀ O Λ₀ hΛ₀0 hdeg0
  refine ⟨O ∪ O', ?_, fun S S' hSS₀ hSO hSS hCo Λ₁ _ => ?_⟩
  · have hu : ((O ∪ O').card : ℝ) ≤ (O.card : ℝ) + O'.card := by exact_mod_cast Finset.card_union_le O O'
    have hml : 1 ≤ logScale N ^ ml := one_le_pow₀ hL1
    have h1 : 2 + Λ₀ ≤ 2 * Cb * logScale N ^ ml := by
      rw [hΛ₀, hCb]
      have := mul_nonneg (abs_nonneg Cl) (pow_nonneg hL0 ml)
      nlinarith [abs_nonneg Cl]
    have h2 : ((O ∪ O').card : ℝ) ≤ (2 + Λ₀) * O.card := by linarith
    refine h2.trans ?_
    refine (mul_le_mul h1 hO (Nat.cast_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [pow_add]; ring
  intro z hz
  obtain ⟨z', hz', hz0, hzz, hz'z, hz'ρ⟩ := tasm_shell F.E N (by omega) z hz
  have hz'0 : 0 < z' := hz0.trans_le hzz
  obtain ⟨Pr, hPr⟩ : ∃ Pr : Fin N → Fin N → Prop, Pr = fun i j => ∃ l, l ≠ j ∧ Ne F L back Z S₀ i l ∧
      scRf N ≤ L.I.pr F.E back (Z i) (Z l) ∧ L.I.pr F.E back (Z i) (Z l) * L.I.pu F.E back (Z i) (Z l) ≤
        Ct * logScale N ^ mt * (charge N * scTau N / scRf N) := ⟨_, rfl⟩
  obtain ⟨Pairs, hPairs⟩ : ∃ Pairs : Finset (Fin N × Fin N), Pairs = (S ×ˢ S).filter fun p =>
      p.2 ≠ p.1 ∧ Fine F L back Z y κ z' (Icc L.I.b L.T') p.1 p.2 ∧ Pr p.1 p.2 := ⟨_, rfl⟩
  have hsum : ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (Pr i), Uw F L back Z y κ z (Icc L.I.b L.T') i j ≤
      2 * (charge N / z') * (Pairs.card : ℝ) := by
    have h1 := tasm_sum_shell F L back Z κ hκ0.le y z z' hz0 (Icc L.I.b L.T') hzz hz'z S
      (fun i j => if Pr i j then (1 : ℝ) else 0) (fun i j => by split_ifs <;> norm_num)
    have e1 : ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (Pr i), Uw F L back Z y κ z (Icc L.I.b L.T') i j =
        ∑ i ∈ S, ∑ j ∈ S.erase i, Uw F L back Z y κ z (Icc L.I.b L.T') i j *
          (if Pr i j then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    have e2 : (∑ i ∈ S, ∑ j ∈ S.erase i, if Fine F L back Z y κ z' (Icc L.I.b L.T') i j then
        (if Pr i j then (1 : ℝ) else 0) else 0) = (Pairs.card : ℝ) := by
      rw [hPairs, Finset.card_filter, Finset.sum_product]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.filter_ne' S i, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · simp [hj]
      · by_cases hf : Fine F L back Z y κ z' (Icc L.I.b L.T') i j
        · simp [hj, hf]
        · simp [hj, hf]
    rw [e1, ← e2]
    exact h1
  suffices hmain : 2 * (charge N / z') * (Pairs.card : ℝ) ≤ tiny L (1 / 20) by
    refine le_trans (le_of_eq ?_) (hsum.trans hmain)
    rw [hPr]
    congr!
  -- the triples of a class
  obtain ⟨𝒯, h𝒯⟩ : ∃ 𝒯 : Fin K → Finset (Fin 3 → Fin N), 𝒯 = fun e => Finset.univ.filter fun τ =>
      Function.Injective τ ∧ τ 0 ∈ S ∧ τ 1 ∈ S ∧
      Fine F L back Z y κ z' (Icc L.I.b L.T') (τ 0) (τ 1) ∧ Ne F L back Z S₀ (τ 0) (τ 2) ∧
      ‖(Z (τ 0)).2 - (Z (τ 2)).2‖ ≤ B / rr e ∧
      ∃ t ∈ Icc t₁ (t₁ + 8 * L.h'), ‖(F.E.φ t (L.I.from' back) (Z (τ 0))).1 -
        (F.E.φ t (L.I.from' back) (Z (τ 2))).1‖ ≤ 3 * rr e := ⟨_, rfl⟩
  have hcover : Pairs.card ≤ ∑ e ∈ Finset.univ, (𝒯 e).card := by
    refine tasm_pairs_card (n := 1) Finset.univ 𝒯 Pairs fun p hp => ?_
    rw [hPairs] at hp
    obtain ⟨hpS, hne, hfine, hPp⟩ := Finset.mem_filter.1 hp
    obtain ⟨hiS, hjS⟩ := Finset.mem_product.1 hpS
    rw [hPr] at hPp
    obtain ⟨l, hlj, hNe, hRr, hru⟩ := hPp
    obtain ⟨i, j⟩ := p
    dsimp only at *
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = L.I.pr F.E back (Z i) (Z l) := ⟨_, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = L.I.pu F.E back (Z i) (Z l) := ⟨_, rfl⟩
    rw [← hr] at hRr hru
    rw [← hu] at hru
    have hr0 : 0 < r := hR.trans_le hRr
    have hrB : r * u ≤ B := by
      refine hru.trans ?_
      rw [hB, hggR, hΛ', hCa]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hL0 _))
        (div_nonneg (mul_nonneg hq0.le hτ.le) hR.le)
      linarith [le_abs_self Ct]
    have hur : r / L.I.h ≤ u := by rw [hu, hr]; exact le_max_right _ _
    have hvu : ‖(Z i).2 - (Z l).2‖ ≤ u := by rw [hu]; exact le_max_left _ _
    have hrh : r ^ 2 ≤ L.I.h * B := by
      have h1 := (mul_le_mul_of_nonneg_left hur hr0.le).trans hrB
      rw [mul_div_assoc', div_le_iff₀ hh0] at h1
      nlinarith
    have hrs : r ≤ s := by
      rw [hs, ← Real.sqrt_sq hr0.le]
      exact Real.sqrt_le_sqrt (hrh.trans (mul_le_mul_of_nonneg_right hhh hB0.le))
    have hrN : r ≤ scRf N * (N : ℝ) ^ (6 : ℝ) := by
      have h1 : r ≤ 1 := by
        have : r ^ 2 ≤ 1 := hrh.trans (mul_le_one₀ hh1 hB0.le hB1)
        nlinarith
      refine h1.trans ?_
      have hR1 : (N : ℝ) ^ (-1 : ℝ) ≤ scRf N := by
        rw [stg_scRf_eq]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [eta])
      have h2 : (N : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ (6 : ℝ) ≤ scRf N * (N : ℝ) ^ (6 : ℝ) :=
        mul_le_mul_of_nonneg_right hR1 (Real.rpow_nonneg hN0.le _)
      refine le_trans ?_ h2
      rw [← Real.rpow_add hN0]
      exact Real.one_le_rpow hN1 (by norm_num)
    obtain ⟨e, heK, he1, he2⟩ := tasm_dyadic N h3 6 (scRf N) r hR hRr hrN
    rw [← hK] at heK
    have hre : rr ⟨e, heK⟩ = scRf N * 2 ^ e := by rw [hrr]; exact min_eq_left (he1.trans hrs)
    have h2r : r ≤ 2 * rr ⟨e, heK⟩ := by rw [hre]; exact he2.trans (le_of_eq (by rw [pow_succ]; ring))
    have hler : rr ⟨e, heK⟩ ≤ r := hre ▸ he1
    have hr_e := hrr0 ⟨e, heK⟩
    -- a visit
    have hvis : ∃ t ∈ Icc L.I.a L.I.b, ‖(F.E.φ t (L.I.from' back) (Z i)).1 -
        (F.E.φ t (L.I.from' back) (Z l)).1‖ ≤ 3 * rr ⟨e, heK⟩ := by
      obtain ⟨v, ⟨t, ht, rfl⟩, hv⟩ := Real.lt_sInf_add_pos
        (s := (fun u => max (F.E.ε N) ‖(L.I.path F.E back u (Z i)).1 - (L.I.path F.E back u (Z l)).1‖) ''
          Icc L.I.a L.I.b) ((nonempty_Icc.2 hab).image _) hr_e
      refine ⟨t, ht, ?_⟩
      have h1 : max (F.E.ε N) ‖(L.I.path F.E back t (Z i)).1 - (L.I.path F.E back t (Z l)).1‖ <
          r + rr ⟨e, heK⟩ := by rw [hr]; exact hv
      have h2 := (le_max_right _ _).trans_lt h1
      unfold Step.path at h2
      linarith
    have hlj' : i ≠ l := hNe.2.2.1
    refine ⟨⟨e, heK⟩, Finset.mem_univ _, ![i, j, l], ?_, rfl, rfl⟩
    rw [h𝒯]
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, hiS, hjS, hfine, hNe, ?_, ?_⟩
    · intro x y hxy
      fin_cases x <;> fin_cases y <;> first
        | rfl
        | exact absurd hxy (Ne.symm hne)
        | exact absurd hxy hne
        | exact absurd hxy hlj'
        | exact absurd hxy (Ne.symm hlj')
        | exact absurd hxy (Ne.symm hlj)
        | exact absurd hxy hlj
    · change ‖(Z i).2 - (Z l).2‖ ≤ B / rr ⟨e, heK⟩
      rw [le_div_iff₀ hr_e]
      have := mul_le_mul hvu hler hr_e.le ((norm_nonneg _).trans hvu)
      linarith [mul_comm u r]
    · obtain ⟨t, ht, hx⟩ := hvis
      have htθ : t ∈ Icc F.α F.θ := ⟨hL.start.trans ht.1, ht.2.trans (hL.suffix.trans hL.stop)⟩
      exact ⟨t, hwin t htθ (by linarith [ht.1]) (by linarith [ht.2]), hx⟩
  -- degree
  obtain ⟨d₁, hd₁⟩ : ∃ d : ℕ, d = ⌈C₀ * logScale N ^ m₀⌉₊ := ⟨_, rfl⟩
  obtain ⟨d₂, hd₂⟩ : ∃ d : ℕ, d = ⌈Λ₀⌉₊ := ⟨_, rfl⟩
  have hdeg : ∀ e v, ((𝒯 e).filter fun τ => ∃ i, τ i = v).card ≤ 3 * (d₁ * d₂) := by
    intro e v
    have hmem : ∀ τ ∈ 𝒯 e, τ 0 ∈ S ∧ τ 1 ∈ S ∧
        Fine F L back Z y κ z' (Icc L.I.b L.T') (τ 0) (τ 1) ∧ Ne F L back Z S₀ (τ 0) (τ 2) := by
      intro τ hτ
      rw [h𝒯] at hτ
      obtain ⟨-, -, h0, h1, hf, hn, -⟩ := Finset.mem_filter.1 hτ
      exact ⟨h0, h1, hf, hn⟩
    refine tasm_deg3 (fun v => F.ccomp (L.I.from' back) Z 20 v)
      (fun v => S₀.filter fun i => Ne F L back Z S₀ i v) d₁ d₂ (𝒯 e) (fun τ hτ => ?_) (fun τ hτ => ?_)
      (fun τ hτ => ?_) v
    · obtain ⟨-, -, hf, hn⟩ := hmem τ hτ
      have hkeep (i : Fin N) (hi : i ∈ S) : i ∉ O₂ :=
        fun hi' => hSO i hi (Finset.mem_union_left _ (Finset.mem_union_right _ hi'))
      have ht := hmem τ hτ
      have h1 := hAdjZ z' hz'ρ _ (hkeep _ ht.1) _ (hkeep _ ht.2.1) hf
      exact ⟨h1.1, h1.2, Finset.mem_filter.2 ⟨hn.2.1, mkt_Ne_comm F L back Z S₀ _ _ hn⟩,
        Finset.mem_filter.2 ⟨hn.1, hn⟩⟩
    · obtain ⟨h0, h1, -, -⟩ := hmem τ hτ
      have hc : ∀ x ∈ S, (F.ccomp (L.I.from' back) Z 20 x).card ≤ d₁ := fun x hx => by
        have : ((F.ccomp (L.I.from' back) Z 20 x).card : ℝ) ≤ (d₁ : ℝ) :=
          (hCo.comp x (hSS hx)).trans (hd₁ ▸ Nat.le_ceil _)
        exact_mod_cast this
      exact ⟨hc _ h0, hc _ h1⟩
    · obtain ⟨-, -, -, hn⟩ := hmem τ hτ
      have hc : ∀ x ∈ S₀, (S₀.filter fun i => Ne F L back Z S₀ i x).card ≤ d₂ := fun x hx => by
        have : ((S₀.filter fun i => Ne F L back Z S₀ i x).card : ℝ) ≤ (d₂ : ℝ) :=
          (mkt_ne_card_le F L back Z S₀ Λ₀ hdeg0 x hx).trans (hd₂ ▸ Nat.le_ceil _)
        exact_mod_cast this
      exact ⟨hc _ hn.1, hc _ hn.2.1⟩
  have hD : ((3 * (d₁ * d₂) : ℕ) : ℝ) ≤ 3 * (C₀ + 1) * Cb * logScale N ^ (m₀ + ml) := by
    have h1 : (d₁ : ℝ) ≤ (C₀ + 1) * logScale N ^ m₀ := by
      have h3' := (Nat.ceil_lt_add_one (mul_nonneg hC₀.le (pow_nonneg hL0 m₀))).le
      have h4' : 1 ≤ logScale N ^ m₀ := one_le_pow₀ hL1
      rw [hd₁]; linarith
    have h2 : (d₂ : ℝ) ≤ Cb * logScale N ^ ml := by
      have h3' := (Nat.ceil_lt_add_one hΛ₀0).le
      have h4' : 1 ≤ logScale N ^ ml := one_le_pow₀ hL1
      rw [hd₂, hCb]
      rw [hΛ₀] at h3' ⊢
      linarith
    have := mul_le_mul h1 h2 (Nat.cast_nonneg _) (mul_nonneg (by positivity) (pow_nonneg hL0 _))
    push_cast
    rw [pow_add]
    linarith
  -- each class
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (N : ℝ) ^ 2 * scTau N * z' * L.h' * gg N ^ 4 * scRf N ^ 2 := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = 90000 * C * logScale N ^ m * Λ' ^ 4 * ((3 * (d₁ * d₂) : ℕ) : ℝ) * Y := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by
    rw [hW]
    have := pow_nonneg hL0 m
    positivity
  have hclass : ∀ e ∈ Finset.univ, 2 * (charge N / z') * ((𝒯 e).card : ℝ) ≤ W := by
    intro e _
    have hmem : ∀ τ ∈ 𝒯 e, Function.Injective τ ∧ τ 0 ∈ S ∧ τ 1 ∈ S ∧
        Fine F L back Z y κ z' (Icc L.I.b L.T') (τ 0) (τ 1) ∧ Ne F L back Z S₀ (τ 0) (τ 2) ∧
        ‖(Z (τ 0)).2 - (Z (τ 2)).2‖ ≤ B / rr e ∧
        ∃ t ∈ Icc t₁ (t₁ + 8 * L.h'), ‖(F.E.φ t (L.I.from' back) (Z (τ 0))).1 -
          (F.E.φ t (L.I.from' back) (Z (τ 2))).1‖ ≤ 3 * rr e := by
      intro τ hτ
      rw [h𝒯] at hτ
      exact (Finset.mem_filter.1 hτ).2
    have hc := hcount e z' hz' (𝒯 e) (fun τ hτ i => by
        obtain ⟨-, h0, h1, -, hn, -⟩ := hmem τ hτ
        have hO0 : ∀ x ∈ S, x ∉ O := fun x hx h => hSO x hx (Finset.mem_union_left _ h)
        obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        · exact fun hm => hO0 _ h0 (Finset.mem_union_left _ hm)
        · exact fun hm => hO0 _ h1 (Finset.mem_union_left _ hm)
        · exact fun hm => hrem _ _ hn (fun h => hSO _ h0 (Finset.mem_union_right _ h))
            (Finset.mem_union_left _ hm))
      (fun τ hτ => by
        obtain ⟨hinj, h0, h1, hf, hn, hv, hx⟩ := hmem τ hτ
        refine ⟨hinj, hf, fun k => ?_, hv, hx⟩
        obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        · exact hpr.speed _ (hSS₀ h0)
        · exact hpr.speed _ (hSS₀ h1)
        · exact hpr.speed _ hn.2.1)
      _ (hdeg e)
    have hr_e := hrr0 e
    have hU0 : 0 < 5 * B / rr e := div_pos (by linarith) hr_e
    have hmin : (5 * B / rr e) * min 1 ((5 * B / rr e) ^ 3) ≤ (5 * B / rr e) ^ 4 := by
      have := mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) ((5 * B / rr e) ^ 3)) hU0.le
      exact this.trans (le_of_eq (by ring))
    rw [add_sub_cancel_left] at hc
    have hfac : 8 * L.h' * (3 * rr e) ^ 2 * ((5 * B / rr e) * min 1 ((5 * B / rr e) ^ 3)) ≤
        45000 * L.h' * B ^ 4 / scRf N ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hmin
        (show 0 ≤ 8 * L.h' * (3 * rr e) ^ 2 from mul_nonneg (by linarith) (sq_nonneg _))
      have e1 : 8 * L.h' * (3 * rr e) ^ 2 * (5 * B / rr e) ^ 4 = 45000 * L.h' * B ^ 4 / rr e ^ 2 := by
        field_simp
        ring
      refine h1.trans (e1.le.trans ?_)
      refine div_le_div_of_nonneg_left (mul_nonneg (by linarith) (pow_nonneg hB0.le _)) (by positivity) ?_
      exact pow_le_pow_left₀ hR.le (hrrR e) 2
    have hc' : ((𝒯 e).card : ℝ) ≤ C * logScale N ^ m * (z' / scRf N) ^ 2 *
        ((N : ℝ) ^ 3 * scTau N * scRf N ^ 2 * (45000 * L.h' * B ^ 4 / scRf N ^ 2)) *
          ((3 * (d₁ * d₂) : ℕ) : ℝ) := by
      refine hc.trans ?_
      have : 0 ≤ C * logScale N ^ m := mul_nonneg hC.le (pow_nonneg hL0 _)
      gcongr
    have hzq : 0 ≤ 2 * (charge N / z') := by positivity
    refine (mul_le_mul_of_nonneg_left hc' hzq).trans (le_of_eq ?_)
    rw [hW, hY, hB, hq]
    field_simp
    ring
  have hfin : 2 * (charge N / z') * (Pairs.card : ℝ) ≤ (K : ℝ) * W := by
    have h1 : (Pairs.card : ℝ) ≤ ∑ e : Fin K, ((𝒯 e).card : ℝ) := by exact_mod_cast hcover
    have hzq : 0 ≤ 2 * (charge N / z') := by positivity
    refine (mul_le_mul_of_nonneg_left h1 hzq).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum hclass).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine hfin.trans ?_
  have hKL : (K : ℝ) ≤ 14 * logScale N := by linarith
  have hYb : Y ≤ (N : ℝ) ^ (-(1 / 10 : ℝ)) * (likelihoodScale N * L.I.h) := by
    refine le_trans ?_ (stg_third_budget2 N (by omega) L.I.h L.h' hh0.le hlevel.2)
    rw [hY]
    have : z' ≤ scRho N := hz'ρ
    gcongr
  have hKW : (K : ℝ) * W ≤ (K0 * logScale N ^ (m + 1 + mt * 4 + m₀ + ml)) * Y := by
    have h1 : W ≤ 90000 * C * logScale N ^ m * Λ' ^ 4 * (3 * (C₀ + 1) * Cb * logScale N ^ (m₀ + ml)) * Y := by
      rw [hW]
      have : 0 ≤ 90000 * C * logScale N ^ m * Λ' ^ 4 :=
        mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hL0 _)) (by positivity)
      gcongr
    refine (mul_le_mul hKL h1 hW0 (by positivity)).trans (le_of_eq ?_)
    rw [hK0, hΛ']
    simp only [pow_add, pow_mul]
    ring
  refine hKW.trans ?_
  have hpoly : K0 * logScale N ^ (m + 1 + mt * 4 + m₀ + ml) ≤ (N : ℝ) ^ ((1 : ℝ) / 50) := h5 N (by omega)
  refine (mul_le_mul hpoly hYb hY0 (Real.rpow_nonneg hN0.le _)).trans ?_
  unfold tiny
  rw [← mul_assoc, ← Real.rpow_add hN0]
  refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)) ?_
  exact mul_nonneg hp0 hh0.le

end ChaosF.Proofs
