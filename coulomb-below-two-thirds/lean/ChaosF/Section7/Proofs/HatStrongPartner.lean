module

public import ChaosF.Section7.Proofs.HatStrongPairDegree
public import ChaosF.Section7.Proofs.ArrHatBase

public import ChaosF.Section7.Proofs.StgPairs
public import ChaosF.Section7.Proofs.StgBoundary
public import ChaosF.Section7.Proofs.StgBudget

/-! # Clause `partner` on one array (Part 3, point N).

Fine pairs with `pr ≤ Λ R_dir` or `pr · pu ≤ Λ q τ / R` are all met within `y(u) = max(Λ R_dir, 2 Λ q τ / (R u))`, where
`u` is the dyadic class of the relative speed.  `y(u) ∈ [R_dir, R]`, so `stg_boundary` counts them; only logarithms are
lost against the budget `N R_dir² ≤ N^{-10 η} p h`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set MeasureTheory Classical

set_option maxHeartbeats 800000 in
/-- Clause `partner` on one array. -/
theorem w2_hat_strong_partner_base (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hBoundary : w2_hat_StrongBoundary P Bs T pad Cf cf κ (a+2) χ) :
    arr_hat_Base P Bs T pad Cf cf a χ fun F L Z Y Λ Λ₁ c S₀ S => stg_partner F L false Z Y κ Λ Λ₁ c S₀ S := by
  have hκ0 : 0 < κ := by linarith
  intro Cl ml Ct mt C₀ m₀ hC₀
  obtain ⟨C, hC, m, N₁, hbd⟩ := hBoundary
  obtain ⟨Cj,hCj,mj,N₆,hAdj⟩ := arr_hat_adj P hP Bs T pad Cf cf κ χ hχ hκ (a+2) (by linarith)
  obtain ⟨N₂, hsc⟩ := stg_pair_scales P Bs T pad Cf cf κ
  obtain ⟨Ca, hCa⟩ : ∃ Ca : ℝ, Ca = |Ct| + 1 := ⟨_, rfl⟩
  have hCa1 : 1 ≤ Ca := by rw [hCa]; linarith [abs_nonneg Ct]
  have hCa0 : 0 < Ca := zero_lt_one.trans_le hCa1
  obtain ⟨N₃, h3'⟩ := tasm_log_le Ca hCa0 mt (78393 * eta) (by norm_num [eta])
  obtain ⟨N₄, h4'⟩ := tasm_log_le (8 * Ca) (by positivity) mt (6356 * eta) (by norm_num [eta])
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = 14 * 160 * C * Ca ^ 2 * (2 * (C₀ + 1)) := ⟨_, rfl⟩
  have hK00 : 0 < K0 := by rw [hK0]; positivity
  obtain ⟨N₅, h5'⟩ := tasm_log_le K0 hK00 (1 + mt * 2 + 6 + m₀) (1 / 200000) (by norm_num)
  let mU := max m mj
  refine ⟨C+Cj, 1/200000, by positivity, by norm_num, mU, N₁+N₂+N₃+N₄+N₅+N₆+3, ?_⟩
  intro F N L hN hS hout
  let back := false
  have hL := hout.1
  have h3 : 3 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast h3
  obtain ⟨hτpad, hsm, hlog, hκρ⟩ := hsc F N _ (by omega) hS
  obtain ⟨hL1, hlogL, -⟩ := tasm_logScale N h3
  have hL0 : 0 ≤ logScale N := zero_le_one.trans hL1
  have hab := hL.order
  have ha1 : L.I.a ∈ Icc F.α F.θ := ⟨hL.start, (hab.trans hL.suffix).trans hL.stop⟩
  have hp := (tut_log_le_p N (by omega)).2
  have he : a+1+1 = a+2 := by ring
  have hBd := hbd F N L (by omega) hS ⟨_,hout⟩
  have hAd := hAdj F N L (by omega) hS ⟨_,hout⟩
  refine arr_hat_mono (arr_hat_inter (a := a+1) hp (he ▸ hBd) (he ▸ hAd)) ?_
  intro Zh ξ H
  let Z := shift Zh ξ
  let Y₀ := arr_hat_y F L χ Zh Z
  obtain ⟨O₁,hO₁,hcount⟩ := H.1
  obtain ⟨O₂,hO₂,hAdjZ⟩ := H.2
  let O := O₁ ∪ O₂
  have hp0 : 0 ≤ likelihoodScale N := zero_le_one.trans hp
  have hlog0 : 0 ≤ Real.log N := by linarith
  dsimp only
  intro S₀ hpr _
  refine ⟨O, ?_, fun S S' hSS₀ hSO hSS hCo Λ₁ _ => ?_⟩
  · have hcard : (O.card : ℝ) ≤ (O₁.card : ℝ)+(O₂.card : ℝ) := by exact_mod_cast Finset.card_union_le O₁ O₂
    refine (hcard.trans (add_le_add hO₁ hO₂)).trans ?_
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ hp0
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hlog0 hlogL m).trans
      (pow_le_pow_right₀ hL1 (le_max_left _ _))) hC.le)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (le_max_right _ _)) hCj.le)
  have hkeep₁ (i : Fin N) (hi : i ∈ S) : i ∉ O₁ := fun hm => hSO i hi (Finset.mem_union_left _ hm)
  have hkeep₂ (i : Fin N) (hi : i ∈ S) : i ∉ O₂ := fun hm => hSO i hi (Finset.mem_union_right _ hm)
  intro z hz
  obtain ⟨z', hz', hz0, hzz, hz'z, hz'ρ⟩ := tasm_shell F.E N (by omega) z hz
  have hz'0 : 0 < z' := hz0.trans_le hzz
  have hz'I : z' ∈ Icc (F.E.ε N) (scRho N) := ⟨hz.1.trans hzz, hz'ρ⟩
  have hspeed : ∀ i ∈ S, ‖(Z i).2‖ ≤ logScale N ^ 2 := fun i hi => hpr.speed i (hSS₀ hi)
  -- scales
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hN0 _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hN0 _
  have hbf : 0 < scBf N := Real.rpow_pos_of_pos hN0 _
  have hq : charge N = (N : ℝ)⁻¹ := rfl
  have hq0 : 0 < charge N := by rw [hq]; positivity
  obtain ⟨Rd, hRd⟩ : ∃ Rd : ℝ, Rd = scRdir N := ⟨_, rfl⟩
  have hRd0 : 0 < Rd := by rw [hRd, stg_scRdir_eq N hN0]; positivity
  obtain ⟨Gq, hGq⟩ : ∃ Gq : ℝ, Gq = charge N * scTau N / scRf N := ⟨_, rfl⟩
  have hGq0 : 0 < Gq := by rw [hGq]; positivity
  have hGqe : Gq = (N : ℝ) ^ ((-598275 : ℝ) * eta) := by
    rw [hGq, stg_charge_eq, stg_scTau_eq, stg_scRf_eq, div_eq_mul_inv, ← Real.rpow_neg hN0.le,
      ← Real.rpow_add hN0, ← Real.rpow_add hN0]
    congr 1
    simp only [eta]
    norm_num
  have hGqRd : Gq ≤ Rd := by
    rw [hGqe, hRd, stg_scRdir_eq N hN0]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [eta])
  obtain ⟨Λ', hΛ'⟩ : ∃ Λ' : ℝ, Λ' = Ca * logScale N ^ mt := ⟨_, rfl⟩
  have hΛ'1 : 1 ≤ Λ' := by rw [hΛ']; exact one_le_mul_of_one_le_of_one_le hCa1 (one_le_pow₀ hL1)
  have hΛ'0 : 0 < Λ' := zero_lt_one.trans_le hΛ'1
  have hΛΛ : Ct * logScale N ^ mt ≤ Λ' := by
    rw [hΛ', hCa]
    exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self Ct]) (pow_nonneg hL0 _)
  obtain ⟨y, hy⟩ : ∃ y : ℝ → ℝ, y = fun u => max (Λ' * Rd) (2 * Λ' * Gq / u) := ⟨_, rfl⟩
  have hyR : ∀ u : ℝ, scBf N / 4 ≤ u → y u ∈ Icc (scRdir N) (scRf N) := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le (by linarith) hu
    rw [hy]
    dsimp only
    refine ⟨?_, max_le ?_ ?_⟩
    · rw [← hRd]
      exact (le_mul_of_one_le_left hRd0.le hΛ'1).trans (le_max_left _ _)
    · have h1 : Λ' ≤ (N : ℝ) ^ (78393 * eta) := hΛ' ▸ h3' N (by omega)
      have e : Rd = scRf N * (N : ℝ) ^ ((-78393 : ℝ) * eta) := by
        rw [hRd, scRdir, stg_powScale_eq]
        congr 2
        norm_num
      have e1 : (N : ℝ) ^ (78393 * eta) * (N : ℝ) ^ ((-78393 : ℝ) * eta) = 1 := by
        rw [← Real.rpow_add hN0, show (78393 : ℝ) * eta + (-78393) * eta = 0 by ring, Real.rpow_zero]
      rw [e]
      have h2 := mul_le_mul_of_nonneg_right h1
        (mul_nonneg hR.le (Real.rpow_nonneg hN0.le ((-78393 : ℝ) * eta)))
      refine h2.trans (le_of_eq ?_)
      linear_combination scRf N * e1
    · rw [div_le_iff₀ hu0]
      have h1 : 8 * Λ' ≤ (N : ℝ) ^ (6356 * eta) := by
        have := h4' N (by omega)
        rw [hΛ']
        linarith
      have h2 : 8 * Λ' * Gq ≤ scRf N * scBf N := by
        refine (mul_le_mul_of_nonneg_right h1 hGq0.le).trans (le_of_eq ?_)
        have e : scBf N = (N : ℝ) ^ ((-90000 : ℝ) * eta) := by
          rw [scBf, stg_powScale_eq]
          norm_num
        rw [hGqe, e, stg_scRf_eq, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
        congr 1
        ring
      have h3'' := mul_le_mul_of_nonneg_left hu hR.le
      nlinarith
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈2 * (6 : ℝ) * Real.log N⌉₊ + 1 := ⟨_, rfl⟩
  have hKL : (K : ℝ) ≤ 14 * logScale N := by
    have h1 : (K : ℝ) ≤ 14 * Real.log N := by
      rw [hK]
      refine (tasm_dyadic_card N h3 6 (by norm_num)).trans_eq ?_
      norm_num
    linarith
  obtain ⟨uu, huu⟩ : ∃ uu : Fin K → ℝ, uu = fun e : Fin K => scBf N / 4 * 2 ^ (e : ℕ) := ⟨_, rfl⟩
  have huulo : ∀ e, scBf N / 4 ≤ uu e := fun e => by
    rw [huu]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have huu0 : ∀ e, 0 < uu e := fun e => lt_of_lt_of_le (by positivity) (huulo e)
  obtain ⟨𝒯, h𝒯⟩ : ∃ 𝒯 : Fin K → Finset (Fin 2 → Fin N), 𝒯 = fun e => Finset.univ.filter fun τ =>
      Function.Injective τ ∧ τ 0 ∈ S ∧ τ 1 ∈ S ∧ uu e ≤ spd F L back Z (τ 0) (τ 1) ∧
      spd F L back Z (τ 0) (τ 1) ≤ 2 * uu e ∧ L.I.pr F.E back (Z (τ 0)) (Z (τ 1)) ≤ y (uu e) ∧
      Fine F L back Z Y₀ κ z' (Icc L.I.b L.T') (τ 0) (τ 1) := ⟨_, rfl⟩
  have hmem : ∀ e, ∀ τ ∈ 𝒯 e, Function.Injective τ ∧ τ 0 ∈ S ∧ τ 1 ∈ S ∧ uu e ≤ spd F L back Z (τ 0) (τ 1) ∧
      spd F L back Z (τ 0) (τ 1) ≤ 2 * uu e ∧ L.I.pr F.E back (Z (τ 0)) (Z (τ 1)) ≤ y (uu e) ∧
      Fine F L back Z Y₀ κ z' (Icc L.I.b L.T') (τ 0) (τ 1) := fun e τ hτ => by
    rw [h𝒯] at hτ
    exact (Finset.mem_filter.1 hτ).2
  -- the sum
  obtain ⟨Pr, hPr⟩ : ∃ Pr : Fin N → Fin N → Prop, Pr = fun i j =>
      L.I.pr F.E back (Z i) (Z j) ≤ Ct * logScale N ^ mt * scRdir N ∨
      L.I.pr F.E back (Z i) (Z j) * L.I.pu F.E back (Z i) (Z j) ≤
        Ct * logScale N ^ mt * (charge N * scTau N / scRf N) := ⟨_, rfl⟩
  have hzq : 0 ≤ 2 * (charge N / z') := by positivity
  have hsum : ∑ i ∈ S, ∑ j ∈ S.erase i, (if Pr i j then
        Uw F L back Z Y₀ κ z (Icc L.I.b L.T') i j else 0) ≤
      ∑ e : Fin K, 2 * (charge N / z') * ((𝒯 e).card : ℝ) := by
    refine stg_pair_sum S
      (fun i j => Pr i j ∧ Fine F L back Z Y₀ κ z' (Icc L.I.b L.T') i j) _ 𝒯
      (fun _ => 2 * (charge N / z')) (fun _ => hzq) (fun i hi j hj hne hp => ?_) (fun i hi j hj hne hp => ?_)
    · obtain ⟨hp, hf⟩ := hp
      obtain ⟨hsp1, hsp2, hsp3⟩ := stg_pair_speed F L back Z P Bs T pad Cf cf κ z' hS hτpad hsm hlog _ _ i j
        (hspeed i hi) (hspeed j hj) hf h3
      have hlo : scBf N / 4 ≤ spd F L back Z i j := by linarith
      have hup : spd F L back Z i j ≤ scBf N / 4 * (N : ℝ) ^ (6 : ℝ) := by
        refine hsp2.trans ?_
        have h1 := Real.log_le_self hN0.le
        have h2 : Real.log N ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ hlog0 h1 2
        have h4 : (N : ℝ) ^ (-1 : ℝ) ≤ scBf N := by
          have e : scBf N = (N : ℝ) ^ ((-90000 : ℝ) * eta) := by
            rw [scBf, stg_powScale_eq]
            norm_num
          rw [e]
          exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [eta])
        have h5 : (N : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ (6 : ℝ) = (N : ℝ) ^ 5 := by
          rw [← Real.rpow_add hN0, ← Real.rpow_natCast (N : ℝ) 5]
          norm_num
        have h6 := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hN0.le (6 : ℝ))
        rw [h5] at h6
        have h7 : 16 * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 5 := by
          rw [show (N : ℝ) ^ 5 = N ^ 3 * N ^ 2 by ring]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact (show (16 : ℝ) ≤ 3 ^ 3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hN3 3)
        linarith
      obtain ⟨e, heK, he1, he2⟩ := tasm_dyadic N h3 6 (scBf N / 4) (spd F L back Z i j) (by positivity) hlo hup
      rw [← hK] at heK
      have hue : uu ⟨e, heK⟩ = scBf N / 4 * 2 ^ e := by rw [huu]
      have h2u : spd F L back Z i j ≤ 2 * uu ⟨e, heK⟩ := by
        rw [hue]
        exact he2.trans (le_of_eq (by rw [pow_succ]; ring))
      have h1u : uu ⟨e, heK⟩ ≤ spd F L back Z i j := hue ▸ he1
      have hu0 := huu0 ⟨e, heK⟩
      have hv := (hsp3 _ (huulo ⟨e, heK⟩) h1u h2u).1
      have hpr0 : 0 < L.I.pr F.E back (Z i) (Z j) := by
        refine (stg_eps_pos F N (by omega)).trans_le (le_csInf ((nonempty_Icc.2 hab).image _) ?_)
        rintro v ⟨t,ht,rfl⟩
        exact le_max_left _ _
      have hry : L.I.pr F.E back (Z i) (Z j) ≤ y (uu ⟨e, heK⟩) := by
        rw [hPr] at hp
        rw [hy]
        dsimp only
        rcases hp with h | h
        · refine le_trans (h.trans ?_) (le_max_left _ _)
          rw [← hRd]
          exact mul_le_mul_of_nonneg_right hΛΛ hRd0.le
        · refine le_trans ?_ (le_max_right _ _)
          rw [le_div_iff₀ hu0]
          have hpu : uu ⟨e, heK⟩ / 2 ≤ L.I.pu F.E back (Z i) (Z j) := hv.trans (le_max_left _ _)
          have h1 := mul_le_mul_of_nonneg_left hpu hpr0.le
          have h2 : Ct * logScale N ^ mt * (charge N * scTau N / scRf N) ≤ Λ' * Gq := by
            rw [hGq]
            exact mul_le_mul_of_nonneg_right hΛΛ (hGq ▸ hGq0.le)
          linarith
      have hij : i ≠ j := hf.1
      refine ⟨⟨e, heK⟩, ?_, ?_⟩
      · rw [h𝒯]
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, hi, hj, h1u, h2u, hry, hf⟩
        intro x y' hxy
        fin_cases x <;> fin_cases y' <;> first
          | rfl
          | exact absurd hxy hij
          | exact absurd hxy.symm hij
      · have hsh := tut_shell_fine F N L back Z κ hκ0.le Y₀ z z' hz0 (Icc L.I.b L.T') hzz hz'z i j
        split_ifs
        · exact hsh.2
    · split_ifs with h
      · have hsh := tut_shell_fine F N L back Z κ hκ0.le Y₀ z z' hz0 (Icc L.I.b L.T') hzz hz'z i j
        unfold Uw
        rw [ite_eq_right]
        exact fun hf => hp ⟨h, hsh.1 hf⟩
      · rfl
  suffices hmain : ∑ e : Fin K, 2 * (charge N / z') * ((𝒯 e).card : ℝ) ≤ tiny L (1 / 200000) by
    refine le_trans (le_of_eq ?_) (hsum.trans hmain)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter, hPr]
    congr!
  -- each class
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = ⌈C₀ * logScale N ^ m₀⌉₊ := ⟨_, rfl⟩
  have hdle : ((2 * d : ℕ) : ℝ) ≤ 2 * (C₀ + 1) * logScale N ^ m₀ := by
    have h3'' := (Nat.ceil_lt_add_one (mul_nonneg hC₀.le (pow_nonneg hL0 m₀))).le
    have h4'' : 1 ≤ logScale N ^ m₀ := one_le_pow₀ hL1
    have : (d : ℝ) ≤ (C₀ + 1) * logScale N ^ m₀ := by rw [hd]; linarith
    push_cast
    linarith
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = 160 * C * Λ' ^ 2 * logScale N ^ 6 * (2 * (C₀ + 1) * logScale N ^ m₀) *
      ((N : ℝ) * Rd ^ 2) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by
    rw [hW]
    have := pow_nonneg hL0 m₀
    positivity
  have hclass : ∀ e ∈ (Finset.univ : Finset (Fin K)), 2 * (charge N / z') * ((𝒯 e).card : ℝ) ≤ W := by
    intro e _
    rcases Finset.eq_empty_or_nonempty (𝒯 e) with h | ⟨τ₀, hτ₀⟩
    · rw [h, Finset.card_empty, Nat.cast_zero, mul_zero]
      exact hW0
    obtain ⟨-, h00, h01, hu1, hu2, -, hf0⟩ := hmem e τ₀ hτ₀
    have hu4 : uu e ≤ 4 * Real.log N ^ 2 := hu1.trans (stg_pair_speed F L back Z P Bs T pad Cf cf κ z' hS
      hτpad hsm hlog _ _ _ _ (hspeed _ h00) (hspeed _ h01) hf0 h3).2.1
    have hu0 := huu0 e
    have hyI := hyR (uu e) (huulo e)
    have hc := hcount (y (uu e)) hyI (uu e) ⟨huulo e, hu4⟩ z' hz'I (𝒯 e) (fun τ hτ => by
        obtain ⟨hinj, h0, h1, h2, h4, h5, h6⟩ := hmem e τ hτ
        refine ⟨hinj, fun i => ?_, h2, h4, h5, h6⟩
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · exact hkeep₁ _ h0
        · exact hkeep₁ _ h1)
      ⟨_, S', hCo, fun τ hτ i => by
        obtain ⟨-, h0, h1, -⟩ := hmem e τ hτ
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · exact hSS h0
        · exact hSS h1⟩
      (2 * d) (fun v => hd ▸ w2_hat_strong_pair_degree F L back Z Y₀ κ z' C₀ m₀ S S' hSS hCo (𝒯 e) (fun τ hτ => by
          obtain ⟨-, h0, h1, -, -, -, h6⟩ := hmem e τ hτ
          exact ⟨h0, h1, h6⟩) (fun i hi j hj hf => hAdjZ z' hz'ρ i (hkeep₂ i hi) j (hkeep₂ j hj) hf) v)
    obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = y (uu e) := ⟨_, rfl⟩
    rw [← hY] at hc hyI
    have hY0 : 0 ≤ Y := le_trans (hRd ▸ hRd0.le) hyI.1
    have hc' : ((𝒯 e).card : ℝ) ≤ C * (N : ℝ) ^ 2 * Y * z' * Y * uu e ^ 3 * ((2 * d : ℕ) : ℝ) := by
      refine hc.trans ?_
      have : 0 ≤ C * (N : ℝ) ^ 2 * Y * z' := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (min_le_left _ _) this) (pow_nonneg hu0.le 3)) (Nat.cast_nonneg _)
    have hlogS : Real.log N ^ 2 ≤ logScale N ^ 2 := pow_le_pow_left₀ hlog0 hlogL 2
    have hL2 : 1 ≤ logScale N ^ 2 := one_le_pow₀ hL1
    have huL : uu e ≤ 4 * logScale N ^ 2 := by linarith
    have hYu : Y ^ 2 * uu e ^ 3 ≤ 80 * Λ' ^ 2 * Rd ^ 2 * logScale N ^ 6 := by
      have h1 : Y ^ 2 ≤ (Λ' * Rd) ^ 2 + (2 * Λ' * Gq / uu e) ^ 2 := by
        rw [hY, hy]
        dsimp only
        rcases max_choice (Λ' * Rd) (2 * Λ' * Gq / uu e) with h | h <;> rw [h]
        · exact le_add_of_nonneg_right (sq_nonneg _)
        · exact le_add_of_nonneg_left (sq_nonneg _)
      have h2 : Y ^ 2 * uu e ^ 3 ≤ (Λ' * Rd) ^ 2 * uu e ^ 3 + 4 * Λ' ^ 2 * Gq ^ 2 * uu e := by
        refine (mul_le_mul_of_nonneg_right h1 (pow_nonneg hu0.le 3)).trans (le_of_eq ?_)
        have := hu0.ne'
        field_simp
        ring
      have h4'' : 4 * Λ' ^ 2 * Gq ^ 2 * uu e ≤ 4 * Λ' ^ 2 * Rd ^ 2 * uu e := by
        have := pow_le_pow_left₀ hGq0.le hGqRd 2
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity)) hu0.le
      have h5'' : uu e ^ 3 + 4 * uu e ≤ 80 * logScale N ^ 6 := by
        have h6 : uu e ^ 3 ≤ (4 * logScale N ^ 2) ^ 3 := pow_le_pow_left₀ hu0.le huL 3
        have h7 : logScale N ^ 2 ≤ logScale N ^ 6 := pow_le_pow_right₀ hL1 (by norm_num)
        have e : (4 * logScale N ^ 2) ^ 3 = 64 * logScale N ^ 6 := by ring
        linarith
      have h8 := mul_le_mul_of_nonneg_left h5'' (show 0 ≤ Λ' ^ 2 * Rd ^ 2 by positivity)
      have e1 : (Λ' * Rd) ^ 2 * uu e ^ 3 + 4 * Λ' ^ 2 * Rd ^ 2 * uu e =
          Λ' ^ 2 * Rd ^ 2 * (uu e ^ 3 + 4 * uu e) := by ring
      have e2 : Λ' ^ 2 * Rd ^ 2 * (80 * logScale N ^ 6) = 80 * Λ' ^ 2 * Rd ^ 2 * logScale N ^ 6 := by ring
      linarith
    refine (mul_le_mul_of_nonneg_left hc' hzq).trans ?_
    have e1 : 2 * (charge N / z') * (C * (N : ℝ) ^ 2 * Y * z' * Y * uu e ^ 3 * ((2 * d : ℕ) : ℝ)) =
        (2 * C * N * ((2 * d : ℕ) : ℝ)) * (Y ^ 2 * uu e ^ 3) := by
      rw [hq]
      field_simp
    rw [e1]
    refine (mul_le_mul_of_nonneg_left hYu (by positivity)).trans ?_
    have e2 : (2 * C * N * ((2 * d : ℕ) : ℝ)) * (80 * Λ' ^ 2 * Rd ^ 2 * logScale N ^ 6) =
        160 * C * Λ' ^ 2 * logScale N ^ 6 * ((2 * d : ℕ) : ℝ) * ((N : ℝ) * Rd ^ 2) := by ring
    rw [e2, hW]
    have : 0 ≤ 160 * C * Λ' ^ 2 * logScale N ^ 6 := mul_nonneg (by positivity) (pow_nonneg hL0 _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdle this)
      (mul_nonneg hN0.le (sq_nonneg _))
  refine (Finset.sum_le_sum hclass).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- the budget
  have hh : scH N ≤ L.I.h := by
    rcases hL.level with ⟨hh, -, -, -⟩ | ⟨hh, -, -, -⟩
    · rw [hh]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (mul_le_mul_of_nonneg_right
        (show (((-260880 : ℤ)) : ℝ) ≤ ((-219583 : ℤ) : ℝ) by norm_num) (by norm_num [eta]))
    · exact hh.ge
  have hbudget := stg_partner_budget N (by omega) L.I.h hh
  rw [← hRd] at hbudget
  have hh0 : 0 ≤ L.I.h := le_trans (Real.rpow_nonneg hN0.le _) hh
  have hKW : (K : ℝ) * W ≤ (K0 * logScale N ^ (1 + mt * 2 + 6 + m₀)) * ((N : ℝ) * Rd ^ 2) := by
    refine (mul_le_mul_of_nonneg_right hKL hW0).trans (le_of_eq ?_)
    rw [hW, hK0, hΛ']
    simp only [pow_add, pow_mul]
    ring
  refine hKW.trans ?_
  have hpoly : K0 * logScale N ^ (1 + mt * 2 + 6 + m₀) ≤ (N : ℝ) ^ ((1 : ℝ) / 200000) := h5' N (by omega)
  refine (mul_le_mul hpoly hbudget (mul_nonneg hN0.le (sq_nonneg _)) (Real.rpow_nonneg hN0.le _)).trans
    (le_of_eq ?_)
  unfold tiny
  rw [← mul_assoc, ← Real.rpow_add hN0]
  congr 2
  norm_num

end ChaosF.Proofs
