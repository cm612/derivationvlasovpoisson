module

public import ChaosF.Section7.Proofs.ArrHatMksCount

/-! # The inverse squared distance clause of the translated marked sums -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

theorem arr_hat_mks_edge (P : Prof) (_hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hκ : 1 ≤ κ) (ha : 0<a) (hClass : arr_hat_Class P Bs T pad Cf cf κ χ)
    (hadj : arr_hat_Adj P Bs T pad Cf cf κ χ) :
    arr_hat_Base P Bs T pad Cf cf a χ fun F L Z y _ Λ₁ _ _ S => mks_EdgeP F L false Z y κ Λ₁ S := by
  have hκ0 : 0 < κ := by linarith
  intro Cl ml Ct mt C₀ m₀ hC₀
  obtain ⟨C, hC, m, N₁, hcl⟩ := arr_hat_mks_triple P Bs T pad Cf cf κ χ hClass (a+1+1) (by linarith) 4 14 1
  obtain ⟨N₂, hlev⟩ := tasm_level (10 * Cf)
  obtain ⟨Cj, hCj, mj, N₃, hAdj⟩ := hadj (a+1+1) (by linarith)
  let Kbudget := 94500000 * C * (C₀+1)^2
  let M := max (m+5+2*m₀) mj
  have hC₁ : C ≤ Kbudget := by
    have h1 : (1:ℝ) ≤ (C₀+1)^2 := one_le_pow₀ (by linarith)
    unfold Kbudget
    nlinarith [mul_le_mul_of_nonneg_left h1 hC.le]
  refine ⟨Kbudget+Cj, 1, by unfold Kbudget; positivity, one_pos, M, N₁+N₂+N₃+3, ?_⟩
  intro F N L hN hS hout
  have hL := hout.1
  have h3 : 3 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast h3
  -- scales
  obtain ⟨hL1, hlogL, -⟩ := tasm_logScale N h3
  have hL2 : 1 ≤ logScale N ^ 2 := one_le_pow₀ hL1
  have hL0 : 0 ≤ logScale N := zero_le_one.trans hL1
  have hlog1 := tcl_log_ge_one N h3
  obtain ⟨hh0, hhh, h8, hRh, hchτ⟩ := hlev F N L _ (by omega) hL
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hN0 _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hN0 _
  have hτ1 : scTau N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
  obtain ⟨lo, hlo⟩ : ∃ lo : ℝ, lo = scRf N / L.h' := ⟨_, rfl⟩
  have hlo0 : 0 < lo := by rw [hlo]; exact div_pos hR hh0
  have hlo1 : lo ≤ 1 := by rw [hlo, div_le_one hh0]; exact hRh
  have hloh : lo * L.h' = scRf N := by rw [hlo, div_mul_cancel₀ _ hh0.ne']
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
  obtain ⟨E, hE⟩ : ∃ E : Finset (Fin K), E = Finset.univ.filter fun e : Fin K => lo * 2 ^ (e : ℕ) ≤ 3 * logScale N ^ 2 :=
    ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : Fin K → ℝ, u = fun e : Fin K => min (lo * 2 ^ (e : ℕ)) (3 * logScale N ^ 2) := ⟨_, rfl⟩
  have hulo : ∀ e, lo ≤ u e := fun e => by
    rw [hu]
    exact le_min (le_mul_of_one_le_right hlo0.le (one_le_pow₀ (by norm_num))) (by linarith)
  have hu0 : ∀ e, 0 < u e := fun e => hlo0.trans_le (hulo e)
  have hu3 : ∀ e, u e ≤ 3 * logScale N ^ 2 := fun e => by rw [hu]; exact min_le_right _ _
  obtain ⟨t₁, ht1, ht2, hwin⟩ := tasm_window F L _ hL h8 hhh hS.ok.length hh0
  have hTriple := hcl F N L (by omega) hS ⟨_, hout⟩ (Fin K) (by rw [Fintype.card_fin]; exact hKN) (by rw [Fintype.card_fin, pow_one]; exact hKlog)
    (fun _ => t₁) (fun _ => t₁ + 8 * L.h') (fun _ => 5 * scRf N) (fun e => 2 * u e) (fun e => 5 * u e) (fun e => by
      have hRu : scRf N ≤ u e * L.h' := by
        rw [← hloh]; exact mul_le_mul_of_nonneg_right (hulo e) hh0.le
      refine ⟨ht1, by linarith, ht2, by linarith, by linarith [hu0 e], ?_, ?_⟩
      · rw [add_sub_cancel_left]
        have e1 : 8 * L.h' * (5 * u e) = 40 * (u e * L.h') := by ring
        linarith
      · have hCτ : 0 ≤ 10 * Cf * L.h' * scTau N * lo := by
          have := hS.env.data.C_pos
          positivity
        have e1 : Cf * scTau N * (5 * scRf N) = (10 * Cf * L.h' * scTau N * lo) / 2 := by
          rw [← hloh]; ring
        have := mul_le_mul_of_nonneg_right hchτ hlo0.le
        rw [e1]; linarith [hulo e])
  have hAdj' := hAdj F N L (by omega) hS ⟨_, hout⟩
  refine arr_hat_mono (arr_hat_inter (a := a+1) (tut_log_le_p N (by omega)).2 hTriple hAdj') ?_
  intro Zh ξ h
  let Z := shift Zh ξ
  let y := arr_hat_y F L χ Zh Z
  obtain ⟨O₁, hO₁, hcount⟩ := h.1
  obtain ⟨O₂, hO₂, hAdjZ⟩ := h.2
  let O := O₁ ∪ O₂
  have hp0 : 0 ≤ likelihoodScale N := zero_le_one.trans (tut_log_le_p N (by omega)).2
  dsimp only
  intro S₀ _ _
  refine ⟨O, ?_, fun S S' _ hSO hSS hCo Λ₁ hΛ => ?_⟩
  · have hp₁ : C * logScale N ^ m ≤ Kbudget * logScale N ^ M :=
      mul_le_mul hC₁ (pow_le_pow_right₀ hL1 (by unfold M; omega)) (pow_nonneg hL0 _) (by unfold Kbudget; positivity)
    have hp₂ : Cj * logScale N ^ mj ≤ Cj * logScale N ^ M :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (le_max_right _ _)) hCj.le
    have hcard : (O.card : ℝ) ≤ (O₁.card : ℝ) + (O₂.card : ℝ) := by exact_mod_cast Finset.card_union_le O₁ O₂
    have ha₁ := hO₁.trans (mul_le_mul_of_nonneg_right hp₁ hp0)
    have ha₂ := hO₂.trans (mul_le_mul_of_nonneg_right hp₂ hp0)
    linarith only [hcard, ha₁, ha₂]
  have hΛ' : Kbudget * logScale N ^ (m+5+2*m₀) ≤ Λ₁ := by
    refine (mul_le_mul ?_ (pow_le_pow_right₀ hL1 (le_max_left _ _)) (pow_nonneg hL0 _) (by unfold Kbudget; positivity)).trans hΛ
    linarith only [hCj]
  have hOa (i : Fin N) (hi : i ∈ S) : i ∉ O₁ := fun hm => hSO i hi (Finset.mem_union_left _ hm)
  have hOb (i : Fin N) (hi : i ∈ S) : i ∉ O₂ := fun hm => hSO i hi (Finset.mem_union_right _ hm)
  -- the sum
  intro z hz
  obtain ⟨z', hz', hz0, hzz, hz'z, hz'ρ⟩ := tasm_shell F.E N (by omega) z hz
  have hz'0 : 0 < z' := hz0.trans_le hzz
  have hq : charge N = (N : ℝ)⁻¹ := rfl
  have hq0 : 0 ≤ 2 * (charge N / z') := by rw [hq]; positivity
  have hw0 : ∀ i k : Fin N, 0 ≤ charge N / (scRf N * max (scRf N / L.h') ‖(Z i).2 - (Z k).2‖ ^ 2) :=
    fun i k => by rw [hq]; positivity
  refine (tasm_sum_shell F L false Z κ hκ0.le y z z' hz0 (Icc L.I.b L.T') hzz hz'z S
    (fun i j => ∑ k ∈ ((S.erase i).erase j).filter (Marked' F L false Z i),
      charge N / (scRf N * max (scRf N / L.h') ‖(Z i).2 - (Z k).2‖ ^ 2))
    (fun i _ => Finset.sum_nonneg fun k _ => hw0 i k)).trans ?_
  obtain ⟨W, hW⟩ : ∃ W : Fin K → ℝ, W = fun e => charge N / (scRf N * u e ^ 2) := ⟨_, rfl⟩
  have hW0 : ∀ e, 0 ≤ W e := fun e => by
    have := hu0 e
    rw [hW, hq]; positivity
  have hsp : ∀ i ∈ S, ‖(Z i).2‖ ≤ logScale N ^ 2 := fun i hi => hCo.speed _ (hSS hi)
  have hcov := tasm_weighted_triple E S (Fine F L false Z y κ z' (Icc L.I.b L.T'))
    (fun i _ k => Marked' F L false Z i k)
    (fun e i _ k => u e ≤ max lo ‖(Z i).2 - (Z k).2‖ ∧ max lo ‖(Z i).2 - (Z k).2‖ ≤ 2 * u e)
    (fun i _ k => charge N / (scRf N * max (scRf N / L.h') ‖(Z i).2 - (Z k).2‖ ^ 2)) W
    (fun e _ => hW0 e) (fun i hi j _ k hk _ _ _ _ _ => by
      obtain ⟨d, hd⟩ : ∃ d : ℝ, d = max lo ‖(Z i).2 - (Z k).2‖ := ⟨_, rfl⟩
      have hdlo : lo ≤ d := hd ▸ le_max_left _ _
      have hd3 : d ≤ 3 * logScale N ^ 2 := by
        have h2 := norm_sub_le (Z i).2 (Z k).2
        rw [hd]
        exact max_le (by linarith) (by linarith [hsp i hi, hsp k hk])
      have hdN : d ≤ lo * (N : ℝ) ^ (6 : ℝ) := by
        have hR1 : (N : ℝ)⁻¹ ≤ scRf N := by
          rw [← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [eta])
        have hh1 : L.h' ≤ 1 := by linarith
        have hRlo : scRf N ≤ lo := by
          rw [← hloh]; exact mul_le_of_le_one_right hlo0.le hh1
        have hLN : logScale N ≤ 2 * N := by
          have : logScale N ≤ 2 * (N : ℝ) := Real.log_le_self (by positivity)
          exact this
        have hN3' : (12 : ℝ) ≤ (N : ℝ) ^ 3 :=
          (show (12 : ℝ) ≤ 3 ^ 3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hN3 3)
        have h12 : 3 * logScale N ^ 2 ≤ (N : ℝ) ^ 5 := by
          have h1 := pow_le_pow_left₀ hL0 hLN 2
          have h2 := mul_le_mul_of_nonneg_right hN3' (sq_nonneg (N : ℝ))
          have e1 : (N : ℝ) ^ 5 = (N : ℝ) ^ 3 * (N : ℝ) ^ 2 := by ring
          have e2 : (2 * (N : ℝ)) ^ 2 = 4 * (N : ℝ) ^ 2 := by ring
          linarith
        rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        refine hd3.trans (h12.trans ?_)
        have e1 : (N : ℝ) ^ 5 = (N : ℝ)⁻¹ * (N : ℝ) ^ 6 := by field_simp
        rw [e1]
        exact mul_le_mul_of_nonneg_right (hR1.trans hRlo) (pow_nonneg hN0.le _)
      obtain ⟨e, heK, he1, he2⟩ := tasm_dyadic N h3 6 lo d hlo0 hdlo hdN
      rw [← hK] at heK
      have hle : lo * 2 ^ e ≤ 3 * logScale N ^ 2 := he1.trans hd3
      have hue : u ⟨e, heK⟩ = lo * 2 ^ e := by rw [hu]; exact min_eq_left hle
      have h2u : d ≤ 2 * u ⟨e, heK⟩ := by
        rw [hue]; exact he2.trans (le_of_eq (by rw [pow_succ]; ring))
      refine ⟨⟨e, heK⟩, ?_, ?_, ?_⟩
      · rw [hE]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hle⟩
      · rw [← hd, hue]; exact ⟨he1, hue ▸ h2u⟩
      · rw [hW, ← hlo, ← hd]
        have := hu0 ⟨e, heK⟩
        refine div_le_div_of_nonneg_left (by rw [hq]; positivity) (by positivity) ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ this.le (hue ▸ he1) 2) hR.le)
  refine (mul_le_mul_of_nonneg_left hcov hq0).trans ?_
  -- each class
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (N : ℝ) * scTau N * z' * L.h' * scRf N := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2250000 * C * logScale N ^ (m + 4) *
      (3 * (C₀ + 1) ^ 2 * logScale N ^ (2 * m₀)) * Y := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hL0 _))
      (mul_nonneg (by positivity) (pow_nonneg hL0 _))) hY0
  have hclass : ∀ e ∈ E, 2 * (charge N / z') * (W e * ((tasm_tri S
      (Fine F L false Z y κ z' (Icc L.I.b L.T')) fun i j k => Marked' F L false Z i k ∧
        (u e ≤ max lo ‖(Z i).2 - (Z k).2‖ ∧ max lo ‖(Z i).2 - (Z k).2‖ ≤ 2 * u e)).card : ℝ)) ≤ B := by
    intro e _
    obtain ⟨𝒮, h𝒮⟩ : ∃ 𝒮, 𝒮 = tasm_tri S (Fine F L false Z y κ z' (Icc L.I.b L.T'))
        (fun i _ k => Marked' F L false Z i k ∧
          (u e ≤ max lo ‖(Z i).2 - (Z k).2‖ ∧ max lo ‖(Z i).2 - (Z k).2‖ ≤ 2 * u e)) := ⟨_, rfl⟩
    rw [← h𝒮]
    obtain ⟨hdeg, hDb⟩ : (∀ v, (𝒮.filter fun τ => ∃ i, τ i = v).card ≤ 3 * ⌈C₀ * logScale N ^ m₀⌉₊ ^ 2) ∧
        ((3 * ⌈C₀ * logScale N ^ m₀⌉₊ ^ 2 : ℕ) : ℝ) ≤ 3 * (C₀ + 1) ^ 2 * logScale N ^ (2 * m₀) := by
      have h := fun v => arr_hat_tri_degree F L Z y κ z' C₀ m₀ hC₀.le hL1
        S' hCo S hSS (fun i hi j hj => hAdjZ z' hz'ρ i (hOb i hi) j (hOb j hj)) (fun i _ k => Marked' F L false Z i k ∧
          (u e ≤ max lo ‖(Z i).2 - (Z k).2‖ ∧ max lo ‖(Z i).2 - (Z k).2‖ ≤ 2 * u e))
        (fun i j k ⟨⟨t, ht, _, _, hx⟩, _⟩ => ⟨t, ht, hx.trans (by linarith)⟩) v
      refine ⟨fun v => ?_, (h ⟨0, by omega⟩).2⟩
      rw [h𝒮]; exact (h v).1
    have hc := hcount e z' hz' 𝒮 (fun τ hτ i => by
        rw [h𝒮] at hτ
        exact hOa _ ((tasm_mem_tri.1 hτ).2.1 i))
      (fun τ hτ => by
        rw [h𝒮] at hτ
        obtain ⟨hinj, hmem, hfine, ⟨t, ht, hta, htb, hx⟩, -, h2⟩ := tasm_mem_tri.1 hτ
        refine ⟨hinj, hfine, fun k => hsp _ (hmem k), ?_, t, hwin t ht hta htb, hx⟩
        exact (le_max_right _ _).trans h2)
      _ hdeg
    have hU0 := hu0 e
    have hmin : (5 * u e) * min 1 ((5 * u e) ^ 3) ≤ (5 * u e) ^ 4 := by
      have := mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) ((5 * u e) ^ 3)) (show 0 ≤ 5 * u e by linarith)
      exact this.trans (le_of_eq (by ring))
    rw [add_sub_cancel_left] at hc
    have hc' : (𝒮.card : ℝ) ≤ C * logScale N ^ m * (z' / scRf N) ^ 2 *
        ((N : ℝ) ^ 3 * scTau N * scRf N ^ 2 * (8 * L.h' * (5 * scRf N) ^ 2 * (5 * u e) ^ 4)) *
          ((3 * ⌈C₀ * logScale N ^ m₀⌉₊ ^ 2 : ℕ) : ℝ) := by
      refine hc.trans ?_
      have : 0 ≤ C * logScale N ^ m := mul_nonneg hC.le (pow_nonneg hL0 _)
      gcongr
    have hWe := hW0 e
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc' hWe) hq0).trans ?_
    have e1 : 2 * (charge N / z') * (W e * (C * logScale N ^ m * (z' / scRf N) ^ 2 *
          ((N : ℝ) ^ 3 * scTau N * scRf N ^ 2 * (8 * L.h' * (5 * scRf N) ^ 2 * (5 * u e) ^ 4)) *
            ((3 * ⌈C₀ * logScale N ^ m₀⌉₊ ^ 2 : ℕ) : ℝ)))
        = 250000 * C * logScale N ^ m * u e ^ 2 * ((3 * ⌈C₀ * logScale N ^ m₀⌉₊ ^ 2 : ℕ) : ℝ) * Y := by
      rw [hW, hq, hY]
      field_simp
      ring
    rw [e1, hB]
    have hu2 : u e ^ 2 ≤ 9 * logScale N ^ 4 :=
      (pow_le_pow_left₀ hU0.le (hu3 e) 2).trans (le_of_eq (by ring))
    refine mul_le_mul_of_nonneg_right ?_ hY0
    have e2 : 2250000 * C * logScale N ^ (m + 4) * (3 * (C₀ + 1) ^ 2 * logScale N ^ (2 * m₀))
        = 250000 * C * logScale N ^ m * (9 * logScale N ^ 4) * (3 * (C₀ + 1) ^ 2 * logScale N ^ (2 * m₀)) := by
      rw [pow_add]; ring
    rw [e2]
    have h0 : 0 ≤ 250000 * C * logScale N ^ m := mul_nonneg (by positivity) (pow_nonneg hL0 _)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hu2 h0) hDb (Nat.cast_nonneg _)
      (mul_nonneg h0 (mul_nonneg (by positivity) (pow_nonneg hL0 _)))
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum hclass).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hEcard : (E.card : ℝ) ≤ 14 * logScale N := by
    have h1 : E.card ≤ K := (Finset.card_le_univ _).trans_eq (Fintype.card_fin K)
    have h2 : (E.card : ℝ) ≤ K := by exact_mod_cast h1
    linarith
  refine (mul_le_mul_of_nonneg_right hEcard hB0).trans ?_
  have hYρ : Y ≤ N * scTau N * scRho N * L.f' * (charge N / scRf N) := by
    have : (N : ℝ) * scTau N * scRho N * L.f' * (charge N / scRf N)
        = (N : ℝ) * scTau N * scRho N * L.h' * scRf N := by
      rw [hq]; unfold Restart.f'; field_simp
    rw [this, hY]
    gcongr
  have hΛ0 : 0 ≤ 94500000 * C * (C₀ + 1) ^ 2 * logScale N ^ (m + 5 + 2 * m₀) :=
    mul_nonneg (by positivity) (pow_nonneg hL0 _)
  have e3 : 14 * logScale N * B = (94500000 * C * (C₀ + 1) ^ 2 * logScale N ^ (m + 5 + 2 * m₀)) * Y := by
    rw [hB, pow_add _ (m + 5), pow_add _ m 4, pow_add _ m 5]; ring
  rw [e3]
  exact mul_le_mul hΛ' hYρ hY0 (hΛ0.trans hΛ')

end ChaosF.Proofs
