module
public import ChaosF.Section4.Proofs.TrpPassC
public import ChaosF.Section4.Proofs.TrpRows
public import ChaosF.Section4.Proofs.TrpExt

/-! # `trp_pass_stmt`: the passage from the list `S` to the list `Dᶜ` (L4059-4075) -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical

theorem trp_mul_chain {s s1 W W1 c c1 A : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ s1) (hW : 0 ≤ W) (hW1 : W ≤ W1)
    (hc : 0 ≤ c) (hc1 : c ≤ c1) (hA : 0 ≤ A) :
    2 * (s * (A * W)) * c ≤ 2 * (s1 * (A * W1)) * c1 := by
  have h1 : s * (A * W) ≤ s1 * (A * W1) :=
    mul_le_mul hs1 (mul_le_mul_of_nonneg_left hW1 hA) (mul_nonneg hA hW) (le_trans hs hs1)
  have h2 : s * (A * W) * c ≤ s1 * (A * W1) * c1 :=
    mul_le_mul h1 hc1 hc (le_trans (mul_nonneg hs (mul_nonneg hA hW)) h1)
  linarith

theorem trp_qd_eq {N : ℕ} (hN : 2 ≤ N) : |charge N| / (Step.dFlat N) ^ 2 = (N : ℝ) ^ (-(242882 * eta)) := by
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hx0 : (0 : ℝ) < N := by linarith
  have hd : Step.dFlat N = (N : ℝ) ^ (-(378559 * eta)) := trp_dflat_eq (by omega)
  have hq : charge N = (N : ℝ) ^ (-(1 : ℝ)) := by
    unfold charge; rw [Real.rpow_neg_one]
  rw [hq, hd, abs_of_pos (Real.rpow_pos_of_pos hx0 _), ← Real.rpow_natCast, ← Real.rpow_mul hx0.le,
    ← Real.rpow_sub hx0]
  congr 1; norm_num [eta]

theorem trp_a0_nonneg {N : ℕ} (hN : 2 ≤ N) : 0 ≤ a0 (Step.dFlat N) N := by
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hx0 : (0 : ℝ) < N := by linarith
  unfold a0
  apply add_nonneg
  · unfold scD
    rw [trp_LS_eq]
    exact mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg (Real.rpow_nonneg hx0.le _) _)
  · unfold charge
    exact div_nonneg (by positivity) (sq_nonneg _)

theorem trp_exp_prod (N : ℕ) (hN : 2 ≤ N) :
    (N : ℝ) ^ (-(260880 * eta)) * (N : ℝ) ^ (-(242882 * eta)) * (N : ℝ) ^ (217121 * eta)
      * (N : ℝ) ^ (119251 * eta) = (N : ℝ) ^ (-(167390 * eta)) := by
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hx0 : (0 : ℝ) < N := by linarith
  simp only [← Real.rpow_add hx0]
  congr 1; ring

theorem trp_rpow_comb (N : ℕ) (hN : 2 ≤ N) :
    (N : ℝ) ^ (-(3000 * eta)) * (likelihoodScale N * scH N) = (N : ℝ) ^ (3825 * eta) * (N : ℝ) ^ (-(167390 * eta)) := by
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hx0 : (0 : ℝ) < N := by linarith
  rw [trp_LS_eq, trp_scH_eq]
  simp only [← Real.rpow_add hx0]
  congr 1; ring

/-- **Passage from the list `S` to the list `Dᶜ`** (L4059-4075). -/
theorem trp_pass_stmt (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a CK : ℝ) (ha : 0 < a) (hC : 0 ≤ CK) :
    TrpPassStmt χ T pad Cf cf a CK := by
  obtain ⟨Ct, hCt, mt, N₀t, ht⟩ := trp_tests χ hχ T pad Cf cf (a + 1) CK (by linarith) hC
  obtain ⟨Ce, hCe, me, N₀e, he⟩ := trp_ext χ hχ T pad Cf cf (a + 1) (by linarith)
  obtain ⟨C₁, hC₁, N₀o, ho⟩ := trp_one χ hχ T pad Cf cf
  refine ⟨Ct + Ce, by positivity, max mt me, ?_⟩
  intro C' m'
  obtain ⟨N₁, hN₁⟩ := trp_num_final (2 * max mt me + m') (6 * (4 * Ce + C₁) * Ct * |C'|)
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (32 + 2 * Cf)
  refine ⟨3000 * eta, by have := trp_eta_pos; positivity,
    max (max N₀t N₀e) (max (max N₀o N₁) (max N₂ 2)), ?_⟩
  intro E hE hT N hN hN2 I back K g hH
  have hN1t : N₀t ≤ N := by omega
  have hN1e : N₀e ≤ N := by omega
  have hN1o : N₀o ≤ N := by omega
  have hN1 : N₁ ≤ N := by omega
  have hN2N : N₂ ≤ N := by omega
  obtain ⟨Gt, hGt, hZt⟩ := ht E hE hT N hN1t hN2 I back K g hH
  obtain ⟨Ge, hGe, hZe⟩ := he E hE hT N hN1e hN2 I hH.inner hH.time back Finset.univ
  have hβ : BetaRange E.β := hE.beta
  have hI : I.h = scH N := hH.inner.1
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hx0 : (0 : ℝ) < N := by linarith
  have hh0 : 0 < I.h := by rw [hI, trp_scH_eq]; exact Real.rpow_pos_of_pos hx0 _
  have htE : I.InTime E.T := by rw [hT]; exact hH.time
  have hbig : 32 + 2 * Cf ≤ (N : ℝ) := by
    have : (N₂ : ℝ) ≤ N := by exact_mod_cast hN2N
    linarith
  have hL1 : (1 : ℝ) ≤ logScale N := (trp_logScale_bounds hN2).1
  have hLM1 : (1 : ℝ) ≤ logScale N ^ max mt me := one_le_pow₀ hL1
  have hLM0 : 0 ≤ logScale N ^ max mt me := by linarith
  have hLm0 : 0 ≤ logScale N ^ m' := pow_nonneg (by linarith) _
  have hLt : logScale N ^ mt ≤ logScale N ^ max mt me := pow_le_pow_right₀ hL1 (le_max_left _ _)
  have hLe : logScale N ^ me ≤ logScale N ^ max mt me := pow_le_pow_right₀ hL1 (le_max_right _ _)
  have hp1 : 1 ≤ likelihoodScale N := by
    rw [trp_LS_eq]; exact Real.one_le_rpow hx1 (by have := trp_eta_pos; norm_num [eta])
  have hpos : 0 ≤ likelihoodScale N := by linarith
  refine ⟨Gt ∩ Ge, trp_sample_inter a hGt hGe hp1, ?_⟩
  intro Z hZ
  obtain ⟨Dt, hDt_card, hDt⟩ := hZt Z hZ.1
  obtain ⟨_, hiv, De, hDe_card, hDe⟩ := hZe Z hZ.2
  refine ⟨Dt ∪ De, ?_, ?_⟩
  · have h1 : Ct * logScale N ^ mt * likelihoodScale N ≤ Ct * logScale N ^ max mt me * likelihoodScale N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLt hCt.le) hpos
    have h2 : Ce * logScale N ^ me * likelihoodScale N ≤ Ce * logScale N ^ max mt me * likelihoodScale N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLe hCe.le) hpos
    have hcard : ((Dt ∪ De).card : ℝ) ≤ (Dt.card : ℝ) + (De.card : ℝ) := by
      exact_mod_cast Finset.card_union_le Dt De
    calc ((Dt ∪ De).card : ℝ) ≤ (Dt.card : ℝ) + (De.card : ℝ) := hcard
      _ ≤ Ct * logScale N ^ mt * likelihoodScale N + Ce * logScale N ^ me * likelihoodScale N :=
          add_le_add hDt_card hDe_card
      _ ≤ Ct * logScale N ^ max mt me * likelihoodScale N + Ce * logScale N ^ max mt me * likelihoodScale N :=
          add_le_add h1 h2
      _ = (Ct + Ce) * logScale N ^ max mt me * likelihoodScale N := by ring
  · intro D hD S hS hSc
    have hDt' : Dt ⊆ D := subset_trans Finset.subset_union_left hD
    have hDe' : De ⊆ D := subset_trans Finset.subset_union_right hD
    have hGsub : Dᶜ ⊆ Finset.univ \ Dt := by
      rw [Finset.compl_eq_univ_sdiff]
      exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hDt'
    have ha0 := trp_a0_nonneg hN2
    obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = 2 * (Ce * logScale N ^ max mt me * I.h * a0 (Step.dFlat N) N)
        + C₁ * I.h * |charge N| / (Step.dFlat N) ^ 2 := ⟨_, rfl⟩
    have hs0 : 0 ≤ s := by
      rw [hs_def]
      have h1 : 0 ≤ Ce * logScale N ^ max mt me * I.h * a0 (Step.dFlat N) N :=
        mul_nonneg (mul_nonneg (mul_nonneg hCe.le hLM0) hh0.le) ha0
      have h2 : 0 ≤ C₁ * I.h * |charge N| / (Step.dFlat N) ^ 2 :=
        div_nonneg (mul_nonneg (mul_nonneg hC₁.le hh0.le) (abs_nonneg _)) (sq_nonneg _)
      linarith
    have hW0 : 0 ≤ trpW I E := trp_W_nonneg hβ (by omega) I hh0.le
    have hPb : ∀ i ∈ Dᶜ, ∀ j ∈ Dᶜ.erase i, ∀ t ∈ Ioc I.a I.b,
        ‖trpP I E χ back ((univ.erase i).erase j) Z t i‖ ≤ s := by
      intro i hi j hj t ht'
      have hiD : i ∉ D := Finset.mem_compl.1 hi
      have hiDe : i ∉ De := fun h => hiD (hDe' h)
      have hext1 := hDe i hiDe univ
      have hext2 := hiv i
      have hjne : j ≠ i := Finset.ne_of_mem_erase hj
      have hone := ho E hE hT N hN1o hN2 I back hH.time j i Z t
      have hP := trp_P_bound hE htE hN2 hbig hh0 hχ back Z i j hjne t ht'
        (Ce * logScale N ^ me * I.h * a0 (Step.dFlat N) N) _ hext1 hext2 hone
      have hV : Ce * logScale N ^ me * I.h * a0 (Step.dFlat N) N
          ≤ Ce * logScale N ^ max mt me * I.h * a0 (Step.dFlat N) N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLe hCe.le) hh0.le) ha0
      rw [hs_def]
      linarith
    have hTb : ∀ i ∈ Dᶜ, ∀ j ∈ Dᶜ.erase i,
        |trpT I E χ back (fun t => trpM I E χ K back g t (Z i) (Z j)) Z i j|
          ≤ s * trpV I E χ K back g (Z i) (Z j) := fun i hi j hj =>
      trp_T_bound hE hχ hH hT hβ (by omega) hC back Z i j hh0.le s (fun t ht' => hPb i hi j hj t ht')
    have hrowV : ∀ k ∈ Dᶜ, ∑ l ∈ Dᶜ.erase k, trpV I E χ K back g (Z k) (Z l)
        ≤ Ct * logScale N ^ max mt me * trpW I E := by
      intro k _
      have hsub : Dᶜ.erase k ⊆ (Finset.univ \ Dt).erase k := Finset.erase_subset_erase k hGsub
      calc ∑ l ∈ Dᶜ.erase k, trpV I E χ K back g (Z k) (Z l)
          ≤ ∑ l ∈ (Finset.univ \ Dt).erase k, trpV I E χ K back g (Z k) (Z l) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun l _ _ => trp_V_nonneg hh0.le _ _)
        _ ≤ Ct * logScale N ^ mt * trpW I E := (hDt k).1
        _ ≤ Ct * logScale N ^ max mt me * trpW I E :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLt hCt.le) hW0
    have hrow : ∀ i ∈ Dᶜ, ∑ j ∈ Dᶜ.erase i, s * trpV I E χ K back g (Z i) (Z j)
        ≤ s * (Ct * logScale N ^ max mt me * trpW I E) := by
      intro i hi
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hrowV i hi) hs0
    have hcol : ∀ j ∈ Dᶜ, ∑ i ∈ Dᶜ.erase j, s * trpV I E χ K back g (Z i) (Z j)
        ≤ s * (Ct * logScale N ^ max mt me * trpW I E) := by
      intro j hj
      have hsw : ∑ i ∈ Dᶜ.erase j, s * trpV I E χ K back g (Z i) (Z j)
          = ∑ i ∈ Dᶜ.erase j, s * trpV I E χ K back g (Z j) (Z i) :=
        Finset.sum_congr rfl fun i _ => by rw [trp_V_symm hH (Z i) (Z j)]
      rw [hsw, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hrowV j hj) hs0
    have hR0 : 0 ≤ s * (Ct * logScale N ^ max mt me * trpW I E) :=
      mul_nonneg hs0 (mul_nonneg (mul_nonneg hCt.le hLM0) hW0)
    have key : |trpFull I E χ K back g Z Dᶜ - trpFull I E χ K back g Z S|
        ≤ 2 * (s * (Ct * logScale N ^ max mt me * trpW I E)) * (Sᶜ.card : ℝ) := by
      unfold trpFull
      exact trp_pair_bound Dᶜ S hS (fun i j => trpT I E χ back (fun t => trpM I E χ K back g t (Z i) (Z j)) Z i j)
        (fun i j => s * trpV I E χ K back g (Z i) (Z j)) (fun i hi j hj => hTb i hi j hj)
        (fun i j => mul_nonneg hs0 (trp_V_nonneg hh0.le _ _)) hR0 hrow hcol
    have hPP := trp_pPlus_le N hN2
    have hcardb : (Sᶜ.card : ℝ) ≤ |C'| * logScale N ^ m' * (3 * (N : ℝ) ^ (119251 * eta)) := by
      have h1 : C' * logScale N ^ m' * pPlus (scH N) N ≤ |C'| * logScale N ^ m' * pPlus (scH N) N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C') hLm0) hPP.1
      have h2 : |C'| * logScale N ^ m' * pPlus (scH N) N
          ≤ |C'| * logScale N ^ m' * (3 * (N : ℝ) ^ (119251 * eta)) :=
        mul_le_mul_of_nonneg_left hPP.2 (mul_nonneg (abs_nonneg _) hLm0)
      linarith [hSc]
    have hA0 : 0 ≤ (N : ℝ) ^ (-(242882 * eta)) := Real.rpow_nonneg hx0.le _
    have hs1 : s ≤ (4 * Ce + C₁) * logScale N ^ max mt me * (I.h * (N : ℝ) ^ (-(242882 * eta))) := by
      have hA := trp_a0_le N hN2
      have hqd := trp_qd_eq hN2
      have k1 : Ce * logScale N ^ max mt me * I.h * a0 (Step.dFlat N) N
          ≤ Ce * logScale N ^ max mt me * I.h * (2 * (N : ℝ) ^ (-(242882 * eta))) :=
        mul_le_mul_of_nonneg_left hA (mul_nonneg (mul_nonneg hCe.le hLM0) hh0.le)
      have k2 : C₁ * I.h * (N : ℝ) ^ (-(242882 * eta)) ≤
          C₁ * I.h * (N : ℝ) ^ (-(242882 * eta)) * logScale N ^ max mt me :=
        le_mul_of_one_le_right (mul_nonneg (mul_nonneg hC₁.le hh0.le) hA0) hLM1
      have e1 : s = 2 * (Ce * logScale N ^ max mt me * I.h * a0 (Step.dFlat N) N)
          + C₁ * I.h * ((N : ℝ) ^ (-(242882 * eta))) := by
        rw [hs_def, mul_div_assoc, hqd]
      have e2 : (4 * Ce + C₁) * logScale N ^ max mt me * (I.h * (N : ℝ) ^ (-(242882 * eta)))
          = 2 * (Ce * logScale N ^ max mt me * I.h * (2 * (N : ℝ) ^ (-(242882 * eta))))
            + C₁ * I.h * (N : ℝ) ^ (-(242882 * eta)) * logScale N ^ max mt me := by ring
      rw [e1, e2]
      linarith [k1, k2]
    have hWb : trpW I E ≤ (N : ℝ) ^ (217121 * eta) := trp_W_le hβ hN2 I hI
    have hchain := trp_mul_chain hs0 hs1 hW0 hWb (Nat.cast_nonneg _) hcardb
      (mul_nonneg hCt.le hLM0)
    have hexpr : 2 * ((4 * Ce + C₁) * logScale N ^ max mt me * (I.h * (N : ℝ) ^ (-(242882 * eta)))
          * (Ct * logScale N ^ max mt me * (N : ℝ) ^ (217121 * eta)))
          * (|C'| * logScale N ^ m' * (3 * (N : ℝ) ^ (119251 * eta)))
        = (6 * (4 * Ce + C₁) * Ct * |C'|) * (logScale N ^ max mt me * logScale N ^ max mt me * logScale N ^ m')
          * (I.h * (N : ℝ) ^ (-(242882 * eta)) * (N : ℝ) ^ (217121 * eta) * (N : ℝ) ^ (119251 * eta)) := by
      ring
    have hprod : I.h * (N : ℝ) ^ (-(242882 * eta)) * (N : ℝ) ^ (217121 * eta) * (N : ℝ) ^ (119251 * eta)
        = (N : ℝ) ^ (-(167390 * eta)) := by
      rw [hI, trp_scH_eq, trp_exp_prod N hN2]
    have hJ : logScale N ^ (2 * max mt me + m') = logScale N ^ max mt me * logScale N ^ max mt me * logScale N ^ m' := by
      rw [pow_add, two_mul, pow_add]
    have hK := hN₁ N hN1 hN2
    rw [hJ] at hK
    rw [abs_sub_comm] at key
    have hfin : 2 * (s * (Ct * logScale N ^ max mt me * trpW I E)) * (Sᶜ.card : ℝ)
        ≤ (N : ℝ) ^ (3825 * eta) * (N : ℝ) ^ (-(167390 * eta)) := by
      calc 2 * (s * (Ct * logScale N ^ max mt me * trpW I E)) * (Sᶜ.card : ℝ)
          ≤ 2 * ((4 * Ce + C₁) * logScale N ^ max mt me * (I.h * (N : ℝ) ^ (-(242882 * eta)))
              * (Ct * logScale N ^ max mt me * (N : ℝ) ^ (217121 * eta)))
              * (|C'| * logScale N ^ m' * (3 * (N : ℝ) ^ (119251 * eta))) := hchain
        _ = (6 * (4 * Ce + C₁) * Ct * |C'|) * (logScale N ^ max mt me * logScale N ^ max mt me * logScale N ^ m')
              * (I.h * (N : ℝ) ^ (-(242882 * eta)) * (N : ℝ) ^ (217121 * eta) * (N : ℝ) ^ (119251 * eta)) := hexpr
        _ = (6 * (4 * Ce + C₁) * Ct * |C'|) * (logScale N ^ max mt me * logScale N ^ max mt me * logScale N ^ m')
              * (N : ℝ) ^ (-(167390 * eta)) := by rw [hprod]
        _ ≤ (N : ℝ) ^ (3825 * eta) * (N : ℝ) ^ (-(167390 * eta)) :=
              mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hx0.le _)
    rw [← trp_rpow_comb N hN2] at hfin
    exact key.trans hfin

end ChaosF.Proofs
