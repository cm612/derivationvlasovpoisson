module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section4.Proofs.TrpMeanFinC
public import ChaosF.Section4.Proofs.TrpMeanTop
public import ChaosF.Section4.Proofs.TrpExt
public import ChaosF.Section4.Proofs.TrpPassB
public import ChaosF.Section4.Proofs.TrpPassN
public import ChaosF.Section4.Proofs.TrpTop
public import ChaosF.Section4.Proofs.TrpMean
public import ChaosF.Section4.Proofs.TrpMeanKerA

/-! # `trp_mean_stmt`: the mean part of `triple_sum_test` (final assembly)

`trp_mean_stmt : TrpMeanStmt χ T pad Cf cf a CK`, with `c = η` and `D₀ = ∅`. -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical

theorem trp_c0_bound {N : ℕ} {E : Env} (hβ : BetaRange E.β) (hN : 2 ≤ N) :
    |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ)) ≤ trpPw N (-999926) := by
  rw [trp_q_pow hN]
  have h1 := trp_eps_pow hβ hN
  have hp := (trpPw_pos hN (-1000000)).le
  calc trpPw N (-1000000) * (E.ε N) ^ (-(1 / 10000 : ℝ)) ≤ trpPw N (-1000000) * trpPw N 74 :=
        mul_le_mul_of_nonneg_left h1 hp
    _ = trpPw N (-999926) := by rw [trpPw_mul hN]; norm_num

theorem trp_c1_bound {N : ℕ} {h : ℝ} (hh : h = trpPw N (-260880)) (hN : 2 ≤ N) (C : ℝ) (hC : 0 ≤ C) :
    C * h * |charge N| / (Step.dFlat N) ^ 2 ≤ C * trpPw N (-503762) := by
  have e2 : h * |charge N| / (Step.dFlat N) ^ 2 = trpPw N (-503762) := by
    rw [hh, trp_q_pow hN, trp_d_pow hN, div_eq_mul_inv, trpPw_pow hN 2 (-378559), ← trpPw_neg hN,
      trpPw_mul hN, trpPw_mul hN]
    congr 1; norm_num
  have e : C * h * |charge N| / (Step.dFlat N) ^ 2 = C * (h * |charge N| / (Step.dFlat N) ^ 2) := by ring
  rw [e, e2]

/-- The integrability of the pair integrand `t ↦ trpB(t; i, k)` on the step. -/
theorem trp_hint {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (I : Step N) (ht : I.InTime E.T)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (K : Pos → Pos) (back : Bool) (g : Phase → Phase → ℝ)
    (hg : Measurable (Function.uncurry g)) (Z : Config N) (i k : Fin N) (hki : k ≠ i)
    (hN : 2 ≤ N) (hbig : 32 + 2 * Cf ≤ (N : ℝ)) (hRN : (N : ℝ)⁻¹ ≤ Step.dFlat N) (hh : 0 < I.h)
    (c0 c1 : ℝ)
    (hD : ∀ t z, ‖trpD (RepulsiveChaos.markLaw E.f (I.from' back)) (trpM I E χ K back g) t z‖ ≤ c0)
    (hP : ∀ t, ‖trpPK I E χ back t (Z i) (Z k)‖ ≤ c1) :
    Integrable (fun t => trpB I E χ K back g Z i k t) (trpNu I) := by
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw E.f (I.from' back)) :=
    (dns_markLaw_facts hE.data.toDensData _ (trp_from_padded hE I ht back)).1
  have hM := trpM_meas hE ht hχ back hg (K := K)
  have hDm : Measurable (fun t : ℝ => trpD (RepulsiveChaos.markLaw E.f (I.from' back))
      (trpM I E χ K back g) t (Z i)) :=
    (trpD_meas (μ := RepulsiveChaos.markLaw E.f (I.from' back)) hM).comp
      (measurable_id.prodMk measurable_const)
  have hPm : Measurable (fun t : ℝ => trpPK I E χ back t (Z i) (Z k)) :=
    (trpPK_meas hE I ht χ hχ back hN hbig hRN hh).comp
      (((measurable_const.prodMk measurable_const)).prodMk measurable_id)
  have hcont : Continuous (fun p : (Pos →L[ℝ] ℝ) × Pos => p.1 p.2) := by fun_prop
  have hmeas : Measurable (fun t => trpB I E χ K back g Z i k t) :=
    hcont.measurable.comp (hDm.prodMk hPm)
  have hc0 : 0 ≤ c0 := (norm_nonneg _).trans (hD 0 (Z i))
  refine Integrable.of_bound hmeas.aestronglyMeasurable (c0 * c1) (ae_of_all _ fun t => ?_)
  unfold trpB
  simp only [Real.norm_eq_abs]
  rw [← Real.norm_eq_abs]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hD t (Z i)) (hP t) (norm_nonneg _) hc0)

/-- **`trp_mean_stmt`**: the mean part of `triple_sum_test` (`c = η`, `D₀ = ∅`). -/
theorem trp_mean_stmt (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a CK : ℝ) (ha : 0 < a) (hC : 0 ≤ CK) :
    TrpMeanStmt χ T pad Cf cf a CK := by
  obtain ⟨CB, hCB, NB, hKB⟩ := trpKer_bound χ hχ T pad Cf cf CK hC
  obtain ⟨CM, hCM, NM, hKM⟩ := trpKer_mean_abs χ hχ T pad Cf cf CK hC
  obtain ⟨Cβ, hCβ, Nβ, hKβ⟩ := trpKer_mean_bias χ hχ T pad Cf cf CK hC
  obtain ⟨C1, hC1, N1, hKD⟩ := trpKer_D_bound χ hχ T pad Cf cf CK hC
  obtain ⟨Cone, hCone, N0, hKo⟩ := trp_one χ hχ T pad Cf cf
  obtain ⟨CT, hCT, hMean⟩ := trp_mean (a + 1) (by linarith)
  obtain ⟨Ce, hCe, me, Ne, hExt⟩ := trp_ext χ hχ T pad Cf cf (a + 1) (by linarith)
  refine ⟨1, one_pos, 0, fun C' m' => ?_⟩
  obtain ⟨Nlog, hlog⟩ := trpPw_logabs ((|C'| + Ce) * C1 + (|C'| + 2) * (1 + Ce) * C1 + |C'| * C1 * Cone)
    (me + m')
  obtain ⟨Na1, ha1⟩ := trpPw_absorb (4 * Cβ) 559 (by norm_num) (by norm_num)
  obtain ⟨Na2, ha2⟩ := trpPw_absorb (4 * (CT * (2 * CM + 2 * Real.sqrt (CB * CM) + CB))) 71842
    (by norm_num) (by norm_num)
  obtain ⟨Na3, ha3⟩ := trpPw_absorb 4 71842 (by norm_num) (by norm_num)
  obtain ⟨N2, hN2c⟩ := exists_nat_ge (32 + 2 * Cf)
  refine ⟨eta, trp_eta_pos, max (max (max NB NM) (max Nβ N1)) (max (max N0 Ne)
    (max (max Nlog Na1) (max (max Na2 Na3) (max N2 2)))), fun E hE hT N hNN hN2 I back K g H => ?_⟩
  simp only [max_le_iff, and_assoc] at hNN
  obtain ⟨hNB, hNM, hNβ, hN1, hN0, hNe, hNl, hNa1, hNa2, hNa3, hN2N, -⟩ := hNN
  have ha1N := ha1 N hNa1 hN2
  have ha2N := ha2 N hNa2 hN2
  have ha3N := ha3 N hNa3 hN2
  have hlogN := hlog N hNl hN2
  have hbig : 32 + 2 * Cf ≤ (N : ℝ) := by
    have : (N2 : ℝ) ≤ N := by exact_mod_cast hN2N
    linarith
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hx0 : (0 : ℝ) < N := by linarith
  have htE : I.InTime E.T := by rw [hT]; exact H.time
  have hβ : BetaRange E.β := hE.beta
  have hh0 : 0 < I.h := by rw [H.inner.1, trp_scH_eq]; exact Real.rpow_pos_of_pos hx0 _
  have hh : I.h = trpPw N (-260880) := trp_h_pow H.inner.1
  have hR := trp_dflat_facts hN2
  have hRN := hR.2
  have hε : 0 < E.ε N := (trp_eps_facts hβ (by omega)).1
  have hp1 : (1 : ℝ) ≤ likelihoodScale N := by
    rw [trp_p_pow, ← trpPw_zero (N := N)]; exact trpPw_le hN2 (by norm_num)
  have hPpos : 0 ≤ likelihoodScale N := by linarith
  have hLnn : 0 ≤ logScale N := by linarith [(trp_logScale_bounds hN2).1]
  have hh1 : I.h ≤ 1 := by rw [hh, ← trpPw_zero (N := N)]; exact trpPw_le hN2 (by norm_num)
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw E.f (I.from' back)) :=
    (dns_markLaw_facts hE.data.toDensData _ (trp_from_padded hE I htE back)).1
  -- the kernel bounds
  have hBB : ∀ z z', |trpKer I E χ K back g z z'| ≤ CB * trpPw N (-1025448) := fun z z' =>
    (hKB E hE hT N hNB hN2 I back K g H z z').trans (trp_B_num hβ hN2 hh CB hCB.le)
  have hMM : ∀ z, ∫ z', |trpKer I E χ K back g z z'| ∂(RepulsiveChaos.markLaw E.f (I.from' back))
      ≤ CM * trpPw N (-1782566) := fun z =>
    ((hKM E hE hT N hNM hN2 I back K g H z).1).trans (trp_M_num hβ hN2 hh CM hCM.le)
  have hMc : ∀ z', ∫ z, |trpKer I E χ K back g z z'| ∂(RepulsiveChaos.markLaw E.f (I.from' back))
      ≤ CM * trpPw N (-1782566) := fun z' =>
    ((hKM E hE hT N hNM hN2 I back K g H z').2).trans (trp_M_num hβ hN2 hh CM hCM.le)
  have hβb : ∀ z, |∫ z', trpKer I E χ K back g z z' ∂(RepulsiveChaos.markLaw E.f (I.from' back))|
      ≤ 2 * Cβ * trpPw N (-2161125) := fun z =>
    (hKβ E hE hT N hNβ hN2 I back K g H z).trans (trp_beta_num hβ hN2 hh Cβ hCβ.le)
  have hKmeas : Measurable (Function.uncurry fun z z' => trpKer I E χ K back g z z') :=
    trpKer_meas hE I htE χ hχ K back g H.meas hN2 hbig hRN hh0
  have hDb : ∀ t z, ‖trpD (RepulsiveChaos.markLaw E.f (I.from' back)) (trpM I E χ K back g) t z‖
      ≤ C1 * trpPw N (-999926) := fun t z =>
    (hKD E hE hT N hN1 hN2 I back K g H t z).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (trp_c0_bound hβ hN2) hC1.le)
  obtain ⟨Gm, hGm, hZm⟩ := hMean N hN2 (RepulsiveChaos.markLaw E.f (I.from' back))
    (fun z z' => trpKer I E χ K back g z z') hKmeas (CB * trpPw N (-1025448)) (CM * trpPw N (-1782566))
    (2 * Cβ * trpPw N (-2161125)) (mul_pos hCB (trpPw_pos hN2 _)) (mul_pos hCM (trpPw_pos hN2 _))
    hBB hMM hMc hβb
  obtain ⟨Ge, hGe, hZe⟩ := hExt E hE hT N hNe hN2 I H.inner H.time back Finset.univ
  have hGm' : SampleGood (a + 1) 1 (productLaw E.f (I.from' back) N) Gm := hGm
  refine ⟨Gm ∩ Ge, trp_sample_inter a hGm' hGe hp1, fun Z hZ => ?_⟩
  have hZ1 := hZm Z hZ.1
  have hZ2 := (hZe Z hZ.2).1
  try dsimp only at hZ1
  have hmean := trp_mean_num (p := likelihoodScale N) (B := CB * trpPw N (-1025448))
    (M := CM * trpPw N (-1782566)) (β := 2 * Cβ * trpPw N (-2161125)) hN2 CB CM Cβ CT hCB.le hCM.le
    hCβ.le hCT.le trp_p_pow rfl rfl rfl
  have hK1 : |∑ i, ∑ k ∈ univ.erase i, trpKer I E χ K back g (Z i) (Z k)| ≤
      2 * Cβ * trpPw N (-161125) + CT * (2 * CM + 2 * Real.sqrt (CB * CM) + CB) * trpPw N (-232408) :=
    hZ1.trans hmean
  have hadd : ∀ (t : ℝ) (i : Fin N) (S : Finset (Fin N)),
      trpP I E χ back S Z t i = ∑ k ∈ S.erase i, trpP I E χ back {k} Z t i :=
    fun t i S => trp_add hE I htE χ hχ back hN2 hbig hR.1 hRN hε hh0 S Z t i
  have hPKb : ∀ t i k, k ≠ i →
      ‖trpPK I E χ back t (Z i) (Z k)‖ ≤ Cone * I.h * |charge N| / (Step.dFlat N) ^ 2 := by
    intro t i k hki
    have := hKo E hE hT N hN0 hN2 I back H.time k i Z t
    rw [trpP_single_eq I E χ back Z t hki] at this
    exact this
  have hint : ∀ i k : Fin N, k ≠ i → Integrable (fun t => trpB I E χ K back g Z i k t) (trpNu I) :=
    fun i k hki => trp_hint hE I htE χ hχ K back g H.meas Z i k hki hN2 hbig hRN hh0 _ _ hDb
      (fun t => hPKb t i k hki)
  have hPt : ∀ t ∈ Ioc I.a I.b, ∀ i,
      ‖trpP I E χ back univ Z t i‖ ≤ priceExtS I E χ (Step.dFlat N) back univ Z i := by
    intro t ht i
    rw [trpP_eq htE back univ Z i ht]
    exact (norm_fst_le _).trans ((price_ext_uniform I E hE htE hN2 hh0 hbig χ hχ (Step.dFlat N) hR.1 hRN hε
      back univ Z).1 i t (Ioc_subset_Icc_self ht))
  have hs : ∀ i, 0 ≤ priceExtS I E χ (Step.dFlat N) back univ Z i := fun i =>
    (norm_nonneg _).trans ((norm_fst_le _).trans ((price_ext_uniform I E hE htE hN2 hh0 hbig χ hχ
      (Step.dFlat N) hR.1 hRN hε back univ Z).1 i I.a (Set.left_mem_Icc.2 htE.order)))
  have hA : ∀ t i, ∑ k ∈ univ.erase i, trpB I E χ K back g Z i k t
      = trpD (RepulsiveChaos.markLaw E.f (I.from' back)) (trpM I E χ K back g) t (Z i)
          (trpP I E χ back univ Z t i) := by
    intro t i
    rw [hadd t i univ, map_sum]
    apply Finset.sum_congr rfl
    intro k hk
    unfold trpB
    rw [trpP_single_eq I E χ back Z t (Finset.ne_of_mem_erase hk)]
  have hc1nn : 0 ≤ Cone * I.h * |charge N| / (Step.dFlat N) ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg hCone.le hh0.le) (abs_nonneg _)) (sq_nonneg _)
  have hcN : ∀ S : Finset (Fin N), (S.card : ℝ) ≤ N := fun S => by
    exact_mod_cast (Finset.card_le_univ S).trans (by simp)
  have hlogLe : logScale N ^ 0 = 1 := pow_zero _
  have hWU : ∑ i, priceExtS I E χ (Step.dFlat N) back univ Z i ^ 2 ≤ Ce * logScale N ^ me := by
    have hh1' : Ce * logScale N ^ me * I.h ≤ Ce * logScale N ^ me :=
      mul_le_of_le_one_right (mul_nonneg hCe.le (pow_nonneg hLnn _)) hh1
    exact hZ2.trans hh1'
  have hW0 : 0 ≤ ∑ i, priceExtS I E χ (Step.dFlat N) back univ Z i ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsq_sub : ∀ S : Finset (Fin N), ∑ i ∈ S, priceExtS I E χ (Step.dFlat N) back univ Z i ^ 2
      ≤ ∑ i, priceExtS I E χ (Step.dFlat N) back univ Z i ^ 2 := fun S =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => sq_nonneg _)
  refine ⟨∅, ?_, fun D _ hDcard => ?_⟩
  · simp only [Finset.card_empty, Nat.cast_zero, pow_zero, one_mul]
    exact hPpos
  have hdU : (D.card : ℝ) ≤ |C'| * logScale N ^ m' * trpPw N 100315 := by
    have h1 := hDcard.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self C') (pow_nonneg hLnn _)) hPpos)
    rw [trp_p_pow] at h1
    exact h1
  have hd0 : (0 : ℝ) ≤ D.card := Nat.cast_nonneg _
  have hSD0 : 0 ≤ ∑ i ∈ D, priceExtS I E χ (Step.dFlat N) back univ Z i :=
    Finset.sum_nonneg fun i _ => hs i
  have hSDc0 : 0 ≤ ∑ i ∈ Dᶜ, priceExtS I E χ (Step.dFlat N) back univ Z i :=
    Finset.sum_nonneg fun i _ => hs i
  have hSD : ∑ i ∈ D, priceExtS I E χ (Step.dFlat N) back univ Z i
      ≤ (D.card : ℝ) + ∑ i, priceExtS I E χ (Step.dFlat N) back univ Z i ^ 2 :=
    (trp_sum_le_card_add_sq D _).trans (add_le_add (le_refl _) (hsq_sub D))
  have hSDc : ∑ i ∈ Dᶜ, priceExtS I E χ (Step.dFlat N) back univ Z i
      ≤ (N : ℝ) + ∑ i, priceExtS I E χ (Step.dFlat N) back univ Z i ^ 2 :=
    (trp_sum_le_card_add_sq Dᶜ _).trans (add_le_add (hcN Dᶜ) (hsq_sub Dᶜ))
  have hnum := trp_rem_num hN2 (|C'|) Ce C1 Cone (abs_nonneg C') hCe.le hC1.le hCone.le hh hd0 hdU hW0
    hWU hSD0 hSD hSDc0 hSDc (mul_nonneg hC1.le (trpPw_pos hN2 _).le) le_rfl hc1nn
    (trp_c1_bound hh hN2 Cone hCone.le)
  have hrem := trp_rem_bound I E χ K back g Z D (C1 * trpPw N (-999926))
    (Cone * I.h * |charge N| / (Step.dFlat N) ^ 2) (fun i => priceExtS I E χ (Step.dFlat N) back univ Z i)
    hA hDb hPt hPKb (mul_nonneg hC1.le (trpPw_pos hN2 _).le) hc1nn hh0.le htE.length hs hint
  rw [Real.norm_eq_abs] at hrem
  have hfin : ((|C'| + Ce) * C1 + (|C'| + 2) * (1 + Ce) * C1 + |C'| * C1 * Cone) * logScale N ^ (me + m')
      * trpPw N (-421371) ≤ trpPw N (-417546) := by
    calc _ ≤ trpPw N 3825 * trpPw N (-421371) := mul_le_mul_of_nonneg_right hlogN (trpPw_pos hN2 _).le
      _ = trpPw N (-417546) := by rw [trpPw_mul hN2]; norm_num
  have hR1 := hrem.trans (hnum.trans hfin)
  have A1 : 2 * Cβ * trpPw N (-161125) ≤ trpPw N (-160566) / 2 := by
    have e : trpPw N (-160566) = trpPw N 559 * trpPw N (-161125) := by rw [trpPw_mul hN2]; norm_num
    rw [e]
    have := mul_le_mul_of_nonneg_right ha1N (trpPw_pos hN2 (-161125)).le
    linarith
  have A2 : CT * (2 * CM + 2 * Real.sqrt (CB * CM) + CB) * trpPw N (-232408) ≤ trpPw N (-160566) / 4 := by
    have e : trpPw N (-160566) = trpPw N 71842 * trpPw N (-232408) := by rw [trpPw_mul hN2]; norm_num
    rw [e]
    have := mul_le_mul_of_nonneg_right ha2N (trpPw_pos hN2 (-232408)).le
    linarith
  have A3 : trpPw N (-417546) ≤ trpPw N (-160566) / 4 := by
    have h4 : (4 : ℝ) ≤ trpPw N 256980 := ha3N.trans (trpPw_le hN2 (by norm_num))
    have e : trpPw N (-160566) = trpPw N 256980 * trpPw N (-417546) := by
      rw [trpPw_mul hN2]; norm_num
    rw [e]
    have := mul_le_mul_of_nonneg_right h4 (trpPw_pos hN2 (-417546)).le
    linarith
  have hTT : (N : ℝ) ^ (-eta) * (likelihoodScale N * scH N) = trpPw N (-160566) := by
    have e4 : (N : ℝ) ^ (-eta) = trpPw N (-1) := by unfold trpPw; congr 1; ring
    have e5 : (N : ℝ) ^ (-(260880 * eta)) = trpPw N (-260880) := by unfold trpPw; congr 1; ring
    rw [e4, trp_p_pow, trp_scH_eq N, e5,
      show trpPw N (-1) * (trpPw N 100315 * trpPw N (-260880))
        = trpPw N (-1) * trpPw N 100315 * trpPw N (-260880) by ring,
      trpPw_mul hN2, trpPw_mul hN2]
    norm_num
  rw [hTT]
  have hdec := trp_mean_split I E χ K back g Z D hadd hint
  rw [hdec]
  refine (abs_add_le _ _).trans ?_
  linarith [hK1, hR1, A1, A2, A3]

end ChaosF.Proofs
