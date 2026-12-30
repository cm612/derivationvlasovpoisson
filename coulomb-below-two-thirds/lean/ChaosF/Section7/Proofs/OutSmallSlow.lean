module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.OutSmallDegreeMean
public import ChaosF.Section7.Proofs.OutSmallRow
public import ChaosF.Section7.Proofs.ArrVisitMean
public import ChaosF.Section4.Proofs.PrcMeas

/-! Measurable slow-pair events on the longer step scales. -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory S7
open scoped ENNReal

private lemma out_small_slow_scale {N : ℕ} (hN : 2 ≤ N) (I : Step N) (hI : I.Scales)
    (β : ℝ) (hβ : BetaRange β) :
    (N : ℝ) ^ 2 * (I.h * coreRadius β N ^ 2 * scu0 N ^ 4) ≤ likelihoodScale N := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : (0 : ℝ) < N := zero_lt_one.trans_le hn
  have hh : I.h ≤ sch1 N := by
    rcases hI with h | h | h <;> rw [h.1]
    · exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
    · exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
  calc
    _ ≤ (N : ℝ)^2 * (sch1 N * coreRadius β N ^ 2 * scu0 N ^ 4) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hh (sq_nonneg _))
        (pow_nonneg (Real.rpow_nonneg hp.le _) _)) (sq_nonneg _)
    _ ≤ _ := by
      simp only [sch1, coreRadius, scu0, powScale, likelihoodScale, ← Real.rpow_mul_natCast hp.le]
      rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_add hp]
      apply Real.rpow_le_rpow_of_exponent_le hn
      norm_num [eta]
      linarith [hβ.1]

theorem out_small_slow (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N ≥ N₀, 2 ≤ N → ∀ I : Step N, I.Scales → I.d = scd1 N → I.InTime T → ∀ b,
        ∃ U : Set (Fin 2 → Phase), MeasurableSet U ∧
          (N : ℝ≥0∞)^2 * (Measure.pi fun _ : Fin 2 => RepulsiveChaos.markLaw E.f (I.from' b)) U ≤
            ENNReal.ofReal (C * logScale N * likelihoodScale N) ∧
          ∀ w : Fin 2 → Phase, Small E I b (w 0) (w 1) →
            I.pu E b (w 0) (w 1) < 2 * Uof E I b (w 0) (w 1) → w ∈ U := by
  classical
  obtain ⟨C, hC, N₀, hmean⟩ := out_small_degree_mean_wide T pad Cf cf
  refine ⟨12 * 8^4 * C, by positivity, N₀, ?_⟩
  intro E hE hET N hN₀ hN I hI hd ht b
  have htE : I.InTime E.T := hET.symm ▸ ht
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : (0 : ℝ) < N := zero_lt_one.trans_le hn
  have hh := (miss_step_scales I hN hI).1
  let ε := E.ε N
  let u₀ := scu0 N
  have he : 0 < ε := Real.rpow_pos_of_pos hp _
  have hu₀ : 0 < u₀ := Real.rpow_pos_of_pos hp _
  have heN : (N : ℝ)⁻¹ ≤ ε := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith [hE.beta.2])
  have heσ : ε ≤ scSigma N := Real.rpow_le_rpow_of_exponent_le hn (by
    norm_num [eta]; linarith [hE.beta.1])
  have hσ : scSigma N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num [eta])
  have hσN : scSigma N ≤ 4 * (N : ℝ)^2 := hσ.trans (by nlinarith only [hn, sq_nonneg ((N:ℝ)-1)])
  obtain ⟨S, hS, hSr, hgrid⟩ := out_small_row_grid hN heN heσ hσN
  have hL : 0 ≤ logScale N := zero_le_one.trans (st_logScale_one hN)
  let μ := RepulsiveChaos.markLaw E.f (I.from' b)
  have hs := miss_padded hE htE (miss_from_mem htE b)
  have : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData _ hs).1
  let ν := Measure.pi (fun _ : Fin 2 => μ)
  let v (y : ℝ) := 8 * u₀ * ε / y
  let P (y : ℝ) (x w : Phase) := I.pr E b x w ≤ y ∧ ‖x.2 - w.2‖ ≤ v y
  let A (y : ↥S) : Set (Fin 2 → Phase) :=
    if (y : ℝ)^2 ≤ 8 * u₀ * ε * I.h then {w | P y (w 0) (w 1)} else ∅
  have hmeas (y : ↥S) : MeasurableSet {w : Fin 2 → Phase | P y (w 0) (w 1)} := by
    have hpair : Measurable (fun w : Fin 2 → Phase => (w 0, w 1)) :=
      (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
    have hpr := (prc_pr_measurable hE I htE b).comp hpair
    have hv : Measurable (fun w : Fin 2 → Phase => ‖(w 0).2 - (w 1).2‖) :=
      (((measurable_pi_apply 0).snd).sub ((measurable_pi_apply 1).snd)).norm
    exact (measurableSet_le hpr measurable_const).inter (measurableSet_le hv measurable_const)
  have hAm (y : ↥S) : MeasurableSet (A y) := by
    dsimp only [A]
    split_ifs
    · exact hmeas y
    · exact MeasurableSet.empty
  let B := 8^4 * C * (I.h * ε^2 * u₀^4)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hprob (y : ↥S) : ν (A y) ≤ ENNReal.ofReal B := by
    dsimp only [A]
    split_ifs with hy
    swap
    · simp
    have hey := (hSr y y.property).1
    have hy₀ : (0 : ℝ) < y := he.trans_le hey
    have hyv : (y : ℝ) / I.h ≤ v y := by
      apply (div_le_iff₀ hh).mpr
      dsimp only [v]
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hy₀).mpr
      simpa only [pow_two] using hy
    have hmarg (x : Phase) : μ {w | P y x w} ≤ ENNReal.ofReal B := by
      obtain ⟨D, _, hD, hcontain⟩ := hmean E hE hET N hN₀ hN I hI hd ht b x y hy₀ (v y) hyv
      have hsub : {w | P y x w} ⊆ D := fun w hw => hcontain w hw.1 hw.2
      have hratio : ε / (y : ℝ) ≤ 1 := (div_le_one hy₀).mpr hey
      have hbound : C * I.h * (y : ℝ)^2 * (v y)^4 ≤ B := by
        calc
          _ = B * (ε / (y : ℝ))^2 := by dsimp only [B, v]; field_simp [hy₀.ne']
          _ ≤ _ := mul_le_of_le_one_right hB
            (pow_le_one₀ (div_nonneg he.le hy₀.le) hratio)
      exact (measure_mono hsub).trans (by
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ D)]
        exact ENNReal.ofReal_le_ofReal (hD.trans hbound))
    have hprod := arr_visit_fin_two μ (P y) (ENNReal.ofReal B) univ MeasurableSet.univ (hmeas y) hmarg
    simpa only [mem_univ, true_and, measure_univ, mul_one] using hprod
  refine ⟨⋃ y : ↥S, A y, MeasurableSet.iUnion hAm, ?_, ?_⟩
  · have hsum : ν (⋃ y : ↥S, A y) ≤ ENNReal.ofReal ((S.card : ℝ) * B) := by
      calc
        _ ≤ ∑' _j : ↥S, ENNReal.ofReal B := (measure_iUnion_le A).trans (tsum_le_tsum hprob)
        _ = _ := by
          rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    refine (mul_le_mul_of_nonneg_left hsum bot_le).trans ?_
    rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (N : ℝ)^2)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (N : ℝ)^2 * ((12 * logScale N) * B) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS hB) (sq_nonneg _)
      _ = (12 * 8^4 * C * logScale N) * ((N : ℝ)^2 * (I.h * ε^2 * u₀^4)) := by dsimp [B]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (out_small_slow_scale hN I hI E.β hE.beta) (by positivity)
  · intro w hw hslow
    let q := I.pr E b (w 0) (w 1)
    have hq : ε ≤ q := (ratio_price_min I E hE htE hN b (w 0) (w 1)).1
    have hq₀ := he.trans_le hq
    obtain ⟨y, hy, hqy, hyq⟩ := hgrid q ⟨hq, hw⟩
    have hy₀ := hq₀.trans_le hqy
    have hslow' : max (q / I.h) ‖(w 0).2 - (w 1).2‖ < 2 * (u₀ * ε / q) := by
      simpa only [Step.pu, max_comm, Uof, q, u₀, ε] using hslow
    have hsq : q^2 ≤ 2 * u₀ * ε * I.h := by
      have h := (le_max_left (q / I.h) ‖(w 0).2 - (w 1).2‖).trans hslow'.le
      have h' := (div_le_iff₀ hh).mp h
      have h'' := mul_le_mul_of_nonneg_right h' hq₀.le
      rw [show 2 * (u₀*ε/q) * I.h * q = 2*u₀*ε*I.h by field_simp] at h''
      simpa only [pow_two] using h''
    have hy' : y^2 ≤ 8 * u₀ * ε * I.h := by
      have h := pow_le_pow_left₀ hy₀.le hyq 2
      nlinarith only [h, hsq]
    have hspeed : ‖(w 0).2 - (w 1).2‖ ≤ v y := by
      refine ((le_max_right (q / I.h) _).trans hslow'.le).trans ?_
      dsimp only [v]
      rw [show 2 * (u₀*ε/q) = (2*u₀*ε)/q by ring]
      apply (div_le_div_iff₀ hq₀ hy₀).mpr
      have h := mul_le_mul_of_nonneg_left hyq (show 0 ≤ 2 * u₀ * ε by positivity)
      nlinarith only [h, mul_nonneg (show 0 ≤ 4 * u₀ * ε by positivity) hq₀.le]
    refine mem_iUnion.mpr ⟨⟨y, hy⟩, ?_⟩
    simpa only [A, ite_eq_left hy', mem_ofPred_eq, P, Subtype.coe_mk] using And.intro hqy hspeed

end ChaosF.Proofs
