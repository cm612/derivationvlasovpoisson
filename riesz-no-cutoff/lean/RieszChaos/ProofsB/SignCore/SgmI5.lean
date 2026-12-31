module

public import RieszChaos.ProofsB.SignCore.SgmI5C
public import RieszChaos.ProofsB.SignCore.SgmI4B

/-! # `sgm_bad` for ordinary trials (part D)

The block product is bounded by a power of the sum of the brackets; the integral over
the complement of the good set is estimated by the second moment and the probability
of the complement (estimate with a free parameter `t`, measurable superset `toMeasurable`),
and the probability is polynomially small by `sgm_good_const` and the mark tail. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric
open scoped ENNReal

/-- The sum of the `k`-th powers of the japanese brackets of the marks. -/
noncomputable def sgmjM (k N : ℕ) (Z : Config N) : ℝ := ∑ l : Fin N, japaneseBracket (Z l) ^ k

lemma sgmjM_nonneg (k N : ℕ) (Z : Config N) : 0 ≤ sgmjM k N Z :=
  Finset.sum_nonneg fun l _ => pow_nonneg (japaneseBracket_pos _).le _

/-- A block is bounded by `c` times the sum of the brackets as soon as the raw symbol is. -/
lemma sgmj_block_le (D : CutTrial) (n : ℕ) {N : ℕ} (b : SignBlock N) (s u c : ℝ)
    (M : Config N → ℝ) (hM : ∀ Z, 0 ≤ M Z) (hc : 0 ≤ c)
    (hcut : ∀ i j : Fin N, i ≠ j → ∀ Z : Config N, |cut_raw D n N s i j u Z| ≤ c * M Z)
    (hmul : ∀ z w, |b.multiplier z w| ≤ 1) (Z : Config N) :
    |cut_block_value D n b s u Z| ≤ c * M Z := by
  cases b with
  | pair i j hij => exact hcut i j hij Z
  | triple i j k hij hik hjk Θ =>
      have h1 : |Θ (Z i) (Z k)| ≤ 1 := hmul (Z i) (Z k)
      simp only [cut_block_value, abs_mul]
      calc |Θ (Z i) (Z k)| * |cut_raw D n N s i j u Z|
          ≤ 1 * (c * M Z) := mul_le_mul h1 (hcut i j hij Z) (abs_nonneg _) zero_le_one
        _ = c * M Z := one_mul _

/-- The pointwise bound of the raw symbol in terms of the sum of the brackets. -/
lemma sgmj_cut_le_M (D : CutTrial) (n N : ℕ) (s u : ℝ) (k : ℕ) (K e : ℝ) (hK : 0 ≤ K)
    (hpt : ∀ i j : Fin N, i ≠ j → ∀ Z : Config N,
      |cut_raw D n N s i j u Z| ≤ K * (N : ℝ) ^ e * (japaneseBracket (Z i) ^ k + japaneseBracket (Z j) ^ k)) :
    ∀ i j : Fin N, i ≠ j → ∀ Z : Config N,
      |cut_raw D n N s i j u Z| ≤ (2 * K * (N : ℝ) ^ e) * sgmjM k N Z := by
  intro i j hij Z
  refine (hpt i j hij Z).trans ?_
  have hx : japaneseBracket (Z i) ^ k ≤ sgmjM k N Z :=
    Finset.single_le_sum (f := fun l => japaneseBracket (Z l) ^ k)
      (fun l _ => pow_nonneg (japaneseBracket_pos _).le _) (Finset.mem_univ i)
  have hy : japaneseBracket (Z j) ^ k ≤ sgmjM k N Z :=
    Finset.single_le_sum (f := fun l => japaneseBracket (Z l) ^ k)
      (fun l _ => pow_nonneg (japaneseBracket_pos _).le _) (Finset.mem_univ j)
  have hc : 0 ≤ K * (N : ℝ) ^ e := mul_nonneg hK (Real.rpow_nonneg (by positivity) _)
  have := mul_le_mul_of_nonneg_left (add_le_add hx hy) hc
  linarith

theorem sgm_bad_ordinary (D : CutTrial) (hF : ∀ N, D.F N = D.g) (hb : BaseProfile D.α D.T D.g)
    (h : sgm_good_const D) : sgm_bad D := by
  obtain ⟨k, K, e, hK, hpt⟩ := sgmj_raw_bound D hb hF
  have key : ∀ N s, productLaw (D.F N) s N = productLaw D.g s N := fun N s => by rw [hF N]
  intro r _
  obtain ⟨Cm, hCm0, hCm⟩ := sgmj_sum_pow_moment (f := D.g) (Φ := D.flow.Φ) hb D.frame k (2 * r)
  obtain ⟨Cr, hCr0, hCr⟩ := sgmj_sum_pow_moment (f := D.g) (Φ := D.flow.Φ) hb D.frame k r
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  filter_upwards [eventually_ge_atTop 1] with n hn
  intro δ₀ hδ₀ A hA
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = A + |e| * r + 2 * r + 2 := ⟨_, rfl⟩
  have hQA : A + 2 ≤ Q := by
    rw [hQdef]
    have := mul_nonneg (abs_nonneg e) hr0
    linarith
  have hQ0 : 0 < Q := by linarith
  have hPpos : 0 < 2 * Q := by linarith
  have E1 := h (1 / 2) (by norm_num) (2 * Q) hPpos
  have E2 := cut_repeat_mark_tail_eventually (η := δ₀ / 2) hb D.frame (half_pos hδ₀) (2 * Q)
  have G1 : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop 2
  have G2 : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ (N : ℝ) ^ (δ₀ / 2) :=
    ((tendsto_rpow_atTop (half_pos hδ₀)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  have G3 : ∀ᶠ N : ℕ in atTop, (2 * K) ^ r * (2 + Cm) ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (E1.and (E2.and (G1.and (G2.and G3))))
  refine ⟨N₀, fun p hvalid hmul => ?_⟩
  obtain ⟨E1N, E2N, G1N, G2N, G3N⟩ := hN₀ p.N p.hN.1
  have hN1 : 1 ≤ p.N := p.hN.2
  have hN0 : (0 : ℝ) < (p.N : ℝ) := by exact_mod_cast (show 0 < p.N by omega)
  have hs' : p.s ∈ profileTimeInterval D.T := profileTimeInterval_subset p.hs
  haveI hv1 : IsProbabilityMeasure (oneParticleMeasure (D.g p.s)) :=
    hb.isProbabilityMeasure_vlasovMeasure D.frame hs'
  haveI hprob : IsProbabilityMeasure (productLaw D.g p.s p.N) := by
    unfold productLaw productMeasure
    infer_instance
  simp only [key]
  set μ := productLaw D.g p.s p.N with hμdef
  set c : ℝ := 2 * K * (p.N : ℝ) ^ e with hcdef
  have hc0 : 0 ≤ c := by
    rw [hcdef]
    exact mul_nonneg (mul_nonneg (by norm_num) hK) (Real.rpow_nonneg hN0.le _)
  -- the block bound and the product bound
  have hcut : ∀ e' : Fin r, ∀ i j : Fin p.N, i ≠ j → ∀ Z : Config p.N,
      |cut_raw D n p.N p.s i j (p.u e') Z| ≤ c * sgmjM k p.N Z := fun e' =>
    sgmj_cut_le_M D n p.N p.s (p.u e') k K e hK
      (fun i j hij Z => hpt p.N hN1 p.s p.hs n hn i j hij (p.u e') (p.hu e') Z)
  have hprod : ∀ Z : Config p.N,
      |∏ e', cut_block_value D n (p.blocks e') p.s (p.u e') Z| ≤ c ^ r * sgmjM k p.N Z ^ r := by
    intro Z
    have h1 : |∏ e', cut_block_value D n (p.blocks e') p.s (p.u e') Z|
        ≤ (c * sgmjM k p.N Z) ^ r := by
      refine sgmi_prod_bound _ _ (mul_nonneg hc0 (sgmjM_nonneg k p.N Z)) fun e' => ?_
      exact sgmj_block_le D n (p.blocks e') p.s (p.u e') c (sgmjM k p.N) (sgmjM_nonneg k p.N) hc0
        (hcut e') (fun z w => sgmi_multiplier_le_one D.row (p.blocks e') (hmul e') z w) Z
    rwa [mul_pow] at h1
  have hmeasP : Measurable (fun Z : Config p.N =>
      ∏ e', cut_block_value D n (p.blocks e') p.s (p.u e') Z) :=
    sgmi_prod_meas D n hN1 p.blocks hvalid p.s p.u
  have hMr : Integrable (fun Z : Config p.N => sgmjM k p.N Z ^ r) μ := (hCr p.N hN1 p.s p.hs).1
  have hsq : ∀ Z : Config p.N, (sgmjM k p.N Z ^ r) ^ 2 = sgmjM k p.N Z ^ (2 * r) := by
    intro Z
    rw [← pow_mul, mul_comm]
  have hsq_int : Integrable (fun Z : Config p.N => (sgmjM k p.N Z ^ r) ^ 2) μ := by
    simp only [hsq]
    exact (hCm p.N hN1 p.s p.hs).1
  have hint_abs : Integrable (fun Z : Config p.N =>
      |∏ e', cut_block_value D n (p.blocks e') p.s (p.u e') Z|) μ := by
    refine Integrable.mono' (hMr.const_mul (c ^ r))
      (continuous_abs.measurable.comp hmeasP).aestronglyMeasurable (ae_of_all _ fun Z => ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact hprod Z
  have hint_prod : Integrable (fun Z : Config p.N =>
      ∏ e', cut_block_value D n (p.blocks e') p.s (p.u e') Z) μ :=
    Integrable.mono' hint_abs hmeasP.aestronglyMeasurable
      (ae_of_all _ fun Z => (Real.norm_eq_abs _).le)
  -- the bad set
  set S := (sgmGood D p.N p.s δ₀)ᶜ with hSdef
  set T := toMeasurable μ S with hTdef
  have hTmeas : MeasurableSet T := measurableSet_toMeasurable μ S
  have hST : S ⊆ T := subset_toMeasurable μ S
  have hTμ : μ.real T = μ.real S := by
    unfold Measure.real
    rw [measure_toMeasurable]
  have hsub := sgmi_bad_subset D p.s δ₀ G1N G2N hδ₀
  have E1s := E1N p.s p.hs
  have E2s := E2N p.s p.hs
  rw [key] at E1s
  have hμS : μ.real S ≤ 2 * (p.N : ℝ) ^ (-(2 * Q)) := by
    calc μ.real S ≤ μ.real ({Z : Config p.N | ¬ PredictionGoodRow (1 / 2) D.α D.T D.g D.χ D.row D.flow p.s p.N Z}
          ∪ {Z : Config p.N | ∃ i : Fin p.N, (p.N : ℝ) ^ (δ₀ / 2) ≤ japaneseBracket (Z i)}) :=
            measureReal_mono hsub
      _ ≤ μ.real {Z : Config p.N | ¬ PredictionGoodRow (1 / 2) D.α D.T D.g D.χ D.row D.flow p.s p.N Z}
          + μ.real {Z : Config p.N | ∃ i : Fin p.N, (p.N : ℝ) ^ (δ₀ / 2) ≤ japaneseBracket (Z i)} :=
            measureReal_union_le _ _
      _ ≤ (p.N : ℝ) ^ (-(2 * Q)) + (p.N : ℝ) ^ (-(2 * Q)) := add_le_add E1s E2s
      _ = 2 * (p.N : ℝ) ^ (-(2 * Q)) := by ring
  -- the integral over the bad set
  have hsetI : ∫ Z in S, |∏ e', cut_block_value D n (p.blocks e') p.s (p.u e') Z| ∂μ
      ≤ c ^ r * ∫ Z in T, sgmjM k p.N Z ^ r ∂μ := by
    calc ∫ Z in S, |∏ e', cut_block_value D n (p.blocks e') p.s (p.u e') Z| ∂μ
        ≤ ∫ Z in S, c ^ r * sgmjM k p.N Z ^ r ∂μ :=
          integral_mono hint_abs.integrableOn (hMr.const_mul _).integrableOn (fun Z => hprod Z)
      _ = c ^ r * ∫ Z in S, sgmjM k p.N Z ^ r ∂μ := integral_const_mul _ _
      _ ≤ c ^ r * ∫ Z in T, sgmjM k p.N Z ^ r ∂μ :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_set hMr.integrableOn
            (ae_of_all _ fun Z => pow_nonneg (sgmjM_nonneg k p.N Z) r) (ae_of_all _ fun Z hZ => hST hZ))
            (pow_nonneg hc0 r)
  have hAM : ∫ Z in T, sgmjM k p.N Z ^ r ∂μ ≤
      (∫ Z, (sgmjM k p.N Z ^ r) ^ 2 ∂μ) / (2 * (p.N : ℝ) ^ Q) +
        (p.N : ℝ) ^ Q * μ.real T / 2 := by
    have := sgmj_setIntegral_le_sq μ (fun Z => sgmjM k p.N Z ^ r) hMr hsq_int hTmeas
      (t := (p.N : ℝ) ^ Q) (Real.rpow_pos_of_pos hN0 Q)
    simpa only [mul_comm] using this
  have hmoment : ∫ Z, (sgmjM k p.N Z ^ r) ^ 2 ∂μ ≤ (p.N : ℝ) ^ (2 * r) * (1 + (p.N : ℝ) * Cm) := by
    simp only [hsq]
    exact (hCm p.N hN1 p.s p.hs).2
  have hA2 : 2 * (p.N : ℝ) ^ (-(2 * Q)) ≤ (p.N : ℝ) ^ (-A) := by
    have hN1r : (1 : ℝ) ≤ (p.N : ℝ) := by exact_mod_cast hN1
    calc 2 * (p.N : ℝ) ^ (-(2 * Q)) ≤ (p.N : ℝ) * (p.N : ℝ) ^ (-(2 * Q)) :=
          mul_le_mul_of_nonneg_right G1N (Real.rpow_nonneg hN0.le _)
      _ = (p.N : ℝ) ^ (1 + -(2 * Q)) := by rw [Real.rpow_add hN0, Real.rpow_one]
      _ ≤ (p.N : ℝ) ^ (-A) := Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)
  have harith := sgmj_tail_arith G1N r hK hCm0 hA.le hQdef G3N (μ.real T)
    (by rw [hTμ]; exact hμS)
  have hbound : ∫ Z in S, |∏ e', cut_block_value D n (p.blocks e') p.s (p.u e') Z| ∂μ
      ≤ (p.N : ℝ) ^ (-A) := by
    refine hsetI.trans ?_
    refine (mul_le_mul_of_nonneg_left hAM (pow_nonneg hc0 r)).trans ?_
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hc0 r)) harith
    exact add_le_add (div_le_div_of_nonneg_right hmoment (by positivity)) le_rfl
  have hfin : μ S ≤ ENNReal.ofReal ((p.N : ℝ) ^ (-A)) := by
    calc μ S = ENNReal.ofReal (μ.real S) := by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ ENNReal.ofReal ((p.N : ℝ) ^ (-A)) := ENNReal.ofReal_le_ofReal (hμS.trans hA2)
  exact ⟨hint_prod, hbound, hfin⟩

/-- The second form of the bad-set bound: the ordinary regime is `sgm_bad_ordinary`, the
mixture regime is `sgmi_bad_of_mixture`. -/
theorem sgm_bad_of_good (D : CutTrial)
    (hs : CutMixture D.α D.T D.g D.flow.Φ D.F → cut_path_score_at D) (h : sgm_good_const D) :
    sgm_bad D :=
  sgmi_bad_of_good_repaired D hs h (fun hF hb => sgm_bad_ordinary D hF hb h)

end RieszChaos.ProofsB
