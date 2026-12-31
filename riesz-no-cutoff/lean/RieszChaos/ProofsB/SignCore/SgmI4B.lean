module

public import RieszChaos.ProofsB.SignCore.SgmI4A

/-! # `sgm_bad` in the mixture regime (part B of `sgm_bad_of_good`)

In the mixture regime `hb` gives a uniform amplitude `|cut_raw| ≤ C N^κ` for all marks,
so every block product is bounded by `(C N^κ)^r`, and the probability of the bad set
is polynomially small by `sgm_good_const` and `cut_mix_mark_tail`. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric
open scoped ENNReal

lemma sgmi_cut_mix_good (D : CutTrial) (h : sgm_good_const D) : cut_mix_good_at D := by
  unfold cut_mix_good_at
  exact fun A hA => h 1 one_pos A hA

theorem sgmi_bad_of_mixture (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (hb : cut_path_score_at D) (h : sgm_good_const D) : sgm_bad D := by
  obtain ⟨-, -, -, hamp, -⟩ := cut_path_inputs D hm (sgmi_cut_mix_good D h) hb
  obtain ⟨C, κ, hC0, HC⟩ := hamp
  intro r _
  refine Eventually.of_forall fun n => ?_
  intro δ₀ hδ₀ A hA
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = max A (A + κ * r) + 3 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = |T| + 1 := ⟨_, rfl⟩
  have hPpos : 0 < P := by rw [hP]; positivity
  have hE1 := h (1 / 2) (by norm_num) P hPpos
  have hE2 := cut_mix_mark_tail D hm (η := δ₀ / 2) (half_pos hδ₀) P
  have hgrow : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ (N : ℝ) ^ (δ₀ / 2) :=
    ((tendsto_rpow_atTop (half_pos hδ₀)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  have hN2 : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop 2
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    ((hE1.and (hE2.and (hgrow.and (hN2.and HC)))).and
      (eventually_ge_atTop (⌈C ^ r⌉₊ + 2)))
  refine ⟨N₀, fun p hvalid hmul => ?_⟩
  obtain ⟨⟨E1, E2, Gr, N2, HCn⟩, hK⟩ := hN₀ p.N p.hN.1
  have hN1 : 1 ≤ p.N := p.hN.2
  have hNpos : (0 : ℝ) < (p.N : ℝ) := by linarith
  have hCr : C ^ r ≤ (p.N : ℝ) := by
    have h1 : ⌈C ^ r⌉₊ ≤ p.N := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hCN : 0 ≤ C * (p.N : ℝ) ^ κ := mul_nonneg hC0 (Real.rpow_nonneg hNpos.le _)
  have hv : IsProbabilityMeasure (oneParticleMeasure (D.F p.N p.s)) :=
    D.prob p.N hN1 p.s (profileTimeInterval_subset p.hs)
  have hprob : IsProbabilityMeasure (productLaw (D.F p.N) p.s p.N) := by
    unfold productLaw productMeasure
    infer_instance
  have hbound : ∀ Z : Config p.N,
      |∏ e, cut_block_value D n (p.blocks e) p.s (p.u e) Z| ≤ (C * (p.N : ℝ) ^ κ) ^ r := by
    intro Z
    refine sgmi_prod_bound (fun e => cut_block_value D n (p.blocks e) p.s (p.u e) Z) _ hCN ?_
    intro e
    exact sgmi_block_bound D n (p.blocks e) p.s (p.u e) _
      (fun i j Z' => HCn p.s n i j Z' (p.u e))
      (fun z w => sgmi_multiplier_le_one D.row (p.blocks e) (hmul e) z w) Z
  have hmeas : Measurable (fun Z : Config p.N => ∏ e, cut_block_value D n (p.blocks e) p.s (p.u e) Z) :=
    sgmi_prod_meas D n hN1 p.blocks hvalid p.s p.u
  have hint : Integrable (fun Z : Config p.N => ∏ e, cut_block_value D n (p.blocks e) p.s (p.u e) Z)
      (productLaw (D.F p.N) p.s p.N) :=
    sgmi_integrable_of_bound _ _ hmeas _ hbound
  have hsub := sgmi_bad_subset D p.s δ₀ N2 Gr hδ₀
  have hkey : 2 * (p.N : ℝ) ^ (-P) ≤ (p.N : ℝ) ^ (-T) := by
    have hPT : 1 ≤ P - T := by rw [hP]; linarith [le_abs_self T]
    have h1 : (p.N : ℝ) ^ (-T) = (p.N : ℝ) ^ (-P) * (p.N : ℝ) ^ (P - T) := by
      rw [← Real.rpow_add hNpos]
      congr 1
      ring
    have h2 : (p.N : ℝ) ^ (1 : ℝ) ≤ (p.N : ℝ) ^ (P - T) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hPT
    rw [Real.rpow_one] at h2
    have h3 : 0 ≤ (p.N : ℝ) ^ (-P) := Real.rpow_nonneg hNpos.le _
    rw [h1]
    linarith [mul_le_mul_of_nonneg_left h2 h3, mul_le_mul_of_nonneg_left N2 h3]
  have htail : (productLaw (D.F p.N) p.s p.N).real (sgmGood D p.N p.s δ₀)ᶜ ≤ (p.N : ℝ) ^ (-T) := by
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
    linarith [E1 p.s p.hs, E2 p.s p.hs, hkey]
  have hint_bd : ∫ Z in (sgmGood D p.N p.s δ₀)ᶜ,
      |∏ e, cut_block_value D n (p.blocks e) p.s (p.u e) Z| ∂productLaw (D.F p.N) p.s p.N
      ≤ (p.N : ℝ) ^ (-A) := by
    refine (sgmi_setIntegral_le (productLaw (D.F p.N) p.s p.N)
      (fun Z => ∏ e, cut_block_value D n (p.blocks e) p.s (p.u e) Z) _ hbound _).trans ?_
    have hB0 : 0 ≤ (C * (p.N : ℝ) ^ κ) ^ r := by positivity
    refine (mul_le_mul_of_nonneg_left htail hB0).trans ?_
    have hpow : (C * (p.N : ℝ) ^ κ) ^ r = C ^ r * (p.N : ℝ) ^ (κ * (r : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast ((p.N : ℝ) ^ κ) r, ← Real.rpow_mul hNpos.le]
    rw [hpow, mul_assoc, ← Real.rpow_add hNpos]
    have hexp : κ * (r : ℝ) + -T ≤ -A - 3 := by
      rw [hT]; linarith [le_max_right A (A + κ * r)]
    have h3 : (p.N : ℝ) ^ (κ * (r : ℝ) + -T) ≤ (p.N : ℝ) ^ (-A - 3) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
    calc C ^ r * (p.N : ℝ) ^ (κ * (r : ℝ) + -T)
        ≤ C ^ r * (p.N : ℝ) ^ (-A - 3) := mul_le_mul_of_nonneg_left h3 (pow_nonneg hC0 r)
      _ ≤ (p.N : ℝ) * (p.N : ℝ) ^ (-A - 3) :=
          mul_le_mul_of_nonneg_right hCr (Real.rpow_nonneg hNpos.le _)
      _ = (p.N : ℝ) ^ ((1 : ℝ) + (-A - 3)) := by rw [Real.rpow_add hNpos, Real.rpow_one]
      _ ≤ (p.N : ℝ) ^ (-A) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hT_A : (p.N : ℝ) ^ (-T) ≤ (p.N : ℝ) ^ (-A) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [hT]; linarith [le_max_left A (A + κ * r)])
  have hthird : (productLaw (D.F p.N) p.s p.N) (sgmGood D p.N p.s δ₀)ᶜ
      ≤ ENNReal.ofReal ((p.N : ℝ) ^ (-A)) := by
    calc (productLaw (D.F p.N) p.s p.N) (sgmGood D p.N p.s δ₀)ᶜ
        = ENNReal.ofReal ((productLaw (D.F p.N) p.s p.N).real (sgmGood D p.N p.s δ₀)ᶜ) := by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (htail.trans hT_A)
  exact ⟨hint, hint_bd, hthird⟩

/-- `sgm_bad_of_good` with the ordinary regimes left as an explicit input. The mixture
regime is proved from `hb` and `h`; for ordinary laws (`F N = g`, `BaseProfile`) the
statement `sgm_bad` is the open hypothesis `hord`. -/
theorem sgmi_bad_of_good_repaired (D : CutTrial)
    (hb : CutMixture D.α D.T D.g D.flow.Φ D.F → cut_path_score_at D) (h : sgm_good_const D)
    (hord : (∀ N, D.F N = D.g) → BaseProfile D.α D.T D.g → sgm_bad D) : sgm_bad D := by
  rcases D.regime with ⟨hF, hf, _⟩ | ⟨hm, _⟩
  · exact hord hF hf
  · exact sgmi_bad_of_mixture D hm (hb hm) h

end RieszChaos.ProofsB
