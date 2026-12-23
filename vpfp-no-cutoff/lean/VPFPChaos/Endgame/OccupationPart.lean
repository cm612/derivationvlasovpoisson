module

public import VPFPChaos.Endgame.OccPair
public import VPFPChaos.Endgame.IidBound
public import VPFPChaos.Endgame.Assembly

/-! # The occupation part (companion note, `occupation_part`)

`occupation_part_of`: the frozen `OccupationPart` for every `T ≤ T0` from the good stop (`StopExistsStatement`)
and the pair-occupation estimate (`OccPairStatement`). For `N ≥ N0` the stop is transported from `Sp N` to the
product space by the measure preserving embedding `toSp`; for `3 ≤ N < N0` the stop `ζ = 0` is used, which
is admissible because `failureRate I N ≥ 1/N`. -/

@[expose] public section

namespace VPFPChaos.Endgame

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set
open VPFPChaos VPFPChaos.Dynkin VPFPChaos.Hierarchy VPFPChaos.Stops VPFPChaos.Girsanov
open scoped NNReal ENNReal

/-- The failure rate is at least `1 / N` for `N ≥ 3`. -/
theorem one_div_le_failureRate (I : Interaction) {N : ℕ} (hN : 3 ≤ N) : 1 / (N : ℝ) ≤ failureRate I N := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  unfold failureRate
  split_ifs
  · have h1 : (N : ℝ) ^ (-(1 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 5 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_neg_one] at h1
    simpa using h1
  · have hlog : 0 < Real.log N := Real.log_pos (by linarith)
    have := Real.log_le_sub_one_of_pos hNpos
    exact one_div_le_one_div_of_le hlog (by linarith)

/-- The pair occupation vanishes for the stop `ζ = 0`. -/
theorem pairOccupation_zero (I : Interaction) (T : ℝ≥0) {N : ℕ} (b D : ℝ) (i j : Fin N) (z0 : Config N)
    (w : Fin N → C(ℝ≥0, Pos)) : pairOccupation I T b D i j z0 w 0 = 0 := by
  rw [pairOccupation_eq]
  have : {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ ENNReal.ofReal t < 0} = ∅ := by
    ext t
    simp
  rw [this]
  simp

/-- **The occupation part** (blueprint `occupation_part`). -/
theorem occupation_part_of {I : Interaction} {α Mα Λ : ℝ} (hstop : StopExistsStatement I α Mα Λ)
    (hpair : OccPairStatement I) : OccupationStatement I α Mα Λ := by
  obtain ⟨Ts, c, hTs, -, hc, hex⟩ := hstop
  refine ⟨Ts, hTs, ?_⟩
  intro T hT hTT
  have hc' : c.Ok I T := hc.mono hTT
  obtain ⟨Cp, N0, hCp⟩ := hpair T c hc'
  refine ⟨max (max c.C Cp) (N0 : ℝ) + 1, by positivity, ?_⟩
  intro fIn hfIn W hW N hN
  set C : ℝ := max (max c.C Cp) (N0 : ℝ) + 1 with hCdef
  have hcC : c.C ≤ C := by
    have := le_max_left c.C Cp
    have := le_max_left (max c.C Cp) (N0 : ℝ)
    linarith
  have hCpC : Cp ≤ C := by
    have := le_max_right c.C Cp
    have := le_max_left (max c.C Cp) (N0 : ℝ)
    linarith
  have hN0C : (N0 : ℝ) ≤ C := by
    have := le_max_right (max c.C Cp) (N0 : ℝ)
    linarith
  have hfr := failureRate_nonneg I hN
  have := initialMeasure_isProb hfIn
  have := hW.isProbabilityMeasure
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  by_cases hNN : N0 ≤ N
  · obtain ⟨ζ, hζ⟩ := hex fIn hfIn W hW N hN
    have hζ' := hζ.mono hTT
    have hmp := toSp_measurePreserving fIn N W
    have emb : MeasurableEmbedding (toSp (N := N)) := (toSpEquiv N).measurableEmbedding
    refine ⟨fun ω => ζ (toSp ω), hζ.meas.comp emb.measurable, fun ω => hζ.le_life (toSp ω), ?_, ?_⟩
    · have h1 := hmp.measure_preimage_emb emb {p | ζ p ≤ (T : ℝ≥0∞)}
      have h2 : {ω | ζ (toSp ω) ≤ (T : ℝ≥0∞)} = toSp ⁻¹' {p | ζ p ≤ (T : ℝ≥0∞)} := rfl
      rw [h2, h1]
      refine hζ'.prob.trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_right hcC hfr
    · intro i j hij
      have h1 := hmp.lintegral_comp_emb emb
        (fun p : Sp N => pairOccupation I T (bR N) (Dd N) i j p.1.1 p.2 (ζ p))
      refine le_trans (le_of_eq h1) ?_
      refine (hCp N fIn W ζ hNN hζ' i j hij).trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_right hCpC (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · push Not at hNN
    refine ⟨fun _ => 0, measurable_const, fun _ => zero_le, ?_, ?_⟩
    · refine le_trans (measure_mono (Set.subset_univ _)) ?_
      rw [measure_univ]
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := one_div_le_failureRate I hN
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have hNC : (N : ℝ) ≤ C := by
        have : (N : ℝ) ≤ N0 := by exact_mod_cast hNN.le
        linarith
      calc (1 : ℝ) = (N : ℝ) * (1 / N) := by field_simp
        _ ≤ C * failureRate I N := mul_le_mul hNC h1 (by positivity) (by linarith)
    · intro i j hij
      simp only [pairOccupation_zero, lintegral_zero]
      exact zero_le

end VPFPChaos.Endgame
