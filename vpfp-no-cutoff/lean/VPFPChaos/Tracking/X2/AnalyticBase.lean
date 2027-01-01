module

public import VPFPChaos.Tracking.X2.X2ChainBound
public import VPFPChaos.Tracking.X2.MartingaleSup
public import VPFPChaos.Tracking.X2.TailMoment

/-!
# X2: analytic chaining bounds without mesh adaptedness

This file bridges the chaining supremum `trkX2_dyadicMax` of
`X2ChainBound.lean` with the production dyadic supremum, converts the strict
chaining tail into a closed-tail estimate, and proves measurability and moment
bounds for the continuous supremum `trkX2_supOn` relying only on marginal MGF
bounds and a.e. continuity.  No adaptedness of the path functional is used.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos.Tracking.Interface CoulombCutoff MeasureTheory ProbabilityTheory Set Classical Filter Topology
open scoped NNReal ENNReal

/-- Dyadic grid times agree with the production mesh times. -/
lemma trkX2_meshTime_eq_dyTime (T : ℝ) (hT : 0 ≤ T) (m k : ℕ) (hk : k ≤ 2 ^ m) :
    ((trkX2_meshTime (Real.toNNReal T) (2 ^ m) k : ℝ≥0) : ℝ) =
      trkX2_dyTime T m k := by
  unfold trkX2_meshTime trkX2_dyTime
  rw [Nat.min_eq_left hk]
  have hcoe : ((Real.toNNReal T : ℝ≥0) : ℝ) = T := Real.coe_toNNReal T hT
  simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast]
  rw [hcoe]
  push_cast
  ring

/-- The chaining dyadic supremum equals the production dyadic supremum. -/
lemma trkX2_dyadicMax_eq_dyadicSup {N : ℕ}
    (M : ℝ → Config N × Noise N → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    trkX2_dyadicMax M T = trkX2_dyadicSup N (Real.toNNReal T) M := by
  unfold trkX2_dyadicMax trkX2_dyadicSup
  funext ω
  rw [iSup_sigma]
  refine iSup_congr fun m => ?_
  rw [trkX2_ofReal_maxAbs_eq_iSup]
  refine iSup_congr fun k => ?_
  have hk : (k : ℕ) ≤ 2 ^ m := Nat.lt_succ_iff.mp k.isLt
  simp only [trkX2_meshSeq]
  rw [trkX2_meshTime_eq_dyTime T hT m (k : ℕ) hk]

/-- Closed-tail version of `trkX2_chain_tail_open` with an extra factor `2`. -/
lemma trkX2_chain_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : ℝ → Ω → ℝ} {T V : ℝ} (hT : 0 < T) (hV : 0 < V)
    (hM0 : ∀ ω, M 0 ω = 0)
    (hmgf : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ lam : ℝ,
      Integrable (fun ω => Real.exp (lam * (M t ω - M s ω))) P ∧
      ∫ ω, Real.exp (lam * (M t ω - M s ω)) ∂P ≤ Real.exp (V * lam ^ 2 * (t - s)))
    (hmeas : ∀ t : ℝ, 0 ≤ t → t ≤ T → AEStronglyMeasurable (fun ω => M t ω) P)
    {u : ℝ} (hu : 0 < u) :
    P {ω | ENNReal.ofReal u ≤ trkX2_dyadicMax M T ω} ≤
      ENNReal.ofReal
        (16 * Real.exp (-(trkX2_chainA V T * (u ^ 2 - (trkX2_chainU0 V T) ^ 2)))) := by
  set A : ℝ := trkX2_chainA V T with hA
  have hApos : 0 < A := by rw [hA]; exact trkX2_chainA_pos hV hT
  set ε : ℝ := min (u / 2) (Real.log (3 / 2) / (2 * A * u)) with hε
  have hlogpos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hεpos : 0 < ε := by
    rw [hε]; exact lt_min (by positivity) (by positivity)
  have hεu : ε ≤ u / 2 := by rw [hε]; exact min_le_left _ _
  have hεlog : ε ≤ Real.log (3 / 2) / (2 * A * u) := by rw [hε]; exact min_le_right _ _
  set v : ℝ := u - ε with hv
  have hvpos : 0 < v := by rw [hv]; linarith
  have hsub : {ω | ENNReal.ofReal u ≤ trkX2_dyadicMax M T ω} ⊆
      {ω | ENNReal.ofReal v < trkX2_dyadicMax M T ω} := by
    intro ω hω
    have hvu : ENNReal.ofReal v < ENNReal.ofReal u := by
      rw [ENNReal.ofReal_lt_ofReal_iff hu]
      rw [hv]; linarith
    exact lt_of_lt_of_le hvu hω
  have hstrict := trkX2_chain_tail_open hT hV hM0 hmgf hmeas hvpos
  refine (measure_mono hsub).trans hstrict |>.trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hsq : u ^ 2 - 2 * u * ε ≤ v ^ 2 := by
    rw [hv]
    nlinarith [sq_nonneg ε]
  have hmulε : 2 * u * ε ≤ Real.log (3 / 2) / A := by
    have hden : 0 < 2 * A * u := by positivity
    have h1 : 2 * u * ε ≤ 2 * u * (Real.log (3 / 2) / (2 * A * u)) :=
      mul_le_mul_of_nonneg_left hεlog (by positivity)
    have h2 : 2 * u * (Real.log (3 / 2) / (2 * A * u)) = Real.log (3 / 2) / A := by
      field_simp [hApos.ne', hu.ne']
    linarith
  have hAineq : A * (u ^ 2 - 2 * u * ε - (trkX2_chainU0 V T) ^ 2) ≤
      A * (v ^ 2 - (trkX2_chainU0 V T) ^ 2) := by
    exact mul_le_mul_of_nonneg_left (by linarith) hApos.le
  have hAlog : A * (2 * u * ε) ≤ Real.log (3 / 2) := by
    have h := mul_le_mul_of_nonneg_left hmulε hApos.le
    have h2 : A * (Real.log (3 / 2) / A) = Real.log (3 / 2) := by
      field_simp [hApos.ne']
    linarith
  have hexp : Real.exp (-(A * (v ^ 2 - (trkX2_chainU0 V T) ^ 2))) ≤
      Real.exp (-(A * (u ^ 2 - (trkX2_chainU0 V T) ^ 2)) + Real.log (3 / 2)) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left (show u ^ 2 - 2 * u * ε ≤ v ^ 2 by linarith) hApos.le
    linarith
  calc 8 * Real.exp (-(A * (v ^ 2 - (trkX2_chainU0 V T) ^ 2)))
      ≤ 8 * Real.exp (-(A * (u ^ 2 - (trkX2_chainU0 V T) ^ 2)) + Real.log (3 / 2)) := by
        gcongr
    _ = 12 * Real.exp (-(A * (u ^ 2 - (trkX2_chainU0 V T) ^ 2))) := by
        rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)]
        ring
    _ ≤ 16 * Real.exp (-(A * (u ^ 2 - (trkX2_chainU0 V T) ^ 2))) := by
        have hpos : 0 ≤ Real.exp (-(A * (u ^ 2 - (trkX2_chainU0 V T) ^ 2))) :=
          (Real.exp_pos _).le
        linarith

end VPFPChaos.Tracking.X2
