module

public import RieszChaos.ProofsB.S5.Limit.S5LimitDetBound
public import RieszChaos.ProofsB.S5.Base.S5BaseUpdate
public import RieszChaos.ProofsB.S4.S4S1First
public import RieszChaos.ProofsB.S5.Regularity.S5CharacteristicRegularity
public import RieszChaos.ProofsB.S5.FiniteStep.S5FiniteStepDeriv

public import RieszChaos.ProofsB.S5.FiniteStep.S5FiniteStepGeom03

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos
set_option maxHeartbeats 790000 in
/-- Bound on the first tested iterate minus the independent path family. -/
lemma norm_scaledPath_testedFamily_one_sub_zero_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} (hα : IsRieszExponent α) (hχ : SmoothCutoff χ)
    (hf : StrongProfile α T f) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (n : ℕ) (i j start : Fin N) (Z : Config N)
    (hstart : start = i ∨ start = j) :
    ∀ r ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z : Phase,
      ‖scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row Φ n s N i j start Z 1) r z -
        scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row Φ n s N i j start Z 0) r z‖ ≤
        pathBaseBound hα hχ hf row hrow hd hN := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  let lval : ℝ := signB row N
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  have hhle : h ≤ 1 := signH_le_one'' row hrow hN
  have hlpos : 0 < lval := signB_pos' row hN
  have hlh : lval ≤ signH row N := (signBPrime_le_signB_le_signH row hrow hN).2
  have hbase : BaseProfile α T f := hf.toBaseProfile
  let S : Finset (Fin N) := predictionIndexSet i j
  let B : Fin N → ℝ → Phase := fun k q =>
    backgroundPath α χ row Φ n s N i j n k q Z
  let CQ : ℝ := predictionQUnscaledBound hα hχ row hd hN hlpos hlh
  let CE : ℝ := profileFieldBound hbase
  have hCQ_nonneg : 0 ≤ CQ := predictionQUnscaledBound_nonneg hα hχ row hd hN hlpos hlh
  have hCE_nonneg : 0 ≤ CE := profileFieldBound_nonneg hbase
  have hQb : ∀ Y W : Pos, ‖predictionQ α χ row N lval Y W‖ ≤ CQ :=
    fun Y W => norm_predictionQ_le_unscaledBound hα hχ row hd hN hlpos hlh Y W
  have hBcont : ∀ k : Fin N, ContinuousOn (fun q : ℝ => B k q) (Set.Icc (0 : ℝ) h) :=
    continuousOn_backgroundPath_final (Φ := Φ) (f := f) (α := α) (T := T)
      hΦ hχ hrow hN hs hT n i j Z
  intro r hr z
  let z₀ : Phase := unscalePhase b h z
  let rhsA : ℝ → Pos := fun q =>
    ∑ k ∈ S, ((N : ℝ)⁻¹) • predictionQ α χ row N lval
      (position (independentPath Φ s q z₀ - B k q))
      (velocity (independentPath Φ s q z₀ - B k q))
  let rhsE : ℝ → Pos := fun q =>
    rieszField α f (s + q) (position (independentPath Φ s q z₀))
  have hF1_eq : ∀ r' : ℝ,
      testedFamily α χ row Φ n s N i j start Z 1 r' z₀ = integralUpdate rhsA z₀ r' := by
    intro r'
    have hsucc := testedFamily_succ (α := α) (χ := χ) (row := row) (Φ := Φ)
      n s N i j start Z (t := 0) hstart
    have hfun0 : testedFamily α χ row Φ n s N i j start Z 0 =
        fun q z' => independentPath Φ s q z' := by
      funext q z'
      exact testedFamily_zero α χ row Φ n s N i j start Z q z'
    have h1 : testedFamily α χ row Φ n s N i j start Z (0 + 1) r' z₀ =
        sumUpdatePath S α χ row N lval
          (testedFamily α χ row Φ n s N i j start Z 0) B z₀ r' := by
      simpa using (congrFun (congrFun hsucc r') z₀)
    rw [h1]
    simp [sumUpdatePath, hfun0, rhsA, S, B, lval]
  have hAcont : ContinuousOn rhsA (Set.Icc (0 : ℝ) h) := by
    refine continuousOn_finsetSum S (fun k hk => ?_)
    have hpath := continuousOn_independentPath hΦ hs hT hhle z₀
    have hsub : ContinuousOn (fun q : ℝ => independentPath Φ s q z₀ - B k q)
        (Set.Icc (0 : ℝ) h) := hpath.sub (hBcont k)
    have hq := continuousOn_predictionQ_comp (α := α) (χ := χ) (row := row)
      (N := N) (lval := lval) hχ hsub
    exact continuousOn_smul_const_fun hq ((N : ℝ)⁻¹)
  have hEcont : ContinuousOn rhsE (Set.Icc (0 : ℝ) h) := by
    have hfield := RieszChaos.ProofsB.rieszField_continuousOn (α := α) (T := T) (f := f)
      hα hbase.toC2
    have hpath := continuousOn_independentPath hΦ hs hT hhle z₀
    have hpos : ContinuousOn (fun q : ℝ => position (independentPath Φ s q z₀))
        (Set.Icc (0 : ℝ) h) :=
      (ContinuousLinearMap.fst ℝ Pos Pos).continuous.comp_continuousOn hpath
    have hmap : ContinuousOn (fun q : ℝ =>
        (s + q, position (independentPath Φ s q z₀))) (Set.Icc (0 : ℝ) h) :=
      (continuous_const.add continuous_id).continuousOn.prodMk hpos
    have hmaps : Set.MapsTo (fun q : ℝ =>
        (s + q, position (independentPath Φ s q z₀))) (Set.Icc (0 : ℝ) h)
        (profileTimeInterval T ×ˢ (Set.univ : Set Pos)) := by
      intro q hq
      refine ⟨⟨?_, ?_⟩, mem_univ _⟩
      · linarith [hs.1, hq.1]
      · linarith [hs.2, hq.2, hhle]
    have hcomp := hfield.comp hmap hmaps
    simpa [rhsE, Function.comp_def] using hcomp
  have hrhsA_le : ∀ q : ℝ, ‖rhsA q‖ ≤ CQ := by
    intro q
    have hterm : ∀ k ∈ S, ‖((N : ℝ)⁻¹) • predictionQ α χ row N lval
        (position (independentPath Φ s q z₀ - B k q))
        (velocity (independentPath Φ s q z₀ - B k q))‖ ≤ (N : ℝ)⁻¹ * CQ := by
      intro k hk
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
      exact mul_le_mul_of_nonneg_left (hQb _ _) (inv_nonneg.mpr (Nat.cast_nonneg N))
    calc ‖rhsA q‖
        ≤ ∑ k ∈ S, (N : ℝ)⁻¹ * CQ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
      _ = (S.card : ℝ) * ((N : ℝ)⁻¹ * CQ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * ((N : ℝ)⁻¹ * CQ) := by
          have hcard : (S.card : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast (by simpa using Finset.card_le_univ S)
          have hpos : 0 ≤ (N : ℝ)⁻¹ * CQ :=
            mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) hCQ_nonneg
          exact mul_le_mul_of_nonneg_right hcard hpos
      _ = CQ := by
          have hNne : (N : ℝ) ≠ 0 := by positivity
          field_simp [hNne]
  have hrhsE_le : ∀ q ∈ Set.Icc (0 : ℝ) h, ‖rhsE q‖ ≤ CE := by
    intro q hq
    have hsq : s + q ∈ profileTimeInterval T := by
      refine ⟨?_, ?_⟩
      · linarith [hs.1, hq.1]
      · linarith [hs.2, hq.2, hhle]
    exact norm_rieszField_le_profileFieldBound hbase hsq _
  have hFbound : ∀ r' ∈ Set.Icc (0 : ℝ) h,
      ‖∫ q in (0 : ℝ)..r', (rhsA q - rhsE q)‖ ≤ h * (CQ + CE) := by
    intro r' hr'
    have hcontA_r : ContinuousOn rhsA (Set.Icc (0 : ℝ) r') :=
      hAcont.mono (fun q hq => ⟨hq.1, le_trans hq.2 hr'.2⟩)
    have hcontE_r : ContinuousOn rhsE (Set.Icc (0 : ℝ) r') :=
      hEcont.mono (fun q hq => ⟨hq.1, le_trans hq.2 hr'.2⟩)
    have hdiff_cont : ContinuousOn (fun q : ℝ => rhsA q - rhsE q)
        (Set.Icc (0 : ℝ) r') := hcontA_r.sub hcontE_r
    have hintDiff : IntervalIntegrable (fun q : ℝ => rhsA q - rhsE q)
        volume (0 : ℝ) r' := by
      have h' : ContinuousOn (fun q : ℝ => rhsA q - rhsE q)
          (Set.uIcc (0 : ℝ) r') := by rwa [Set.uIcc_of_le hr'.1]
      exact h'.intervalIntegrable
    have hnormInt : IntervalIntegrable (fun q : ℝ => ‖rhsA q - rhsE q‖)
        volume (0 : ℝ) r' := hintDiff.norm
    have h1 : ‖∫ q in (0 : ℝ)..r', (rhsA q - rhsE q)‖ ≤
        ∫ q in (0 : ℝ)..r', ‖rhsA q - rhsE q‖ :=
      intervalIntegral.norm_integral_le_integral_norm hr'.1
    have h2 : ∫ q in (0 : ℝ)..r', ‖rhsA q - rhsE q‖ ≤
        ∫ _q in (0 : ℝ)..r', (CQ + CE) := by
      refine intervalIntegral.integral_mono_on hr'.1 hnormInt intervalIntegrable_const ?_
      intro q hq
      have hq_h : q ∈ Set.Icc (0 : ℝ) h := ⟨hq.1, le_trans hq.2 hr'.2⟩
      calc ‖rhsA q - rhsE q‖ ≤ ‖rhsA q‖ + ‖rhsE q‖ := norm_sub_le _ _
        _ ≤ CQ + CE := add_le_add (hrhsA_le q) (hrhsE_le q hq_h)
    have h3 : ∫ _q in (0 : ℝ)..r', (CQ + CE) = r' * (CQ + CE) := by
      rw [intervalIntegral.integral_const]
      simp
    have h4 : r' * (CQ + CE) ≤ h * (CQ + CE) :=
      mul_le_mul_of_nonneg_right hr'.2 (add_nonneg hCQ_nonneg hCE_nonneg)
    exact h1.trans (h2.trans (by rw [h3]; exact h4))
  have hIeq : independentPath Φ s r z₀ =
      integralUpdate rhsE z₀ r := by
    refine independentPath_eq_integralUpdate hΦ hs hT hr.1 (le_trans hr.2 hhle) z₀ ?_
    exact hEcont.mono (fun q hq => ⟨hq.1, le_trans hq.2 hr.2⟩)
  have hmain := scaled_integralUpdate_sub_of_forcing
    (rhsI := rhsA) (rhsE := rhsE) (z0 := z₀)
    (Ipath := independentPath Φ s r z₀) (u := r) (b := b) (h := h)
    (M := h * (CQ + CE)) hr.1 hr.2 hbpos hhpos
    (hAcont.mono (fun q hq => ⟨hq.1, le_trans hq.2 hr.2⟩))
    (hEcont.mono (fun q hq => ⟨hq.1, le_trans hq.2 hr.2⟩))
    hIeq (fun r' hr' => hFbound r' ⟨hr'.1, le_trans hr'.2 hr.2⟩)
  have hF1_scaled : scaledPath b h
      (testedFamily α χ row Φ n s N i j start Z 1) r z =
      scalePhase b h (integralUpdate rhsA z₀ r) := by
    simp only [scaledPath]
    have hz : unscalePhase b h z = z₀ := rfl
    rw [hz, hF1_eq r]
  have hF0_scaled : scaledPath b h
      (testedFamily α χ row Φ n s N i j start Z 0) r z =
      scalePhase b h (independentPath Φ s r z₀) := by
    simp only [scaledPath]
    have hz : unscalePhase b h z = z₀ := rfl
    rw [hz]
    exact congrArg (scalePhase b h)
      (testedFamily_zero α χ row Φ n s N i j start Z r z₀)
  have hgoal : scaledPath b h
        (testedFamily α χ row Φ n s N i j start Z 1) r z -
      scaledPath b h
        (testedFamily α χ row Φ n s N i j start Z 0) r z =
      scalePhase b h (integralUpdate rhsA z₀ r - independentPath Φ s r z₀) := by
    rw [hF1_scaled, hF0_scaled, ← scalePhase_sub]
  rw [hgoal]
  have hmain' : ‖scalePhase b h (integralUpdate rhsA z₀ r - independentPath Φ s r z₀)‖ ≤
      (h / b) * (h * (CQ + CE)) := by
    simpa [b, h] using hmain
  refine hmain'.trans_eq ?_
  unfold pathBaseBound
  dsimp only

set_option maxHeartbeats 400000 in
/-- Global geometric contraction of the tested iterates in the path variable. -/
theorem testedFamily_path_geom
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} (hα : IsRieszExponent α) (hχ : SmoothCutoff χ)
    (hf : StrongProfile α T f) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (n : ℕ) (i j start : Fin N) (Z : Config N)
    (hstart : start = i ∨ start = j)
    (hQ : PredictionScaledForceDerivInput α χ row N (signB row N) 1) :
    ∀ t : ℕ, ∀ r ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z : Phase,
      ‖scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row Φ n s N i j start Z (t + 1)) r z -
        scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row Φ n s N i j start Z t) r z‖ ≤
        pathBaseBound hα hχ hf row hrow hd hN *
          ((signH row N) ^ 2 * hQ.C 1 * predMbar row N (signB row N)) ^ t := by
  let Kp : ℝ := pathBaseBound hα hχ hf row hrow hd hN
  let L : ℝ := (signH row N) ^ 2 * hQ.C 1 * predMbar row N (signB row N)
  have hKp_nonneg : 0 ≤ Kp := pathBaseBound_nonneg hα hχ hf row hrow hd hN
  have hL_nonneg : 0 ≤ L := by
    have hC := hQ.C_nonneg 1
    have hM := predMbar_nonneg (N := N) row (signB_pos' row hN)
    have hh := signH_pos'' row hN
    dsimp [L]
    positivity
  have hbase := norm_scaledPath_testedFamily_one_sub_zero_le
    (α := α) (T := T) (f := f) (Φ := Φ) (χ := χ) hα hχ hf hΦ hrow hd hN hs hT
    n i j start Z hstart
  intro t
  induction t with
  | zero =>
      intro r hr z
      simpa [Kp, L] using hbase r hr z
  | succ t ih =>
      have hδ0 : 0 ≤ Kp * L ^ t := mul_nonneg hKp_nonneg (pow_nonneg hL_nonneg t)
      have hnext := testedFamily_path_step_le (α := α) (T := T) (f := f) (Φ := Φ)
        hΦ hχ hrow hd hN hs hT n i j start Z hstart hQ t hδ0 ih
      intro r hr z
      calc ‖scaledPath (signBPrime row N) (signH row N)
            (testedFamily α χ row Φ n s N i j start Z (t + 1 + 1)) r z -
          scaledPath (signBPrime row N) (signH row N)
            (testedFamily α χ row Φ n s N i j start Z (t + 1)) r z‖
          ≤ L * (Kp * L ^ t) := by
            simpa [L, Nat.add_assoc] using hnext r hr z
        _ = Kp * L ^ (t + 1) := by
            rw [pow_succ]
            ring


end RieszChaos
