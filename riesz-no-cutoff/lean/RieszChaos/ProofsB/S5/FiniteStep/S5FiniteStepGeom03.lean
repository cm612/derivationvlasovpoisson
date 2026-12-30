module

public import RieszChaos.ProofsB.S5.Limit.S5LimitDetBound
public import RieszChaos.ProofsB.S5.Base.S5BaseUpdate
public import RieszChaos.ProofsB.S4.S4S1First
public import RieszChaos.ProofsB.S5.Regularity.S5CharacteristicRegularity
public import RieszChaos.ProofsB.S5.FiniteStep.S5FiniteStepDeriv

public import RieszChaos.ProofsB.S5.FiniteStep.S5FiniteStepGeom02

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos
set_option maxHeartbeats 400000 in
/-- One-step geometric contraction of consecutive tested iterates, in the
global majorant regime. -/
lemma testedFamily_path_step_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (n : ℕ) (i j start : Fin N) (Z : Config N)
    (hstart : start = i ∨ start = j)
    (hQ : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    (t : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hprev : ∀ q ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z : Phase,
      ‖scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row Φ n s N i j start Z (t + 1)) q z -
        scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row Φ n s N i j start Z t) q z‖ ≤ δ) :
    ∀ r ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z : Phase,
      ‖scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row Φ n s N i j start Z (t + 2)) r z -
        scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row Φ n s N i j start Z (t + 1)) r z‖ ≤
        ((signH row N) ^ 2 * hQ.C 1 * predMbar row N (signB row N)) * δ := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  let lval : ℝ := signB row N
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  have hlpos : 0 < lval := signB_pos' row hN
  have hhle : h ≤ 1 := signH_le_one'' row hrow hN
  have hlh : lval ≤ signH row N := (signBPrime_le_signB_le_signH row hrow hN).2
  have hMnn : 0 ≤ predMbar row N lval := predMbar_nonneg (N := N) row hlpos
  have hLnn : 0 ≤ (signH row N) ^ 2 * hQ.C 1 * predMbar row N (signB row N) := by
    have hC := hQ.C_nonneg 1
    positivity
  intro r hr z
  let S : Finset (Fin N) := predictionIndexSet i j
  let B : Fin N → ℝ → Phase := fun k q =>
    backgroundPath α χ row Φ n s N i j n k q Z
  have hScont : ∀ u : ℕ, ∀ z' : Phase, ContinuousOn (fun q : ℝ =>
      scaledPath b h (testedFamily α χ row Φ n s N i j start Z u) q z')
      (Set.Icc (0 : ℝ) h) :=
    continuousOn_scaledPath_testedFamily (Φ := Φ) (f := f) (α := α) (T := T)
      hΦ hχ hrow hN hs hT n i j start Z
  have hBcont : ∀ k : Fin N, ContinuousOn (fun q : ℝ => B k q) (Set.Icc (0 : ℝ) h) :=
    continuousOn_backgroundPath_final (Φ := Φ) (f := f) (α := α) (T := T)
      hΦ hχ hrow hN hs hT n i j Z
  have hQcont : ∀ t' : ℕ, ∀ k ∈ S, ContinuousOn (fun q : ℝ =>
      predictionQ α χ row N (signB row N)
        (position (testedFamily α χ row Φ n s N i j start Z t' q
            (unscalePhase b h z) - B k q))
        (velocity (testedFamily α χ row Φ n s N i j start Z t' q
            (unscalePhase b h z) - B k q)))
      (Set.Icc (0 : ℝ) r) := by
    intro t' k hk
    have hpath := continuousOn_testedFamily_apply (Φ := Φ) (f := f) (α := α) (T := T)
      hΦ hχ hrow hN hs hT n i j start Z t' (unscalePhase b h z)
    exact (continuousOn_predictionQ_sub_paths (α := α) (χ := χ) (row := row)
      (N := N) (lval := signB row N) hχ hpath (hBcont k)).mono
      (fun q hq => ⟨hq.1, le_trans hq.2 hr.2⟩)
  have hFnext := scaledPath_testedFamily_succ_eq (α := α) (χ := χ) (row := row)
    (N := N) hN Φ n s i j start Z (t := t + 1) hstart hr
    (fun _ : Fin N => (0 : Phase)) z (hQcont (t + 1))
  have hFcurr := scaledPath_testedFamily_succ_eq (α := α) (χ := χ) (row := row)
    (N := N) hN Φ n s i j start Z (t := t) hstart hr
    (fun _ : Fin N => (0 : Phase)) z (hQcont t)
  have hdiff : scaledPath b h (testedFamily α χ row Φ n s N i j start Z (t + 2)) r z -
        scaledPath b h (testedFamily α χ row Φ n s N i j start Z (t + 1)) r z =
      ∑ k ∈ S,
        (scaledSummandUpdate α χ row N lval b h
            (testedFamily α χ row Φ n s N i j start Z (t + 1))
            (fun q _ => B k q) r (z, 0) -
          scaledSummandUpdate α χ row N lval b h
            (testedFamily α χ row Φ n s N i j start Z t)
            (fun q _ => B k q) r (z, 0)) := by
    have hFnext' : scaledPath b h (testedFamily α χ row Φ n s N i j start Z (t + 2)) r z =
        freeScaled h r z + ∑ k ∈ S,
          scaledSummandUpdate α χ row N lval b h
            (testedFamily α χ row Φ n s N i j start Z (t + 1))
            (fun q _ => B k q) r (z, 0) := by
      simpa [b, h, lval, S, B] using hFnext
    have hFcurr' : scaledPath b h (testedFamily α χ row Φ n s N i j start Z (t + 1)) r z =
        freeScaled h r z + ∑ k ∈ S,
          scaledSummandUpdate α χ row N lval b h
            (testedFamily α χ row Φ n s N i j start Z t)
            (fun q _ => B k q) r (z, 0) := by
      simpa [b, h, lval, S, B] using hFcurr
    rw [hFnext', hFcurr', add_sub_add_left_eq_sub, Finset.sum_sub_distrib]
  have hterm_bound : ∀ k ∈ S,
      ‖scaledSummandUpdate α χ row N lval b h
          (testedFamily α χ row Φ n s N i j start Z (t + 1))
          (fun q _ => B k q) r (z, 0) -
        scaledSummandUpdate α χ row N lval b h
          (testedFamily α χ row Φ n s N i j start Z t)
          (fun q _ => B k q) r (z, 0)‖ ≤
      (N : ℝ)⁻¹ * h * (hQ.C 1 * h * predMbar row N lval) * δ := by
    intro k hk
    have hcont₁ : ContinuousOn (fun q : ℝ =>
        scaledRelativePath b h (testedFamily α χ row Φ n s N i j start Z (t + 1))
          (fun q _ => B k q) q (z, 0)) (Set.Icc (0 : ℝ) h) := by
      have h1 := hScont (t + 1) z
      have h2 : ContinuousOn (fun q : ℝ => scalePhase b h (B k q)) (Set.Icc (0 : ℝ) h) :=
        (continuous_scalePhase b h).comp_continuousOn (hBcont k)
      refine (h1.sub h2).congr ?_
      intro q hq
      simp [scaledRelativePath, scaledPath]
    have hcont₂ : ContinuousOn (fun q : ℝ =>
        scaledRelativePath b h (testedFamily α χ row Φ n s N i j start Z t)
          (fun q _ => B k q) q (z, 0)) (Set.Icc (0 : ℝ) h) := by
      have h1 := hScont t z
      have h2 : ContinuousOn (fun q : ℝ => scalePhase b h (B k q)) (Set.Icc (0 : ℝ) h) :=
        (continuous_scalePhase b h).comp_continuousOn (hBcont k)
      refine (h1.sub h2).congr ?_
      intro q hq
      simp [scaledRelativePath, scaledPath]
    have hδ : ∀ q ∈ Set.Icc (0 : ℝ) h,
        ‖scaledPath b h (testedFamily α χ row Φ n s N i j start Z (t + 1)) q (z, 0).1 -
          scaledPath b h (testedFamily α χ row Φ n s N i j start Z t) q (z, 0).1‖ ≤ δ := by
      intro q hq
      exact hprev q hq z
    exact norm_scaledSummandUpdate_diff_sameBg_le hχ hrow hd hN hlpos hlh hQ
      hr hcont₁ hcont₂ hδ
  have hsum_bound : ‖∑ k ∈ S,
      (scaledSummandUpdate α χ row N lval b h
          (testedFamily α χ row Φ n s N i j start Z (t + 1))
          (fun q _ => B k q) r (z, 0) -
        scaledSummandUpdate α χ row N lval b h
          (testedFamily α χ row Φ n s N i j start Z t)
          (fun q _ => B k q) r (z, 0))‖ ≤
      (signH row N) ^ 2 * hQ.C 1 * predMbar row N (signB row N) * δ := by
    let V : ℝ := (N : ℝ)⁻¹ * h * (hQ.C 1 * h * predMbar row N lval) * δ
    have hVnn : 0 ≤ V := by
      have hC := hQ.C_nonneg 1
      dsimp [V]
      positivity
    have h1 := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_bound)
    have h2 : ∑ k ∈ S, V = (S.card : ℝ) * V := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have h3 : (S.card : ℝ) * V ≤ (N : ℝ) * V := by
      have hcard : (S.card : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (by simpa using Finset.card_le_univ S)
      exact mul_le_mul_of_nonneg_right hcard hVnn
    have h4 : (N : ℝ) * V = (signH row N) ^ 2 * hQ.C 1 * predMbar row N (signB row N) * δ := by
      dsimp [V, b, h, lval]
      have hNne : (N : ℝ) ≠ 0 := by positivity
      field_simp [hNne]
    exact h1.trans (h2.trans_le (h3.trans_eq h4))
  rw [hdiff]
  simpa [b, h] using hsum_bound

/-- Uniform bound for the Riesz field from the base profile. -/
noncomputable def profileFieldBound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) : ℝ :=
  Classical.choose hbase.field_boundedLipschitz.bounded

lemma profileFieldBound_nonneg {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) : 0 ≤ profileFieldBound hbase :=
  (Classical.choose_spec hbase.field_boundedLipschitz.bounded).1

lemma norm_rieszField_le_profileFieldBound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    ‖rieszField α f t x‖ ≤ profileFieldBound hbase := by
  have h := (Classical.choose_spec hbase.field_boundedLipschitz.bounded).2
    t ht (x, (0 : Pos))
  simpa [profileFieldBound, position] using h

/-- Global bound for the unscaled regularised force `predictionQ`. -/
noncomputable def predictionQUnscaledBound {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) (row : ScalesRow) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N) : ℝ :=
  let C := Classical.choose (predictionQ_norm_le_plan hα hχ row hd hN hl hlh)
  C * (1 + lval ^ (-(1 + α)))

lemma predictionQUnscaledBound_nonneg {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) (row : ScalesRow) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N) :
    0 ≤ predictionQUnscaledBound hα hχ row hd hN hl hlh := by
  have hC := (Classical.choose_spec (predictionQ_norm_le_plan hα hχ row hd hN hl hlh)).1
  have hp : 0 ≤ lval ^ (-(1 + α)) := Real.rpow_nonneg hl.le _
  unfold predictionQUnscaledBound
  exact mul_nonneg hC (by positivity)

lemma norm_predictionQ_le_unscaledBound {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) (row : ScalesRow) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N)
    (Y W : Pos) :
    ‖predictionQ α χ row N lval Y W‖ ≤
      predictionQUnscaledBound hα hχ row hd hN hl hlh := by
  have hspec := Classical.choose_spec (predictionQ_norm_le_plan hα hχ row hd hN hl hlh)
  have hC0 : 0 ≤ Classical.choose (predictionQ_norm_le_plan hα hχ row hd hN hl hlh) := hspec.1
  have hbound := hspec.2 Y W
  have hB := predictionRadius_ge_lval row hd hN hl hlh W
  have hbase_ge : lval ≤ predictionRadius row N lval W + ‖Y‖ := by
    have := norm_nonneg Y; linarith
  have hbase_pos : 0 < predictionRadius row N lval W + ‖Y‖ := by
    have hBpos := predictionRadius_pos row hN hl W
    positivity
  have hexp : -(1 + α) ≤ 0 := by linarith [hα.pos]
  have hpow : (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) ≤
      lval ^ (-(1 + α)) :=
    Real.rpow_le_rpow_of_nonpos hl hbase_ge hexp
  have h1 : 1 + (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) ≤
      1 + lval ^ (-(1 + α)) := by linarith
  calc ‖predictionQ α χ row N lval Y W‖
      ≤ Classical.choose (predictionQ_norm_le_plan hα hχ row hd hN hl hlh) *
          (1 + (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α))) := hbound
    _ ≤ Classical.choose (predictionQ_norm_le_plan hα hχ row hd hN hl hlh) *
          (1 + lval ^ (-(1 + α))) := by gcongr
    _ = predictionQUnscaledBound hα hχ row hd hN hl hlh := rfl

/-- Explicit global bound for the first-step difference between the tested
family and the independent family. -/
noncomputable def pathBaseBound {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) : ℝ :=
  let hbase := hf.toBaseProfile
  let hl := signB_pos' row hN
  let hlh := (signBPrime_le_signB_le_signH row hrow hN).2
  let CQ := predictionQUnscaledBound hα hχ row hd hN hl hlh
  let CE := profileFieldBound hbase
  (signH row N / signBPrime row N) * (signH row N * (CQ + CE))

lemma pathBaseBound_nonneg {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) : 0 ≤ pathBaseBound hα hχ hf row hrow hd hN := by
  have hCQ := predictionQUnscaledBound_nonneg hα hχ row hd hN
    (signB_pos' row hN) ((signBPrime_le_signB_le_signH row hrow hN).2)
  have hCE := profileFieldBound_nonneg hf.toBaseProfile
  have hb := signBPrime_pos' row hN
  have hh := signH_pos'' row hN
  unfold pathBaseBound
  positivity


end RieszChaos
