module

public import RieszChaos.ProofsB.S5.Limit.S5LimitDetBound
public import RieszChaos.ProofsB.S5.Base.S5BaseUpdate
public import RieszChaos.ProofsB.S4.S4S1First
public import RieszChaos.ProofsB.S5.Regularity.S5CharacteristicRegularity
public import RieszChaos.ProofsB.S5.FiniteStep.S5FiniteStepDeriv

public import RieszChaos.ProofsB.S5.FiniteStep.S5FiniteStepGeom08

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos
lemma testedFamilyJBoundConst_spec
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {s : ℝ}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) (hdα : (row.d : ℝ) ≤ 2 - α) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (n : ℕ) (i j start : Fin N) (Z : Config N)
    (hstart : start = i ∨ start = j)
    (hQ1 : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    (hLp1 : (signH row N) ^ 2 * hQ1.C 1 * predMbar row N (signB row N) < 1) :
    ∀ t : ℕ, ∀ q ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z : Phase,
      ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j start Z t) q) z‖ ≤
        testedFamilyJBoundConst hα hχ hf hΦ hrow hd hdα hN hs hT
          n i j start Z hstart hQ1 hLp1 :=
  (Classical.choose_spec (testedFamily_Jbound_all (α := α) (T := T) (f := f) (Φ := Φ)
    (χ := χ) hα hχ hf hΦ hrow hd hdα hN hs hT n i j start Z hstart hQ1 hLp1)).2

/-- Explicit choice of the derivative-contraction constant for the tested
family. -/
noncomputable def testedFamilyJGeomConst
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {s : ℝ}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) (hdα : (row.d : ℝ) ≤ 2 - α) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (n : ℕ) (i j start : Fin N) (Z : Config N)
    (hstart : start = i ∨ start = j)
    (hQ1 : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    (hQ2 : PredictionScaledForceDerivInput α χ row N (signB row N) 2)
    {L : ℝ} (hL0 : 0 ≤ L) (hL1 : L < 1)
    (hLpath_lt : (signH row N) ^ 2 * hQ1.C 1 * predMbar row N (signB row N) < L) : ℝ :=
  Classical.choose (testedFamily_J_geom (α := α) (T := T) (f := f) (Φ := Φ)
    (χ := χ) hα hχ hf hΦ hrow hd hdα hN hs hT n i j start Z hstart
    hQ1 hQ2 hL0 hL1 hLpath_lt)

lemma testedFamilyJGeomConst_nonneg
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {s : ℝ}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) (hdα : (row.d : ℝ) ≤ 2 - α) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (n : ℕ) (i j start : Fin N) (Z : Config N)
    (hstart : start = i ∨ start = j)
    (hQ1 : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    (hQ2 : PredictionScaledForceDerivInput α χ row N (signB row N) 2)
    {L : ℝ} (hL0 : 0 ≤ L) (hL1 : L < 1)
    (hLpath_lt : (signH row N) ^ 2 * hQ1.C 1 * predMbar row N (signB row N) < L) :
    0 ≤ testedFamilyJGeomConst hα hχ hf hΦ hrow hd hdα hN hs hT
      n i j start Z hstart hQ1 hQ2 hL0 hL1 hLpath_lt :=
  (Classical.choose_spec (testedFamily_J_geom (α := α) (T := T) (f := f) (Φ := Φ)
    (χ := χ) hα hχ hf hΦ hrow hd hdα hN hs hT n i j start Z hstart
    hQ1 hQ2 hL0 hL1 hLpath_lt)).1

lemma testedFamilyJGeomConst_spec
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {s : ℝ}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) (hdα : (row.d : ℝ) ≤ 2 - α) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (n : ℕ) (i j start : Fin N) (Z : Config N)
    (hstart : start = i ∨ start = j)
    (hQ1 : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    (hQ2 : PredictionScaledForceDerivInput α χ row N (signB row N) 2)
    {L : ℝ} (hL0 : 0 ≤ L) (hL1 : L < 1)
    (hLpath_lt : (signH row N) ^ 2 * hQ1.C 1 * predMbar row N (signB row N) < L) :
    ∀ t : ℕ, ∀ r ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z : Phase,
      ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
            (testedFamily α χ row Φ n s N i j start Z (t + 1)) r) z -
          fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
            (testedFamily α χ row Φ n s N i j start Z t) r) z‖ ≤
        testedFamilyJGeomConst hα hχ hf hΦ hrow hd hdα hN hs hT
          n i j start Z hstart hQ1 hQ2 hL0 hL1 hLpath_lt * L ^ t :=
  (Classical.choose_spec (testedFamily_J_geom (α := α) (T := T) (f := f) (Φ := Φ)
    (χ := χ) hα hχ hf hΦ hrow hd hdα hN hs hT n i j start Z hstart
    hQ1 hQ2 hL0 hL1 hLpath_lt)).2

set_option maxHeartbeats 790000 in
/-- The exact `N^{-1000}` determinant estimate of `final_one_particle_det_bound`
with all finite-step inputs discharged except the order-two force input and the
small-base hypothesis (written as an implication in the conclusion). -/
theorem final_one_particle_det_bound_of_Q2
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (hf : StrongProfile α T f) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) {N : ℕ} (hN : 1 ≤ N)
    (n : ℕ) (s : ℝ) (i j start : Fin N) (Z : Config N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hstart : start = i ∨ start = j)
    (hQ1 : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    (hQ2 : PredictionScaledForceDerivInput α χ row N (signB row N) 2)
    {C0 L : ℝ} (hC0 : 0 ≤ C0) (hL0 : 0 ≤ L) (hL1 : L < 1)
    (hLpath_lt : (signH row N) ^ 2 * hQ1.C 1 * predMbar row N (signB row N) < L)
    (hLle : L ≤ C0 * (N : ℝ) ^ (-(predictionDelta row)))
    (hn : 1000 < (n : ℝ) * predictionDelta row) (z : Phase) :
    let D1 : ℝ := testedFamilyJBoundConst hα hχ hf hΦ hrow hd hdα hN hs hT
      n i j start Z hstart hQ1 (lt_trans hLpath_lt hL1)
    let Kj : ℝ := testedFamilyJGeomConst hα hχ hf hΦ hrow hd hdα hN hs hT
      n i j start Z hstart hQ1 hQ2 hL0 hL1 hLpath_lt
    0 ≤ D1 ∧ 0 ≤ Kj ∧
      ((max 1 (Kj / (1 - L)) * C0 * (N : ℝ) ^ (-(predictionDelta row))) ^ n ≤ 1 →
        |(clmMatrix (fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
            (testedFamily α χ row Φ n s N i j start Z n) (signH row N)) z)).det - 1| ≤
          (Fintype.card (Sum (Fin 3) (Fin 3)) : ℝ) *
            (Nat.factorial (Fintype.card (Sum (Fin 3) (Fin 3))) : ℝ) *
            (2 * max 1 D1) ^ (Fintype.card (Sum (Fin 3) (Fin 3)) - 1) *
            ((max 1 (Kj / (1 - L)) * C0) ^ n * (N : ℝ) ^ (-1000 : ℝ))) := by
  intro D1 Kj
  have hLp_nonneg : 0 ≤ (signH row N) ^ 2 * hQ1.C 1 * predMbar row N (signB row N) := by
    have hC := hQ1.C_nonneg 1
    have hM := predMbar_nonneg (N := N) row (signB_pos' row hN)
    have hh := signH_pos'' row hN
    positivity
  have hLp1 : (signH row N) ^ 2 * hQ1.C 1 * predMbar row N (signB row N) < 1 :=
    lt_trans hLpath_lt hL1
  have hLp_le_L : (signH row N) ^ 2 * hQ1.C 1 * predMbar row N (signB row N) ≤ L :=
    le_of_lt hLpath_lt
  -- all finite-step inputs except the determinant rate conditions
  obtain ⟨H, hJcont_all⟩ := testedFamily_step_inputs_all (α := α) (T := T) (f := f)
    (Φ := Φ) (χ := χ) hα hχ hf hΦ hrow hd hdα hN hs hT n i j start Z hstart
  have hScont_all : ∀ t : ℕ, ∀ z : Phase, ContinuousOn (fun q : ℝ =>
      scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j start Z t) q z)
      (Set.Icc (0 : ℝ) (signH row N)) :=
    continuousOn_scaledPath_testedFamily (Φ := Φ) hΦ hχ hrow hN hs hT n i j start Z
  have hBcont_all : ∀ k : Fin N, ContinuousOn (fun q : ℝ =>
      backgroundPath α χ row Φ n s N i j n k q Z) (Set.Icc (0 : ℝ) (signH row N)) :=
    continuousOn_backgroundPath_final (Φ := Φ) hΦ hχ hrow hN hs hT n i j Z
  have hzero_all : ∀ t : ℕ, ∀ z : Phase,
      scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j start Z t) 0 z = z := by
    intro t z
    have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
    exact scaledPath_testedFamily_zero_eq (Φ := Φ) hΦ hsP (χ := χ)
      (row := row) hN n i j start Z t z
  have hD1_spec : ∀ t : ℕ, ∀ q ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z' : Phase,
      ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j start Z t) q) z'‖ ≤ D1 :=
    testedFamilyJBoundConst_spec hα hχ hf hΦ hrow hd hdα hN hs hT
      n i j start Z hstart hQ1 hLp1
  have hKj_spec : ∀ t : ℕ, ∀ r ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z' : Phase,
      ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
            (testedFamily α χ row Φ n s N i j start Z (t + 1)) r) z' -
          fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
            (testedFamily α χ row Φ n s N i j start Z t) r) z'‖ ≤ Kj * L ^ t :=
    testedFamilyJGeomConst_spec hα hχ hf hΦ hrow hd hdα hN hs hT
      n i j start Z hstart hQ1 hQ2 hL0 hL1 hLpath_lt
  have hKp_nonneg : 0 ≤ pathBaseBound hα hχ hf row hrow hd hN :=
    pathBaseBound_nonneg hα hχ hf row hrow hd hN
  have hpath_geom : ∀ t : ℕ, ∀ r ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z' : Phase,
      ‖scaledPath (signBPrime row N) (signH row N)
            (testedFamily α χ row Φ n s N i j start Z (t + 1)) r z' -
          scaledPath (signBPrime row N) (signH row N)
            (testedFamily α χ row Φ n s N i j start Z t) r z'‖ ≤
        pathBaseBound hα hχ hf row hrow hd hN * L ^ t := by
    intro t r hr z'
    have hbase := testedFamily_path_geom (α := α) (T := T) (f := f) (Φ := Φ)
      (χ := χ) hα hχ hf hΦ hrow hd hN hs hT n i j start Z hstart hQ1 t r hr z'
    have hpow : ((signH row N) ^ 2 * hQ1.C 1 * predMbar row N (signB row N)) ^ t ≤ L ^ t :=
      pow_le_pow_left₀ hLp_nonneg hLp_le_L t
    exact hbase.trans (mul_le_mul_of_nonneg_left hpow hKp_nonneg)
  have hD1_nonneg : 0 ≤ D1 :=
    testedFamilyJBoundConst_nonneg hα hχ hf hΦ hrow hd hdα hN hs hT
      n i j start Z hstart hQ1 hLp1
  have hKj_nonneg : 0 ≤ Kj :=
    testedFamilyJGeomConst_nonneg hα hχ hf hΦ hrow hd hdα hN hs hT
      n i j start Z hstart hQ1 hQ2 hL0 hL1 hLpath_lt
  refine ⟨hD1_nonneg, hKj_nonneg, ?_⟩
  intro hy1
  have hdet := final_one_particle_det_bound (α := α) (χ := χ) hχ
    (row := row) (N := N) hN hrow hd Φ n s i j start Z hstart hQ1 H
    hScont_all hJcont_all hBcont_all hzero_all hD1_nonneg hKp_nonneg hKj_nonneg
    hL0 hL1 hD1_spec hpath_geom hKj_spec hC0 hLle hy1 hn z
  exact hdet

set_option maxHeartbeats 400000 in
/-- Companion form of `final_one_particle_det_bound_of_Q2` with the remaining
small-base condition as an explicit hypothesis instead of an implication in the
conclusion. -/
theorem final_one_particle_det_bound_of_Q2_hy1
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (hf : StrongProfile α T f) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) {N : ℕ} (hN : 1 ≤ N)
    (n : ℕ) (s : ℝ) (i j start : Fin N) (Z : Config N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hstart : start = i ∨ start = j)
    (hQ1 : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    (hQ2 : PredictionScaledForceDerivInput α χ row N (signB row N) 2)
    {C0 L : ℝ} (hC0 : 0 ≤ C0) (hL0 : 0 ≤ L) (hL1 : L < 1)
    (hLpath_lt : (signH row N) ^ 2 * hQ1.C 1 * predMbar row N (signB row N) < L)
    (hLle : L ≤ C0 * (N : ℝ) ^ (-(predictionDelta row)))
    (hn : 1000 < (n : ℝ) * predictionDelta row)
    (hy1 : (max 1 (testedFamilyJGeomConst hα hχ hf hΦ hrow hd hdα hN hs hT
        n i j start Z hstart hQ1 hQ2 hL0 hL1 hLpath_lt / (1 - L)) * C0 *
        (N : ℝ) ^ (-(predictionDelta row))) ^ n ≤ 1) (z : Phase) :
    |(clmMatrix (fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j start Z n) (signH row N)) z)).det - 1| ≤
      (Fintype.card (Sum (Fin 3) (Fin 3)) : ℝ) *
        (Nat.factorial (Fintype.card (Sum (Fin 3) (Fin 3))) : ℝ) *
        (2 * max 1 (testedFamilyJBoundConst hα hχ hf hΦ hrow hd hdα hN hs hT
          n i j start Z hstart hQ1 (lt_trans hLpath_lt hL1))) ^
          (Fintype.card (Sum (Fin 3) (Fin 3)) - 1) *
        ((max 1 (testedFamilyJGeomConst hα hχ hf hΦ hrow hd hdα hN hs hT
            n i j start Z hstart hQ1 hQ2 hL0 hL1 hLpath_lt / (1 - L)) * C0) ^ n *
          (N : ℝ) ^ (-1000 : ℝ)) := by
  have h := final_one_particle_det_bound_of_Q2 (α := α) (T := T) (f := f) (Φ := Φ)
    hα hχ hf hΦ hrow hd hdα hN n s i j start Z hs hT hstart hQ1 hQ2
    hC0 hL0 hL1 hLpath_lt hLle hn z
  exact h.2.2 hy1


end RieszChaos
