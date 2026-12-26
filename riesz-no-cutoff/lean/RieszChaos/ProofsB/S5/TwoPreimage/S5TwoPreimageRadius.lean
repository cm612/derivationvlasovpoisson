module

public import RieszChaos.ProofsB.S5.TwoPreimage.S5TwoPreimageClose
public import RieszChaos.ProofsB.S5.TwoPreimage.S5TwoPreimageLipschitz

/-!
# Exact two-preimage radii for `fiberX`

This file proves the exact two-preimage radii
`(1/2) * signBPrime` and `(1/2) * (signBPrime / signH)` for good fibre
configurations.  The value closeness comes from `testedPath_close_hu`
(local good-row smallness, no global `predMbar`), and the free-flow error of
independent characteristics is bounded using the Lipschitz Vlasov field
(`S5TwoPreimageLipschitz`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S5TwoPreimage

open RieszChaos
open RieszChaos.ProofsB.S7

/-! ## The exact two-preimage radii -/

/-- **Two-preimage closeness at a good fibre point.** Under the local
good-event smallness bundle, the Lipschitz bound for the independent Vlasov
flow and the explicit scale comparison
`16 b N^{-a_0+κ} ≤ b'`, two good preimages of `fiberX` with the same velocity
differ in position by at most `(1/2) b'`. -/
theorem fiberX_preimage_close_x_of_local_good
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) {s : ℝ} {N : ℕ} {i j : Fin N}
    (hij : i ≠ j)
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hQ0 : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    (hQ1 : PredictionScaledForceDerivInput α χ row N (signBPrime row N) 1)
    (hsmall : LocalSmallnessCore row N 1 (hQ0.C 1) (hQ1.C 1))
    (n : ℕ) {u : ℝ} (hu0 : 0 < u) (huh : u ≤ signH row N) {Z : Config N}
    (hKLip : ∃ K : ℝ, 1 ≤ K ∧
      (∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
        ‖vlasovField α f t z - vlasovField α f t z'‖ ≤ K * ‖z - z'‖) ∧
      K * Real.exp K * signH row N ≤ 1)
    (hgap : 16 * signB row N * predictionTarget row N 0 ≤ signBPrime row N)
    {z z' : Phase}
    (hz : fiberGood α T f χ row flow n s N i j Z z)
    (hz' : fiberGood α T f χ row flow n s N i j Z z')
    (hvel : velocity z = velocity z')
    (hX : fiberX α χ row flow n s N i j u Z z =
      fiberX α χ row flow n s N i j u Z z') :
    ‖position z - position z'‖ ≤ (1 / 2 : ℝ) * signBPrime row N := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  let bc : ℝ := signB row N
  let T0 : ℝ := predictionTarget row N 0
  have hb : 0 < b := signBPrime_pos' row hN
  have hh : 0 < h := signH_pos'' row hN
  have hbc : 0 < bc := signB_pos' row hN
  have hT0 : 0 < T0 := predictionTarget_pos row hrow hN 0
  have hhle : h ≤ 1 := signH_le_one'' row hrow hN
  have hu1 : u ≤ 1 := le_trans huh hhle
  obtain ⟨K, hK1, hKL, hKh⟩ := hKLip
  have hK0 : 0 ≤ K := le_trans zero_le_one hK1
  have hclose_z := fiberX_independent_position_close_of_good (flow := flow)
    (s := s) (N := N) (i := i) (j := j) hij hα hχ hf hrow hd hN hs hT hQ0 hQ1
    hsmall n hu0 huh hz
  have hclose_z' := fiberX_independent_position_close_of_good (flow := flow)
    (s := s) (N := N) (i := i) (j := j) hij hα hχ hf hrow hd hN hs hT hQ0 hQ1
    hsmall n hu0 huh hz'
  have hIndDiff :
      ‖position (independentPath flow.Φ s u z) -
          position (independentPath flow.Φ s u z')‖ ≤
        4 * u * (signB row N / signH row N) * predictionTarget row N 0 := by
    have hsplit : position (independentPath flow.Φ s u z) -
          position (independentPath flow.Φ s u z') =
        (position (independentPath flow.Φ s u z) -
          fiberX α χ row flow n s N i j u Z z) +
        (fiberX α χ row flow n s N i j u Z z -
          fiberX α χ row flow n s N i j u Z z') +
        (fiberX α χ row flow n s N i j u Z z' -
          position (independentPath flow.Φ s u z')) := by abel
    have hzeroX : fiberX α χ row flow n s N i j u Z z -
        fiberX α χ row flow n s N i j u Z z' = 0 := sub_eq_zero.mpr hX
    rw [hsplit, hzeroX, add_zero]
    have h1 : ‖position (independentPath flow.Φ s u z) -
          fiberX α χ row flow n s N i j u Z z‖ ≤
        2 * u * (signB row N / signH row N) * predictionTarget row N 0 := by
      simpa [norm_sub_rev] using hclose_z
    have h2 : ‖fiberX α χ row flow n s N i j u Z z' -
          position (independentPath flow.Φ s u z')‖ ≤
        2 * u * (signB row N / signH row N) * predictionTarget row N 0 := hclose_z'
    calc ‖(position (independentPath flow.Φ s u z) -
            fiberX α χ row flow n s N i j u Z z) +
          (fiberX α χ row flow n s N i j u Z z' -
            position (independentPath flow.Φ s u z'))‖
        ≤ ‖position (independentPath flow.Φ s u z) -
            fiberX α χ row flow n s N i j u Z z‖ +
          ‖fiberX α χ row flow n s N i j u Z z' -
            position (independentPath flow.Φ s u z')‖ := norm_add_le _ _
      _ ≤ 2 * u * (signB row N / signH row N) * predictionTarget row N 0 +
          2 * u * (signB row N / signH row N) * predictionTarget row N 0 :=
          add_le_add h1 h2
      _ = 4 * u * (signB row N / signH row N) * predictionTarget row N 0 := by ring
  have hcont_z : ContinuousOn
      (fun q : ℝ => rieszField α f (s + q) (position (independentPath flow.Φ s q z)))
      (Set.Icc (0 : ℝ) u) :=
    (continuousOn_rieszField_independent hα hf flow.characteristic hs hT hhle z).mono
      (fun q hq => ⟨hq.1, le_trans hq.2 huh⟩)
  have hcont_z' : ContinuousOn
      (fun q : ℝ => rieszField α f (s + q) (position (independentPath flow.Φ s q z')))
      (Set.Icc (0 : ℝ) u) :=
    (continuousOn_rieszField_independent hα hf flow.characteristic hs hT hhle z').mono
      (fun q hq => ⟨hq.1, le_trans hq.2 huh⟩)
  have hlin := norm_independentPath_position_sub_linear_le_exp (Φ := flow.Φ)
    (K := K) flow.characteristic hs hT hu0.le hu1 hK0 hKL z z' hcont_z hcont_z'
  have hcoef_x : K * Real.exp (K * u) * u ^ 2 / 2 ≤ (1 / 2 : ℝ) := by
    have hu_le_1 : u ≤ 1 := hu1
    have hexp_le : Real.exp (K * u) ≤ Real.exp K := by
      apply Real.exp_le_exp.mpr
      nlinarith [hK0, hu_le_1]
    have hu2_le_h : u ^ 2 ≤ h := by nlinarith [hu0.le, huh, hh.le, hhle]
    calc K * Real.exp (K * u) * u ^ 2 / 2
        ≤ K * Real.exp K * u ^ 2 / 2 := by
          gcongr
      _ ≤ K * Real.exp K * h / 2 := by gcongr
      _ ≤ (1 / 2 : ℝ) := by nlinarith [hKh]
  have hlin_x : ‖position (independentPath flow.Φ s u z) -
      position (independentPath flow.Φ s u z') -
      (position z - position z')‖ ≤ (1 / 2 : ℝ) * ‖position z - position z'‖ := by
    have hrew : position (independentPath flow.Φ s u z) -
        position (independentPath flow.Φ s u z') - (position z - position z') =
        position (independentPath flow.Φ s u z) -
        position (independentPath flow.Φ s u z') - (position z - position z') -
        u • (velocity z - velocity z') := by
      rw [hvel, sub_self, smul_zero, sub_zero]
    have hz_norm : ‖z - z'‖ = ‖position z - position z'‖ := by
      rw [Prod.norm_def]
      have hv : ‖(z - z').2‖ = 0 := by
        have hzero : (z - z').2 = 0 := by
          have h' : velocity z - velocity z' = 0 := sub_eq_zero.mpr hvel
          simpa [velocity] using h'
        rw [hzero, norm_zero]
      rw [hv, max_eq_left (norm_nonneg _)]
      rfl
    calc ‖position (independentPath flow.Φ s u z) -
        position (independentPath flow.Φ s u z') - (position z - position z')‖
        = ‖position (independentPath flow.Φ s u z) -
            position (independentPath flow.Φ s u z') - (position z - position z') -
            u • (velocity z - velocity z')‖ := congrArg norm hrew
        _ ≤ K * Real.exp (K * u) * u ^ 2 / 2 * ‖z - z'‖ := hlin
        _ = (K * Real.exp (K * u) * u ^ 2 / 2) * ‖position z - position z'‖ := by
          rw [hz_norm]
        _ ≤ (1 / 2 : ℝ) * ‖position z - position z'‖ := by
          exact mul_le_mul_of_nonneg_right hcoef_x (norm_nonneg _)
  have hx_le : ‖position z - position z'‖ ≤
      2 * ‖position (independentPath flow.Φ s u z) -
        position (independentPath flow.Φ s u z')‖ := by
    have htri : ‖position z - position z'‖ ≤
        ‖position (independentPath flow.Φ s u z) -
          position (independentPath flow.Φ s u z')‖ +
        ‖position (independentPath flow.Φ s u z) -
          position (independentPath flow.Φ s u z') -
          (position z - position z')‖ := by
      have hEq : position z - position z' =
          (position (independentPath flow.Φ s u z) -
            position (independentPath flow.Φ s u z')) -
          (position (independentPath flow.Φ s u z) -
            position (independentPath flow.Φ s u z') -
            (position z - position z')) := by abel
      calc ‖position z - position z'‖ =
          ‖(position (independentPath flow.Φ s u z) -
            position (independentPath flow.Φ s u z')) -
          (position (independentPath flow.Φ s u z) -
            position (independentPath flow.Φ s u z') -
            (position z - position z'))‖ := congrArg norm hEq
        _ ≤ _ := norm_sub_le _ _
    nlinarith [htri, hlin_x]
  have hIndGap : 4 * u * (bc / h) * T0 ≤ 4 * bc * T0 := by
    have hu_over_h : u / h ≤ 1 := (div_le_one hh).mpr huh
    have hEq : 4 * u * (bc / h) * T0 = 4 * bc * T0 * (u / h) := by
      dsimp [bc, T0]
      field_simp [hh.ne']
    rw [hEq]
    have hmul := mul_le_mul_of_nonneg_left hu_over_h
      (show 0 ≤ 4 * bc * T0 by positivity)
    simpa using hmul
  have hgap' : 2 * (4 * bc * T0) ≤ (1 / 2 : ℝ) * signBPrime row N := by
    dsimp [bc, T0] at hgap ⊢
    linarith
  calc ‖position z - position z'‖
      ≤ 2 * ‖position (independentPath flow.Φ s u z) -
          position (independentPath flow.Φ s u z')‖ := hx_le
    _ ≤ 2 * (4 * u * (signB row N / signH row N) * predictionTarget row N 0) :=
        mul_le_mul_of_nonneg_left hIndDiff (by norm_num)
    _ ≤ 2 * (4 * bc * T0) := by
        have := mul_le_mul_of_nonneg_left hIndGap (show 0 ≤ (2 : ℝ) by norm_num)
        exact this
    _ ≤ (1 / 2 : ℝ) * signBPrime row N := hgap'

/-- **Two-preimage closeness in velocity.** Same local hypotheses; two good
preimages with the same position differ in velocity by at most
`(1/2) * (b' / h)`. -/
theorem fiberX_preimage_close_v_of_local_good
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) {s : ℝ} {N : ℕ} {i j : Fin N}
    (hij : i ≠ j)
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hQ0 : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    (hQ1 : PredictionScaledForceDerivInput α χ row N (signBPrime row N) 1)
    (hsmall : LocalSmallnessCore row N 1 (hQ0.C 1) (hQ1.C 1))
    (n : ℕ) {u : ℝ} (hu0 : 0 < u) (huh : u ≤ signH row N) {Z : Config N}
    (hKLip : ∃ K : ℝ, 1 ≤ K ∧
      (∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
        ‖vlasovField α f t z - vlasovField α f t z'‖ ≤ K * ‖z - z'‖) ∧
      K * Real.exp K * signH row N ≤ 1)
    (hgap : 16 * signB row N * predictionTarget row N 0 ≤ signBPrime row N)
    {z z' : Phase}
    (hz : fiberGood α T f χ row flow n s N i j Z z)
    (hz' : fiberGood α T f χ row flow n s N i j Z z')
    (hpos : position z = position z')
    (hX : fiberX α χ row flow n s N i j u Z z =
      fiberX α χ row flow n s N i j u Z z') :
    ‖velocity z - velocity z'‖ ≤
      (1 / 2 : ℝ) * (signBPrime row N / signH row N) := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  let bc : ℝ := signB row N
  let T0 : ℝ := predictionTarget row N 0
  have hb : 0 < b := signBPrime_pos' row hN
  have hh : 0 < h := signH_pos'' row hN
  have hbc : 0 < bc := signB_pos' row hN
  have hT0 : 0 < T0 := predictionTarget_pos row hrow hN 0
  have hhle : h ≤ 1 := signH_le_one'' row hrow hN
  have hu1 : u ≤ 1 := le_trans huh hhle
  obtain ⟨K, hK1, hKL, hKh⟩ := hKLip
  have hK0 : 0 ≤ K := le_trans zero_le_one hK1
  have hclose_z := fiberX_independent_position_close_of_good (flow := flow)
    (s := s) (N := N) (i := i) (j := j) hij hα hχ hf hrow hd hN hs hT hQ0 hQ1
    hsmall n hu0 huh hz
  have hclose_z' := fiberX_independent_position_close_of_good (flow := flow)
    (s := s) (N := N) (i := i) (j := j) hij hα hχ hf hrow hd hN hs hT hQ0 hQ1
    hsmall n hu0 huh hz'
  have hIndDiff :
      ‖position (independentPath flow.Φ s u z) -
          position (independentPath flow.Φ s u z')‖ ≤
        4 * u * (signB row N / signH row N) * predictionTarget row N 0 := by
    have hsplit : position (independentPath flow.Φ s u z) -
          position (independentPath flow.Φ s u z') =
        (position (independentPath flow.Φ s u z) -
          fiberX α χ row flow n s N i j u Z z) +
        (fiberX α χ row flow n s N i j u Z z -
          fiberX α χ row flow n s N i j u Z z') +
        (fiberX α χ row flow n s N i j u Z z' -
          position (independentPath flow.Φ s u z')) := by abel
    have hzeroX : fiberX α χ row flow n s N i j u Z z -
        fiberX α χ row flow n s N i j u Z z' = 0 := sub_eq_zero.mpr hX
    rw [hsplit, hzeroX, add_zero]
    have h1 : ‖position (independentPath flow.Φ s u z) -
          fiberX α χ row flow n s N i j u Z z‖ ≤
        2 * u * (signB row N / signH row N) * predictionTarget row N 0 := by
      simpa [norm_sub_rev] using hclose_z
    have h2 : ‖fiberX α χ row flow n s N i j u Z z' -
          position (independentPath flow.Φ s u z')‖ ≤
        2 * u * (signB row N / signH row N) * predictionTarget row N 0 := hclose_z'
    calc ‖(position (independentPath flow.Φ s u z) -
            fiberX α χ row flow n s N i j u Z z) +
          (fiberX α χ row flow n s N i j u Z z' -
            position (independentPath flow.Φ s u z'))‖
        ≤ ‖position (independentPath flow.Φ s u z) -
            fiberX α χ row flow n s N i j u Z z‖ +
          ‖fiberX α χ row flow n s N i j u Z z' -
            position (independentPath flow.Φ s u z')‖ := norm_add_le _ _
      _ ≤ 2 * u * (signB row N / signH row N) * predictionTarget row N 0 +
          2 * u * (signB row N / signH row N) * predictionTarget row N 0 :=
          add_le_add h1 h2
      _ = 4 * u * (signB row N / signH row N) * predictionTarget row N 0 := by ring
  have hcont_z : ContinuousOn
      (fun q : ℝ => rieszField α f (s + q) (position (independentPath flow.Φ s q z)))
      (Set.Icc (0 : ℝ) u) :=
    (continuousOn_rieszField_independent hα hf flow.characteristic hs hT hhle z).mono
      (fun q hq => ⟨hq.1, le_trans hq.2 huh⟩)
  have hcont_z' : ContinuousOn
      (fun q : ℝ => rieszField α f (s + q) (position (independentPath flow.Φ s q z')))
      (Set.Icc (0 : ℝ) u) :=
    (continuousOn_rieszField_independent hα hf flow.characteristic hs hT hhle z').mono
      (fun q hq => ⟨hq.1, le_trans hq.2 huh⟩)
  have hlin := norm_independentPath_position_sub_linear_le_exp (Φ := flow.Φ)
    (K := K) flow.characteristic hs hT hu0.le hu1 hK0 hKL z z' hcont_z hcont_z'
  have hcoef_v : K * Real.exp (K * u) * u / 2 ≤ (1 / 2 : ℝ) := by
    have hexp_le : Real.exp (K * u) ≤ Real.exp K := by
      apply Real.exp_le_exp.mpr
      nlinarith [hK0, hu1]
    calc K * Real.exp (K * u) * u / 2
        ≤ K * Real.exp K * u / 2 := by gcongr
      _ ≤ K * Real.exp K * h / 2 := by gcongr
      _ ≤ (1 / 2 : ℝ) := by nlinarith [hKh]
  have hlin_v : ‖position (independentPath flow.Φ s u z) -
      position (independentPath flow.Φ s u z') -
      u • (velocity z - velocity z')‖ ≤
      (1 / 2 : ℝ) * (u * ‖velocity z - velocity z'‖) := by
    have hrew : position (independentPath flow.Φ s u z) -
        position (independentPath flow.Φ s u z') - u • (velocity z - velocity z') =
        position (independentPath flow.Φ s u z) -
        position (independentPath flow.Φ s u z') - (position z - position z') -
        u • (velocity z - velocity z') := by
      rw [hpos, sub_self, sub_zero]
    have hz_norm : ‖z - z'‖ = ‖velocity z - velocity z'‖ := by
      rw [Prod.norm_def]
      have hp : ‖(z - z').1‖ = 0 := by
        have hzero : (z - z').1 = 0 := by
          have h' : position z - position z' = 0 := sub_eq_zero.mpr hpos
          simpa [position] using h'
        rw [hzero, norm_zero]
      rw [hp, max_eq_right (norm_nonneg _)]
      rfl
    calc ‖position (independentPath flow.Φ s u z) -
        position (independentPath flow.Φ s u z') -
        u • (velocity z - velocity z')‖
        = ‖position (independentPath flow.Φ s u z) -
            position (independentPath flow.Φ s u z') - (position z - position z') -
            u • (velocity z - velocity z')‖ := congrArg norm hrew
        _ ≤ K * Real.exp (K * u) * u ^ 2 / 2 * ‖z - z'‖ := hlin
        _ = (K * Real.exp (K * u) * u / 2) * (u * ‖velocity z - velocity z'‖) := by
          rw [hz_norm]
          ring
        _ ≤ (1 / 2 : ℝ) * (u * ‖velocity z - velocity z'‖) := by
          exact mul_le_mul_of_nonneg_right hcoef_v
            (mul_nonneg hu0.le (norm_nonneg _))
  have hu_le : u * ‖velocity z - velocity z'‖ ≤
      2 * ‖position (independentPath flow.Φ s u z) -
        position (independentPath flow.Φ s u z')‖ := by
    have htri : u * ‖velocity z - velocity z'‖ ≤
        ‖position (independentPath flow.Φ s u z) -
          position (independentPath flow.Φ s u z')‖ +
        ‖position (independentPath flow.Φ s u z) -
          position (independentPath flow.Φ s u z') -
          u • (velocity z - velocity z')‖ := by
      have hnorm_smul : ‖u • (velocity z - velocity z')‖ = u * ‖velocity z - velocity z'‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hu0]
      rw [← hnorm_smul]
      have hEq : u • (velocity z - velocity z') =
          (position (independentPath flow.Φ s u z) -
            position (independentPath flow.Φ s u z')) -
          (position (independentPath flow.Φ s u z) -
            position (independentPath flow.Φ s u z') -
            u • (velocity z - velocity z')) := by abel
      calc ‖u • (velocity z - velocity z')‖ =
          ‖(position (independentPath flow.Φ s u z) -
            position (independentPath flow.Φ s u z')) -
          (position (independentPath flow.Φ s u z) -
            position (independentPath flow.Φ s u z') -
            u • (velocity z - velocity z'))‖ := congrArg norm hEq
        _ ≤ _ := norm_sub_le _ _
    nlinarith [htri, hlin_v]
  have hvel_le : ‖velocity z - velocity z'‖ ≤ 8 * (bc / h) * T0 := by
    have hdiv := mul_le_mul_of_nonneg_left hu_le (inv_nonneg.mpr hu0.le)
    have hleft : u⁻¹ * (u * ‖velocity z - velocity z'‖) =
        ‖velocity z - velocity z'‖ := by field_simp [hu0.ne']
    have hright : u⁻¹ * (2 * ‖position (independentPath flow.Φ s u z) -
        position (independentPath flow.Φ s u z')‖) ≤
        8 * (bc / h) * T0 := by
      have hInd' : ‖position (independentPath flow.Φ s u z) -
          position (independentPath flow.Φ s u z')‖ ≤
          4 * u * (bc / h) * T0 := by
        have hEq : 4 * u * (signB row N / signH row N) * predictionTarget row N 0 =
            4 * u * (bc / h) * T0 := by rfl
        rwa [hEq] at hIndDiff
      have h1 : u⁻¹ * (2 * ‖position (independentPath flow.Φ s u z) -
          position (independentPath flow.Φ s u z')‖) ≤
          u⁻¹ * (2 * (4 * u * (bc / h) * T0)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hInd' (by norm_num)) (inv_nonneg.mpr hu0.le)
      have h2 : u⁻¹ * (2 * (4 * u * (bc / h) * T0)) = 8 * (bc / h) * T0 := by
        field_simp [hu0.ne']
        ring
      exact h1.trans_eq h2
    rw [hleft] at hdiv
    exact hdiv.trans hright
  have hgap' : 8 * bc * T0 ≤ (1 / 2 : ℝ) * b := by
    dsimp [bc, T0, b] at hgap ⊢
    linarith
  have hfinal : 8 * (bc / h) * T0 ≤ (1 / 2 : ℝ) * (b / h) := by
    have hEq1 : 8 * (bc / h) * T0 = (8 * bc * T0) / h := by field_simp [hh.ne']
    rw [hEq1]
    have hdiv := div_le_div_of_nonneg_right hgap' hh.le
    calc (8 * bc * T0) / h ≤ ((1 / 2 : ℝ) * b) / h := hdiv
      _ = (1 / 2 : ℝ) * (b / h) := by ring
  calc ‖velocity z - velocity z'‖ ≤ 8 * (bc / h) * T0 := hvel_le
    _ ≤ (1 / 2 : ℝ) * (b / h) := hfinal
    _ = (1 / 2 : ℝ) * (signBPrime row N / signH row N) := rfl

end RieszChaos.ProofsB.S5TwoPreimage
