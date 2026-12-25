module

public import RieszChaos.ProofsB.Sign.SignInitialTime

/-!
# Initial-time integration-by-parts and potential bounds

This module continues `SignInitialTime`: `predictionPotential_le_const`, the
derivative of the initial scalar field along the phase direction, the
pointwise decomposition of the zero-offset block integrand, the integration
by parts identity `initial_pair_ibp_identity`, and the velocity-slice bounds.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology BigOperators InnerProductSpace

namespace RieszChaos

lemma norm_sureBasis (k : Fin 3) : ‖sureBasis k‖ = 1 := by
  unfold sureBasis
  rw [PiLp.norm_single]
  simp

lemma predictionPotential_le_const {α : ℝ} (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N) (Y : Pos) :
    predictionPotential α χ row N Y ≤
      4 * ((signA row N) ^ (1 - α) / (α - 1)) := by
  have hApos : 0 < signA row N := signA_pos row hN
  have hα1 : 0 < α - 1 := by linarith [hα.1]
  let Y0 : Pos := (signA row N / 2) • sureBasis (0 : Fin 3)
  have hY0norm : ‖Y0‖ = signA row N / 2 := by
    unfold Y0
    rw [norm_smul, norm_sureBasis, mul_one, Real.norm_eq_abs,
      abs_of_pos (half_pos hApos)]
  have hY0pos : 0 < ‖Y0‖ := by rw [hY0norm]; positivity
  have hY0ne : Y0 ≠ 0 := norm_pos_iff.mp hY0pos
  have hY0lt : ‖Y0‖ < signA row N := by
    rw [hY0norm]; linarith
  have hY0_bound : predictionPotential α χ row N Y0 ≤
      4 * ((signA row N) ^ (1 - α) / (α - 1)) := by
    have h := predictionPotential_le_rpow hα hχ hrow hN hY0ne
    have hpow : ‖Y0‖ ^ (1 - α) = (signA row N) ^ (1 - α) / (2 : ℝ) ^ (1 - α) := by
      rw [hY0norm, Real.div_rpow hApos.le (by norm_num : (0 : ℝ) ≤ 2) (1 - α)]
    have h2 : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 - α) := by
      have hmono := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (show (-2 : ℝ) ≤ 1 - α by linarith [hα.1, hα.2])
      have hval : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
          Real.rpow_natCast]
        norm_num
      rwa [hval] at hmono
    have hquot : (signA row N) ^ (1 - α) / (2 : ℝ) ^ (1 - α) ≤
        4 * (signA row N) ^ (1 - α) := by
      have h2pos : 0 < (2 : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos (by norm_num) _
      rw [div_le_iff₀ h2pos]
      have : (signA row N) ^ (1 - α) ≤ 4 * (signA row N) ^ (1 - α) * (2 : ℝ) ^ (1 - α) := by
        have hnonneg : 0 ≤ (signA row N) ^ (1 - α) :=
          Real.rpow_nonneg hApos.le _
        have hfactor : 1 ≤ 4 * (2 : ℝ) ^ (1 - α) := by linarith
        calc (signA row N) ^ (1 - α)
            = 1 * (signA row N) ^ (1 - α) := (one_mul _).symm
          _ ≤ (4 * (2 : ℝ) ^ (1 - α)) * (signA row N) ^ (1 - α) :=
              mul_le_mul_of_nonneg_right hfactor hnonneg
          _ = 4 * (signA row N) ^ (1 - α) * (2 : ℝ) ^ (1 - α) := by ring
      exact this
    calc predictionPotential α χ row N Y0
        ≤ ‖Y0‖ ^ (1 - α) / (α - 1) := h
      _ = ((signA row N) ^ (1 - α) / (2 : ℝ) ^ (1 - α)) / (α - 1) := by rw [hpow]
      _ ≤ (4 * (signA row N) ^ (1 - α)) / (α - 1) := by
          exact div_le_div_of_nonneg_right hquot hα1.le
      _ = 4 * ((signA row N) ^ (1 - α) / (α - 1)) := by ring
  have hV0 : predictionPotential α χ row N 0 = predictionPotential α χ row N Y0 := by
    have h := predictionPotential_eq_of_norm_lt_signA hα hχ hrow hN hY0ne hY0lt
    exact h.symm
  by_cases hY : Y = 0
  · rw [hY, hV0]; exact hY0_bound
  · rcases lt_or_ge ‖Y‖ (signA row N) with hlt | hge
    · rw [predictionPotential_eq_of_norm_lt_signA hα hχ hrow hN hY hlt, hV0]
      exact hY0_bound
    · have h := predictionPotential_le_rpow hα hχ hrow hN hY
      have hpow : ‖Y‖ ^ (1 - α) ≤ (signA row N) ^ (1 - α) :=
        Real.rpow_le_rpow_of_nonpos hApos hge (by linarith [hα.1])
      have hdiv : ‖Y‖ ^ (1 - α) / (α - 1) ≤ (signA row N) ^ (1 - α) / (α - 1) :=
        div_le_div_of_nonneg_right hpow hα1.le
      have hnonneg : 0 ≤ (signA row N) ^ (1 - α) / (α - 1) :=
        div_nonneg (Real.rpow_nonneg hApos.le _) hα1.le
      exact h.trans (hdiv.trans (by linarith))


lemma fderiv_predictionPotential_comp_sub_apply {α : ℝ} (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    (zi z' : Phase) (k : Fin 3) :
    fderiv ℝ (fun z : Phase => predictionPotential α χ row N
        (position zi - position z)) z' (phaseDirection k) =
      (predictionForce α χ row N (position zi - position z') : Fin 3 → ℝ) k := by
  let v : Phase := phaseDirection k
  let q : Pos := predictionForce α χ row N (position zi - position z')
  have hfst : HasFDerivAt (fun z : Phase => position z)
      (ContinuousLinearMap.fst ℝ Pos Pos) z' := by
    simpa [position] using (hasFDerivAt_fst (E := Pos) (F := Pos) (p := z'))
  have hsub : HasFDerivAt (fun z : Phase => position zi - position z)
      (-(ContinuousLinearMap.fst ℝ Pos Pos)) z' := by
    have h := (hasFDerivAt_const (position zi) z').sub hfst
    convert h using 1
    simp
  have hV := hasFDerivAt_predictionPotential (α := α) hα hχ hrow hN
    (position zi - position z')
  have hW : HasFDerivAt (fun z : Phase => predictionPotential α χ row N
      (position zi - position z))
      ((-(innerSL ℝ q)).comp (-(ContinuousLinearMap.fst ℝ Pos Pos))) z' := by
    have h := hV.comp z' hsub
    simpa [Function.comp_def] using h
  change fderiv ℝ (fun z : Phase => predictionPotential α χ row N
      (position zi - position z)) z' v = q k
  rw [hW.fderiv]
  change (-(innerSL ℝ q)) (-(ContinuousLinearMap.fst ℝ Pos Pos v)) = q k
  have hv : ContinuousLinearMap.fst ℝ Pos Pos v = sureBasis k := rfl
  rw [hv]
  simp [q, innerSL_apply_apply, sureBasis, EuclideanSpace.inner_single_right]

lemma norm_fderiv_predictionPotential_comp_sub_phaseDirection_le {α : ℝ}
    (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    (zi z' : Phase) (k : Fin 3) :
    ‖fderiv ℝ (fun z : Phase => predictionPotential α χ row N
        (position zi - position z)) z' (phaseDirection k)‖ ≤
      (signA row N) ^ (-α) := by
  rw [fderiv_predictionPotential_comp_sub_apply (α := α) hα hχ hrow hN zi z' k]
  have hcoord : |(predictionForce α χ row N (position zi - position z') : Fin 3 → ℝ) k| ≤
      ‖predictionForce α χ row N (position zi - position z')‖ :=
    abs_apply_le_norm _ k
  have hnorm : ‖predictionForce α χ row N (position zi - position z')‖ ≤
      (signA row N) ^ (-α) :=
    norm_predictionForce_le hα hχ hrow hN _
  rw [Real.norm_eq_abs]
  exact hcoord.trans hnorm

lemma differentiableAt_predictionPotential_comp_sub {α : ℝ} (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    (zi z' : Phase) :
    DifferentiableAt ℝ (fun z : Phase => predictionPotential α χ row N
      (position zi - position z)) z' := by
  have hfst : HasFDerivAt (fun z : Phase => position z)
      (ContinuousLinearMap.fst ℝ Pos Pos) z' := by
    simpa [position] using (hasFDerivAt_fst (E := Pos) (F := Pos) (p := z'))
  have hsub : HasFDerivAt (fun z : Phase => position zi - position z)
      (-(ContinuousLinearMap.fst ℝ Pos Pos)) z' := by
    have h := (hasFDerivAt_const (position zi) z').sub hfst
    convert h using 1
    simp
  exact (hasFDerivAt_predictionPotential (α := α) hα hχ hrow hN
    (position zi - position z')).differentiableAt.comp z' hsub.differentiableAt

lemma exists_bound_f_of_strongProfile {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase, |f s z| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := RieszChaos.ProofsB.densityPackage_f_value_decay (hf.toBaseProfile.toC2)
  refine ⟨C, hC0, fun z => ?_⟩
  have h := hC s hs z
  have hbase : 1 ≤ 1 + phaseNormSq z := by linarith [phaseNormSq_nonneg z]
  have hpow : (1 + phaseNormSq z) ^ (-4 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hbase (by norm_num)
  calc |f s z| = ‖f s z‖ := (Real.norm_eq_abs _).symm
    _ ≤ C * (1 + phaseNormSq z) ^ (-4 : ℝ) := h
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hpow hC0
    _ = C := mul_one C

lemma exists_bound_fderiv_f_of_strongProfile {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase, ‖fderiv ℝ (f s) z‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := RieszChaos.ProofsB.densityPackage_f_fderiv_bound (hf.toBaseProfile.toC2)
  refine ⟨C, hC0, fun z => ?_⟩
  have h := hC s hs z
  have hbase : 1 ≤ 1 + phaseNormSq z := by linarith [phaseNormSq_nonneg z]
  have hpow : (1 + phaseNormSq z) ^ (-5 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hbase (by norm_num)
  calc ‖fderiv ℝ (f s) z‖ ≤ C * (1 + phaseNormSq z) ^ (-5 : ℝ) := h
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hpow hC0
    _ = C := mul_one C

lemma integrable_norm_fderiv_f_of_strongProfile {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    Integrable (fun z : Phase => ‖fderiv ℝ (f s) z‖) volume := by
  let hC2 := hf.toBaseProfile.toC2
  obtain ⟨C, hC0, hC⟩ := RieszChaos.ProofsB.densityPackage_f_fderiv_bound hC2
  have hx : Integrable (fun x : Pos => (1 + ‖x‖ ^ 2) ^ (-2 : ℝ))
      (volume : Measure Pos) :=
    RieszChaos.ProofsB.integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)
  have hprod : Integrable (fun z : Phase =>
      (1 + ‖z.1‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ)) volume := by
    rw [Measure.volume_eq_prod]
    exact hx.mul_prod hx
  have hmaj : Integrable (fun z : Phase =>
      C * ((1 + ‖z.1‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ))) volume :=
    hprod.const_mul C
  have hmeas : AEStronglyMeasurable (fun z : Phase => ‖fderiv ℝ (f s) z‖) volume := by
    have hC1 : ContDiff ℝ 1 (fderiv ℝ (f s)) := hC2.contDiff_two s hs |>.fderiv_right (m := 1) (by norm_num)
    exact hC1.continuous.norm.aestronglyMeasurable
  refine Integrable.mono' hmaj hmeas (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hbase : 1 ≤ 1 + phaseNormSq z := by linarith [phaseNormSq_nonneg z]
  have h5 : (1 + phaseNormSq z) ^ (-5 : ℝ) ≤ (1 + phaseNormSq z) ^ (-4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hbase (by norm_num)
  have h4 := RieszChaos.ProofsB.one_add_phaseNormSq_rpow_neg_four_le z.1 z.2
  calc ‖fderiv ℝ (f s) z‖ ≤ C * (1 + phaseNormSq z) ^ (-5 : ℝ) := hC s hs z
    _ ≤ C * (1 + phaseNormSq z) ^ (-4 : ℝ) := mul_le_mul_of_nonneg_left h5 hC0
    _ ≤ C * ((1 + ‖z.1‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ)) :=
        mul_le_mul_of_nonneg_left h4 hC0

lemma exists_bound_velocityScore_of_strongProfile {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase, ‖velocityScore f s z‖ ≤ C :=
  norm_velocityScore_le_of_strongProfile hf hs

lemma exists_bound_fderiv_velocityScore_coord_of_strongProfile {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T) (k : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase,
      ‖fderiv ℝ (fun z' : Phase => (velocityScore f s z' : Fin 3 → ℝ) k) z‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := norm_fderiv_velocityScore_le_of_strongProfile hf hs
  refine ⟨C, hC0, fun z => norm_fderiv_velocityScore_coord_le hf hs hC k z⟩


lemma inner_pos_eq_sum (u v : Pos) :
    ⟪u, v⟫_ℝ = ∑ k : Fin 3, ((u : Fin 3 → ℝ) k) * ((v : Fin 3 → ℝ) k) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_comm]

lemma initial_integrand_eq_sum {α : ℝ} (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    (f : ℝ → Phase → ℝ) (s : ℝ) (zi z' : Phase) :
    f s zi * f s z' * initialPairL α χ row N f s zi z' =
      ∑ k : Fin 3, initialScalarField α χ row N f s zi k z' *
        fderiv ℝ (fun z : Phase => predictionPotential α χ row N
          (position zi - position z)) z' (phaseDirection k) := by
  have hderiv : ∀ k : Fin 3,
      fderiv ℝ (fun z : Phase => predictionPotential α χ row N
        (position zi - position z)) z' (phaseDirection k) =
        (predictionForce α χ row N (position zi - position z') : Fin 3 → ℝ) k :=
    fun k => fderiv_predictionPotential_comp_sub_apply (α := α) hα hχ hrow hN zi z' k
  simp_rw [hderiv]
  let c : ℝ := 1 - χ (‖velocity zi - velocity z'‖ / signW row N)
  let a : Fin 3 → ℝ := fun k =>
    (velocityScore f s zi : Fin 3 → ℝ) k - (velocityScore f s z' : Fin 3 → ℝ) k
  let q : Fin 3 → ℝ := fun k =>
    (predictionForce α χ row N (position zi - position z') : Fin 3 → ℝ) k
  have hsum : (∑ k : Fin 3, initialScalarField α χ row N f s zi k z' *
      (predictionForce α χ row N (position zi - position z') : Fin 3 → ℝ) k)
      = (f s zi * f s z' * c) * ∑ k : Fin 3, a k * q k := by
    have hterm : ∀ k : Fin 3,
        initialScalarField α χ row N f s zi k z' *
          (predictionForce α χ row N (position zi - position z') : Fin 3 → ℝ) k
        = (f s zi * f s z' * c) * (a k * q k) := by
      intro k
      simp [initialScalarField, c, a, q]
      ring
    calc (∑ k : Fin 3, initialScalarField α χ row N f s zi k z' *
          (predictionForce α χ row N (position zi - position z') : Fin 3 → ℝ) k)
        = ∑ k : Fin 3, (f s zi * f s z' * c) * (a k * q k) :=
            Finset.sum_congr rfl fun k _ => hterm k
      _ = (f s zi * f s z' * c) * ∑ k : Fin 3, a k * q k := by
            rw [Finset.mul_sum]
  rw [hsum]
  unfold initialPairL
  have hinner := inner_pos_eq_sum
    (velocityScore f s zi - velocityScore f s z')
    (predictionForce α χ row N (position zi - position z'))
  have hinner' : ⟪velocityScore f s zi - velocityScore f s z',
      predictionForce α χ row N (position zi - position z')⟫_ℝ =
      ∑ k : Fin 3, a k * q k := by
    rw [hinner]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [a, q]
  rw [hinner']
  simp [c]
  ring


lemma continuous_initialScalarField {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    (zi : Phase) (k : Fin 3) :
    Continuous (fun z : Phase => initialScalarField α χ row N f s zi k z) :=
  continuous_iff_continuousAt.mpr fun z =>
    (differentiableAt_initialScalarField hf hs hχ row hN zi k z).continuousAt

lemma continuous_predictionPotential_comp_sub {α : ℝ} (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    (zi : Phase) :
    Continuous (fun z : Phase => predictionPotential α χ row N
      (position zi - position z)) :=
  continuous_iff_continuousAt.mpr fun z =>
    (differentiableAt_predictionPotential_comp_sub (α := α) hα hχ hrow hN zi z).continuousAt

lemma abs_initialScalarField_le {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    (zi : Phase) (k : Fin 3) (z : Phase)
    {Cψ : ℝ} (hψ : ∀ w : Phase, ‖velocityScore f s w‖ ≤ Cψ) :
    |initialScalarField α χ row N f s zi k z| ≤
      |f s zi| * (2 * Cψ) * |f s z| := by
  have hw : 0 < signW row N := signW_pos row hN
  have hC1 : |1 - χ (‖velocity zi - velocity z‖ / signW row N)| ≤ 1 := by
    have hb := smoothCutoff_nonneg_le_one hχ
      (div_nonneg (norm_nonneg (velocity zi - velocity z)) hw.le)
    exact abs_le.mpr ⟨by linarith [hb.1, hb.2], by linarith [hb.1, hb.2]⟩
  have hD1 : |(velocityScore f s zi : Fin 3 → ℝ) k -
      (velocityScore f s z : Fin 3 → ℝ) k| ≤ 2 * Cψ := by
    calc |(velocityScore f s zi : Fin 3 → ℝ) k - (velocityScore f s z : Fin 3 → ℝ) k|
        ≤ |(velocityScore f s zi : Fin 3 → ℝ) k| + |(velocityScore f s z : Fin 3 → ℝ) k| :=
            abs_sub _ _
      _ ≤ ‖velocityScore f s zi‖ + ‖velocityScore f s z‖ := by
            gcongr
            · exact abs_apply_le_norm (velocityScore f s zi) k
            · exact abs_apply_le_norm (velocityScore f s z) k
      _ ≤ Cψ + Cψ := add_le_add (hψ zi) (hψ z)
      _ = 2 * Cψ := by ring
  have hCψ0 : 0 ≤ Cψ := le_trans (norm_nonneg _) (hψ zi)
  unfold initialScalarField
  rw [abs_mul, abs_mul, abs_mul]
  calc |f s zi| * |f s z| * |1 - χ (‖velocity zi - velocity z‖ / signW row N)| *
        |(velocityScore f s zi : Fin 3 → ℝ) k - (velocityScore f s z : Fin 3 → ℝ) k|
      = |f s zi| * (|f s z| *
          (|1 - χ (‖velocity zi - velocity z‖ / signW row N)| *
            |(velocityScore f s zi : Fin 3 → ℝ) k - (velocityScore f s z : Fin 3 → ℝ) k|)) := by
          ring
    _ ≤ |f s zi| * (|f s z| * (1 * (2 * Cψ))) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact mul_le_mul hC1 hD1 (abs_nonneg _) zero_le_one
    _ = |f s zi| * (2 * Cψ) * |f s z| := by ring


lemma integrable_finset_sum_phase {ι : Type*} (s : Finset ι)
    {f : ι → Phase → ℝ} (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun z : Phase => ∑ i ∈ s, f i z) volume := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (integrable_const (0 : ℝ) (μ := (volume : Measure Phase)))
  | insert a s ha ih =>
      have hfa : Integrable (f a) volume := hf a (Finset.mem_insert_self a s)
      have hfs : Integrable (fun z : Phase => ∑ i ∈ s, f i z) volume :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hsum : (fun z : Phase => ∑ i ∈ insert a s, f i z) =
          fun z : Phase => f a z + ∑ i ∈ s, f i z := by
        funext z
        rw [Finset.sum_insert ha]
      rw [hsum]
      exact hfa.add hfs

lemma integral_finset_sum_phase {ι : Type*} (s : Finset ι)
    {f : ι → Phase → ℝ} (hf : ∀ i ∈ s, Integrable (f i) volume) :
    (∫ z : Phase, ∑ i ∈ s, f i z ∂volume) =
      ∑ i ∈ s, ∫ z : Phase, f i z ∂volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hfa : Integrable (f a) volume := hf a (Finset.mem_insert_self a s)
      have hfs : Integrable (fun z : Phase => ∑ i ∈ s, f i z) volume :=
        integrable_finset_sum_phase s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hsum : (fun z : Phase => ∑ i ∈ insert a s, f i z) =
          fun z : Phase => f a z + ∑ i ∈ s, f i z := by
        funext z
        rw [Finset.sum_insert ha]
      rw [hsum, integral_add hfa hfs]
      have ih' : (∫ z : Phase, ∑ i ∈ s, f i z ∂volume) =
          ∑ i ∈ s, ∫ z : Phase, f i z ∂volume :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      rw [ih', Finset.sum_insert ha]

lemma integrable_fin_sum_phase {ι : Type*} [Fintype ι]
    {f : ι → Phase → ℝ} (hf : ∀ i, Integrable (f i) volume) :
    Integrable (fun z : Phase => ∑ i : ι, f i z) volume := by
  simpa using integrable_finset_sum_phase Finset.univ
    (f := f) (fun i _ => hf i)

lemma integral_fin_sum_phase {ι : Type*} [Fintype ι]
    {f : ι → Phase → ℝ} (hf : ∀ i, Integrable (f i) volume) :
    (∫ z : Phase, ∑ i : ι, f i z ∂volume) =
      ∑ i : ι, ∫ z : Phase, f i z ∂volume := by
  simpa using integral_finset_sum_phase Finset.univ
    (f := f) (fun i _ => hf i)

theorem initial_pair_ibp_identity {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (N : ℕ) (hN : 1 ≤ N)
    (zi : Phase) :
    (∫ z' : Phase, f s zi * f s z' *
        initialPairL α χ row N f s zi z' ∂volume) =
      -∫ z' : Phase, predictionPotential α χ row N (position zi - position z') *
        (∑ k : Fin 3, fderiv ℝ (fun z : Phase =>
          initialScalarField α χ row N f s zi k z) z' (phaseDirection k)) ∂volume := by
  obtain ⟨Cψ, hCψ0, hψ⟩ := exists_bound_velocityScore_of_strongProfile hf hs
  obtain ⟨Cψ', hCψ'0, hψvec⟩ := norm_fderiv_velocityScore_le_of_strongProfile hf hs
  have hψ' : ∀ (k : Fin 3) (z : Phase),
      ‖fderiv ℝ (fun z' : Phase => (velocityScore f s z' : Fin 3 → ℝ) k) z‖ ≤ Cψ' :=
    fun k z => norm_fderiv_velocityScore_coord_le hf hs hψvec k z
  have hfint : Integrable (fun z : Phase => |f s z|) volume := by
    have h := (hf.toBaseProfile.classical).integrable s hs
    have hnorm := h.norm
    simpa [Real.norm_eq_abs] using hnorm
  have hfderivint : Integrable (fun z : Phase => ‖fderiv ℝ (f s) z‖) volume :=
    integrable_norm_fderiv_f_of_strongProfile hf hs
  let W : Phase → ℝ := fun z =>
    predictionPotential α χ row N (position zi - position z)
  let C0 : ℝ := 4 * ((signA row N) ^ (1 - α) / (α - 1))
  have hC0_nonneg : 0 ≤ C0 := by
    have hα1 : 0 < α - 1 := by linarith [hα.1]
    have hpow : 0 ≤ (signA row N) ^ (1 - α) :=
      Real.rpow_nonneg (signA_pos row hN).le _
    exact mul_nonneg (by norm_num) (div_nonneg hpow hα1.le)
  have hWabs : ∀ z : Phase, |W z| ≤ C0 := by
    intro z
    have hnn : 0 ≤ W z := predictionPotential_nonneg hχ hrow hN _
    rw [show W z = predictionPotential α χ row N (position zi - position z) from rfl,
      abs_of_nonneg hnn]
    exact predictionPotential_le_const hα hχ hrow hN _
  have hWcont : Continuous W :=
    continuous_predictionPotential_comp_sub (α := α) hα hχ hrow hN zi
  have hApos : 0 < signA row N := signA_pos row hN
  have hCA_nonneg : 0 ≤ (signA row N) ^ (-α) :=
    Real.rpow_nonneg hApos.le _
  have hA_nonneg : 0 ≤ signA row N := hApos.le
  -- the k-th IBP identity
  have hIBPk : ∀ k : Fin 3,
      (∫ z' : Phase, initialScalarField α χ row N f s zi k z' *
          fderiv ℝ W z' (phaseDirection k) ∂volume) =
        -∫ z' : Phase, W z' *
          fderiv ℝ (fun z : Phase => initialScalarField α χ row N f s zi k z)
            z' (phaseDirection k) ∂volume := by
    intro k
    let S : Phase → ℝ := fun z => initialScalarField α χ row N f s zi k z
    have hScont : Continuous S := continuous_initialScalarField hf hs hχ row hN zi k
    have hSmeas : Measurable S := hScont.measurable
    have hfderivS_meas : Measurable (fun z : Phase => fderiv ℝ S z (phaseDirection k)) :=
      measurable_fderiv_apply_const ℝ (f := S) (phaseDirection k)
    have hfderivW_meas : Measurable (fun z : Phase =>
        fderiv ℝ W z (phaseDirection k)) :=
      measurable_fderiv_apply_const ℝ (f := W) (phaseDirection k)
    have hSW : Integrable (fun z : Phase => S z * W z) := by
      have hmeas : AEStronglyMeasurable (fun z : Phase => S z * W z) volume :=
        (hScont.mul hWcont).measurable.aestronglyMeasurable
      have hbound : ∀ z : Phase, ‖S z * W z‖ ≤
          (|f s zi| * (2 * Cψ) * C0) * |f s z| := by
        intro z
        rw [Real.norm_eq_abs, abs_mul]
        calc |S z| * |W z|
            ≤ (|f s zi| * (2 * Cψ) * |f s z|) * C0 :=
              mul_le_mul (abs_initialScalarField_le hf hs hχ row hN zi k z hψ)
                (hWabs z) (abs_nonneg _) (by positivity)
          _ = (|f s zi| * (2 * Cψ) * C0) * |f s z| := by ring
      exact Integrable.mono' (hfint.const_mul (|f s zi| * (2 * Cψ) * C0))
        hmeas (Filter.Eventually.of_forall hbound)
    have hSfderivW : Integrable (fun z : Phase => S z * fderiv ℝ W z (phaseDirection k)) := by
      have hmeas : AEStronglyMeasurable
          (fun z : Phase => S z * fderiv ℝ W z (phaseDirection k)) volume :=
        (hSmeas.mul hfderivW_meas).aestronglyMeasurable
      have hbound : ∀ z : Phase,
          ‖S z * fderiv ℝ W z (phaseDirection k)‖ ≤
            (|f s zi| * (2 * Cψ) * (signA row N) ^ (-α)) * |f s z| := by
        intro z
        have hWderiv : |fderiv ℝ W z (phaseDirection k)| ≤ (signA row N) ^ (-α) := by
          have h := norm_fderiv_predictionPotential_comp_sub_phaseDirection_le
            (α := α) hα hχ hrow hN zi z k
          rwa [Real.norm_eq_abs] at h
        rw [Real.norm_eq_abs, abs_mul]
        calc |S z| * |fderiv ℝ W z (phaseDirection k)|
            ≤ (|f s zi| * (2 * Cψ) * |f s z|) * (signA row N) ^ (-α) :=
              mul_le_mul (abs_initialScalarField_le hf hs hχ row hN zi k z hψ)
                hWderiv (abs_nonneg _) (by positivity)
          _ = (|f s zi| * (2 * Cψ) * (signA row N) ^ (-α)) * |f s z| := by ring
      exact Integrable.mono' (hfint.const_mul (|f s zi| * (2 * Cψ) * (signA row N) ^ (-α)))
        hmeas (Filter.Eventually.of_forall hbound)
    have hfderivSW : Integrable (fun z : Phase =>
        fderiv ℝ S z (phaseDirection k) * W z) := by
      have hmeas : AEStronglyMeasurable
          (fun z : Phase => fderiv ℝ S z (phaseDirection k) * W z) volume :=
        (hfderivS_meas.mul hWcont.measurable).aestronglyMeasurable
      have hmaj : Integrable (fun z : Phase =>
          C0 * (|f s zi| * (Cψ' * |f s z| + 2 * Cψ * ‖fderiv ℝ (f s) z‖))) volume := by
        have h1 : Integrable (fun z : Phase =>
            (C0 * |f s zi| * Cψ') * |f s z|) volume :=
          hfint.const_mul (C0 * |f s zi| * Cψ')
        have h2 : Integrable (fun z : Phase =>
            (C0 * |f s zi| * (2 * Cψ)) * ‖fderiv ℝ (f s) z‖) volume :=
          hfderivint.const_mul (C0 * |f s zi| * (2 * Cψ))
        have hsum := h1.add h2
        have h_eq : (fun z : Phase =>
            C0 * (|f s zi| * (Cψ' * |f s z| + 2 * Cψ * ‖fderiv ℝ (f s) z‖))) =
            (fun z : Phase => (C0 * |f s zi| * Cψ') * |f s z|) +
              (fun z : Phase => (C0 * |f s zi| * (2 * Cψ)) * ‖fderiv ℝ (f s) z‖) := by
          funext z
          simp only [Pi.add_apply]
          ring
        rw [h_eq]
        exact hsum
      have hbound : ∀ z : Phase,
          ‖fderiv ℝ S z (phaseDirection k) * W z‖ ≤
            C0 * (|f s zi| * (Cψ' * |f s z| + 2 * Cψ * ‖fderiv ℝ (f s) z‖)) := by
        intro z
        rw [Real.norm_eq_abs, abs_mul]
        have hd := norm_fderiv_initialScalarField_phaseDirection_le hf hs hχ row hN
          zi k z (Cψ := Cψ) (Cψ' := Cψ') hψ (hψ' k)
        calc |fderiv ℝ S z (phaseDirection k)| * |W z|
            ≤ (|f s zi| * (Cψ' * |f s z| + 2 * Cψ * ‖fderiv ℝ (f s) z‖)) * C0 :=
              mul_le_mul hd (hWabs z) (abs_nonneg _)
                (mul_nonneg (abs_nonneg _) (by positivity))
          _ = C0 * (|f s zi| * (Cψ' * |f s z| + 2 * Cψ * ‖fderiv ℝ (f s) z‖)) := by ring
      exact Integrable.mono' hmaj hmeas (Filter.Eventually.of_forall hbound)
    have hfderivW : ∀ z : Phase, DifferentiableAt ℝ W z := fun z =>
      differentiableAt_predictionPotential_comp_sub (α := α) hα hχ hrow hN zi z
    have hSdiff : ∀ z : Phase, DifferentiableAt ℝ S z := fun z =>
      differentiableAt_initialScalarField hf hs hχ row hN zi k z
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := volume) (f := S) (g := W) (v := phaseDirection k)
      hfderivSW hSfderivW hSW
      (fun z _ => hSdiff z) (fun z _ => hfderivW z)
    have hR : (fun z : Phase =>
        fderiv ℝ S z (phaseDirection k) * W z) =
        fun z : Phase => W z * fderiv ℝ S z (phaseDirection k) := by
      funext z; ring
    rw [hR] at h
    exact h
  -- pointwise sum identity and integration
  have hterm_int : ∀ k : Fin 3, Integrable (fun z : Phase =>
      initialScalarField α χ row N f s zi k z *
        fderiv ℝ W z (phaseDirection k)) volume := by
    intro k
    -- same bound as hSfderivW
    let S : Phase → ℝ := fun z => initialScalarField α χ row N f s zi k z
    have hScont : Continuous S := continuous_initialScalarField hf hs hχ row hN zi k
    have hfderivW_meas : Measurable (fun z : Phase =>
        fderiv ℝ W z (phaseDirection k)) :=
      measurable_fderiv_apply_const ℝ (f := W) (phaseDirection k)
    have hmeas : AEStronglyMeasurable
        (fun z : Phase => S z * fderiv ℝ W z (phaseDirection k)) volume :=
      (hScont.measurable.mul hfderivW_meas).aestronglyMeasurable
    have hbound : ∀ z : Phase,
        ‖S z * fderiv ℝ W z (phaseDirection k)‖ ≤
          (|f s zi| * (2 * Cψ) * (signA row N) ^ (-α)) * |f s z| := by
      intro z
      have hWderiv : |fderiv ℝ W z (phaseDirection k)| ≤ (signA row N) ^ (-α) := by
        have h := norm_fderiv_predictionPotential_comp_sub_phaseDirection_le
          (α := α) hα hχ hrow hN zi z k
        rwa [Real.norm_eq_abs] at h
      rw [Real.norm_eq_abs, abs_mul]
      calc |S z| * |fderiv ℝ W z (phaseDirection k)|
          ≤ (|f s zi| * (2 * Cψ) * |f s z|) * (signA row N) ^ (-α) :=
            mul_le_mul (abs_initialScalarField_le hf hs hχ row hN zi k z hψ)
              hWderiv (abs_nonneg _) (by positivity)
        _ = (|f s zi| * (2 * Cψ) * (signA row N) ^ (-α)) * |f s z| := by ring
    exact Integrable.mono' (hfint.const_mul (|f s zi| * (2 * Cψ) * (signA row N) ^ (-α)))
      hmeas (Filter.Eventually.of_forall hbound)
  have hWterm_int : ∀ k : Fin 3, Integrable (fun z : Phase =>
      W z * fderiv ℝ (fun z : Phase => initialScalarField α χ row N f s zi k z)
        z (phaseDirection k)) volume := by
    intro k
    -- conjugate the bound already proved inside hIBPk by recomputing
    let S : Phase → ℝ := fun z => initialScalarField α χ row N f s zi k z
    have hScont : Continuous S := continuous_initialScalarField hf hs hχ row hN zi k
    have hfderivS_meas : Measurable (fun z : Phase => fderiv ℝ S z (phaseDirection k)) :=
      measurable_fderiv_apply_const ℝ (f := S) (phaseDirection k)
    have hmeas : AEStronglyMeasurable
        (fun z : Phase => W z * fderiv ℝ S z (phaseDirection k)) volume :=
      (hWcont.measurable.mul hfderivS_meas).aestronglyMeasurable
    have hmaj : Integrable (fun z : Phase =>
        C0 * (|f s zi| * (Cψ' * |f s z| + 2 * Cψ * ‖fderiv ℝ (f s) z‖))) volume := by
      have h1 : Integrable (fun z : Phase => (C0 * |f s zi| * Cψ') * |f s z|) volume :=
        hfint.const_mul (C0 * |f s zi| * Cψ')
      have h2 : Integrable (fun z : Phase =>
          (C0 * |f s zi| * (2 * Cψ)) * ‖fderiv ℝ (f s) z‖) volume :=
        hfderivint.const_mul (C0 * |f s zi| * (2 * Cψ))
      have hsum := h1.add h2
      have h_eq : (fun z : Phase =>
          C0 * (|f s zi| * (Cψ' * |f s z| + 2 * Cψ * ‖fderiv ℝ (f s) z‖))) =
          fun z : Phase => (C0 * |f s zi| * Cψ') * |f s z| +
            (C0 * |f s zi| * (2 * Cψ)) * ‖fderiv ℝ (f s) z‖ := by
        funext z
        ring_nf
      rw [h_eq]
      exact hsum
    have hbound : ∀ z : Phase,
        ‖W z * fderiv ℝ S z (phaseDirection k)‖ ≤
          C0 * (|f s zi| * (Cψ' * |f s z| + 2 * Cψ * ‖fderiv ℝ (f s) z‖)) := by
      intro z
      rw [Real.norm_eq_abs, abs_mul]
      have hd := norm_fderiv_initialScalarField_phaseDirection_le hf hs hχ row hN
        zi k z (Cψ := Cψ) (Cψ' := Cψ') hψ (hψ' k)
      exact mul_le_mul (hWabs z) hd (abs_nonneg _) hC0_nonneg
    exact Integrable.mono' hmaj hmeas (Filter.Eventually.of_forall hbound)
  calc
    (∫ z' : Phase, f s zi * f s z' *
        initialPairL α χ row N f s zi z' ∂volume)
        = ∫ z' : Phase, ∑ k : Fin 3,
            initialScalarField α χ row N f s zi k z' *
              fderiv ℝ W z' (phaseDirection k) ∂volume := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun z' =>
              initial_integrand_eq_sum (α := α) hα hχ hrow hN f s zi z'
    _ = ∑ k : Fin 3, ∫ z' : Phase,
            initialScalarField α χ row N f s zi k z' *
              fderiv ℝ W z' (phaseDirection k) ∂volume := by
            rw [integral_fin_sum_phase hterm_int]
    _ = ∑ k : Fin 3, (-∫ z' : Phase, W z' *
            fderiv ℝ (fun z : Phase => initialScalarField α χ row N f s zi k z)
              z' (phaseDirection k) ∂volume) := by
            apply Finset.sum_congr rfl
            intro k _
            exact hIBPk k
    _ = -∑ k : Fin 3, ∫ z' : Phase, W z' *
            fderiv ℝ (fun z : Phase => initialScalarField α χ row N f s zi k z)
              z' (phaseDirection k) ∂volume := by
            rw [Finset.sum_neg_distrib]
    _ = -∫ z' : Phase, ∑ k : Fin 3, W z' *
            fderiv ℝ (fun z : Phase => initialScalarField α χ row N f s zi k z)
              z' (phaseDirection k) ∂volume := by
            rw [integral_fin_sum_phase hWterm_int]
    _ = -∫ z' : Phase, W z' *
        (∑ k : Fin 3, fderiv ℝ (fun z : Phase =>
          initialScalarField α χ row N f s zi k z) z' (phaseDirection k)) ∂volume := by
            congr 1
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun z' => by
              simp only
              rw [Finset.mul_sum]



lemma exists_vel_integral_abs_f_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    ∃ Mρ : ℝ, 0 ≤ Mρ ∧ ∀ x : Pos,
      ∫ v : Pos, |f s (x, v)| ∂volume ≤ Mρ := by
  let hC2 := hf.toBaseProfile.toC2
  obtain ⟨M, hM0, hM⟩ := RieszChaos.ProofsB.densityPackage_spatialDensity_uniform_bound hC2
  refine ⟨M, hM0, fun x => ?_⟩
  have hpos : ∀ v : Pos, 0 < f s (x, v) := fun v => hC2.positive s hs (x, v)
  have heq : (fun v : Pos => |f s (x, v)|) = fun v : Pos => f s (x, v) := by
    funext v
    exact abs_of_pos (hpos v)
  rw [heq]
  have hρ : spatialDensity f s x = ∫ v : Pos, f s (x, v) ∂volume := rfl
  rw [← hρ]
  exact (abs_le.mp (hM s hs x)).2

lemma exists_vel_integral_norm_fderiv_f_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    ∃ Md : ℝ, 0 ≤ Md ∧ ∀ x : Pos,
      ∫ v : Pos, ‖fderiv ℝ (f s) (x, v)‖ ∂volume ≤ Md := by
  let hC2 := hf.toBaseProfile.toC2
  obtain ⟨C, hC0, hC⟩ := RieszChaos.ProofsB.densityPackage_f_fderiv_bound hC2
  have hint2 : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-2 : ℝ))
      (volume : Measure Pos) :=
    RieszChaos.ProofsB.integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)
  have hI2_nonneg : 0 ≤ ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) ∂volume :=
    integral_nonneg (fun v => by positivity)
  refine ⟨C * (∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) ∂volume), mul_nonneg hC0 hI2_nonneg, fun x => ?_⟩
  have hmaj : Integrable (fun v : Pos => C * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) volume :=
    hint2.const_mul C
  have hmeas : AEStronglyMeasurable (fun v : Pos =>
      ‖fderiv ℝ (f s) (x, v)‖) volume := by
    have hC1 : ContDiff ℝ 1 (fderiv ℝ (f s)) :=
      hC2.contDiff_two s hs |>.fderiv_right (m := 1) (by norm_num)
    have hcont : Continuous (fun v : Pos => ‖fderiv ℝ (f s) (x, v)‖) := by
      have hm : Continuous (fun v : Pos => (x, v)) := continuous_const.prodMk continuous_id
      exact (hC1.continuous.comp hm).norm
    exact hcont.aestronglyMeasurable
  have hbound : ∀ v : Pos, ‖fderiv ℝ (f s) (x, v)‖ ≤ C * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by
    intro v
    have h := hC s hs (x, v)
    have hbase : 1 ≤ 1 + phaseNormSq ((x, v) : Phase) := by
      linarith [phaseNormSq_nonneg ((x, v) : Phase)]
    have h5 : (1 + phaseNormSq ((x, v) : Phase)) ^ (-5 : ℝ) ≤
        (1 + phaseNormSq ((x, v) : Phase)) ^ (-4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hbase (by norm_num)
    have h4 := RieszChaos.ProofsB.one_add_phaseNormSq_rpow_neg_four_le x v
    have hxle : (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) ≤ 1 := by
      have hxbase : 1 ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]
      exact Real.rpow_le_one_of_one_le_of_nonpos hxbase (by norm_num)
    calc ‖fderiv ℝ (f s) (x, v)‖
        ≤ C * (1 + phaseNormSq ((x, v) : Phase)) ^ (-5 : ℝ) := h
      _ ≤ C * (1 + phaseNormSq ((x, v) : Phase)) ^ (-4 : ℝ) :=
          mul_le_mul_of_nonneg_left h5 hC0
      _ ≤ C * ((1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h4 hC0
      _ ≤ C * (1 * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ hC0
          exact mul_le_mul_of_nonneg_right hxle (by positivity)
      _ = C * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by ring
  have hint_slice : Integrable (fun v : Pos => ‖fderiv ℝ (f s) (x, v)‖) volume :=
    hmaj.mono' hmeas (Filter.Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hbound v)
  calc ∫ v : Pos, ‖fderiv ℝ (f s) (x, v)‖ ∂volume
      ≤ ∫ v : Pos, C * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) ∂volume :=
        integral_mono hint_slice hmaj hbound
    _ = C * (∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) ∂volume) := by
        rw [integral_const_mul]

end RieszChaos
