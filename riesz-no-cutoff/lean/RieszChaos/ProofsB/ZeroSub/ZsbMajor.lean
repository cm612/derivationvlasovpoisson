module

public import RieszChaos.ProofsB.ZeroSub.ZsbDensity

/-! # Regularised single-row kernels with separately specified transport

Adapted from the positive centring and regularised kernel proofs using
only the slice and frame properties. Constants here are for a fixed row.
-/
@[expose] public section

open MeasureTheory Set Filter Topology RieszChaos.Proofs
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

lemma zsb_schwartz_value_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ZsbSlice α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖f t z‖ ≤ C * (1 + phaseNormSq z) ^ (-4 : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := hf.rapid_decay_two 0 (by norm_num) 8
  refine ⟨C, hC, ?_⟩
  intro t ht z
  have h := hbound t ht z
  rw [norm_iteratedFDeriv_zero] at h
  have hb : 0 < japaneseBracket z := japaneseBracket_pos z
  have hbr : japaneseBracket z ^ (8 : ℕ) = (1 + phaseNormSq z) ^ (4 : ℕ) := by
    have h2 : japaneseBracket z ^ 2 = 1 + phaseNormSq z := japaneseBracket_sq z
    calc japaneseBracket z ^ (8 : ℕ) = (japaneseBracket z ^ 2) ^ (4 : ℕ) := by ring
      _ = (1 + phaseNormSq z) ^ (4 : ℕ) := by rw [h2]
  have hpos : 0 < 1 + phaseNormSq z := by linarith [phaseNormSq_nonneg z]
  have h4 : 0 < (1 + phaseNormSq z) ^ (4 : ℕ) := by positivity
  have hle : (1 + phaseNormSq z) ^ (4 : ℕ) * ‖f t z‖ ≤ C := by
    rwa [hbr] at h
  have hup : ‖f t z‖ ≤ C / ((1 + phaseNormSq z) ^ (4 : ℕ)) := by
    rw [le_div_iff₀ h4]
    simpa [mul_comm] using hle
  have hinv : C / ((1 + phaseNormSq z) ^ (4 : ℕ)) =
      C * (1 + phaseNormSq z) ^ (-4 : ℝ) := by
    rw [div_eq_mul_inv]
    congr 1
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le,
      Real.rpow_natCast]
  exact hup.trans_eq hinv

lemma zsb_spatialDensity_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ZsbSlice α T f) :
    ContinuousOn (fun p : ℝ × Pos => spatialDensity f p.1 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Pos)) := by
  obtain ⟨C, hC, hbound⟩ := zsb_schwartz_value_bound hf
  have hb : Integrable (fun v : Pos => C * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ))
      (volume : Measure Pos) :=
    (integrable_one_add_norm_sq_rpow_neg (p := 4) (by norm_num)).const_mul C
  have hcont : ContinuousOn
      (fun p : ℝ × Pos => spatialDensity f p.1 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Pos)) := by
    refine continuousOn_of_dominated (μ := (volume : Measure Pos))
      (X := ℝ × Pos) (α := Pos) (G := ℝ)
      (s := profileTimeInterval T ×ˢ (univ : Set Pos))
      (F := fun p x => f p.1 (p.2, x))
      (bound := fun v => C * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ)) ?_ ?_ hb ?_
    · intro p hp
      have h1 : Continuous (fun v : Pos => f p.1 (p.2, v)) :=
        (hf.contDiff_two p.1 hp.1).continuous.comp
          (continuous_const.prodMk continuous_id)
      exact h1.aestronglyMeasurable
    · intro p hp
      refine Filter.Eventually.of_forall fun v => ?_
      have h := hbound p.1 hp.1 (p.2, v)
      have hle := one_add_phaseNormSq_rpow_neg_le_velocity p.2 v (p := 4)
      calc ‖f p.1 (p.2, v)‖ ≤ C * (1 + phaseNormSq ((p.2, v) : Phase)) ^ (-4 : ℝ) := h
        _ ≤ C * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) :=
            mul_le_mul_of_nonneg_left hle hC
    · refine Filter.Eventually.of_forall fun v => ?_
      have hpath : ContinuousOn
          (fun p : ℝ × Pos => (p.1, (p.2, v)))
          (profileTimeInterval T ×ˢ (univ : Set Pos)) := by fun_prop
      exact (hf.contDiffOn.continuousOn.comp hpath
        (fun p hp => ⟨hp.1, mem_univ _⟩))
  simpa [spatialDensity] using hcont

lemma zsb_spatialDensity_continuous {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ZsbSlice α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Continuous (fun x : Pos => spatialDensity f t x) := by
  have hcont := zsb_spatialDensity_continuousOn (f := f) hf
  have hmap : Continuous (fun x : Pos => (t, x)) := continuous_const.prodMk continuous_id
  have hcomp : ContinuousOn
      ((fun p : ℝ × Pos => spatialDensity f p.1 p.2) ∘ (fun x : Pos => (t, x)))
      (univ : Set Pos) :=
    hcont.comp hmap.continuousOn (fun x _ => ⟨ht, mem_univ _⟩)
  simpa [Function.comp_def] using (continuousOn_univ.mp hcomp)

lemma zsb_exists_spatialMajorant {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ZsbSlice α T f) :
    ∃ (W : Pos → ℝ) (C : ℝ), 0 ≤ C ∧ Integrable W ∧
      (∀ t ∈ profileTimeInterval T, ∀ x : Pos, |spatialDensity f t x| ≤ W x) ∧
      (∀ t ∈ profileTimeInterval T, Integrable (spatialDensity f t)) := by
  obtain ⟨C, hC, hbound⟩ := zsb_schwartz_value_bound hf
  have h2 : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-2 : ℝ))
      (volume : Measure Pos) := integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)
  have h4 : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-4 : ℝ))
      (volume : Measure Pos) := integrable_one_add_norm_sq_rpow_neg (p := 4) (by norm_num)
  set I2 : ℝ := ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) with hI2
  have hI2_nonneg : 0 ≤ I2 := integral_nonneg fun v => by positivity
  let W : Pos → ℝ := fun x => C * I2 * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)
  have hWint : Integrable W := h2.const_mul (C * I2)
  have hsliceInt : ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      Integrable (fun v : Pos => f t (x, v)) := by
    intro t ht x
    refine (h4.const_mul C).mono' ?_ ?_
    · exact ((hf.contDiff_two t ht).continuous.comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun v => ?_
      have h := hbound t ht (x, v)
      have hle := one_add_phaseNormSq_rpow_neg_le_velocity x v (p := 4)
      calc ‖f t (x, v)‖ ≤ C * (1 + phaseNormSq ((x, v) : Phase)) ^ (-4 : ℝ) := h
        _ ≤ C * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) := mul_le_mul_of_nonneg_left hle hC
  have hρ_bound : ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      |spatialDensity f t x| ≤ W x := by
    intro t ht x
    have hint := hsliceInt t ht x
    have hpt : ∀ v : Pos, ‖f t (x, v)‖ ≤
        (C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by
      intro v
      have h := hbound t ht (x, v)
      have hle := one_add_phaseNormSq_rpow_neg_four_le x v
      calc ‖f t (x, v)‖ ≤ C * (1 + phaseNormSq ((x, v) : Phase)) ^ (-4 : ℝ) := h
        _ ≤ C * ((1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hle hC
        _ = (C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by ring
    have hint2 : Integrable (fun v : Pos =>
        (C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) :=
      h2.const_mul _
    have hmain : ‖spatialDensity f t x‖ ≤
        ∫ v : Pos, (C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by
      unfold spatialDensity
      calc ‖∫ v : Pos, f t (x, v)‖ ≤ ∫ v : Pos, ‖f t (x, v)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ _ := integral_mono hint.norm hint2 hpt
    rw [Real.norm_eq_abs] at hmain
    refine hmain.trans_eq ?_
    rw [integral_const_mul, ← hI2]
    simp only [W]
    ring
  refine ⟨W, C * I2, mul_nonneg hC hI2_nonneg, hWint, hρ_bound, ?_⟩
  intro t ht
  refine hWint.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact (zsb_spatialDensity_continuous hf ht).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact hρ_bound t ht x

theorem zsb_rb_regField_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : ZsbSlice α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    ContinuousOn (fun p : ℝ × Pos => regularisedRieszField α χ R f p.1 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Pos)) := by
  obtain ⟨W, C, hC0, hWint, hWb, -⟩ := zsb_exists_spatialMajorant hbase
  have hKc := pr_regKernel_continuous hα hχ hR
  have hKb : ∀ y : Pos, ‖regularisedKernel α χ R y‖ ≤ R ^ (-α) := pr_regKernel_bound hα hχ hR
  have hρc := zsb_spatialDensity_continuousOn hbase
  unfold regularisedRieszField
  refine continuousOn_of_dominated (bound := fun y => W y * R ^ (-α)) ?_ ?_ ?_ ?_
  · intro p hp
    exact ((zsb_spatialDensity_continuous hbase hp.1).smul
      (hKc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · intro p hp
    refine Filter.Eventually.of_forall fun y => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hWb p.1 hp.1 y) (hKb _) (norm_nonneg _)
      ((abs_nonneg _).trans (hWb p.1 hp.1 y))
  · exact hWint.mul_const _
  · refine Filter.Eventually.of_forall fun y => ?_
    have hρ : ContinuousOn (fun p : ℝ × Pos => spatialDensity f p.1 y)
        (profileTimeInterval T ×ˢ (univ : Set Pos)) :=
      hρc.comp (continuous_fst.prodMk continuous_const).continuousOn
        (fun p hp => ⟨hp.1, mem_univ _⟩)
    have hK : ContinuousOn (fun p : ℝ × Pos => regularisedKernel α χ R (p.2 - y))
        (profileTimeInterval T ×ˢ (univ : Set Pos)) :=
      (hKc.comp (continuous_snd.sub continuous_const)).continuousOn
    exact hρ.smul hK

theorem zsb_rb_regPulled_bound {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : ZsbSlice α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    (Φ : ℝ → ℝ → Phase → Phase) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      |regularisedPulledBackKernel α χ R f Φ t z z'| ≤ M := by
  obtain ⟨B, hB0, hB⟩ := hbase.bounded
  have hR0 : 0 ≤ R ^ (-α) := Real.rpow_nonneg hR.le _
  refine ⟨B * (R ^ (-α) + R ^ (-α)), mul_nonneg hB0 (by linarith), ?_⟩
  intro t ht z z'
  unfold regularisedPulledBackKernel regularisedLinearisedKernel regularisedForceKernel position
  refine (abs_real_inner_le_norm _ _).trans ?_
  refine mul_le_mul (hB t ht _) ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) hB0
  · exact pr_regKernel_bound hα hχ hR _
  · exact zsb_pr_kernel_field_bound hbase ht (fun y => pr_regKernel_bound hα hχ hR y) _

#print axioms zsb_schwartz_value_bound
#print axioms zsb_spatialDensity_continuousOn
#print axioms zsb_spatialDensity_continuous
#print axioms zsb_exists_spatialMajorant
#print axioms zsb_rb_regField_continuousOn
#print axioms zsb_rb_regPulled_bound

end RieszChaos.ProofsB
