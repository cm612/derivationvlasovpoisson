module

public import RieszChaos.ProofsB.Zero.ZerEnvD
public import RieszChaos.Variants.ZeroDensityDefs
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter

namespace RieszChaos.ProofsB

/-! # Envelope for flat profiles (plan Z2 / TeX 2066-2071)

For a flat profile `f`, there is a smooth positive `g0` with polynomially
decaying derivatives, derivatives controlled by `g0` itself, and
`f 0 ≤ C g0²`.  The construction: `g0 = c · (zerEnv √f0 ⋆ ρ)` with `ρ` a unit
bump and `c` the normalising constant. -/

/-- The Japanese bracket dominates `(1 + ‖z‖)/2`. -/
lemma zer_bracket_ge (z : Phase) : 1 + ‖z‖ ≤ 2 * japaneseBracket z := by
  unfold japaneseBracket
  have hq1 : 1 ≤ Real.sqrt (1 + phaseNormSq z) := by
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + phaseNormSq z by
      linarith [phaseNormSq_nonneg z])
    rwa [Real.sqrt_one] at h
  have hsq : ‖z‖ ^ 2 ≤ 1 + phaseNormSq z := by
    rw [phaseNormSq_def, Prod.norm_def]
    rcases le_total ‖z.1‖ ‖z.2‖ with h | h
    · rw [max_eq_right h]
      nlinarith [norm_nonneg z.1, norm_nonneg z.2]
    · rw [max_eq_left h]
      nlinarith [norm_nonneg z.1, norm_nonneg z.2]
  have hnq : ‖z‖ ≤ Real.sqrt (1 + phaseNormSq z) := by
    calc ‖z‖ = Real.sqrt (‖z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg z)).symm
      _ ≤ Real.sqrt (1 + phaseNormSq z) := Real.sqrt_le_sqrt hsq
  linarith

/-- Polynomial decay of `√(f 0)`, from the uniform Schwartz bound at time `0`. -/
lemma zer_f0_decay {α T : ℝ} {f : ℝ → Phase → ℝ} (h : FlatProfile α T f) (k : ℕ) :
    ∃ K : ℝ, ∀ z : Phase, Real.sqrt (f 0 z) * (1 + ‖z‖) ^ k ≤ K := by
  have hT0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [h.hT]⟩
  obtain ⟨C, _, hC⟩ := h.schwartz.bound 0 (2 * k)
  refine ⟨1 + 4 ^ k * C, fun z => ?_⟩
  have hb := hC 0 hT0 z
  have hf0 : 0 ≤ f 0 z := h.nonnegative 0 hT0 z
  rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg hf0] at hb
  have hB := zer_bracket_ge z
  have hP : (1 + ‖z‖) ^ (2 * k) ≤ 4 ^ k * japaneseBracket z ^ (2 * k) := by
    have h1 : (1 + ‖z‖) ^ (2 * k) ≤ (2 * japaneseBracket z) ^ (2 * k) :=
      pow_le_pow_left₀ (by positivity) hB _
    rw [mul_pow, show (2 : ℝ) ^ (2 * k) = 4 ^ k by rw [pow_mul]; norm_num] at h1
    exact h1
  have hX : f 0 z * (1 + ‖z‖) ^ (2 * k) ≤ 4 ^ k * C := by
    calc f 0 z * (1 + ‖z‖) ^ (2 * k) ≤ f 0 z * (4 ^ k * japaneseBracket z ^ (2 * k)) :=
          mul_le_mul_of_nonneg_left hP hf0
      _ = 4 ^ k * (japaneseBracket z ^ (2 * k) * f 0 z) := by ring
      _ ≤ 4 ^ k * C := mul_le_mul_of_nonneg_left hb (by positivity)
  have hu2 : (Real.sqrt (f 0 z) * (1 + ‖z‖) ^ k) ^ 2 = f 0 z * (1 + ‖z‖) ^ (2 * k) := by
    rw [mul_pow, Real.sq_sqrt hf0, ← pow_mul, mul_comm k 2]
  have hu0 : 0 ≤ Real.sqrt (f 0 z) * (1 + ‖z‖) ^ k :=
    mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (by positivity) _)
  nlinarith [sq_nonneg (Real.sqrt (f 0 z) * (1 + ‖z‖) ^ k - 1 / 2)]

/-- The envelope of a profile with polynomial decay is integrable. -/
lemma zer_env_integrable {s : Phase → ℝ} (hs0 : ∀ z, 0 ≤ s z) {M : ℝ} (hM : ∀ z, s z ≤ M)
    (hdec : ∀ k : ℕ, ∃ K : ℝ, ∀ z, s z * (1 + ‖z‖) ^ k ≤ K) :
    Integrable (zerEnv s) := by
  obtain ⟨B, hB⟩ := zerEnv_decay hs0 hM hdec 8
  haveI : (volume : Measure Phase).IsAddHaarMeasure := by
    rw [show (volume : Measure Phase) = Measure.prod (volume : Measure Pos) (volume : Measure Pos)
      from rfl]
    infer_instance
  have hr : (Module.finrank ℝ Phase : ℝ) < 8 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin]
    norm_num
  have hint := (integrable_one_add_norm (μ := (volume : Measure Phase)) (r := 8) hr).const_mul B
  refine hint.mono' (zerEnv_continuous hs0 hM).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  have hw : 0 < (1 + ‖z‖) ^ 8 := by positivity
  have hpow : (1 + ‖z‖) ^ (-(8 : ℝ)) = ((1 + ‖z‖) ^ 8)⁻¹ := by
    rw [Real.rpow_neg (by positivity), show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  rw [Real.norm_of_nonneg (zerEnv_nonneg hs0 hM z), hpow, ← div_eq_mul_inv, le_div_iff₀ hw]
  exact hB z

/-- The envelope theorem for flat profiles (plan Z2, TeX 2066-2071). -/
theorem zer_envelope {α T : ℝ} {f : ℝ → Phase → ℝ} (h : FlatProfile α T f) :
    ∃ g0 : Phase → ℝ, (∀ z, 0 < g0 z) ∧ ContDiff ℝ (⊤ : ℕ∞) g0 ∧ Integrable g0 ∧
      ∫ z, g0 z = 1 ∧
      (∀ n k : ℕ, ∃ C : ℝ, ∀ z, (1 + ‖z‖) ^ k * ‖iteratedFDeriv ℝ n g0 z‖ ≤ C) ∧
      (∀ n : ℕ, ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ n g0 z‖ ≤ C * g0 z) ∧
      ∃ C : ℝ, ∀ z, f 0 z ≤ C * g0 z ^ 2 := by
  have hT0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [h.hT]⟩
  have hnn0 : ∀ z, 0 ≤ f 0 z := fun z => h.nonnegative 0 hT0 z
  have hpos : ∃ z0, 0 < f 0 z0 := by
    by_contra hc
    push_neg at hc
    have h0 : ∀ z, f 0 z = 0 := fun z => le_antisymm (hc z) (hnn0 z)
    have hm := h.initial_mass_one
    simp [h0] at hm
  obtain ⟨z0, hz0⟩ := hpos
  have hs0 : ∀ z, 0 ≤ Real.sqrt (f 0 z) := fun z => Real.sqrt_nonneg _
  have hdec : ∀ k : ℕ, ∃ K : ℝ, ∀ z, Real.sqrt (f 0 z) * (1 + ‖z‖) ^ k ≤ K :=
    fun k => zer_f0_decay h k
  obtain ⟨K0, hK0⟩ := hdec 0
  have hM : ∀ z, Real.sqrt (f 0 z) ≤ K0 := fun z => by simpa using hK0 z
  set s : Phase → ℝ := fun z => Real.sqrt (f 0 z) with hsdef
  have hs0' : ∀ z, 0 ≤ s z := hs0
  have hM' : ∀ z, s z ≤ K0 := hM
  have hdec' : ∀ k : ℕ, ∃ K : ℝ, ∀ z, s z * (1 + ‖z‖) ^ k ≤ K := hdec
  have hspos : 0 < s z0 := Real.sqrt_pos.mpr hz0
  have ha_pos : ∀ z, 0 < zerEnv s z := zerEnv_pos hs0' hM' hspos
  have hg1_cont : ContDiff ℝ (⊤ : ℕ∞) (zerG1 s) := zerG1_contDiff hs0' hM'
  have hsand : ∀ z, Real.exp (-1) * zerEnv s z ≤ zerG1 s z ∧
      zerG1 s z ≤ Real.exp 1 * zerEnv s z := fun z => zerG1_bounds hs0' hM' z
  have hlow : ∀ z, zerEnv s z ≤ Real.exp 1 * zerG1 s z := by
    intro z
    calc zerEnv s z = Real.exp 1 * (Real.exp (-1) * zerEnv s z) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp 1 * zerG1 s z :=
          mul_le_mul_of_nonneg_left (hsand z).1 (Real.exp_nonneg _)
  have hg1_pos : ∀ z, 0 < zerG1 s z := fun z =>
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) (ha_pos z)) (hsand z).1
  have hA_int : Integrable (zerEnv s) := zer_env_integrable hs0' hM' hdec'
  have hg1_int : Integrable (zerG1 s) := by
    refine Integrable.mono' (hA_int.const_mul (Real.exp 1))
      hg1_cont.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (hg1_pos z).le]
    exact (hsand z).2
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ z, zerG1 s z := ⟨_, rfl⟩
  have hIpos : 0 < I := by
    rw [hI, integral_pos_iff_support_of_nonneg (fun z => (hg1_pos z).le) hg1_int]
    have hsupp : Function.support (zerG1 s) = Set.univ :=
      Set.eq_univ_of_forall fun z => (hg1_pos z).ne'
    rw [hsupp]
    simp
  have hIinv : 0 ≤ I⁻¹ := inv_nonneg.mpr hIpos.le
  have hderiv : ∀ n z, ‖iteratedFDeriv ℝ n (I⁻¹ • zerG1 s) z‖ ≤
      I⁻¹ * (Real.exp 1 * zerEnv s z * zerK n) := by
    intro n z
    have hcd : ContDiff ℝ ((n : ℕ) : WithTop ℕ∞) (zerG1 s) := hg1_cont.of_le (by simp)
    rw [iteratedFDeriv_const_smul_apply (hcd.contDiffAt (x := z)), norm_smul,
      Real.norm_of_nonneg hIinv]
    exact mul_le_mul_of_nonneg_left (zerG1_iter_bound hs0' hM' n z) hIinv
  have hK : ∀ n, 0 ≤ zerK n := fun n => integral_nonneg fun y => norm_nonneg _
  have hsmul_cd : ContDiff ℝ (⊤ : ℕ∞) (I⁻¹ • zerG1 s) := by
    rw [Pi.smul_def]
    exact hg1_cont.const_smul _
  refine ⟨I⁻¹ • zerG1 s, ?_, hsmul_cd, hg1_int.smul _, ?_, ?_, ?_, ?_⟩
  · intro z
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.mpr hIpos) (hg1_pos z)
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, ← hI, inv_mul_cancel₀ hIpos.ne']
  · intro n k
    obtain ⟨B, hB⟩ := zerEnv_decay hs0' hM' hdec' k
    refine ⟨I⁻¹ * Real.exp 1 * zerK n * B, fun z => ?_⟩
    calc (1 + ‖z‖) ^ k * ‖iteratedFDeriv ℝ n (I⁻¹ • zerG1 s) z‖
        ≤ (1 + ‖z‖) ^ k * (I⁻¹ * (Real.exp 1 * zerEnv s z * zerK n)) :=
          mul_le_mul_of_nonneg_left (hderiv n z) (by positivity)
      _ = (I⁻¹ * Real.exp 1 * zerK n) * (zerEnv s z * (1 + ‖z‖) ^ k) := by ring
      _ ≤ (I⁻¹ * Real.exp 1 * zerK n) * B :=
          mul_le_mul_of_nonneg_left (hB z)
            (mul_nonneg (mul_nonneg hIinv (Real.exp_pos 1).le) (hK n))
      _ = I⁻¹ * Real.exp 1 * zerK n * B := rfl
  · intro n
    refine ⟨Real.exp 1 * Real.exp 1 * zerK n, fun z => ?_⟩
    calc ‖iteratedFDeriv ℝ n (I⁻¹ • zerG1 s) z‖
        ≤ I⁻¹ * (Real.exp 1 * zerEnv s z * zerK n) := hderiv n z
      _ ≤ I⁻¹ * (Real.exp 1 * (Real.exp 1 * zerG1 s z) * zerK n) := by
          apply mul_le_mul_of_nonneg_left _ hIinv
          apply mul_le_mul_of_nonneg_right _ (hK n)
          exact mul_le_mul_of_nonneg_left (hlow z) (Real.exp_nonneg _)
      _ = Real.exp 1 * Real.exp 1 * zerK n * ((I⁻¹ • zerG1 s) z) := by
          simp only [Pi.smul_apply, smul_eq_mul]; ring
  · refine ⟨(Real.exp 1 * I) ^ 2, fun z => ?_⟩
    have hg1I : zerG1 s z = I * (I⁻¹ * zerG1 s z) := by
      rw [← mul_assoc, mul_inv_cancel₀ hIpos.ne', one_mul]
    simp only [Pi.smul_apply, smul_eq_mul]
    calc f 0 z = s z ^ 2 := (Real.sq_sqrt (hnn0 z)).symm
      _ ≤ zerEnv s z ^ 2 := pow_le_pow_left₀ (hs0' z) (zerEnv_ge hs0' hM' z) 2
      _ ≤ (Real.exp 1 * zerG1 s z) ^ 2 := pow_le_pow_left₀ (ha_pos z).le (hlow z) 2
      _ = (Real.exp 1 * I) ^ 2 * (I⁻¹ * zerG1 s z) ^ 2 := by
          conv_lhs => rw [hg1I]
          ring

end RieszChaos.ProofsB
