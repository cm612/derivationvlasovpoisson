module

public import RieszChaos.ProofsB.VarSup.ProcessGrad
public import RieszChaos.ProofsB.ShlVisit2

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal

theorem mthree_grad_bound_symm (α C r : ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (s : ℝ) (x y : Phase) (u : ℝ) :
    varSupGradBound α C r Φ s x y u = varSupGradBound α C r Φ s y x u := by
  unfold varSupGradBound
  simp only [indicator_apply, mem_ofPred_eq,
    norm_sub_rev (position (Φ (s + u) s x)) (position (Φ (s + u) s y))]

private theorem mthree_drift_indicator {μ : Measure Phase} [IsProbabilityMeasure μ]
    {E : Set Phase} (hE : MeasurableSet E) {a b m : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm0 : 0 ≤ m) (hm : μ E ≤ ENNReal.ofReal m) :
    (∫⁻ y, ENNReal.ofReal (a * E.indicator (fun _ => (1 : ℝ)) y + b) ∂μ) ≤
      ENNReal.ofReal (a * m + b) := by
  have heq (y : Phase) : ENNReal.ofReal (a * E.indicator (fun _ => (1 : ℝ)) y + b) =
      E.indicator (fun _ => ENNReal.ofReal a) y + ENNReal.ofReal b := by
    by_cases hy : y ∈ E
    · rw [indicator_of_mem hy, indicator_of_mem hy, mul_one, ENNReal.ofReal_add ha hb]
    · simp [indicator_of_notMem hy]
  simp_rw [heq]
  rw [lintegral_add_right _ measurable_const, lintegral_indicator hE, setLIntegral_const,
    lintegral_const, measure_univ, mul_one]
  rw [ENNReal.ofReal_add (mul_nonneg ha hm0) hb, ENNReal.ofReal_mul ha]
  gcongr

/-- The two endpoint bounds use a single constant, uniform over the deficit. -/
theorem mthree_grad_zero_row {α T C : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovFrame α T f Φ) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d : ℝ, d ≤ 2 - α → ∀ r s : ℝ, 0 < r → r ≤ 1 →
      s ∈ Icc (0 : ℝ) T → ∀ x : Phase,
      (∫⁻ y, ENNReal.ofReal (varSupGradBound α C r Φ s x y 0) ∂vlasovMeasure f s) ≤
        ENNReal.ofReal (K * r ^ (1 + d)) ∧
      (∫⁻ y, ENNReal.ofReal (varSupGradBound α C r Φ s x y 0 ^ 2) ∂vlasovMeasure f s) ≤
        ENNReal.ofReal (K ^ 2 * r ^ (-1 + 2 * d)) := by
  obtain ⟨M, hM, hvisit⟩ := shl_one_radius_bound hf hΦ
  let K := 2 * C * (8 * M + 1)
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro d hd r s hr hr1 hs x
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  let μ := vlasovMeasure f s
  let : IsProbabilityMeasure μ := hf.isProbabilityMeasure_vlasovMeasure hΦ hs'
  let E : Set Phase := {y | ‖position (Φ s s x) - position (Φ s s y)‖ ≤ 2 * r}
  have hm : MeasurableSet E := by
    have hc := flow_two_time_continuous hΦ hs' hs'
    exact (continuous_const.sub (continuous_fst.comp hc)).norm.measurable measurableSet_Iic
  have hE : μ E ≤ ENNReal.ofReal (M * (2 * r) ^ 3) := by
    simpa only [μ, E, norm_sub_rev (position (Φ s s x))] using
      hvisit s hs' s hs' (position (Φ s s x)) (2 * r) (by positivity)
  let a := C * r ^ (-α)
  let b := a * r ^ (3 : ℕ)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hr3 : r ^ (3 : ℕ) ≤ 1 := by simpa using pow_le_pow_left₀ hr.le hr1 3
  have hba : b ≤ a := mul_le_of_le_one_right ha hr3
  have hp (e : ℝ) : r * r ^ e = r ^ (1 + e) := by rw [Real.rpow_add hr, Real.rpow_one]
  have hform (y : Phase) : varSupGradBound α C r Φ s x y 0 =
      a * E.indicator (fun _ => (1 : ℝ)) y + b := by
    unfold varSupGradBound
    rw [add_zero, add_zero, mul_add]
    change C * r * (r ^ (-1 - α) * E.indicator (fun _ => (1 : ℝ)) y) +
      C * r * r ^ (2 - α) = _
    have ha' : r * r ^ (-1 - α) = r ^ (-α) := by
      rw [hp, show 1 + (-1 - α) = -α by ring]
    have hb' : r * r ^ (2 - α) = r ^ (-α) * r ^ (3 : ℕ) := by
      rw [hp, ← Real.rpow_natCast, ← Real.rpow_add hr]
      push_cast
      congr 1
      ring
    dsimp [a, b]
    rw [mul_assoc C r, ← mul_assoc r, ha', mul_assoc C r, hb']
    ring
  have hm0 : 0 ≤ M * (2 * r) ^ 3 := by positivity
  constructor
  · simp_rw [hform]
    refine (mthree_drift_indicator hm ha hb hm0 hE).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have he : a * (M * (2 * r) ^ 3) + b = C * (8 * M + 1) * r ^ (3 - α) := by
      have hpow : r ^ (-α) * r ^ (3 : ℕ) = r ^ (3 - α) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hr]
        push_cast
        congr 1
        ring
      dsimp [a, b]
      linear_combination (C * (8 * M + 1)) * hpow
    rw [he]
    have hpow := Real.rpow_le_rpow_of_exponent_ge hr hr1 (show 1 + d ≤ 3 - α by linarith)
    exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans (by dsimp [K]; nlinarith [show 0 ≤ C * (8 * M + 1) * r ^ (1 + d) by positivity])
  · have hpoint (y : Phase) : varSupGradBound α C r Φ s x y 0 ^ 2 ≤
        (2 * a) ^ 2 * E.indicator (fun _ => (1 : ℝ)) y + b ^ 2 := by
      rw [hform]
      by_cases hy : y ∈ E
      · rw [indicator_of_mem hy, mul_one, mul_one]
        exact (pow_le_pow_left₀ (add_nonneg ha hb) (by linarith) 2).trans (le_add_of_nonneg_right (sq_nonneg b))
      · simp [indicator_of_notMem hy]
    refine (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hpoint y)).trans ?_
    refine (mthree_drift_indicator hm (sq_nonneg _) (sq_nonneg _) hm0 hE).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hb2 : b ^ 2 ≤ a ^ 2 * r ^ (3 : ℕ) := by
      dsimp [b]
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (pow_nonneg hr.le 3) (sub_nonneg.mpr hr3)]) (sq_nonneg a)
    have hpow : a ^ 2 * r ^ (3 : ℕ) = C ^ 2 * r ^ (3 - 2 * α) := by
      have hsquare : (r ^ (-α)) ^ (2 : ℕ) = r ^ (-2 * α) := by
        rw [← Real.rpow_natCast (r ^ (-α)), ← Real.rpow_mul hr.le]
        push_cast
        congr 1
        ring
      dsimp [a]
      rw [mul_pow, hsquare, ← Real.rpow_natCast r, mul_assoc, ← Real.rpow_add hr]
      push_cast
      congr 2
      ring
    calc
      _ ≤ (32 * M + 1) * (a ^ 2 * r ^ (3 : ℕ)) := by linarith only [hb2, show (2 * a) ^ 2 * (M * (2 * r) ^ 3) = 32 * M * (a ^ 2 * r ^ (3 : ℕ)) by ring]
      _ = (C ^ 2 * (32 * M + 1)) * r ^ (3 - 2 * α) := by rw [hpow]; ring
      _ ≤ (C ^ 2 * (32 * M + 1)) * r ^ (-1 + 2 * d) := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)) (by positivity)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [K]
        have hm2 : 0 ≤ (4 * (8 * M + 1) ^ 2 - (32 * M + 1)) := by nlinarith [sq_nonneg M]
        nlinarith [mul_nonneg (sq_nonneg C) hm2]

theorem mthree_grad_zero_column {α T C : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovFrame α T f Φ) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d : ℝ, d ≤ 2 - α → ∀ r s : ℝ, 0 < r → r ≤ 1 →
      s ∈ Icc (0 : ℝ) T → ∀ y : Phase,
      (∫⁻ x, ENNReal.ofReal (varSupGradBound α C r Φ s x y 0) ∂vlasovMeasure f s) ≤
        ENNReal.ofReal (K * r ^ (1 + d)) ∧
      (∫⁻ x, ENNReal.ofReal (varSupGradBound α C r Φ s x y 0 ^ 2) ∂vlasovMeasure f s) ≤
        ENNReal.ofReal (K ^ 2 * r ^ (-1 + 2 * d)) := by
  obtain ⟨K, hK, hrow⟩ := mthree_grad_zero_row hf hΦ hC
  refine ⟨K, hK, ?_⟩
  intro d hd r s hr hr1 hs y
  simp_rw [fun x : Phase => mthree_grad_bound_symm α C r Φ s x y 0]
  exact hrow d hd r s hr hr1 hs y

end RieszChaos.ProofsB
