module

public import RepulsiveChaos.Restart.Shell.Taylor.GradBound
public import RepulsiveChaos.Restart.Variation.Assembly.Measurable
public import RepulsiveChaos.Restart.Variation.ImpulseMeas
public import RepulsiveChaos.Step.Geometry

@[expose] public section
namespace RepulsiveChaos.VariationAssembly
open MeasureTheory Set
open scoped ENNReal

/-- (VB1) The operator norm of the shell gradient is bounded by the visit weight:
`‖g z z'‖ ≤ B (U/ell) I z z'` for `ball ≥ 8`, from `shell_gradient_bound` (ST9) by
`ContinuousLinearMap.opNorm_le_bound`. -/
theorem gradient_visit_bound (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh)
    (ball : ℝ) (hball : 8 ≤ ball) :
    ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      ∀ z z' : Phase, ‖shellGradient δ N late sh f φ t z z'‖ ≤
        B*(shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ t z z' := by
  obtain ⟨B, hB, N₁, hG⟩ := shell_gradient_bound δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh ball hball
  obtain ⟨Bv, hBv, N₂, hV⟩ := shell_visit_and_primitive_bound δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ'
    hCsh ball (by linarith)
  obtain ⟨Ne, hNe⟩ := shell_ell_range δ σ Csh hδ hδ'
  refine ⟨B, hB, max N₁ (max N₂ Ne), ?_⟩
  intro N f φ t late sh hN hS z z'
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN2' : N₂ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNe' : Ne ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hG' := hG N f φ t late sh hN1 hS
  have hI := (hV N f φ t late sh hN2' hS z z').1
  obtain ⟨hellLo, -, -⟩ := hNe N hNe' late sh hS.valid
  have hNpos : (0:ℝ) < N := by exact_mod_cast (by have := hS.two_le; omega : 0 < N)
  have hell : 0 < shellEll δ N late sh.r :=
    (Real.rpow_pos_of_pos hNpos _).trans_le hellLo
  have hU : 0 ≤ shellU δ N sh.r := by
    unfold shellU charge
    exact div_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)) hS.valid.1.le) (sq_nonneg _)
  have hM : 0 ≤ B*(shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ t z z' :=
    mul_nonneg (mul_nonneg hB.le (div_nonneg hU hell.le)) hI
  refine ContinuousLinearMap.opNorm_le_bound _ hM (fun e => ?_)
  rw [Real.norm_eq_abs]
  calc |shellGradient δ N late sh f φ t z z' e|
      ≤ B*shellU δ N sh.r*(‖e‖/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ t z z' :=
        hG' z z' e
    _ = B*(shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ t z z' * ‖e‖ := by
        ring

/-- (VB9) `stepLength tuning N ≤ spacingD N` for a valid tuning (`c₀, c₁ ≤ 1`). -/
theorem stepLength_le_spacingD (tuning : StepTuning) (ht : tuning.Valid) (N : ℕ) (hN : 1 ≤ N) :
    stepLength tuning N ≤ spacingD N := by
  have hD : 0 ≤ spacingD N := (spacingD_pos (by omega : 0 < N)).le
  have h1 : tuning.c₀ * spacingD N ≤ spacingD N := mul_le_of_le_one_left hD ht.2.1
  have h2 : tuning.c₁ * (tuning.c₀ * spacingD N) ≤ tuning.c₀ * spacingD N :=
    mul_le_of_le_one_left (mul_nonneg ht.1.le hD) ht.2.2.2.1
  unfold stepLength stepSide
  linarith

/-- (VB10) The clipped impulse is at most `ell + 2 bound` in norm. -/
theorem clip_norm_le_cap (ell bound : ℝ) (hell : 0 ≤ ell) (hb : 0 ≤ bound) (A : Phase) :
    ‖clipImpulse ell bound A‖ ≤ ell+2*bound :=
  clip_norm_le_ell ell bound hell hb A

end RepulsiveChaos.VariationAssembly
