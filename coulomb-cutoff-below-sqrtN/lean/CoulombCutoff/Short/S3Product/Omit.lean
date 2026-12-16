module

public import CoulombCutoff.Short.S3Product.OmitSum
public import CoulombCutoff.Short.S3Product.OmitRows

/-!
# Lemma 4 (`lem:omit`): omitting a few labels

Realises Lemma 4 of rev4 (`lem:omit`, printed number 4, L430-461; node A.S3.8; Q8, D8): for
symmetric `H` with `N sup_z ∫ H(z,z') dμ(z') ≲ 1` and `D₀ = N^{1/200}`, with parameter `A` one can
retain a set `𝒢` of all but `O(p)` labels such that, omitting the diagonal,
`max_i ∑_{j∈𝒢} H_ij ≤ D₀` and `max_{i∈𝒢} ∑_j H_ij ≤ D₀`.
Lean form (reading D8 of PLAN §7.2): `0 ≤ H ≤ 2` (the application in §4.2 has `H ≤ 2`); the
hypothesis "`≲ 1`" is `N sup_z ∫ H ≤ C₁ (log N)^{C₁}` (the paper's `≲` convention of §3
allows a power of `log N`, cf. R4.4.7); `𝒢 = omitGood H D₀ Z` is an explicit function of
the configuration (first in a fixed order; A.S3.9), so no choice is involved; the `O(p)` is an
explicit `C p` with `C` depending only on `C₁`. Constants: `∀ C₁, ∃ C, ∀ A ≥ 1, ∃ N₀`, uniform in
`μ` and `H`. The exceptional set is the set where the three conclusions fail.
Differs from the paper: (a) one statement for a single `H`; the paper's application to the pair
`(H, Γ)` (eq:good, R4.4.12) is by applying this twice and intersecting the two retained sets
(`O(2p)` omitted, two exceptional sets); (b) "used only once" is not reflected.

Main declarations: `OmitStatement`, `omit_labels_holds`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Lemma 4 (`lem:omit`; A.S3.8; D8).** -/
def OmitStatement : Prop :=
  ∀ C₁ : ℝ, ∃ C : ℝ, ∀ A : ℝ, 1 ≤ A → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (μ : Measure Phase),
    IsProbabilityMeasure μ → ∀ (H : Phase → Phase → ℝ), Measurable (Function.uncurry H) →
    (∀ z z', H z z' = H z' z) → (∀ z z', 0 ≤ H z z' ∧ H z z' ≤ 2) →
    (∀ z, (N : ℝ) * ∫ z', H z z' ∂μ ≤ C₁ * Real.log N ^ C₁) →
      ParamExceptional A N μ
        {Z | ¬ ((((omitGood H (D0Scale N) Z)ᶜ.card : ℕ) : ℝ) ≤ C * pScale N ∧
          (∀ i, ∑ j ∈ (omitGood H (D0Scale N) Z).erase i, H (Z i) (Z j) ≤ D0Scale N) ∧
          (∀ i ∈ omitGood H (D0Scale N) Z,
            ∑ j ∈ Finset.univ.erase i, H (Z i) (Z j) ≤ D0Scale N))}

/-- Lemma 4 holds (A.S3.8): from A.S3.9-A.S3.13. -/
theorem omit_labels_holds : OmitStatement := by
  intro C₁
  obtain ⟨C', N₂, hC'⟩ := omit_good_card_le
  obtain ⟨N₃, hN₃⟩ := omit_good_rows_le
  refine ⟨|C'|, fun A hA => ?_⟩
  obtain ⟨N₁, hN₁⟩ := omit_failure_prob_le_param (max C₁ 1) A hA
  refine ⟨max (max N₁ N₂) (max N₃ 3), fun N hN μ hμ H hHm hsymm hH hI => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN4 : 3 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hlog1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9; linarith
    have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN4
    linarith
  have hM1 : 1 ≤ max C₁ 1 := le_max_right _ _
  set Λ := max C₁ 1 * Real.log N ^ (max C₁ 1) with hΛ
  have hΛ1 : 1 ≤ Λ := by
    have : 1 ≤ Real.log N ^ (max C₁ 1) := Real.one_le_rpow hlog1 (by linarith)
    rw [hΛ]; nlinarith
  have hI' : ∀ z, (N : ℝ) * ∫ z', H z z' ∂μ ≤ Λ := by
    intro z
    refine (hI z).trans ?_
    rcases le_or_gt 1 C₁ with h | h
    · rw [hΛ, max_eq_left h]
    · rcases le_or_gt C₁ 0 with h0 | h0
      · have : 0 ≤ Real.log N ^ C₁ := Real.rpow_nonneg (by linarith) _
        nlinarith
      · have h2 : Real.log N ^ C₁ ≤ Real.log N ^ (max C₁ 1) :=
          Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left _ _)
        have h3 : 0 ≤ Real.log N ^ C₁ := Real.rpow_nonneg (by linarith) _
        have h4 : 0 ≤ Real.log N ^ (max C₁ 1) := Real.rpow_nonneg (by linarith) _
        rw [hΛ]
        nlinarith [le_max_left C₁ 1]
  have hfail := hN₁ N hN1 μ hμ H hHm hH Λ hΛ1 le_rfl hI'
  refine le_trans (MeasureTheory.measure_mono ?_) hfail
  intro Z hZ
  by_contra hlt
  simp only [Set.mem_ofPred_eq, not_le] at hlt
  apply hZ
  obtain ⟨hr1, hr2⟩ := hN₃ N hN3 H hH Z
  refine ⟨?_, hr1, hr2⟩
  have hcard := hC' N hN2 H hsymm hH Z
  have hp : 0 ≤ pScale N := by unfold pScale; positivity
  have h0 : (0:ℝ) ≤ ((omitGreedy H (D0Scale N) Z).card : ℝ) := by positivity
  calc _ ≤ C' * ((omitGreedy H (D0Scale N) Z).card : ℝ) := hcard
    _ ≤ |C'| * ((omitGreedy H (D0Scale N) Z).card : ℝ) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) h0
    _ ≤ |C'| * pScale N := mul_le_mul_of_nonneg_left hlt.le (abs_nonneg _)

end CoulombCutoff
