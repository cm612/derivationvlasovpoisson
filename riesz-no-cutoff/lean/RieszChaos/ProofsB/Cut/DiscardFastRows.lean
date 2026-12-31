module

public import RieszChaos.ProofsB.Cut.DiscardOrdinary
public import RieszChaos.ProofsB.Cut.DiscardRow

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal

theorem cut_discard_spatial_row {f : ℝ → Phase → ℝ} {s : ℝ}
    (hf : Measurable (f s)) {W U : Pos → ℝ≥0∞} (hW : Measurable W) (hU : Measurable U)
    (hd : ∀ z, ENNReal.ofReal (f s z) ≤ W (velocity z)) {M : ℝ≥0∞}
    {H : Phase → ℝ≥0∞} (z : Phase)
    (hH : ∀ w, H w ≤ M * U (position z - position w)) :
    (∫⁻ w, H w ∂vlasovMeasure f s) ≤
      M * ((∫⁻ x : Pos, U x) * ∫⁻ v : Pos, W v) := calc
  _ ≤ ∫⁻ w, M * U (position z - position w) ∂vlasovMeasure f s := lintegral_mono hH
  _ = M * ∫⁻ w, U (position z - position w) ∂vlasovMeasure f s :=
    lintegral_const_mul _ (hU.comp (measurable_const.sub measurable_fst))
  _ ≤ _ := by
    refine mul_le_mul' le_rfl ?_
    have h := cut_discard_row_lintegral hf hW hU (V := fun _ => 1)
      measurable_const hd z
    simpa only [mul_one] using h

theorem cut_discard_row_abs_integrable {μ : Measure Phase} {K : Phase → ℝ}
    (hK : Measurable K) {B : ℝ} (hB : 0 ≤ B)
    (h : (∫⁻ w, ENNReal.ofReal |K w| ∂μ) ≤ ENNReal.ofReal B) :
    Integrable K μ ∧ (∫ w, |K w| ∂μ) ≤ B := by
  have hi : Integrable K μ := by
    refine ⟨hK.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp only [Real.eNorm_eq_ofReal_abs]
    exact h.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi,(ENNReal.ofReal_le_ofReal_iff hB).1 ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hi.abs (ae_of_all _ fun _ => abs_nonneg _)]

theorem cut_discard_bounded_row (D : CutTrial) (N : ℕ) (s : ℝ) (hN : 1 ≤ N)
    (hs : s ∈ Icc 0 D.T) {W : Pos → ℝ≥0∞} (hW : Measurable W)
    (hd : ∀ z, ENNReal.ofReal (D.F N s z) ≤ W (velocity z))
    {R M C : ℝ} (hR : 0 < R) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hWint : (∫⁻ v : Pos, W v) ≤ ENNReal.ofReal C)
    {P : Phase → Phase → ℝ}
    (hP : ∀ z w, ENNReal.ofReal |P z w| ≤
      ENNReal.ofReal M * cut_tree_radial R D.row.d (position z - position w)) (z : Phase) :
    let d := (D.row.d : ℝ)
    (∫⁻ w, ENNReal.ofReal |P z w| ∂vlasovMeasure (D.F N) s) ≤
      ENNReal.ofReal ((M * (4 * Real.pi * (2:ℝ)^(1+d) / (1+d)) * C) * R^(1+d)) := by
  intro d
  have hd₀ : 0 ≤ d := by
    dsimp [d]
    rcases D.hrow with h | h <;> norm_num [h, scalesRowSubcritical, scalesRowCoulomb]
  refine (cut_discard_spatial_row (D.meas N hN s (profileTimeInterval_subset hs)) hW
    (cut_discard_radial_meas R d) hd z (hP z)).trans ?_
  rw [cut_tree_radial_integral hR hd₀]
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hWint)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hM]
  congr 1
  ring

end RieszChaos.ProofsB
