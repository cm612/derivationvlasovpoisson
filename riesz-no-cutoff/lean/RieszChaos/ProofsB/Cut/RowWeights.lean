module

public import RieszChaos.ProofsB.Cut.MovingTaper
public import RieszChaos.ProofsB.Cut.RowIndex

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter

noncomputable def cut_row_taper (D : CutTrial) (N : ℕ) (u : ℝ) : ℝ :=
  1 - u / signH D.row N

noncomputable def cut_row_gate (D : CutTrial) (N : ℕ) (u : ℝ) : ℝ :=
  cut_row_taper D N u * (1 - smoothExtend D.χ (u / (20 * signm D.row N)))

theorem cut_row_taper_cont (D : CutTrial) (N : ℕ) : Continuous (cut_row_taper D N) := by
  unfold cut_row_taper
  fun_prop

theorem cut_row_gate_cont (D : CutTrial) (N : ℕ) : Continuous (cut_row_gate D N) :=
  (cut_row_taper_cont D N).mul (continuous_const.sub ((contDiff_smoothExtend D.hχ).continuous.comp
    (continuous_id.div_const _)))

theorem cut_row_taper_bound (D : CutTrial) {N : ℕ} (hN : 1 ≤ N)
    (u : ℝ) (hu : u ∈ Icc 0 (signH D.row N)) : |cut_row_taper D N u| ≤ 1 := by
  have hh := signH_pos D.row hN
  unfold cut_row_taper
  have h₀ := div_nonneg hu.1 hh.le
  have h₁ := (div_le_one hh).mpr hu.2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem cut_row_gate_eq (D : CutTrial) {N : ℕ} (hN : 1 ≤ N) (u : ℝ) (hu : 0 ≤ u) :
    cut_row_gate D N u = cut_row_taper D N u * cutEta D.χ D.row N u := by
  have := signm_pos D.row hN
  rw [cut_row_gate,smoothExtend_eq_chi_of_nonneg D.hχ (div_nonneg hu (by positivity))]
  rfl

theorem cut_row_gate_bound (D : CutTrial) {N : ℕ} (hN : 1 ≤ N)
    (u : ℝ) (hu : u ∈ Icc 0 (signH D.row N)) : |cut_row_gate D N u| ≤ 1 := by
  rw [cut_row_gate_eq D hN u hu.1,abs_mul]
  have hm := signm_pos D.row hN
  have hp := div_nonneg hu.1 (show 0 ≤ 20 * signm D.row N by positivity)
  have hχ : |cutEta D.χ D.row N u| ≤ 1 := by
    unfold cutEta
    exact abs_le.mpr ⟨by linarith [D.hχ.le_one hp],by linarith [D.hχ.nonneg hp]⟩
  exact (mul_le_of_le_one_right (abs_nonneg _) hχ).trans (cut_row_taper_bound D hN u hu)

noncomputable def cut_row_integral (D : CutTrial) (n N : ℕ) (s : ℝ) (w : ℝ → ℝ)
    (i j : Fin N) (Z : Config N) :=
  ∫ u in Ioc 0 (signH D.row N), w u * cut_raw D n N s i j u Z

theorem cut_row_term_eq (D : CutTrial) (n : ℕ) {N : ℕ} (s : ℝ)
    (w : ℝ → ℝ) (a : CutTreeBlock N) (Z : Config N) :
    cut_row_term D n s w a Z =
      (N:ℝ)⁻¹ * (cut_row_integral D n N s w a.i a.j Z * cut_row_coeff D a Z) := by
  simp only [cut_row_term,cut_row_piece,cut_row_integral,← mul_assoc,integral_mul_const]

end RieszChaos.ProofsB
