module

public import RieszChaos.ProofsB.Cut.TriTailSplit

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory Filter
open scoped ENNReal

/-- Order the three triangle integrands as in the frozen E2 statement. -/
noncomputable def cut_tri_integrand (D : CutTrial) (n N : ℕ) (s : ℝ)
    (i j k : Fin N) (u v : ℝ) (a : Fin 3) (Z : Config N) : ℝ :=
  ![|cut_raw D n N s i j u Z| * |cut_raw D n N s i k v Z| * switchS D.row N (Z j) (Z k),
    |cut_raw D n N s i j u Z| * |cut_raw D n N s i k v Z| * switchS D.row N (Z i) (Z j),
    |cut_raw D n N s i j u Z| * switchS D.row N (Z i) (Z k) * switchS D.row N (Z j) (Z k)] a

noncomputable def cut_tri_factor (r : ScalesRow) (N : ℕ) (a : Fin 3) : ℝ :=
  let R := signRstar r N ^ (1 + (r.d : ℝ))
  ![R ^ 2, R ^ 2, R * signM r N] a

theorem cut_tri_integrand_nonneg (D : CutTrial) (n N : ℕ) (s : ℝ)
    (i j k : Fin N) (u v : ℝ) (a : Fin 3) (Z : Config N) :
    0 ≤ cut_tri_integrand D n N s i j k u v a Z := by
  have hS (b c : Fin N) : 0 ≤ switchS D.row N (Z b) (Z c) := by unfold switchS; split <;> norm_num
  fin_cases a
  · exact mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hS j k)
  · exact mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hS i j)
  · exact mul_nonneg (mul_nonneg (abs_nonneg _) (hS i k)) (hS j k)

theorem cut_tri_factor_nonneg (r : ScalesRow) (N : ℕ) (hN : 1 ≤ N) (a : Fin 3) :
    0 ≤ cut_tri_factor r N a := by
  have hR := (signRstar_pos r hN).le
  have hm := (signm_pos r hN).le
  fin_cases a <;> simp [cut_tri_factor, signM] <;> positivity

/-- The chart and tail bounds use the same scale and retained factors
as the final rows. The measurable set may depend on the chosen loss. -/
def cut_tri_restriction_input (D : CutTrial) : Prop :=
  cut_uniform D (cut_tri_scale D.row) fun n N s B =>
    ∃ G : Set (Config N), MeasurableSet G ∧
    ∀ i j k : Fin N, i ≠ j → k ∈ predictionIndexSet i j →
      ∀ u ∈ Icc (20 * signm D.row N) (signH D.row N),
      ∀ v ∈ Icc (20 * signm D.row N) (signH D.row N), ∀ a : Fin 3,
      let μ := productLaw (D.F N) s N
      let F := fun Z => ENNReal.ofReal (cut_tri_integrand D n N s i j k u v a Z)
      let R := ENNReal.ofReal (B * cut_tri_factor D.row N a)
      (∫⁻ Z in G, F Z ∂μ) ≤ R ∧ (∫⁻ Z in Gᶜ, F Z ∂μ) ≤ R

/-- Close the exact E2 form once both the restricted chart estimate and
the discarded contribution are available. -/
theorem cut_tri_assemble_conditional (h : ∀ D : CutTrial, cut_tri_restriction_input D) : cut_E2 := by
  intro D
  have hD := h D
  unfold cut_tri_restriction_input cut_uniform at hD
  filter_upwards [hD] with n hn
  intro η hη
  obtain ⟨C,hC,hN⟩ := hn η hη
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [hN, eventually_ge_atTop (1 : ℕ)] with N hrow hN
  intro s hs i j k hij hk u hu v hv
  obtain ⟨G,hG,hGbound⟩ := hrow s hs
  have hb := signB_pos D.row hN
  have hm := signm_pos D.row hN
  have hθ := predictionTheta_pos D.row hN hb
  have hrate : 0 ≤ cut_tri_scale D.row N := by
    unfold cut_tri_scale
    exact add_nonneg (add_nonneg (add_nonneg (pow_nonneg (signH_pos D.row hN).le 4)
      (sq_nonneg _)) (div_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hθ.le _)) (sq_nonneg _)))
      (Real.rpow_nonneg (div_nonneg hb.le hm.le) _)
  have hB : 0 ≤ C * (N : ℝ)^η * cut_tri_scale D.row N :=
    mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hrate
  have hrow (a : Fin 3) :
      (∫ Z, cut_tri_integrand D n N s i j k u v a Z ∂productLaw (D.F N) s N) ≤
        2 * C * (N : ℝ)^η * cut_tri_scale D.row N * cut_tri_factor D.row N a := by
    have hF := cut_tri_integrand_nonneg D n N s i j k u v a
    have hK := mul_nonneg hB (cut_tri_factor_nonneg D.row N hN a)
    exact (cut_tri_tail_split _ G hG _ hF hK hK
      (hGbound i j k hij hk u hu v hv a).1 (hGbound i j k hij hk u hu v hv a).2).trans_eq (by ring)
  refine ⟨?_, ?_, ?_⟩
  · simpa [cut_tri_integrand, cut_tri_factor, mul_assoc] using hrow 0
  · simpa [cut_tri_integrand, cut_tri_factor, mul_assoc] using hrow 1
  · simpa [cut_tri_integrand, cut_tri_factor, mul_assoc] using hrow 2

end RieszChaos.ProofsB
