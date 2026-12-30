module

public import RieszChaos.ProofsB.Cut.PairRepeat
public import RieszChaos.ProofsB.Cut.RepPolyTail

@[expose] public section

namespace RieszChaos.ProofsB

open Set Filter MeasureTheory
open scoped ENNReal

/-- A time weight bounded by one preserves the unsigned impulse envelope. -/
theorem cut_tree_pair_term_le (D : CutTrial) (n N : ℕ) (s : ℝ) (hN : 1 ≤ N)
    (hs : s ∈ Icc 0 D.T) (w : ℝ → ℝ) (hw : ∀ t, |w t| ≤ 1)
    (i j : Fin N) (hij : i ≠ j) (Z : Config N) :
    |cut_pair_term D n N s w i j Z| ≤
      ∫ u in (0:ℝ)..signH D.row N, |cut_raw D n N s i j u Z| := by
  have hh := (signH_pos D.row hN).le
  have hc := (cut_triple_raw_continuousOn D n N hN s hs i j hij Z
    (cut_triple_symbol_continuous D N hN)).abs
  have hi : IntervalIntegrable (fun t => |cut_raw D n N s i j t Z|) volume 0 (signH D.row N) :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hh] using hc)
  rw [cut_pair_term, intervalIntegral.integral_of_le hh, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    (S11.integral_le_of_pointwise_le (fun t => ?_) (fun t => abs_nonneg _) hi.1)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hw _)

/-- Fourth moments of the two unsigned impulses control their product
on a rare event. -/
theorem cut_tree_poly_pair_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {E : Set Ω} (hE : MeasurableSet E)
    {p q P Q : Ω → ℝ} (hp : ∀ x, |p x| ≤ P x) (hq : ∀ x, |q x| ≤ Q x)
    (hP : MemLp (fun x => P x ^ 2) (ENNReal.ofReal 2) μ)
    (hQ : MemLp (fun x => Q x ^ 2) (ENNReal.ofReal 2) μ)
    {R C e c : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hp4 : (∫ x, P x ^ 4 ∂μ) ≤ C * R ^ e)
    (hq4 : (∫ x, Q x ^ 4 ∂μ) ≤ C * R ^ e)
    (htail : μ.real E ≤ R ^ (-(e + 2*c))) :
    |∫ x in E, p x * q x ∂μ| ≤ 2 * C ^ (1/2:ℝ) * R ^ (-c) := by
  have hiP := (hP.integrable (by norm_num)).integrableOn (s := E)
  have hiQ := (hQ.integrable (by norm_num)).integrableOn (s := E)
  have hle (x : Ω) : ‖p x * q x‖ ≤ P x ^ 2 + Q x ^ 2 := by
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul (hp x) (hq x) (abs_nonneg _) ((abs_nonneg _).trans (hp x))).trans ?_
    nlinarith [sq_nonneg (P x - Q x),sq_nonneg (P x),sq_nonneg (Q x)]
  calc
    _ ≤ ∫ x in E, ‖p x * q x‖ ∂μ := by rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ (∫ x in E, P x ^ 2 ∂μ) + ∫ x in E, Q x ^ 2 ∂μ := by
      rw [← integral_add hiP hiQ]
      exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hiP.add hiQ) (ae_of_all _ hle)
    _ ≤ C ^ (1/2:ℝ) * R ^ (-c) + C ^ (1/2:ℝ) * R ^ (-c) :=
      add_le_add (cut_repeat_poly_tail hE hP hR hC hp4 htail) (cut_repeat_poly_tail hE hQ hR hC hq4 htail)
    _ = _ := by ring

end RieszChaos.ProofsB
