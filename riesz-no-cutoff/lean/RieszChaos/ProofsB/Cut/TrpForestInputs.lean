module

public import RieszChaos.ProofsB.Cut.TrpRepeated

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter

/-- The local repeated seed square, with one attached switch for three labels
and two attached switches for four labels. -/
def cut_triple_repeated_forest : Prop :=
  ∀ D : CutTrial, cut_uniform D (fun _ => 1) fun n N s K =>
    ∀ a b : CutTripleIndex N, cut_triple_same_prediction a b →
    let j := cut_six_count (a,b)
    (j = 3 ∨ j = 4) →
    let μ := productLaw (D.F N) s N
    let S := fun (c : CutTripleIndex N) (Z : Config N) => switchS D.row N (Z c.i) (Z c.k)
    (∫ Z, (cut_triple_abs_visit D n N s a.i a.j Z)^2 * S a Z * S b Z ∂μ) ≤
      K * signH D.row N * signRstar D.row N ^ (2 * (D.row.d : ℝ)) *
        signM D.row N ^ (j-2)

/-- At distinct predictions the chart keeps both raw factors. It retains two
switches at five labels and a single switch completing the tree at four. -/
def cut_triple_distinct_forest : Prop :=
  ∀ D : CutTrial, cut_uniform D (fun _ => 1) fun n N s K =>
    ∀ a b : CutTripleIndex N, ¬cut_triple_same_prediction a b →
    ∀ u ∈ Icc (20 * signm D.row N) (signH D.row N),
    ∀ v ∈ Icc (20 * signm D.row N) (signH D.row N),
    let μ := productLaw (D.F N) s N
    let P := fun Z => |cut_raw D n N s a.i a.j u Z| * |cut_raw D n N s b.i b.j v Z|
    let S := fun (c : CutTripleIndex N) (Z : Config N) => switchS D.row N (Z c.i) (Z c.k)
    let B := K * signRstar D.row N ^ (2 + 2 * (D.row.d : ℝ))
    (cut_six_count (a,b) = 5 →
      (∫ Z, P Z * S a Z * S b Z ∂μ) ≤ B * signM D.row N ^ 2) ∧
    (cut_six_count (a,b) = 4 →
      (∫ Z, P Z * S a Z ∂μ) ≤ B * signM D.row N ∨
        (∫ Z, P Z * S b Z ∂μ) ≤ B * signM D.row N)

/-- A joint bound with both retained switches controls the signed triple product. -/
theorem cut_triple_keep_switches (D : CutTrial) (n N : ℕ) (hN : 1 ≤ N) (s : ℝ)
    (a b : CutTripleIndex N) (Θ : Phase → Phase → ℝ) (u v : ℝ)
    (hΘ : ∀ z w, |Θ z w| ≤ switchS D.row N z w)
    (hi : Integrable (fun Z => |cut_raw D n N s a.i a.j u Z| * |cut_raw D n N s b.i b.j v Z|)
      (productLaw (D.F N) s N)) :
    |∫ Z, cut_triple_value D n N s Θ a u Z * cut_triple_value D n N s Θ b v Z
      ∂productLaw (D.F N) s N| ≤
    ∫ Z, |cut_raw D n N s a.i a.j u Z| * |cut_raw D n N s b.i b.j v Z| *
      switchS D.row N (Z a.i) (Z a.k) * switchS D.row N (Z b.i) (Z b.k) ∂productLaw (D.F N) s N := by
  let μ := productLaw (D.F N) s N
  let P := fun Z => |cut_raw D n N s a.i a.j u Z| * |cut_raw D n N s b.i b.j v Z|
  let S := fun (c : CutTripleIndex N) (Z : Config N) => switchS D.row N (Z c.i) (Z c.k)
  have hm (c : CutTripleIndex N) : Measurable (S c) := by
    have hp : Measurable (fun Z : Config N => (Z c.i,Z c.k)) :=
      (measurable_pi_apply c.i).prodMk (measurable_pi_apply c.k)
    simpa only [S, Function.comp_def] using (measurable_switchS D.row hN).comp hp
  have hP Z : 0 ≤ P Z := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hS (c : CutTripleIndex N) (Z : Config N) : 0 ≤ S c Z ∧ S c Z ≤ 1 :=
    cut_triple_switch_le_one D.row N _ _
  have hy : Integrable (fun Z => P Z * S a Z * S b Z) μ := by
    refine hi.mono' ((hi.aestronglyMeasurable.mul (hm a).aestronglyMeasurable).mul
      (hm b).aestronglyMeasurable) (Eventually.of_forall fun Z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hP Z) (hS a Z).1) (hS b Z).1)]
    exact (mul_le_of_le_one_right (mul_nonneg (hP Z) (hS a Z).1) (hS b Z).2).trans
      (mul_le_of_le_one_right (hP Z) (hS a Z).2)
  refine (abs_integral_le_integral_abs (f := fun Z =>
    cut_triple_value D n N s Θ a u Z * cut_triple_value D n N s Θ b v Z)).trans ?_
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hy
  filter_upwards with Z
  simp only [cut_triple_value, abs_mul]
  calc
    _ = P Z * |Θ (Z a.i) (Z a.k)| * |Θ (Z b.i) (Z b.k)| := by unfold P; ring
    _ ≤ P Z * S a Z * S b Z :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hΘ _ _) (hP Z)) (hΘ _ _) (abs_nonneg _)
        (mul_nonneg (hP Z) (hS a Z).1)

end RieszChaos.ProofsB
