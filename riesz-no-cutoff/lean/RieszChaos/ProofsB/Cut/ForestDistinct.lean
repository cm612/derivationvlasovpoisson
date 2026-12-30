module

public import RieszChaos.ProofsB.Cut.ForestPairFull
public import RieszChaos.ProofsB.Cut.TrpForestInputs

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Filter Set
open scoped ENNReal

def cut_forest_distinct_at (D : CutTrial) : Prop :=
  cut_uniform D (fun _ => 1) fun n N s K =>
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

set_option maxHeartbeats 700000 in
theorem cut_forest_distinct (D : CutTrial) (hD : cut_forest_ordinary D) :
    cut_forest_distinct_at D := by
  obtain ⟨hf,_⟩ := cut_forest_base hD
  unfold cut_forest_distinct_at cut_uniform
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  intro η hη
  obtain ⟨δ,hδ,_,A,hA,H⟩ := cut_forest_marked D hD (η := η/4) (by positivity)
  obtain ⟨B,hB,HB⟩ := cut_forest_second_tail D hD hδ (cut_forest_pair_power D.row 2)
  obtain ⟨C,hC,HC⟩ := cut_forest_second_tail D hD hδ (cut_forest_pair_power D.row 1)
  let K := max ((cut_forest_coeff A 4).toReal + (B+B)) ((cut_forest_coeff A 3).toReal + (C+C))
  refine ⟨K,le_trans (by positivity) (le_max_left _ _),?_⟩
  filter_upwards [H 4,H 3,HB,HC,eventually_ge_atTop (1:ℕ)] with N H4 H3 hB' hC' hN
  intro s hs a b hd u hu v hv μ P S R
  have hu' : u ∈ Icc 0 (signH D.row N) :=
    ⟨(mul_nonneg (by norm_num) (signm_pos _ hN).le).trans hu.1,hu.2⟩
  have hv' : v ∈ Icc 0 (signH D.row N) :=
    ⟨(mul_nonneg (by norm_num) (signm_pos _ hN).le).trans hv.1,hv.2⟩
  let G := cut_tri_good_marks D s N δ
  have hg := cut_tri_good_marks_measurable D hf s hs N δ
  let x := cut_raw D n N s a.i a.j u
  let y := cut_raw D n N s b.i b.j v
  have hx := cut_visit_fixed_meas D n N hN s u a.i a.j
  have hS (c : CutTripleIndex N) (Z : Config N) : 0 ≤ S c Z ∧ S c Z ≤ 1 :=
    cut_triple_switch_le_one D.row N _ _
  have hP (Z : Config N) : 0 ≤ P Z := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hR : R = K * (N:ℝ)^η * signRstar D.row N ^ (2 + 2 * (D.row.d:ℝ)) := by
    simp only [R,mul_one]
  rw [hR]
  constructor
  · intro hc
    have H5 := cut_triple_five_marked (H4 s hs n hn (Fin 4)) a b hc u v hu' hv'
    refine cut_forest_pair_full μ G hg x y (fun Z => P Z * S a Z * S b Z) hx ?_
      D.row hN hA 2 4 le_rfl hη u hB (le_max_left _ _)
      (hB' s hs n hn a.i a.j a.hij u hu') (hB' s hs n hn b.i b.j b.hij v hv') ?_
    · intro Z
      have ha := mul_nonneg (hP Z) (hS a Z).1
      exact ⟨mul_nonneg ha (hS b Z).1,(mul_le_of_le_one_right ha (hS b Z).2).trans
        (mul_le_of_le_one_right (hP Z) (hS a Z).2)⟩
    · refine le_trans (lintegral_mono fun Z => le_of_eq ?_) H5
      rw [ENNReal.ofReal_mul (mul_nonneg (hP Z) (hS a Z).1),ENNReal.ofReal_mul (hP Z)]
      unfold P
      rw [ENNReal.ofReal_mul (abs_nonneg _)]
      rfl
  intro hc
  have H4' := cut_triple_four_marked (H3 s hs n hn (Fin 3)) a b hc hd u v hu' hv'
  have aux (c : CutTripleIndex N)
      (h : (∫⁻ Z in G, ENNReal.ofReal |x Z| * ENNReal.ofReal |y Z| * ENNReal.ofReal (S c Z) ∂μ)
        ≤ cut_triple_marked_coeff A N (η/4) 3 * (cut_forest_rate D.row N (some u))^2 *
        cut_forest_rate D.row N none) :
      (∫ Z, P Z * S c Z ∂μ) ≤ K * (N:ℝ)^η * signRstar D.row N ^ (2 + 2 * (D.row.d:ℝ)) *
          signM D.row N := by
    rw [← pow_one (signM D.row N)]
    refine cut_forest_pair_full μ G hg x y (fun Z => P Z * S c Z) hx
      (fun Z => ⟨mul_nonneg (hP Z) (hS c Z).1,mul_le_of_le_one_right (hP Z) (hS c Z).2⟩)
      D.row hN hA 1 3 (by decide) hη u hC (le_max_right _ _)
      (hC' s hs n hn a.i a.j a.hij u hu') (hC' s hs n hn b.i b.j b.hij v hv') ?_
    rw [pow_one]
    refine le_trans (lintegral_mono fun Z => le_of_eq ?_) h
    rw [ENNReal.ofReal_mul (hP Z)]
    unfold P
    rw [ENNReal.ofReal_mul (abs_nonneg _)]
  exact Or.imp (aux a) (aux b) H4'

end RieszChaos.ProofsB
