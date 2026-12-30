module

public import RieszChaos.ProofsB.Cut.TrpForestReindex

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable def cut_triple_marked_coeff (A : ℝ≥0∞) (N : ℕ) (η : ℝ) (m : ℕ) : ℝ≥0∞ :=
  ((2 * 4^m : ℝ≥0∞) ^ Module.finrank ℝ (Fin m → Pos)) * (A * ENNReal.ofReal ((N:ℝ)^η))^m

set_option maxHeartbeats 500000 in
theorem cut_triple_five_marked {D : CutTrial} {n N : ℕ} {s η δ : ℝ} {A : ℝ≥0∞}
    (H : cut_forest_at D n N s δ η A 4 (Fin 4))
    (a b : CutTripleIndex N) (hc : cut_six_count (a,b) = 5)
    (u v : ℝ) (hu : u ∈ Icc 0 (signH D.row N)) (hv : v ∈ Icc 0 (signH D.row N)) :
    let L := fun (c : CutTripleIndex N) t => cut_forest_actual D n N s c.i c.j (some t)
    let S := fun (c : CutTripleIndex N) => cut_forest_actual D n N s c.i c.k none
    ∫⁻ Z in cut_tri_good_marks D s N δ, L a u Z * L b v Z * S a Z * S b Z
      ∂productLaw (D.F N) s N ≤ cut_triple_marked_coeff A N η 4 *
        (cut_forest_rate D.row N (some u))^2 * (cut_forest_rate D.row N none)^2 := by
  intro L S
  obtain ⟨T,e,he,h0,h1,h2,h3⟩ := cut_triple_five_forest a b hc
  let i : Fin 4 → Fin N := ![a.i,b.i,a.i,b.i]
  let j : Fin 4 → Fin N := ![a.j,b.j,a.k,b.k]
  let W : Fin 4 → Option ℝ := ![some u,some v,none,none]
  have hedge (k : Fin 4) : cut_triple_edge T (e k) (i k) (j k) := by
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hW (k : Fin 4) (t : ℝ) (hk : W k = some t) : t ∈ Icc 0 (signH D.row N) := by
    fin_cases k
    · exact (Option.some.inj hk) ▸ hu
    · exact (Option.some.inj hk) ▸ hv
    · cases hk
    · cases hk
  have H' := cut_triple_forest_reindex H T e he i j hedge W hW
  have hL (Z : Config N) : (∏ k, cut_forest_actual D n N s (i k) (j k) (W k) Z) =
      L a u Z * L b v Z * S a Z * S b Z := by
    simp [Fin.prod_univ_four, i,j,W,L,S]
    <;> ac_rfl
  simp_rw [hL] at H'
  refine H'.trans_eq ?_
  simp [cut_triple_marked_coeff,Fin.prod_univ_four,W,cut_forest_rate]
  ring

set_option maxHeartbeats 500000 in
private theorem cut_triple_four_marked_side {D : CutTrial} {n N : ℕ} {s η δ : ℝ} {A : ℝ≥0∞}
    (H : cut_forest_at D n N s δ η A 3 (Fin 3))
    (a b : CutTripleIndex N) (T : CutForest (N := N) (Fin 3) 3)
    (h0 : cut_triple_edge T 0 a.i a.j) (h1 : cut_triple_edge T 1 a.i a.k)
    (h2 : cut_triple_edge T 2 b.i b.j)
    (u v : ℝ) (hu : u ∈ Icc 0 (signH D.row N)) (hv : v ∈ Icc 0 (signH D.row N)) :
    ∫⁻ Z in cut_tri_good_marks D s N δ, cut_forest_actual D n N s a.i a.j (some u) Z *
      cut_forest_actual D n N s b.i b.j (some v) Z * cut_forest_actual D n N s a.i a.k none Z
      ∂productLaw (D.F N) s N ≤ cut_triple_marked_coeff A N η 3 *
        (cut_forest_rate D.row N (some u))^2 * cut_forest_rate D.row N none := by
  let i : Fin 3 → Fin N := ![a.i,a.i,b.i]
  let j : Fin 3 → Fin N := ![a.j,a.k,b.j]
  let W : Fin 3 → Option ℝ := ![some u,none,some v]
  have hedge (k : Fin 3) : cut_triple_edge T k (i k) (j k) := by
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
  have hW (k : Fin 3) (t : ℝ) (hk : W k = some t) : t ∈ Icc 0 (signH D.row N) := by
    fin_cases k
    · exact (Option.some.inj hk) ▸ hu
    · cases hk
    · exact (Option.some.inj hk) ▸ hv
  have H' := cut_triple_forest_reindex H T id Function.injective_id i j hedge W hW
  have hL (Z : Config N) : (∏ k, cut_forest_actual D n N s (i k) (j k) (W k) Z) =
      cut_forest_actual D n N s a.i a.j (some u) Z * cut_forest_actual D n N s b.i b.j (some v) Z *
        cut_forest_actual D n N s a.i a.k none Z := by
    simp [Fin.prod_univ_three,i,j,W]
    <;> ac_rfl
  simp_rw [hL] at H'
  refine H'.trans_eq ?_
  simp [cut_triple_marked_coeff,Fin.prod_univ_three,W,cut_forest_rate]
  ring

theorem cut_triple_four_marked {D : CutTrial} {n N : ℕ} {s η δ : ℝ} {A : ℝ≥0∞}
    (H : cut_forest_at D n N s δ η A 3 (Fin 3))
    (a b : CutTripleIndex N) (hc : cut_six_count (a,b) = 4)
    (hd : ¬ cut_triple_same_prediction a b)
    (u v : ℝ) (hu : u ∈ Icc 0 (signH D.row N)) (hv : v ∈ Icc 0 (signH D.row N)) :
    let L := fun (c : CutTripleIndex N) t => cut_forest_actual D n N s c.i c.j (some t)
    let S := fun (c : CutTripleIndex N) => cut_forest_actual D n N s c.i c.k none
    let C := cut_triple_marked_coeff A N η 3 *
        (cut_forest_rate D.row N (some u))^2 * cut_forest_rate D.row N none
    (∫⁻ Z in cut_tri_good_marks D s N δ, L a u Z * L b v Z * S a Z
      ∂productLaw (D.F N) s N) ≤ C ∨
    (∫⁻ Z in cut_tri_good_marks D s N δ, L a u Z * L b v Z * S b Z
      ∂productLaw (D.F N) s N) ≤ C := by
  intro L S C
  rcases cut_triple_four_forest a b hd hc with ⟨T,h0,h2,h1⟩ | ⟨T,h2,h0,h1⟩
  · exact Or.inl (cut_triple_four_marked_side H a b T h0 h1 h2 u v hu hv)
  · right
    have h := cut_triple_four_marked_side H b a T h0 h1 h2 v u hv hu
    change (∫⁻ Z in cut_tri_good_marks D s N δ, L b v Z * L a u Z * S b Z
      ∂productLaw (D.F N) s N) ≤ C at h
    simpa only [mul_comm (L b v _) (L a u _)] using h

end RieszChaos.ProofsB
