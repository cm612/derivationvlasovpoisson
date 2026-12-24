module
public import RepulsiveChaos.Likelihood.Outer.NearProof

/-! A08: splitting the triple correction into the A06 and A07 pieces. -/

@[expose] public section
namespace RepulsiveChaos
open CoulombCutoff MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal NNReal

theorem outer_triple_split_bound {N : ℕ} (g D : Fin N → Fin N → Pos)
    (r : Fin N → Fin N → ℝ) (y : ℝ) :
    |∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
        ∑ k ∈ Finset.univ.filter (fun k => k ≠ i), inner ℝ (g i j) (D i k)| ≤
      |∑ i, inner ℝ (∑ j ∈ Finset.univ.filter (fun j => j ≠ i), g i j)
        (∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ r i k ≤ y), D i k)| +
      (∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ y < r i j), |inner ℝ (g i j) (D i j)|) +
      |∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
        ∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j ∧ y < r i k),
            inner ℝ (g i j) (D i k)| := by
  classical
  let F := fun i : Fin N => Finset.univ.filter (fun j => j ≠ i)
  let C := fun i : Fin N => Finset.univ.filter (fun k => k ≠ i ∧ r i k ≤ y)
  let W := fun i : Fin N => Finset.univ.filter (fun k => k ≠ i ∧ y < r i k)
  let U := fun i j : Fin N => Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j ∧ y < r i k)
  let h := fun i j k => inner ℝ (g i j) (D i k)
  let A := ∑ i, inner ℝ (∑ j ∈ F i, g i j) (∑ k ∈ C i,D i k)
  let B := ∑ i,∑ j ∈ W i,h i j j
  let V := ∑ i,∑ j ∈ F i,∑ k ∈ U i j,h i j k
  have hsplit (i j : Fin N) : (∑ k ∈ F i,h i j k) =
      (∑ k ∈ C i,h i j k)+(∑ k ∈ W i,h i j k) := by
    have he : (C i).disjUnion (W i) (by
      apply Finset.disjoint_left.mpr
      intro k hk hw
      have h1 := (Finset.mem_filter.mp hk).2.2
      have h2 := (Finset.mem_filter.mp hw).2.2
      exact (not_lt_of_ge h1) h2) = F i := by
        ext k; simp [C,W,F]
        constructor
        · intro h; rcases h with h|h <;> exact h.1
        · intro h; rcases le_or_gt (r i k) y with hr|hr
          · exact Or.inl ⟨h,hr⟩
          · exact Or.inr ⟨h,hr⟩
    rw [← he,Finset.sum_disjUnion]
  have hrep (i j : Fin N) (hj : j ∈ F i) :
      (∑ k ∈ W i,h i j k) = (if j ∈ W i then h i j j else 0)+∑ k ∈ U i j,h i j k := by
    have he : U i j = (W i).erase j := by ext k; simp [U,W,and_comm,and_left_comm]
    rw [he]
    by_cases hh : j ∈ W i
    · rw [if_pos hh,add_comm,Finset.sum_erase_add _ _ hh]
    · rw [if_neg hh,zero_add,Finset.erase_eq_of_notMem hh]
  have hclose (i : Fin N) : (∑ j ∈ F i, ∑ k ∈ C i,h i j k) =
      inner ℝ (∑ j ∈ F i,g i j) (∑ k ∈ C i,D i k) := by
    unfold h
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro j _
    rw [inner_sum]
  have hrepeat (i : Fin N) :
      (∑ j ∈ F i, if j ∈ W i then h i j j else 0) = ∑ j ∈ W i,h i j j := by
    rw [← Finset.sum_filter]
    have he : (F i).filter (fun j => j ∈ W i) = W i := by ext j; simp [F,W]
    rw [he]
  have he : (∑ i,∑ j ∈ F i,∑ k ∈ F i,h i j k) = A+B+V := by
    simp_rw [hsplit,Finset.sum_add_distrib,hclose]
    have hw (i : Fin N) : (∑ j ∈ F i,∑ k ∈ W i,h i j k) =
        (∑ j ∈ W i,h i j j)+∑ j ∈ F i,∑ k ∈ U i j,h i j k := by
      calc
        _ = ∑ j ∈ F i, ((if j ∈ W i then h i j j else 0)+∑ k ∈ U i j,h i j k) :=
          Finset.sum_congr rfl (fun j hj => hrep i j hj)
        _ = _ := by rw [Finset.sum_add_distrib,hrepeat]
    simp_rw [hw,Finset.sum_add_distrib]
    dsimp [A,B,V]
    ring
  change |∑ i,∑ j ∈ F i,∑ k ∈ F i,h i j k| ≤ |A|+(∑ i,∑ j ∈ W i,|h i j j|)+|V|
  rw [he]
  have hb : |B| ≤ ∑ i,∑ j ∈ W i,|h i j j| := by
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl hb)) le_rfl)

end RepulsiveChaos
