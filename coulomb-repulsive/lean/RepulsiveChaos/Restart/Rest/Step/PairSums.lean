module
public import RepulsiveChaos.Restart.Pure.Pairs

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical

noncomputable def offdiagSum {N : ℕ} (S : Finset (Fin N)) (F : Fin N → Fin N → ℝ) : ℝ :=
  ∑ i∈S,∑ j∈S.filter (fun j=>j≠i),F i j

theorem offdiagSum_indicator {N : ℕ} (S : Finset (Fin N)) (F : Fin N → Fin N → ℝ) :
    offdiagSum S F=∑ i,∑ j,if i∈S ∧ j∈S ∧ j≠i then F i j else 0 := by
  unfold offdiagSum
  rw [sum_finset_eq_indicator]
  refine Finset.sum_congr rfl fun i _=>?_
  by_cases hi : i∈S
  · rw [if_pos hi,sum_finset_eq_indicator]
    refine Finset.sum_congr rfl fun j _=>?_
    simp [hi]
  · simp [hi]

theorem offdiagSum_swap {N : ℕ} (S : Finset (Fin N)) (F : Fin N → Fin N → ℝ) :
    offdiagSum S (fun i j=>F j i)=offdiagSum S F := by
  rw [offdiagSum_indicator,offdiagSum_indicator,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
  by_cases hi : i∈S <;> by_cases hj : j∈S <;> by_cases he : j=i <;> simp [hi,hj,he,Ne.symm]

theorem offdiagSum_add {N : ℕ} (S : Finset (Fin N)) (F G : Fin N → Fin N → ℝ) :
    offdiagSum S (fun i j=>F i j+G i j)=offdiagSum S F+offdiagSum S G := by
  simp [offdiagSum,Finset.sum_add_distrib]

theorem offdiagSum_sub {N : ℕ} (S : Finset (Fin N)) (F G : Fin N → Fin N → ℝ) :
    offdiagSum S (fun i j=>F i j-G i j)=offdiagSum S F-offdiagSum S G := by
  simp [offdiagSum,Finset.sum_sub_distrib]

/-- The unordered pair sum equals half the directed sum, with no diagonal
condition needed since both sums expressly omit the diagonal. -/
theorem offdiagSum_twice_pairSum {N : ℕ} (S : Finset (Fin N)) (P : Phase→Phase→ℝ) (Z : Config N)
    (hsym : ∀ i j, P (Z i) (Z j)=P (Z j) (Z i)) :
    offdiagSum S (fun i j=>P (Z i) (Z j))=2*pairSum S P Z := by
  have hpair : pairSum S P Z=∑ i,∑ j,if i∈S ∧ j∈S ∧ i < j then P (Z i) (Z j) else 0 := by
    unfold pairSum
    rw [sum_finset_eq_indicator]
    refine Finset.sum_congr rfl fun i _=>?_
    by_cases hi : i∈S
    · rw [if_pos hi,sum_finset_eq_indicator]
      refine Finset.sum_congr rfl fun j _=>?_
      simp [hi]
    · simp [hi]
  have hrev : (∑ i,∑ j,if i∈S ∧ j∈S ∧ j < i then P (Z i) (Z j) else 0)=pairSum S P Z := by
    rw [Finset.sum_comm,hpair]
    refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
    rw [hsym j i]
    by_cases hi : i∈S <;> by_cases hj : j∈S <;> simp [hi,hj]
  rw [offdiagSum_indicator]
  calc
    _ = ∑ i,∑ j,((if i∈S ∧ j∈S ∧ i < j then P (Z i) (Z j) else 0)+
                    (if i∈S ∧ j∈S ∧ j < i then P (Z i) (Z j) else 0)) := by
      refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
      by_cases hi : i∈S
      swap
      · simp [hi]
      by_cases hj : j∈S
      swap
      · simp [hj]
      rcases lt_trichotomy i j with h|h|h
      · simp [hi,hj,h,h.ne.symm,not_lt_of_ge h.le]
      · subst j; simp
      · simp [hi,hj,h,h.ne,not_lt_of_ge h.le]
    _ = 2*pairSum S P Z := by simp only [Finset.sum_add_distrib,← hpair,hrev];ring

theorem offdiagSum_abs_le {N : ℕ} (S : Finset (Fin N)) (F G : Fin N → Fin N → ℝ)
    (h : ∀ i∈S,∀ j∈S,j≠i→|F i j|≤G i j) : |offdiagSum S F|≤offdiagSum S G := by
  unfold offdiagSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro i hi
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum fun j hj=>h i hi j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2

/-- Sum the two-array remainder inequalities. The two directed linear
contributions give the one ordered signed test after dividing by two. -/
theorem pair_endpoint_from_rows {N : ℕ} (S : Finset (Fin N)) (P : Phase→Phase→ℝ)
    (Y X : Config N) (hsym : ∀ z z',P z z'=P z' z) (g : Fin N → Fin N → ℝ)
    (M R : Fin N → Fin N → ℝ) (B : ℝ) (hB : 0≤B)
    (hrow : ∀ i∈S,∀ j∈S,j≠i→
      |P (X i) (X j)-P (Y i) (Y j)-g i j-g j i|≤B*(M i j+M j i+R i j+R j i)) :
    |pairSum S P X-pairSum S P Y|≤|offdiagSum S g|+B*(offdiagSum S M+offdiagSum S R) := by
  let F := fun i j=>P (X i) (X j)-P (Y i) (Y j)-g i j-g j i
  let G := fun i j=>B*(M i j+M j i+R i j+R j i)
  have h := offdiagSum_abs_le S F G hrow
  have he : offdiagSum S F=2*(pairSum S P X-pairSum S P Y-offdiagSum S g) := by
    unfold F
    rw [offdiagSum_sub,offdiagSum_sub,offdiagSum_sub,offdiagSum_swap S g,
        offdiagSum_twice_pairSum S P X (fun i j=>hsym _ _),offdiagSum_twice_pairSum S P Y (fun i j=>hsym _ _)]
    ring
  have hg : offdiagSum S G=2*B*(offdiagSum S M+offdiagSum S R) := by
    have hm : offdiagSum S G=B*offdiagSum S (fun i j=>M i j+M j i+R i j+R j i) := by
      unfold offdiagSum G
      simp_rw [← Finset.mul_sum]
    rw [hm,offdiagSum_add,offdiagSum_add,offdiagSum_add,offdiagSum_swap S M,offdiagSum_swap S R]
    ring
  rw [he,hg,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at h
  have htri := abs_add_le (pairSum S P X-pairSum S P Y-offdiagSum S g) (offdiagSum S g)
  rw [sub_add_cancel] at htri
  linarith

end RepulsiveChaos.RestartRest
