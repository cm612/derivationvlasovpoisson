module

public import RieszChaos.ProofsB.Mid.MidProjection
public import RieszChaos.ProofsB.Mid.MidSingleMoment

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs Finset
set_option backward.isDefEq.respectTransparency false

def midTripleSum {N : ℕ} (V : Fin N→Fin N→Fin N→ℝ) : ℝ :=
  ∑ i,∑ j,∑ k,if i≠j ∧ i≠k ∧ j≠k then V i j k else 0

def midPairSum {N : ℕ} (V : Fin N→Fin N→ℝ) : ℝ :=
  ∑ i,∑ j,if i≠j then V i j else 0

theorem mid_triple_count {N : ℕ} (i j : Fin N) (hij : i≠j) :
    ((univ : Finset (Fin N)).filter (fun k=>i≠k ∧ j≠k)).card=N-2 := by
  have hsplit : (univ : Finset (Fin N))=(univ.filter (fun k=>i≠k∧j≠k))∪{i,j} := by
    ext k
    simp only [mem_univ,mem_union,mem_filter,mem_insert,mem_singleton,true_and,←not_or]
    tauto
  have hd : Disjoint (univ.filter (fun k=>i≠k∧j≠k)) {i,j} := by
    rw [disjoint_left]
    intro k hk hk'
    simp only [mem_filter,mem_univ,true_and] at hk
    simp only [mem_insert,mem_singleton] at hk'
    rcases hk' with rfl|rfl
    · exact hk.1 rfl
    · exact hk.2 rfl
  have H := congrArg Finset.card hsplit
  rw [Finset.card_union_of_disjoint hd,Finset.card_pair hij,Finset.card_univ,Fintype.card_fin] at H
  omega

/-- A pair carried by two labels of a distinct triple has multiplicity N−2
exactly, including N=0,1,2. -/
theorem mid_triple_pair_last {N : ℕ} (V : Fin N→Fin N→ℝ) :
    midTripleSum (fun i j _=>V i j)=((N-2:ℕ):ℝ)*midPairSum V := by
  unfold midTripleSum midPairSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hij : i≠j
  · rw [if_pos hij,←Finset.sum_filter,Finset.sum_const]
    have he : (univ : Finset (Fin N)).filter (fun k=>i≠j∧i≠k∧j≠k) =
        univ.filter (fun k=>i≠k∧j≠k) := by ext k; simp [hij]
    rw [he,mid_triple_count i j hij,nsmul_eq_mul]
  · simp [hij]

theorem mid_triple_rotate {N : ℕ} (V : Fin N→Fin N→Fin N→ℝ) :
    midTripleSum (fun i j k=>V j k i)=midTripleSum V := by
  unfold midTripleSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro i hi
  have he : (i≠j ∧ i≠k ∧ j≠k) ↔ (j≠k ∧ j≠i ∧ k≠i) := by
    simp only [ne_comm (a:=j) (b:=i),ne_comm (a:=k) (b:=i)]
    tauto
  simp only [he]

theorem mid_triple_pair_first {N : ℕ} (V : Fin N→Fin N→ℝ) :
    midTripleSum (fun _ j k=>V j k)=((N-2:ℕ):ℝ)*midPairSum V := by
  rw [←mid_triple_pair_last]
  exact mid_triple_rotate (fun i j _=>V i j)

theorem mid_pair_one {N : ℕ} (J : Fin N→ℝ) :
    midPairSum (fun i _=>J i)=((N-1:ℕ):ℝ)*∑ i,J i := by
  unfold midPairSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have he : (univ : Finset (Fin N)).filter (fun j=>i≠j) = univ.erase i := by
    ext j; simp [ne_comm]
  rw [he,Finset.card_erase_of_mem (mem_univ _),Finset.card_univ,Fintype.card_fin]

theorem mid_triple_one_middle {N : ℕ} (J : Fin N→ℝ) :
    midTripleSum (fun _ j _=>J j)=((N-2:ℕ):ℝ)*((N-1:ℕ):ℝ)*∑ j,J j := by
  rw [mid_triple_pair_first (fun j _=>J j),mid_pair_one,mul_assoc]

end RieszChaos.ProofsB
