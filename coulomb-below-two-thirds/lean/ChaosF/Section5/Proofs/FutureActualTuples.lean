module
public import ChaosF.Section5.Proofs.FutureFamilyOmit

@[expose] public section
namespace ChaosF.Proofs
open Finset

/-- Actual visit/internal repeated-price tuple list. -/
noncomputable def futureFirstSet {N : ℕ} (S₀ S : Finset (Fin N))
    (Near Hit : Fin N→Fin N→Prop) : Finset (FutureQuad N) := by
  classical
  exact univ.filter fun p=>p.1∈S ∧ p.2.1∈S ∧ p.1≠p.2.1 ∧ p.2.2.1∈S₀ ∧ p.1≠p.2.2.1 ∧
    p.2.2.1=p.2.2.2 ∧ Near p.1 p.2.2.1 ∧ Hit p.1 p.2.1

/-- Actual visit/internal wedge tuple list. Both internal partners
may be omitted as receivers but remain in the frozen source list. -/
noncomputable def futureWedgeSet {N : ℕ} (S₀ S : Finset (Fin N))
    (Near Close Hit : Fin N→Fin N→Prop) (back : Bool) : Finset (FutureQuad N) := by
  classical
  exact univ.filter fun p=>p.1∈S ∧ p.2.1∈S ∧ p.1≠p.2.1 ∧ p.2.2.1∈S₀ ∧ p.1≠p.2.2.1 ∧
    p.2.2.2∈S₀ ∧ p.1≠p.2.2.2 ∧ p.2.2.1≠p.2.2.2 ∧ Near p.1 p.2.2.1 ∧
      Close (if back then p.2.2.1 else p.1) p.2.2.2 ∧ Hit p.1 p.2.1

theorem future_first_set_mem {N : ℕ} (S₀ S : Finset (Fin N)) (Near Hit : Fin N→Fin N→Prop) (p : FutureQuad N) :
    p∈futureFirstSet S₀ S Near Hit ↔ p.1∈S ∧ p.2.1∈S ∧ p.1≠p.2.1 ∧ p.2.2.1∈S₀ ∧ p.1≠p.2.2.1 ∧
      p.2.2.1=p.2.2.2 ∧ Near p.1 p.2.2.1 ∧ Hit p.1 p.2.1 := by
  classical
  simp [futureFirstSet]

theorem future_wedge_set_mem {N : ℕ} (S₀ S : Finset (Fin N)) (Near Close Hit : Fin N→Fin N→Prop)
    (back : Bool) (p : FutureQuad N) :
    p∈futureWedgeSet S₀ S Near Close Hit back ↔ p.1∈S ∧ p.2.1∈S ∧ p.1≠p.2.1 ∧ p.2.2.1∈S₀ ∧ p.1≠p.2.2.1 ∧
      p.2.2.2∈S₀ ∧ p.1≠p.2.2.2 ∧ p.2.2.1≠p.2.2.2 ∧ Near p.1 p.2.2.1 ∧
        Close (if back then p.2.2.1 else p.1) p.2.2.2 ∧ Hit p.1 p.2.1 := by
  classical
  simp [futureWedgeSet]

/-- Further target removal shrinks each actual tuple family. -/
theorem future_first_set_mono {N : ℕ} (S₀ S S' : Finset (Fin N)) (Near Hit : Fin N→Fin N→Prop) (h : S'⊆S) :
    futureFirstSet S₀ S' Near Hit⊆futureFirstSet S₀ S Near Hit := by
  intro p hp
  obtain ⟨hi,hj,hr⟩ := (future_first_set_mem S₀ S' Near Hit p).mp hp
  exact (future_first_set_mem S₀ S Near Hit p).mpr ⟨h hi,h hj,hr⟩

theorem future_wedge_set_mono {N : ℕ} (S₀ S S' : Finset (Fin N)) (Near Close Hit : Fin N→Fin N→Prop) (back : Bool) (h : S'⊆S) :
    futureWedgeSet S₀ S' Near Close Hit back⊆futureWedgeSet S₀ S Near Close Hit back := by
  intro p hp
  obtain ⟨hi,hj,hr⟩ := (future_wedge_set_mem S₀ S' Near Close Hit back p).mp hp
  exact (future_wedge_set_mem S₀ S Near Close Hit back p).mpr ⟨h hi,h hj,hr⟩

/-- The exact nested first-price sum and tuple sum agree. -/
theorem future_first_set_sum {N : ℕ} (S₀ S : Finset (Fin N)) (Near Hit : Fin N→Fin N→Prop)
    [∀ i j,Decidable (Near i j)] [∀ i j,Decidable (Hit i j)]
    (W : Fin N→Fin N→ℝ) :
    (∑ p∈futureFirstSet S₀ S Near Hit,W p.1 p.2.2.1)=
      ∑ i∈S,∑ j∈(S.erase i).filter (Hit i),∑ k∈(S₀.erase i).filter (Near i),W i k := by
  classical
  unfold futureFirstSet
  rw [sum_filter]
  simp only [Fintype.sum_prod_type]
  have h₁ (i j k : Fin N) :
    (∑ l : Fin N,if i∈S ∧ j∈S ∧ i≠j ∧ k∈S₀ ∧ i≠k ∧ k=l ∧ Near i k ∧ Hit i j then W i k else 0)=
      if i∈S ∧ j∈S ∧ i≠j ∧ k∈S₀ ∧ i≠k ∧ Near i k ∧ Hit i j then W i k else 0 := by
    by_cases h : i∈S ∧ j∈S ∧ i≠j ∧ k∈S₀ ∧ i≠k ∧ Near i k ∧ Hit i j
    · obtain ⟨hi,hj,hn,hk,hn',hnr,hh⟩ := h
      simp [hi,hj,hn,hk,hn',hnr,hh]
    · have hz (l : Fin N) : ¬(i∈S ∧ j∈S ∧ i≠j ∧ k∈S₀ ∧ i≠k ∧ k=l ∧ Near i k ∧ Hit i j) :=
        fun h' => h ⟨h'.1,h'.2.1,h'.2.2.1,h'.2.2.2.1,h'.2.2.2.2.1,h'.2.2.2.2.2.2.1,h'.2.2.2.2.2.2.2⟩
      simp [h,hz]
  simp_rw [h₁]
  have hS : S=univ.filter (fun i=>i∈S) := by ext i; simp
  rw [hS,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : i∈S
  · simp only [hi,if_pos,true_and]
    rw [show ((univ.filter (fun i=>i∈S)).erase i).filter (Hit i)=
      univ.filter (fun j=>j∈S ∧ i≠j ∧ Hit i j) by ext j; simp [ne_comm,and_assoc,and_left_comm]]
    rw [sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases hj : j∈S ∧ i≠j ∧ Hit i j
    · obtain ⟨hj,hn,hh⟩ := hj
      simp only [hj,hn,hh,true_and,and_true,if_pos]
      rw [show (S₀.erase i).filter (Near i)=univ.filter (fun k=>k∈S₀ ∧ i≠k ∧ Near i k) by ext k; simp [ne_comm,and_assoc,and_left_comm],sum_filter]
      simp [hi,hj,hn,hh]
    · have hz (k : Fin N) : ¬(j∈S ∧ i≠j ∧ k∈S₀ ∧ i≠k ∧ Near i k ∧ Hit i j) :=
        fun h=>hj ⟨h.1,h.2.1,h.2.2.2.2.2⟩
      simp [hj,hz]
  · simp [hi]
end ChaosF.Proofs

namespace ChaosF.Proofs
open Finset
/-- Exact nested wedge sum in either orientation. -/
theorem future_wedge_set_sum {N : ℕ} (S₀ S : Finset (Fin N)) (Near Close Hit : Fin N→Fin N→Prop)
    [∀ i j,Decidable (Near i j)] [∀ i j,Decidable (Close i j)] [∀ i j,Decidable (Hit i j)]
    (back : Bool) (W : Fin N→Fin N→Fin N→ℝ) :
    (∑ p∈futureWedgeSet S₀ S Near Close Hit back,W p.1 p.2.2.1 p.2.2.2)=
      ∑ i∈S,∑ j∈(S.erase i).filter (Hit i),∑ k∈(S₀.erase i).filter (Near i),
        ∑ l∈((S₀.erase i).erase k).filter (Close (if back then k else i)),W i k l := by
  classical
  unfold futureWedgeSet
  rw [sum_filter]
  simp only [Fintype.sum_prod_type]
  rw [show S=univ.filter (fun i=>i∈S) by ext i; simp,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : i∈S
  · simp only [mem_filter,mem_univ,true_and,hi,if_pos]
    rw [show ((univ.filter (fun i=>i∈S)).erase i).filter (Hit i)=univ.filter (fun j=>j∈S ∧ i≠j ∧ Hit i j) by ext j; simp [ne_comm,and_assoc,and_left_comm],sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases hj : j∈S ∧ i≠j ∧ Hit i j
    · obtain ⟨hj,hn,hh⟩ := hj
      simp only [hj,hn,hh,true_and,and_true,if_pos]
      rw [show (S₀.erase i).filter (Near i)=univ.filter (fun k=>k∈S₀ ∧ i≠k ∧ Near i k) by ext k; simp [ne_comm,and_assoc,and_left_comm],sum_filter]
      simp [hn]
      apply sum_congr rfl
      intro k _
      by_cases hk : k∈S₀ ∧ i≠k ∧ Near i k
      · obtain ⟨hk,hn',hnr⟩ := hk
        simp only [hk,hn',hnr,true_and,and_true,if_pos]
        rw [show ((S₀.erase i).erase k).filter (Close (if back then k else i))=
          univ.filter (fun l=>l∈S₀ ∧ i≠l ∧ k≠l ∧ Close (if back then k else i) l) by ext l; simp [ne_comm,and_assoc,and_left_comm],sum_filter]
        simp
      · have hz (l : Fin N) : ¬(k∈S₀ ∧ i≠k ∧ l∈S₀ ∧ i≠l ∧ k≠l ∧ Near i k ∧ Close (if back then k else i) l) :=
          fun h=>hk ⟨h.1,h.2.1,h.2.2.2.2.2.1⟩
        simp [hk,hz]
    · have hz (k l : Fin N) : ¬(j∈S ∧ i≠j ∧ k∈S₀ ∧ i≠k ∧ l∈S₀ ∧ i≠l ∧ k≠l ∧ Near i k ∧ Close (if back then k else i) l ∧ Hit i j) :=
        fun h=>hj ⟨h.1,h.2.1,h.2.2.2.2.2.2.2.2.2⟩
      simp [hj,hz]
  · simp [hi]
end ChaosF.Proofs
