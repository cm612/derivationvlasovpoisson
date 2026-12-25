module
public import ChaosF.Section5.Proofs.CentralDefectFibre
public import RepulsiveChaos.Restart.Pure.Colour
public import RepulsiveChaos.Restart.Pure.Lists

@[expose] public section
namespace ChaosF.Proofs
open Finset MeasureTheory Set Classical RepulsiveChaos
open scoped ENNReal

noncomputable def centralDistinctTotal {N : ℕ} (K : Phase→Phase→Phase→ℝ) (S : Finset (Fin N)) (w : Config N) : ℝ :=
  ∑ i∈S,∑ j∈S.erase i,∑ k∈(univ.erase i).erase j,K (w i) (w j) (w k)

theorem central_colour_total_eq {N : ℕ} (K : Phase→Phase→Phase→ℝ) (S : Finset (Fin N)) (c : Fin N→Bool) (w : Config N) :
    centralColourTotal K S c w=∑ i,∑ j,∑ k,
      if c i=true ∧ c j=false ∧ c k=true ∧ i≠j ∧ k≠i then (if i∈S ∧ j∈S then K (w i) (w j) (w k) else 0) else 0 := by
  unfold centralColourTotal centralColourColumn centralColourRow
  rw [sum_comm]
  have hS (j : Fin N) : (S.filter (fun i=>c i=true)).filter (fun i=>i≠j) = S.filter (fun i=>c i=true ∧ i≠j) := by ext i; simp [and_assoc]
  simp_rw [sum_filter]
  -- Express the outer restricted sums on the full label set.
  rw [sum_finset_eq_indicator]
  apply sum_congr rfl
  intro i _
  rw [sum_finset_eq_indicator]
  by_cases hi : i∈S <;> by_cases hc : c i=true
  · simp only [hi,hc,true_and,ite_true]
    apply sum_congr rfl
    intro j _
    by_cases hj : j∈S <;> by_cases hcf : c j=false
    · have hij : i≠j := by intro he; subst j; simp [hcf] at hc
      simp only [hj,hcf,hij,true_and,ite_true]
      rw [sum_finset_eq_indicator]
      apply sum_congr rfl
      intro k _
      by_cases hk : k=i <;> simp [hk,hij]
    · simp [hj,hcf]
    · simp [hj,hcf]
    · simp [hj,hcf]
  · simp [hi,hc]
  · simp [hi,hc]
  · simp [hi,hc]

theorem central_distinct_total_eq {N : ℕ} (K : Phase→Phase→Phase→ℝ) (S : Finset (Fin N)) (w : Config N) :
    centralDistinctTotal K S w=∑ i,∑ j,∑ k,
      if i≠j ∧ k≠i ∧ k≠j then (if i∈S ∧ j∈S then K (w i) (w j) (w k) else 0) else 0 := by
  unfold centralDistinctTotal
  rw [sum_finset_eq_indicator]
  apply sum_congr rfl
  intro i _
  by_cases hi : i∈S
  · rw [if_pos hi,sum_finset_eq_indicator]
    apply sum_congr rfl
    intro j _
    by_cases hj : j∈S.erase i
    · obtain ⟨hji,hjS⟩ := mem_erase.mp hj
      rw [if_pos hj,sum_finset_eq_indicator]
      apply sum_congr rfl
      intro k _
      simp [hi,hjS,hji,Ne.symm,and_assoc,and_left_comm, and_comm]
    · by_cases hjS : j∈S
      · have he : j=i := by by_contra h; exact hj (mem_erase.mpr ⟨h,hjS⟩)
        subst j; simp
      · simp [hj,hjS]
  · simp [hi]

theorem central_colour_crude {N : ℕ} (K : Phase→Phase→Phase→ℝ) (S : Finset (Fin N)) (c : Fin N→Bool) (w : Config N)
    (M : ℝ) (hM : 0≤M) (hK : ∀ x y z,|K x y z|≤M) :
    |centralColourTotal K S c w|≤(N:ℝ)^3*M := by
  rw [central_colour_total_eq]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : Fin N,∑ _j : Fin N,∑ _k : Fin N,M := by
      apply sum_le_sum
      intro i _
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro j _
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro k _
      split
      · split
        · exact hK _ _ _
        · simpa using hM
      · simpa using hM
    _ = _ := by simp [pow_succ]; ring

theorem central_distinct_from_colours {N : ℕ} (hN : 2≤N) (K : Phase→Phase→Phase→ℝ) (S : Finset (Fin N))
    (w : Config N) (good : (Fin N→Bool)→Prop) (L M ε : ℝ) (hL : 0≤L) (hM : 0≤M) (hε : 0≤ε)
    (hg : ∀ c,good c→|centralColourTotal K S c w|≤L)
    (hall : ∀ c,|centralColourTotal K S c w|≤M)
    (hbad : ((univ.filter (fun c=>¬good c)).card:ℝ)≤ε*2^N) :
    |centralDistinctTotal K S w|≤8*(L+ε*M) := by
  let X := fun i j k : Fin N=>if i∈S ∧ j∈S then K (w i) (w j) (w k) else 0
  rw [central_distinct_total_eq]
  exact signed_colour_average_sources hN X good L M ε hL hM hε
    (fun c hc=>by rw [←central_colour_total_eq]; exact hg c hc)
    (fun c=>by rw [←central_colour_total_eq]; exact hall c) hbad

end ChaosF.Proofs
