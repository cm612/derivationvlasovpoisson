module
public import RepulsiveChaos.Restart.Defs
public import RepulsiveChaos.Restart.Rest.Step.PairSums

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical

/-- Finite linearity of the unordered pair sum across the residual and
the two-lag dyadic partition. -/
theorem pairSum_partition {N m : ℕ} (S : Finset (Fin N)) (Z : Config N)
    (P P₀ : Phase→Phase→ℝ) (Q : Fin m→Bool→Phase→Phase→ℝ)
    (h : ∀ z z',P z z'=P₀ z z'+∑ k,∑ late : Bool,Q k late z z') :
    pairSum S P Z=pairSum S P₀ Z+∑ k,∑ late : Bool,pairSum S (Q k late) Z := by
  unfold pairSum
  simp_rw [h,Finset.sum_add_distrib]
  congr 1
  calc
    _ = ∑ i∈S,∑ k : Fin m,∑ j∈S.filter (fun j=>i < j),∑ late : Bool,Q k late (Z i) (Z j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ k : Fin m,∑ i∈S,∑ j∈S.filter (fun j=>i < j),∑ late : Bool,Q k late (Z i) (Z j) := by rw [Finset.sum_comm]
    _ = ∑ k : Fin m,∑ i∈S,∑ late : Bool,∑ j∈S.filter (fun j=>i < j),Q k late (Z i) (Z j) := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]

/-- A uniform shell difference bound plus a residual absolute bound
implies the full endpoint estimate. -/
theorem endpoint_partition_bound {N m : ℕ} (S : Finset (Fin N)) (Y X : Config N)
    (P P₀ : Phase→Phase→ℝ) (Q : Fin m→Bool→Phase→Phase→ℝ)
    (h : ∀ z z',P z z'=P₀ z z'+∑ k,∑ late : Bool,Q k late z z')
    (tiny budget : ℝ) (htinyY : |pairSum S P₀ Y|≤tiny) (htinyX : |pairSum S P₀ X|≤tiny)
    (hQ : ∀ k late,|pairSum S (Q k late) X-pairSum S (Q k late) Y|≤budget) :
    |pairSum S P X-pairSum S P Y|≤2*tiny+2*(m:ℝ)*budget := by
  rw [pairSum_partition S X P P₀ Q h,pairSum_partition S Y P P₀ Q h]
  have he : pairSum S P₀ X+(∑ k,∑ late : Bool,pairSum S (Q k late) X)-
      (pairSum S P₀ Y+(∑ k,∑ late : Bool,pairSum S (Q k late) Y))=
      (pairSum S P₀ X-pairSum S P₀ Y)+
        ∑ k,∑ late : Bool,(pairSum S (Q k late) X-pairSum S (Q k late) Y) := by
    simp only [Finset.sum_sub_distrib];ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  have h1 := (abs_sub _ _).trans (add_le_add htinyX htinyY)
  have h2 : |∑ k,∑ late : Bool,(pairSum S (Q k late) X-pairSum S (Q k late) Y)|≤2*(m:ℝ)*budget := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hh (k : Fin m) : |∑ late : Bool,(pairSum S (Q k late) X-pairSum S (Q k late) Y)|≤2*budget := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun late _=>hQ k late).trans_eq ?_)
      simp [Fintype.card_bool]
    refine (Finset.sum_le_sum fun k _=>hh k).trans_eq ?_
    simp [Fintype.card_fin];ring
  nlinarith only [h1,h2]

end RepulsiveChaos.RestartRest
