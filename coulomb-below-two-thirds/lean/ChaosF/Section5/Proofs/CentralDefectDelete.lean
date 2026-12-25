module
public import ChaosF.Section5.Proofs.CentralDefectColour
public import ChaosF.Section5.Proofs.CentralOffSum

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

/-- Removing labels from a directed sum costs both its rows and
its columns. The receiver/source kernel is not required symmetric. -/
theorem central_off_delete {N : ℕ} (S T : Finset (Fin N)) (hTS : T⊆S) (F : Fin N→Fin N→ℝ) (B : ℝ)
    (hB : 0≤B)
    (hrow : ∀ i∈S,∑ j∈S.erase i,|F i j|≤B)
    (hcol : ∀ j∈S,∑ i∈S.erase j,|F i j|≤B) :
    |centralOffSum S F-centralOffSum T F|≤2*((S\T).card:ℝ)*B := by
  let R := S\T
  let f := fun i=>∑ j∈S.erase i,F i j
  have ho : (∑ i∈S,f i)=(∑ i∈R,f i)+(∑ i∈T,f i) := (sum_sdiff hTS).symm
  have hi (i : Fin N) (hi : i∈T) :
      (∑ j∈S.erase i,F i j)=(∑ j∈R,F i j)+(∑ j∈T.erase i,F i j) := by
    have he : (S.erase i)\(T.erase i)=R := by
      ext j
      by_cases hj : j=i
      · subst j; simp [R,hi]
      · simp [R,hj]
    have hsub : T.erase i⊆S.erase i := erase_subset_erase _ hTS
    rw [←he]
    exact (sum_sdiff hsub).symm
  have he : centralOffSum S F-centralOffSum T F=
      (∑ i∈R,f i)+(∑ i∈T,∑ j∈R,F i j) := by
    unfold centralOffSum
    change (∑ i∈S,f i)-_ = _
    rw [ho,show (∑ i∈T,f i)=(∑ i∈T,∑ j∈R,F i j)+(∑ i∈T,∑ j∈T.erase i,F i j) by
      rw [←sum_add_distrib]; exact sum_congr rfl fun i hi'=>hi i hi']
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  have h₁ : |∑ i∈R,f i|≤(R.card:ℝ)*B := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i∈R,B := sum_le_sum fun i hi=>(abs_sum_le_sum_abs _ _).trans (hrow i (mem_sdiff.mp hi).1)
      _ = _ := by simp
  have h₂ : |∑ i∈T,∑ j∈R,F i j|≤(R.card:ℝ)*B := by
    rw [sum_comm]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _j∈R,B := by
        apply sum_le_sum
        intro j hj
        have hj' := mem_sdiff.mp hj
        have hs : T⊆S.erase j := fun i hi=>mem_erase.mpr ⟨by intro he; subst i; exact hj'.2 hi,hTS hi⟩
        exact (abs_sum_le_sum_abs _ _).trans
          ((sum_le_sum_of_subset_of_nonneg hs fun i _ _=>abs_nonneg _).trans (hcol j hj'.1))
      _ = _ := by simp
  exact (add_le_add h₁ h₂).trans_eq (by unfold R; ring)

noncomputable def centralFullTotal {N : ℕ} (K : Phase→Phase→Phase→ℝ) (S : Finset (Fin N)) (w : Config N) : ℝ :=
  ∑ i∈S,∑ j∈S.erase i,∑ k∈univ.erase i,K (w i) (w j) (w k)

theorem central_full_distinct_diag {N : ℕ} (K : Phase→Phase→Phase→ℝ) (S : Finset (Fin N)) (w : Config N) :
    centralFullTotal K S w=centralDistinctTotal K S w+centralOffSum S (fun i j=>K (w i) (w j) (w j)) := by
  unfold centralFullTotal centralDistinctTotal centralOffSum
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  exact (sum_erase_add _ _ (mem_erase.mpr ⟨(mem_erase.mp hj).1,mem_univ _⟩)).symm

theorem central_full_delete {N : ℕ} (K : Phase→Phase→Phase→ℝ) (d W : Phase→Phase→ℝ)
    (S T : Finset (Fin N)) (hTS : T⊆S) (w : Config N) (U J Dmax : ℝ)
    (hU : 0≤U) (hJ : 0≤J) (hDmax : 0≤Dmax) (hd : ∀ x y,0≤d x y)
    (hW : ∀ x y,0≤W x y) (hWs : ∀ x y,W x y=W y x)
    (hK : ∀ x y z,|K x y z|≤U*d x z*W x y)
    (hrowW : ∀ i∈S,∑ j∈S.erase i,W (w i) (w j)≤J)
    (hrowD : ∀ i∈S,∑ k∈univ.erase i,d (w i) (w k)≤Dmax) :
    |centralFullTotal K S w-centralFullTotal K T w|≤2*((S\T).card:ℝ)*(U*Dmax*J) := by
  let F := fun i j : Fin N=>∑ k∈univ.erase i,K (w i) (w j) (w k)
  have hb (i j : Fin N) (hi : i∈S) : |F i j|≤U*Dmax*W (w i) (w j) := by
    unfold F
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ k∈univ.erase i,U*d (w i) (w k)*W (w i) (w j) := sum_le_sum fun k _=>hK _ _ _
      _ = U*(∑ k∈univ.erase i,d (w i) (w k))*W (w i) (w j) := by rw [mul_sum,sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hrowD i hi) hU) (hW _ _)
  have hr (i : Fin N) (hi : i∈S) : ∑ j∈S.erase i,|F i j|≤U*Dmax*J := by
    apply (sum_le_sum fun j _=>hb i j hi).trans
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (hrowW i hi) (mul_nonneg hU hDmax)
  have hc (j : Fin N) (hj : j∈S) : ∑ i∈S.erase j,|F i j|≤U*Dmax*J := by
    calc
      _ ≤ ∑ i∈S.erase j,U*Dmax*W (w i) (w j) := sum_le_sum fun i hi=>hb i j (mem_erase.mp hi).2
      _ = U*Dmax*(∑ i∈S.erase j,W (w j) (w i)) := by rw [mul_sum]; exact sum_congr rfl fun i _=>by rw [hWs (w i) (w j)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hrowW j hj) (mul_nonneg hU hDmax)
  exact central_off_delete S T hTS F _ (by positivity) hr hc

end ChaosF.Proofs
