module
public import ChaosF.Section4.Proofs.FrameFineCanonicalCompare

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

/-- Per-label caps on a signed sum pass to any retained sublist. -/
theorem frame_fine_signed_restrict {κ : Type*} [DecidableEq κ] [LinearOrder κ]
    (S T : Finset κ) (hT : T⊆S) (w : κ→κ→ℝ) (B E : ℝ) (hB : 0≤B)
    (hsym : ∀ i j,w i j=w j i)
    (hrow : ∀ i∈S,∑ j∈S.erase i,|w i j|≤B)
    (hSum : |frameFinePairs S w|≤E) :
    |frameFinePairs T w|≤E+2*B*((S\T).card:ℝ) := by
  let v := fun i j=>if i<j then w i j else 0
  have he (U : Finset κ) : frameFinePairs U w=∑ i∈U,∑ j∈U,v i j := by
    unfold frameFinePairs v
    simp only [sum_filter]
  have hrow' (i : κ) (hi : i∈S) : ∑ j∈S,|v i j|≤B := by
    have hEq : ∑ j∈S,|v i j|=∑ j∈S.filter (fun j=>i<j),|w i j| := by
      rw [sum_filter]
      apply sum_congr rfl
      intro j hj
      unfold v; split_ifs <;> simp
    rw [hEq]
    have hsub : S.filter (fun j=>i<j)⊆S.erase i := by
      intro j hj
      exact mem_erase.mpr ⟨(mem_filter.mp hj).2.ne',(mem_filter.mp hj).1⟩
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun j _ _=>abs_nonneg _)).trans (hrow i hi)
  have hcol' (j : κ) (hj : j∈S) : ∑ i∈S,|v i j|≤B := by
    have hEq : ∑ i∈S,|v i j|=∑ i∈S.filter (fun i=>i<j),|w j i| := by
      rw [sum_filter]
      apply sum_congr rfl
      intro i hi
      unfold v; split_ifs <;> simp [hsym i j]
    rw [hEq]
    have hsub : S.filter (fun i=>i<j)⊆S.erase j := by
      intro i hi
      exact mem_erase.mpr ⟨(mem_filter.mp hi).2.ne,(mem_filter.mp hi).1⟩
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _=>abs_nonneg _)).trans (hrow j hj)
  have h := frame_fine_pair_restrict S T hT v B hB hrow' hcol'
  rw [←he S,←he T] at h
  calc
    _ = |frameFinePairs S w+(frameFinePairs T w-frameFinePairs S w)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hSum (by rwa [abs_sub_comm]))

/-- The current contribution and suffix are each changed in two
steps: marker removal/change, and the dynamical comparison. This
lemma is the local restart identity used at both levels. -/
theorem frame_fine_restart_algebra (P Q Mcur Msuf Ucur Usuf W : ℝ) (e₁ e₂ e₃ e₄ : ℝ)
    (hSplit : P=Mcur+Msuf)
    (hMarkerCur : |Mcur-Ucur|≤e₁) (hMarkerSuf : |Msuf-Usuf|≤e₂)
    (hCur : |Ucur-W|≤e₃) (hSuf : |Usuf-Q|≤e₄) :
    |P-W-Q|≤e₁+e₂+e₃+e₄ := by
  have h1 : |Mcur-W|≤e₁+e₃ := by
    calc
      _ = |(Mcur-Ucur)+(Ucur-W)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hMarkerCur hCur)
  have h2 : |Msuf-Q|≤e₂+e₄ := by
    calc
      _ = |(Msuf-Usuf)+(Usuf-Q)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hMarkerSuf hSuf)
  calc
    _ = |(Mcur-W)+(Msuf-Q)| := by rw [hSplit]; congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
end ChaosF.Proofs
