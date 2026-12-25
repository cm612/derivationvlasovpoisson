module

public import ChaosF.Section7.Proofs.SignedIncrRestoreOffsets
public import ChaosF.Section7.Proofs.SignedWeights

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6

/-- One source contribution to the suffix displacement, with the
charge placed on that term rather than on the entire sum. -/
noncomputable def signedRestoreSuffixTerm {F : Pred} {N : ℕ} (L : Restart N)
    (χ : ℝ → ℝ) (Zh Z : Config N) (i k : Fin N) (t : ℝ) : Pos :=
  charge N • (∫ u in L.I.b..t, (t-u) •
    (F.KR ((F.rel L.I.a Z i k u).1+Uhat F L χ Zh Z i u-Uhat F L χ Zh Z k u)-
      F.KR (F.rel L.I.a Z i k u).1))

noncomputable def signedRestoreSuffixPrice {F : Pred} {N : ℕ} (L : Restart N)
    (χ : ℝ → ℝ) (Zh : Config N) (i k : Fin N) : ℝ :=
  scTau N * (Hw F L Zh i k * (‖Jhat F L χ Zh i‖+‖Jhat F L χ Zh k‖))

theorem signed_restore_shiftQ_sum {F : Pred} {N : ℕ} (L : Restart N)
    (χ : ℝ → ℝ) (Zh Z : Config N) (i j : Fin N) (t : ℝ) :
    shiftQ F L (Uhat F L χ Zh Z) Z i j t =
      ∑ k ∈ (Finset.univ.erase i).erase j, signedRestoreSuffixTerm (F:=F) L χ Zh Z i k t := by
  unfold shiftQ signedRestoreSuffixTerm
  exact Finset.smul_sum

theorem signed_restore_suffix_term_eq {F : Pred} {N : ℕ} (L : Restart N)
    (χ : ℝ → ℝ) (Zh Z Z' : Config N) (i k : Fin N) (t : ℝ)
    (hi : Z i=Z' i) (hk : Z k=Z' k) :
    signedRestoreSuffixTerm (F:=F) L χ Zh Z i k t =
      signedRestoreSuffixTerm (F:=F) L χ Zh Z' i k t := by
  simp [signedRestoreSuffixTerm,Uhat,Pred.rel,Pred.path,hi,hk]

/-- In the difference of suffix displacements, exactly the sources
whose own positions change may be charged. -/
theorem signed_restore_suffix_row_difference {F : Pred} {N : ℕ} (L : Restart N)
    (χ : ℝ → ℝ) (Zh Z Z' : Config N) (i j : Fin N) (t : ℝ)
    (U : Finset (Fin N)) (hi : Z i=Z' i) (hU : ∀ k ∉ U,Z k=Z' k)
    (A : ℝ) (_hA : 0 ≤ A)
    (hTerm : ∀ k ∈ U ∩ (Finset.univ.erase i).erase j,
      ‖signedRestoreSuffixTerm (F:=F) L χ Zh Z i k t‖ ≤ A*signedRestoreSuffixPrice (F:=F) L χ Zh i k ∧
      ‖signedRestoreSuffixTerm (F:=F) L χ Zh Z' i k t‖ ≤ A*signedRestoreSuffixPrice (F:=F) L χ Zh i k) :
    ‖shiftQ F L (Uhat F L χ Zh Z) Z i j t-shiftQ F L (Uhat F L χ Zh Z') Z' i j t‖ ≤
      2*A*(∑ k ∈ U ∩ (Finset.univ.erase i).erase j, signedRestoreSuffixPrice (F:=F) L χ Zh i k) := by
  let I := (Finset.univ.erase i).erase j
  let J := U ∩ I
  let a k := signedRestoreSuffixTerm (F:=F) L χ Zh Z i k t
  let b k := signedRestoreSuffixTerm (F:=F) L χ Zh Z' i k t
  rw [signed_restore_shiftQ_sum,signed_restore_shiftQ_sum,←Finset.sum_sub_distrib]
  change ‖∑ k ∈ I,(a k-b k)‖ ≤ _
  rw [←Finset.sum_subset (Finset.inter_subset_right : J ⊆ I) (fun k hk hkj => by
    have hn : k ∉ U := fun h => hkj (Finset.mem_inter.mpr ⟨h,hk⟩)
    exact sub_eq_zero.mpr (signed_restore_suffix_term_eq L χ Zh Z Z' i k t hi (hU k hn)))]
  calc
    _ ≤ ∑ k ∈ J, ‖a k-b k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ J, 2*A*signedRestoreSuffixPrice (F:=F) L χ Zh i k := by
      apply Finset.sum_le_sum
      intro k hk
      exact ((norm_sub_le _ _).trans (add_le_add (hTerm k hk).1 (hTerm k hk).2)).trans_eq (by ring)
    _ = _ := by rw [Finset.mul_sum]

end ChaosF.S7
