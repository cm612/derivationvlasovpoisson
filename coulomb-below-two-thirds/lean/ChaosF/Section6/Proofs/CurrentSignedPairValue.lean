module
public import ChaosF.Section6.Proofs.CurrentWeightSplit

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical MeasureTheory ChaosF.S6 ChaosF.S7
open scoped RealInnerProductSpace

/-- The offsets of third labels are immaterial in the current
comparison: unlike the forecast itself, both displacements in ycur
are computed on the frozen coarse marks. -/
theorem current_signed_weight_congr {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ→ℝ)
    (Zh Z Z' : Config N) (i j : Fin N) (hi : Z i=Z' i) (hj : Z j=Z' j) :
    currentSignedWeight F L χ Zh Z i j=currentSignedWeight F L χ Zh Z' i j := by
  unfold currentSignedWeight Pred.workAt
  simp only [ycur,Pred.rel,Pred.coef,Pred.path,hi,hj]

noncomputable def currentPairArray {N : ℕ} (Zh : Config N) (i j : Fin N) (xy : Pos×Pos) : Config N :=
  shift Zh (fun k=>if k=i then xy.1 else if k=j then xy.2 else 0)

noncomputable def currentPairValue {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ→ℝ)
    (Zh : Config N) (i j : Fin N) (xy : Pos×Pos) : ℝ :=
  currentSignedWeight F L χ Zh (currentPairArray Zh i j xy) i j

theorem current_pair_value_eq {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ→ℝ)
    (Zh : Config N) (i j : Fin N) (hij : i≠j) (ξ : Fin N→Pos) :
    currentPairValue F L χ Zh i j (ξ i,ξ j)=currentSignedWeight F L χ Zh (shift Zh ξ) i j := by
  unfold currentPairValue
  apply current_signed_weight_congr
  · simp [currentPairArray,shift]
  · simp [currentPairArray,shift,Ne.symm hij]

theorem current_pair_array_continuous {N : ℕ} (Zh : Config N) (i j : Fin N) (k : Fin N) :
    Continuous (fun xy=>currentPairArray Zh i j xy k) := by
  have h : Continuous (fun xy : Pos×Pos=>if k=i then xy.1 else if k=j then xy.2 else 0) := by
    by_cases hi : k=i
    · simpa only [if_pos hi] using (continuous_fst : Continuous (Prod.fst : Pos×Pos→Pos))
    · by_cases hj : k=j
      · simpa only [if_neg hi,if_pos hj] using (continuous_snd : Continuous (Prod.snd : Pos×Pos→Pos))
      · simpa only [if_neg hi,if_neg hj] using (continuous_const : Continuous (fun _ : Pos×Pos=>(0:Pos)))
  exact (continuous_const.sub (h.const_smul (scRf N))).prodMk continuous_const

end ChaosF.Proofs
