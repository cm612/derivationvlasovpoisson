module

public import RieszChaos.ProofsB.Cut.SubIndependentInput
public import RieszChaos.ProofsB.Cut.CoulAdd

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory

theorem cut_sub_stage_add (D : CutTrial) (N : ℕ) {s : ℝ} (hs : s ∈ Icc 0 D.T)
    (hae : ∀ᵐ Z ∂productLaw (D.F N) s N, IsCollisionFree Z)
    {P Q : ConfigObservable N} {A B : ℝ → Phase → Phase → ℝ}
    (hP : SmoothSymmetricCorrection D.T (D.S N) P)
    (hQ : SmoothSymmetricCorrection D.T (D.S N) Q)
    (hA : MicroIntegrable D.T (D.F N) (D.S N) P A s)
    (hB : MicroIntegrable D.T (D.F N) (D.S N) Q B s) :
    SmoothSymmetricCorrection D.T (D.S N) (fun r Z => P r Z + Q r Z) ∧
    MicroIntegrable D.T (D.F N) (D.S N) (fun r Z => P r Z + Q r Z)
      (fun r z w => A r z w + B r z w) s ∧
    cut_sub_stage_error D N (fun r Z => P r Z + Q r Z)
      (fun r z w => A r z w + B r z w) s ≤
        cut_sub_stage_error D N P A s + cut_sub_stage_error D N Q B s := by
  have hPQ := indg_ssc_add hP hQ
  obtain ⟨⟨_,⟨CP,_,hBP⟩,hPt⟩,_,_⟩ := hP
  obtain ⟨⟨_,⟨CQ,_,hBQ⟩,hQt⟩,_,_⟩ := hQ
  let U := fun Z => particleTransportDerivative D.T (D.S N) P s Z + pairKernelAverage (A s) Z
  let V := fun Z => particleTransportDerivative D.T (D.S N) Q s Z + pairKernelAverage (B s) Z
  let W := fun Z => particleTransportDerivative D.T (D.S N) (fun r z => P r z + Q r z) s Z +
    pairKernelAverage (fun z w => A s z w + B s z w) Z
  have he : (fun Z => U Z + V Z) =ᵐ[productLaw (D.F N) s N] W := by
    filter_upwards [hae] with Z hZ
    dsimp only [U,V,W]
    rw [cut_coul_deriv_add (profileTimeInterval_subset hs) hZ hPt hQt,indg_pairAvg_add]
    ac_rfl
  have hSup : configSupNorm (fun Z => P s Z + Q s Z) ≤ configSupNorm (P s) + configSupNorm (Q s) := by
    have hbp : BddAbove (range fun Z => |P s Z|) :=
      ⟨CP,by rintro _ ⟨Z,rfl⟩; exact hBP s (profileTimeInterval_subset hs) Z⟩
    have hbq : BddAbove (range fun Z => |Q s Z|) :=
      ⟨CQ,by rintro _ ⟨Z,rfl⟩; exact hBQ s (profileTimeInterval_subset hs) Z⟩
    unfold configSupNorm
    apply csSup_le (range_nonempty _)
    rintro _ ⟨Z,rfl⟩
    exact (abs_add_le _ _).trans (add_le_add (le_csSup hbp (mem_range_self Z))
      (le_csSup hbq (mem_range_self Z)))
  have hL : configL1Norm (D.F N) s W ≤ configL1Norm (D.F N) s U + configL1Norm (D.F N) s V := by
    have hEW : configL1Norm (D.F N) s W = configL1Norm (D.F N) s (fun Z => U Z + V Z) :=
      integral_congr_ae (he.symm.mono fun _ h => congrArg abs h)
    rw [hEW]
    exact cut_coul_first_add hA.2 hB.2
  refine ⟨hPQ,⟨hA.1.add hB.1,(hA.2.add hB.2).congr he⟩,?_⟩
  unfold cut_sub_stage_error
  exact (add_le_add hSup hL).trans_eq (by dsimp only [U,V]; ac_rfl)

end RieszChaos.ProofsB
