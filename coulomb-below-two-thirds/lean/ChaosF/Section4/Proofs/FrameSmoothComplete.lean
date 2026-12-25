module
public import ChaosF.Section4.Proofs.FrameSmoothMoments

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Classical
open scoped RealInnerProductSpace

/-- All products of at most seven linear forms are linear combinations
of the finite coordinate-product moments. -/
theorem frame_moment_poly_expand (j : ℕ) (hj : j<8) (w : Fin j→Pos) (x : Pos) :
    (∏ k, inner ℝ (w k) x) =
      ∑ i : Fin j→Fin 3,
        (∏ k,inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ (i k)) (w k)) *
          frameMomentPoly ⟨⟨j,hj⟩,i⟩ x := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hex (k : Fin j) : inner ℝ (w k) x =
      ∑ i : Fin 3, inner ℝ (b i) (w k)*inner ℝ (b i) x := by
    calc _ = inner ℝ (∑ i : Fin 3,inner ℝ (b i) (w k) • b i) x := congrArg (fun y=>inner ℝ y x) (b.sum_repr' (w k)).symm
      _ = _ := by rw [sum_inner]; simp only [real_inner_smul_left]
  calc _ = ∏ k,∑ i : Fin 3, inner ℝ (b i) (w k)*inner ℝ (b i) x :=
      Finset.prod_congr rfl fun k _=>hex k
    _ = ∑ i : Fin j→Fin 3,∏ k,inner ℝ (b (i k)) (w k)*inner ℝ (b (i k)) x := by
      rw [Finset.prod_univ_sum,Fintype.piFinset_univ]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.prod_mul_distrib]
      rfl

theorem frame_moment_zero_all (D : Pos→Pos) (hD : Continuous D)
    (hS : ∀ x,1≤‖x‖→D x=0) (hM : frameMoments D=0) :
    ∀ j<8,∀ w : Fin j→Pos, ∫ x,(∏ i,inner ℝ (w i) x) • D x=0 := by
  intro j hj w
  let c (i : Fin j→Fin 3) := ∏ k,inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ (i k)) (w k)
  let P (i : Fin j→Fin 3) := frameMomentPoly ⟨⟨j,hj⟩,i⟩
  have hi (i : Fin j→Fin 3) : Integrable (fun x=>c i • (P i x • D x)) :=
    (frame_moment_integrable D hD hS ⟨⟨j,hj⟩,i⟩).smul (c i)
  calc
    _ = (∫ x,∑ i : Fin j→Fin 3,c i • (P i x • D x)) := by
      apply integral_congr_ae
      exact ae_of_all _ fun x=>by
        change (∏ i,inner ℝ (w i) x) • D x=∑ i : Fin j→Fin 3,c i • (P i x • D x)
        rw [frame_moment_poly_expand j hj w x,Finset.sum_smul]
        simp only [mul_smul]
        rfl
    _ = ∑ i : Fin j→Fin 3,(∫ x,c i • (P i x • D x)) :=
      integral_finsetSum _ fun i _=>hi i
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [integral_smul]
      have h := congrFun hM ⟨⟨j,hj⟩,i⟩
      change (∫ x,P i x • D x)=0 at h
      rw [h,smul_zero]

/-- Difference of two continuous compactly supported fields whose
finite moment vectors coincide has every required cancellation. -/
theorem frame_moment_sub_zero (D H : Pos→Pos)
    (hD : Continuous D) (hH : Continuous H)
    (hDS : ∀ x,1≤‖x‖→D x=0) (hHS : ∀ x,1≤‖x‖→H x=0)
    (hM : frameMoments D=frameMoments H) :
    ∀ j<8,∀ w : Fin j→Pos, ∫ x,(∏ i,inner ℝ (w i) x) • (D x-H x)=0 := by
  apply frame_moment_zero_all (fun x=>D x-H x) (hD.sub hH)
    (fun x hx=>by rw [hDS x hx,hHS x hx,sub_self])
  funext i
  change (∫ x,frameMomentPoly i x • (D x-H x))=0
  simp_rw [smul_sub]
  rw [integral_sub (frame_moment_integrable D hD hDS i) (frame_moment_integrable H hH hHS i)]
  exact sub_eq_zero.mpr (congrFun hM i)

end ChaosF.Proofs
