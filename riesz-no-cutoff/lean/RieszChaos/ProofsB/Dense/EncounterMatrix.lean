module

public import RieszChaos.ProofsB.Dense.OffDiagonalFrame
public import RieszChaos.ProofsB.Dense.PositiveFromDiagonalBudget
public import RieszChaos.Proofs.TbGram2

/-! # Exact matrix realization of the cross-group encounter entries -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Matrix

/-- Exchanging the two variables leaves the time-integrated symmetrized
kernel unchanged, even under the total integral convention. -/
theorem dense_J_kernel_symm {K : ℝ→Phase→Phase→ℝ} (t : ℝ) (x y : Phase) :
    J_kernel K t x y = J_kernel K t y x := by
  unfold J_kernel
  congr 1
  funext s
  simp only [bKernel,symmetrisedKernel,transposedKernel,add_comm]

theorem dense_tbEntry_symm {T : ℝ} {f : ℝ→Phase→ℝ} (H : LinearisedPropagatorData 2 T f)
    (m : ℕ) (t : ℝ) (a b : Phase) :
    tbEntry H m t a b=tbEntry H m t b a := by
  letI := H.finiteMeasure
  let μ := vlasovMeasure f 0
  let F (p : Phase×Phase) := bumpAt m a p.1*bumpAt m b p.2*
    J_kernel (pulledBackKernel 2 f H.Φ) t p.1 p.2
  have he := integral_prod_swap (μ:=μ) (ν:=μ) F
  unfold tbEntry
  calc
    _ = ∫ p : Phase×Phase,F (Prod.swap p) ∂(μ.prod μ) := he.symm
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun p=>by
        change bumpAt m a p.2*bumpAt m b p.1*
          J_kernel (pulledBackKernel 2 f H.Φ) t p.2 p.1 =
          bumpAt m b p.1*bumpAt m a p.2*J_kernel (pulledBackKernel 2 f H.Φ) t p.1 p.2
        rw [dense_J_kernel_symm _ p.2 p.1,mul_comm (bumpAt m a p.2)]

/-- The geometric encounter sum is exactly the squared HS norm of the
off-diagonal block of the finite grid matrix (-J_t). -/
theorem dense_cross_matrix_eq {T : ℝ} {f : ℝ→Phase→ℝ} (H : LinearisedPropagatorData 2 T f)
    (R : ℝ) (m : ℕ) (t : ℝ) (side : Phase→Bool) :
    let n := Fintype.card {x // x∈tbCentres R m}
    let Y : RieszChaos.Proofs.Mat n := fun i j=>-tbEntry H m t (tbCen R m i) (tbCen R m j)
    IsSelfAdjoint Y ∧
      matrixHSSq (RieszChaos.Proofs.denseOffDiag Y (side ∘ tbCen R m)) =
        ∑ q ∈ ((tbCentres R m) ×ˢ (tbCentres R m)).filter (fun p=>side p.1≠side p.2),
          (tbEntry H m t q.1 q.2)^2 := by
  classical
  constructor
  · let Y : RieszChaos.Proofs.Mat (Fintype.card {x // x∈tbCentres R m}) :=
      fun i j=>-tbEntry H m t (tbCen R m i) (tbCen R m j)
    change Y.conjTranspose = Y
    ext i j
    simp only [Matrix.conjTranspose_apply,star_trivial]
    exact congrArg Neg.neg (dense_tbEntry_symm H m t _ _)
  · rw [Finset.sum_filter,Finset.sum_product]
    unfold matrixHSSq
    simp only [RieszChaos.Proofs.denseOffDiag,Function.comp_apply]
    let V (a b : Phase) := if side a=side b then 0 else (tbEntry H m t a b)^2
    have he (a b : Phase) : (if side a=side b then 0 else -tbEntry H m t a b)^2=V a b := by
      by_cases h : side a=side b <;> simp [V,h]
    have hf (a b : Phase) :
        (if side a≠side b then (tbEntry H m t a b)^2 else 0)=V a b := by
      by_cases h : side a=side b <;> simp [V,h]
    simp_rw [he,hf]
    calc
      _ = ∑ i,∑ b ∈ tbCentres R m,V (tbCen R m i) b := by
        exact Finset.sum_congr rfl fun i _=>(sum_tbCen R m (V (tbCen R m i))).symm
      _ = _ := (sum_tbCen R m (fun a=>∑ b ∈ tbCentres R m,V a b)).symm

end RieszChaos.ProofsB
