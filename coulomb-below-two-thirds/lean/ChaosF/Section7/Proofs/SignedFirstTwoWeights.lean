module

public import ChaosF.Section7.Proofs.SignedImpulseAlgebra
public import ChaosF.Section7.Proofs.SignedSuffixKernel

@[expose] public section
namespace ChaosF.S7
open S6

/-- The uncluttered linear tuple weight before the common factor of
one `τ`. Both possible impulse placements are retained. -/
noncomputable def signedLinearTupleWeight {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (Zh : Config N) (i j : Fin N) : ℝ :=
    ∑ k ∈ (Finset.univ.erase i).erase j, Hw F L Zh i k * (‖Jhat F L χ Zh i‖+‖Jhat F L χ Zh k‖)

theorem signed_linear_tuple_budget {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (Zh : Config N) (E : Finset (Fin N × Fin N)) :
    (∑ e ∈ E, edgeDprime (F:=F) L χ Zh e) = scTau N *
      ((∑ e∈E, signedLinearTupleWeight (F:=F) L χ Zh e.1 e.2) +
        (∑ e∈E, signedLinearTupleWeight (F:=F) L χ Zh e.2 e.1)) := by
  unfold edgeDprime dprime signedLinearTupleWeight
  rw [mul_add,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]

/-- The two-source test before the common factor of `τ²`. Its diagonal
must be handled by the second moment of a single suffix kernel. -/
noncomputable def signedSquareTupleWeight {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (Zh : Config N) (i j : Fin N) : ℝ :=
    let S := (Finset.univ.erase i).erase j
    let J := fun k => ‖Jhat F L χ Zh k‖
    ∑ k∈S, ∑ l∈S, Hw F L Zh i k*Hw F L Zh i l*(2*(J i)^2+(J k)^2+(J l)^2)

theorem signed_square_tuple_budget {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (Zh : Config N) (E : Finset (Fin N × Fin N)) :
    (∑ e∈E, (edgeDprime (F:=F) L χ Zh e)^2) ≤ 2*scTau N^2 *
      ((∑ e∈E, signedSquareTupleWeight (F:=F) L χ Zh e.1 e.2) +
        (∑ e∈E, signedSquareTupleWeight (F:=F) L χ Zh e.2 e.1)) := by
  calc
    _ ≤ ∑ e∈E, 2*((dprime F L χ Zh e.1 e.2)^2+(dprime F L χ Zh e.2 e.1)^2) := by
      apply Finset.sum_le_sum
      intro e _
      unfold edgeDprime
      nlinarith [sq_nonneg (dprime F L χ Zh e.1 e.2-dprime F L χ Zh e.2 e.1)]
    _ ≤ ∑ e∈E, 2*(scTau N^2*signedSquareTupleWeight (F:=F) L χ Zh e.1 e.2+
        scTau N^2*signedSquareTupleWeight (F:=F) L χ Zh e.2 e.1) := by
      exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
        (add_le_add (signed_dprime_squared_terms L χ Zh e.1 e.2)
          (signed_dprime_squared_terms L χ Zh e.2 e.1)) (by norm_num)
    _ = _ := by
      simp only [mul_add,Finset.mul_sum,Finset.sum_add_distrib,mul_assoc]

end ChaosF.S7
