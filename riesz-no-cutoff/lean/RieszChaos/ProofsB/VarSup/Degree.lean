module

public import RieszChaos.ProofsB.VarSup.PowerProduct
public import RieszChaos.ProofsB.VarSup.Majorant

/-! # Degree by degree bounds for the product of the two ordered series -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Function
open scoped ENNReal

variable {X : Type} [MeasurableSpace X]

/-- The degree n+2 coefficient of U*U, with B i the signed term of degree i+1. -/
noncomputable def varSupDegree (μ : Measure X) (B : ℕ → X → X → ℝ) (n : ℕ) (x z : X) :=
  B (n+1) x z + B (n+1) z x +
    ∑ i ∈ Finset.range (n+1), ∫ y, B i y x * B (n-i) y z ∂μ

theorem varSupDegree_meas (μ : Measure X) [IsProbabilityMeasure μ] (B : ℕ → X → X → ℝ)
    (hb : ∀ i, Measurable (uncurry (B i))) (n : ℕ) :
    Measurable (uncurry (varSupDegree μ B n)) := by
  unfold uncurry varSupDegree
  refine ((hb (n+1)).add ((hb (n+1)).comp measurable_swap)).add
    (Finset.measurable_sum _ fun i _ => ?_)
  have hm : Measurable (fun p : (X × X) × X => B i p.2 p.1.1 * B (n-i) p.2 p.1.2) :=
    ((hb i).comp (measurable_snd.prodMk measurable_fst.fst)).mul
      ((hb (n-i)).comp (measurable_snd.prodMk measurable_fst.snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem varSupDegree_le (μ : Measure X) [IsProbabilityMeasure μ]
    (P : X → X → ℝ≥0∞) (hp : Measurable (uncurry P)) (hs : ∀ x y, P x y = P y x)
    (D : ℝ≥0∞) (B : ℕ → X → X → ℝ)
    (hb : ∀ i x z, ‖B i x z‖ₑ ≤ D^(i+1)*varSupPower μ P i x z)
    (n : ℕ) (x z : X) :
    ‖varSupDegree μ B n x z‖ₑ ≤ ((n:ℝ≥0∞)+3)*D^(n+2)*varSupPower μ P (n+1) x z := by
  let b := D^(n+2)*varSupPower μ P (n+1) x z
  have hi (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      ‖∫ y, B i y x * B (n-i) y z ∂μ‖ₑ ≤ b := by
    have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    apply (eNorm_integral_le_lintegral_eNorm _).trans
    have hm : Measurable (fun y => varSupPower μ P i x y * varSupPower μ P (n-i) y z) :=
      (varSupPower_meas μ P hp i).of_uncurry_left.mul
        (varSupPower_meas μ P hp (n-i)).of_uncurry_right
    calc
      _ ≤ ∫⁻ y, D^(n+2) * (varSupPower μ P i x y * varSupPower μ P (n-i) y z) ∂μ := by
        refine lintegral_mono fun y => ?_
        simp only [eNorm_mul]
        refine (mul_le_mul' (hb i y x) (hb (n-i) y z)).trans ?_
        rw [varSupPower_symm μ P hp hs i y x, mul_mul_mul_comm, ← pow_add,
          show i + 1 + (n-i+1) = n+2 by omega]
      _ = b := by
        rw [lintegral_const_mul _ hm, varSupPower_mul μ P hp, Nat.add_sub_of_le hle]
  have hzx : ‖B (n+1) z x‖ₑ ≤ b := by
    unfold b
    rw [varSupPower_symm μ P hp hs (n+1) x z]
    exact hb (n+1) z x
  unfold varSupDegree
  refine (eNorm_add_le _ _).trans ?_
  refine (add_le_add ((eNorm_add_le _ _).trans (add_le_add (hb (n+1) x z) hzx))
    ((eNorm_sum_le _ _).trans (Finset.sum_le_sum hi))).trans ?_
  change b + b + ∑ _ ∈ Finset.range (n+1), b ≤ _
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  unfold b
  exact le_of_eq (by ring)

end RieszChaos.ProofsB
