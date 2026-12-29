module

public import RieszChaos.ProofsB.VarSup.BlockVariance

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace RieszChaos.ProofsB

/-- Centering the block average at its product mean gives a bounded test with
small product second moment and expectation equal to the marginal discrepancy. -/
theorem varSup_block_average {X : Type} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {m : ℕ} (hm : 0 < m)
    (A : Fin m → Set X) (hA : ∀ i, MeasurableSet (A i)) (p q : ℝ)
    (hp : ∀ i, P.real (A i) = p) (hq : ∀ i, Q.real (A i) = q)
    (hind : ∀ i j, i ≠ j → Q.real (A i ∩ A j) = q*q) :
    ∃ g : X → ℝ, Measurable g ∧ (∀ x, |g x| ≤ 1) ∧
      (∫ x, (g x)^2 ∂Q) ≤ (m:ℝ)⁻¹ ∧ (∫ x, g x ∂P) = p-q := by
  classical
  let I (i : Fin m) := (A i).indicator (fun _ => (1 : ℝ))
  let S (x : X) := ∑ i, I i x
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
  have hI0 (i : Fin m) (x : X) : 0 ≤ I i x := by
    by_cases hx : x ∈ A i <;> simp [I, hx]
  have hI1 (i : Fin m) (x : X) : I i x ≤ 1 := by
    by_cases hx : x ∈ A i <;> simp [I, hx]
  have hSm : Measurable S :=
    Finset.measurable_sum _ (fun i _ => measurable_const.indicator (hA i))
  have hS0 (x : X) : 0 ≤ S x := Finset.sum_nonneg fun i _ => hI0 i x
  have hS1 (x : X) : S x ≤ m := by
    calc
      S x ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ => hI1 i x
      _ = m := by simp
  let g (x : X) := (m : ℝ)⁻¹ * S x - q
  refine ⟨g, (measurable_const.mul hSm).sub measurable_const, ?_,
    varSup_block_variance Q hm A hA q hq hind, ?_⟩
  · let i : Fin m := ⟨0, hm⟩
    have hq0 : 0 ≤ q := by rw [← hq i]; exact measureReal_nonneg
    have hq1 : q ≤ 1 := by rw [← hq i]; exact measureReal_le_one
    intro x
    have hmean0 := mul_nonneg (inv_nonneg.mpr hm0.le) (hS0 x)
    have hmean1 := mul_le_mul_of_nonneg_left (hS1 x) (inv_nonneg.mpr hm0.le)
    rw [inv_mul_cancel₀ hm0.ne'] at hmean1
    rw [abs_le]
    dsimp only [g]
    constructor <;> linarith
  · have hI (i : Fin m) : Integrable (I i) P :=
      (integrable_const (1 : ℝ)).indicator (hA i)
    have hS : Integrable S P := integrable_finsetSum _ (fun i _ => hI i)
    have hSi : (∫ x, S x ∂P) = m * p := by
      unfold S
      rw [integral_finsetSum _ (fun i _ => hI i)]
      have hmean (i : Fin m) : (∫ x, I i x ∂P) = p :=
        (integral_indicator_one (hA i)).trans (hp i)
      simp [hmean, nsmul_eq_mul]
    change (∫ x, (m : ℝ)⁻¹ * S x - q ∂P) = p-q
    rw [integral_sub (hS.const_mul _) (integrable_const q), integral_const_mul,
      hSi, integral_const, probReal_univ, one_smul, ← mul_assoc, inv_mul_cancel₀ hm0.ne',
      one_mul]

end RieszChaos.ProofsB
