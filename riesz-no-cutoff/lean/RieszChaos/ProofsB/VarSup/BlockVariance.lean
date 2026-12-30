module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped BigOperators

/-- The empirical mean of pairwise independent event indicators with a common
mean has mean-square error at most the reciprocal of the block count. -/
theorem varSup_block_variance {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m) (A : Fin m → Set X)
    (hA : ∀ i, MeasurableSet (A i)) (p : ℝ) (hp : ∀ i, μ.real (A i) = p)
    (hind : ∀ i j, i ≠ j → μ.real (A i ∩ A j) = p * p) :
    (∫ x, (((m : ℝ)⁻¹ * ∑ i, (A i).indicator (fun _ => (1 : ℝ)) x) - p)^2 ∂μ)
      ≤ (m : ℝ)⁻¹ := by
  classical
  let I (s : Set X) := s.indicator (fun _ => (1 : ℝ))
  let f (i : Fin m) (x : X) := I (A i) x - p
  have hmi : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hI (s : Set X) (hs : MeasurableSet s) : Integrable (I s) μ :=
    (integrable_const (1 : ℝ)).indicator hs
  have hmean (s : Set X) (hs : MeasurableSet s) : (∫ x, I s x ∂μ) = μ.real s :=
    integral_indicator_one hs
  have hexp (i j : Fin m) (x : X) :
      f i x * f j x = I (A i ∩ A j) x - p * I (A i) x - p * I (A j) x + p * p := by
    by_cases hi : x ∈ A i <;> by_cases hj : x ∈ A j <;>
      simp [f, I, hi, hj] <;> ring
  have hint (i j : Fin m) : Integrable (fun x => f i x * f j x) μ := by
    simp_rw [hexp]
    exact (((hI _ ((hA i).inter (hA j))).sub ((hI _ (hA i)).const_mul p)).sub
      ((hI _ (hA j)).const_mul p)).add (integrable_const (p * p))
  have hprod (i j : Fin m) :
      (∫ x, f i x * f j x ∂μ) = μ.real (A i ∩ A j) - p * p := by
    simp_rw [hexp]
    have hij := hI _ ((hA i).inter (hA j))
    have hi := (hI _ (hA i)).const_mul p
    have hj := (hI _ (hA j)).const_mul p
    have eadd := integral_add ((hij.sub hi).sub hj) (integrable_const (p * p))
    have esub := integral_sub (hij.sub hi) hj
    simp only [Pi.sub_apply] at eadd esub
    rw [eadd, esub, integral_sub hij hi, integral_const_mul, integral_const_mul,
      hmean _ ((hA i).inter (hA j)), hmean _ (hA i), hmean _ (hA j),
      hp i, hp j, integral_const, probReal_univ, one_smul]
    ring
  have hsum (x : X) :
      ((m : ℝ)⁻¹ * ∑ i, I (A i) x) - p = (m : ℝ)⁻¹ * ∑ i, f i x := by
    simp only [f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hmi, one_mul]
  change (∫ x, (((m : ℝ)⁻¹ * ∑ i, I (A i) x) - p)^2 ∂μ) ≤ (m : ℝ)⁻¹
  simp_rw [hsum, mul_pow, pow_two (∑ i, f i _), Finset.sum_mul_sum]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun j _ => hint i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hint _ j), hprod]
  have hrow (i : Fin m) : ∑ j, (μ.real (A i ∩ A j) - p * p) = p - p * p := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [inter_self, hp i]
    · intro j _ hji
      rw [hind i j hji.symm, sub_self]
  simp_rw [hrow]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hp1 : p ≤ 1 := by
    let i : Fin m := ⟨0, hm⟩
    rw [← hp i]
    exact measureReal_le_one
  calc
    ((m : ℝ)⁻¹)^2 * ((m : ℝ) * (p - p * p)) ≤ ((m : ℝ)⁻¹)^2 * ((m : ℝ) * 1) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg p]) (by positivity)) (sq_nonneg _)
    _ = (m : ℝ)⁻¹ := by field_simp

end RieszChaos.ProofsB
