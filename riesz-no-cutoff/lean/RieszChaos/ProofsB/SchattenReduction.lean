module

public import RieszChaos.Setting.C2Profile
public import RieszChaos.ProofsB.SigmaReduction
public import RieszChaos.ProofsB.HSVolterra
public import RieszChaos.Estimates.SchattenDefs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Schatten-4 route to `lem:schatten` (`lemma_schatten`)

This file contains:

* the Hilbert--Schmidt norm calculus for `IsHilbertSchmidt` along a Hilbert
  basis (`hsNorm_sq_eq_tsum_basis`, adjoint invariance, composition bounds,
  triangle inequality);
* the noncommutative Holder inequality for the custom Schatten-4 class:
  the product of two `IsSchatten4` operators is Hilbert--Schmidt with
  `‖AB‖_HS ≤ ‖A‖_{S4} ‖B‖_{S4}` (`schatten4_comp_hs`);
* uniform propagator bounds and strong continuity from the Volterra
  integral equation (`U_norm_bound`, `U_continuousOn_apply`);
* the Hilbert--Schmidt bound `‖H_t‖_HS ≤ C4 CU t²` for
  `H_t = U_{t,0} - 1 + ∫_0^t T_s ds`, and the algebraic reduction of the two
  remainders `A_t + J_t` and `Σ_t - 1 + J_t` to `H_t` and the Schatten-4
  inputs (`SchattenInputs`);
* `lemma_schatten_reduction`, reducing the frozen statement `lemma_schatten`
  to the packaged Schatten-4 inputs `SchattenInputs`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB

open RieszChaos

universe u

section HSCalculus

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Squared Hilbert--Schmidt norm evaluated along an arbitrary Hilbert basis. -/
lemma hsNorm_sq_eq_tsum_basis {ι : Type*} (b : HilbertBasis ι ℝ E)
    {A : E →L[ℝ] E} (hA : IsHilbertSchmidt A) :
    hsNorm A hA ^ 2 = ∑' i, ‖A (b i)‖ ^ 2 := by
  rw [hsNorm_sq]
  unfold hsNormSq
  exact hsNormSqAlong_eq_of_basis (hsBasis A hA) b A (hsBasis_summable A hA)
    (ps_IsHilbertSchmidt_summable_along hA b)

/-- The Hilbert--Schmidt norm does not depend on the chosen summability proof. -/
lemma hsNorm_congr_proof {A : E →L[ℝ] E} (h1 h2 : IsHilbertSchmidt A) :
    hsNorm A h1 = hsNorm A h2 := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E)
  have hsq1 := hsNorm_sq_eq_tsum_basis b h1
  have hsq2 := hsNorm_sq_eq_tsum_basis b h2
  have hsq : hsNorm A h1 ^ 2 = hsNorm A h2 ^ 2 := hsq1.trans hsq2.symm
  nlinarith [hsNorm_nonneg A h1, hsNorm_nonneg A h2]

/-- Hilbert--Schmidt norm is invariant under equality of operators. -/
lemma hsNorm_congr_op {A B : E →L[ℝ] E} (h : A = B)
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B) :
    hsNorm A hA = hsNorm B hB := by
  subst h
  exact hsNorm_congr_proof hA hB

/-- Adjoint preserves the squared Hilbert--Schmidt basis sum (double Parseval). -/
lemma hsNorm_tsum_adjoint_sq_eq {ι : Type*} (b : HilbertBasis ι ℝ E)
    (A : E →L[ℝ] E) (hb : Summable fun i => ‖A (b i)‖ ^ 2) :
    ∑' i, ‖(A†) (b i)‖ ^ 2 = ∑' i, ‖A (b i)‖ ^ 2 := by
  let f : ι → ι → ℝ := fun i j => ‖⟪b j, A (b i)⟫_ℝ‖ ^ 2
  have hf_slice : ∀ i, Summable (f i) := fun i => b.summable_norm_inner_sq (A (b i))
  have hf_outer : Summable fun i => ∑' j, f i j := by
    simpa only [f, b.tsum_norm_inner_sq] using hb
  have hf_prod : Summable (fun p : ι × ι => f p.1 p.2) :=
    (summable_prod_of_nonneg (f := fun p : ι × ι => f p.1 p.2)
      (fun _ => sq_nonneg _)).2 ⟨hf_slice, hf_outer⟩
  have hf_uncurry : Summable (Function.uncurry f) := hf_prod
  calc
    ∑' i, ‖(A†) (b i)‖ ^ 2 = ∑' j, ∑' i, f i j := by
      apply tsum_congr
      intro j
      calc
        ‖(A†) (b j)‖ ^ 2 = ∑' i, ‖⟪b i, (A†) (b j)⟫_ℝ‖ ^ 2 :=
          (b.tsum_norm_inner_sq ((A†) (b j))).symm
        _ = ∑' i, f i j := by
          apply tsum_congr
          intro i
          simp only [f]
          rw [← ContinuousLinearMap.adjoint_inner_left A (b i) (b j), real_inner_comm]
    _ = ∑' i, ∑' j, f i j := Summable.tsum_comm hf_uncurry
    _ = ∑' i, ‖A (b i)‖ ^ 2 := by
      apply tsum_congr
      intro i
      exact b.tsum_norm_inner_sq (A (b i))

/-- Adjoint preserves the Hilbert--Schmidt norm. -/
lemma hsNorm_adjoint_eq (A : E →L[ℝ] E) (hA : IsHilbertSchmidt A) :
    hsNorm (A†) (ps_isHilbertSchmidt_adjoint A hA) = hsNorm A hA := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E)
  have h1 : hsNorm (A†) (ps_isHilbertSchmidt_adjoint A hA) ^ 2 =
      ∑' i, ‖(A†) (b i)‖ ^ 2 :=
    hsNorm_sq_eq_tsum_basis b (ps_isHilbertSchmidt_adjoint A hA)
  have h2 : hsNorm A hA ^ 2 = ∑' i, ‖A (b i)‖ ^ 2 :=
    hsNorm_sq_eq_tsum_basis b hA
  have hsum := ps_IsHilbertSchmidt_summable_along hA b
  have heq : ∑' i, ‖(A†) (b i)‖ ^ 2 = ∑' i, ‖A (b i)‖ ^ 2 :=
    hsNorm_tsum_adjoint_sq_eq b A hsum
  have hsq : hsNorm (A†) (ps_isHilbertSchmidt_adjoint A hA) ^ 2 = hsNorm A hA ^ 2 :=
    h1.trans (heq.trans h2.symm)
  nlinarith [hsNorm_nonneg (A†) (ps_isHilbertSchmidt_adjoint A hA), hsNorm_nonneg A hA]

/-- Norm of the adjoint in the operator norm. -/
lemma norm_adjoint_eq' (A : E →L[ℝ] E) : ‖A†‖ = ‖A‖ := by simp

/-- Left composition by a bounded operator: Hilbert--Schmidt membership and
norm bound. -/
lemma isHilbertSchmidt_comp_bounded_left (A B : E →L[ℝ] E)
    (hB : IsHilbertSchmidt B) :
    IsHilbertSchmidt (A ∘L B) ∧
      ∀ h, hsNorm (A ∘L B) h ≤ ‖A‖ * hsNorm B hB := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E)
  have hB_sum : Summable fun i => ‖B (b i)‖ ^ 2 :=
    ps_IsHilbertSchmidt_summable_along hB b
  have hle : ∀ i, ‖(A ∘L B) (b i)‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖B (b i)‖ ^ 2 := by
    intro i
    change ‖A (B (b i))‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖B (b i)‖ ^ 2
    calc ‖A (B (b i))‖ ^ 2 ≤ (‖A‖ * ‖B (b i)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2
      _ = ‖A‖ ^ 2 * ‖B (b i)‖ ^ 2 := by ring
  have hsum : Summable fun i => ‖(A ∘L B) (b i)‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle ((hB_sum.mul_left (‖A‖ ^ 2)))
  have hBA : IsHilbertSchmidt (A ∘L B) := ⟨ι, b, hsum⟩
  refine ⟨hBA, fun h => ?_⟩
  have hsq : hsNorm (A ∘L B) h ^ 2 ≤ (‖A‖ * hsNorm B hB) ^ 2 := by
    rw [hsNorm_sq_eq_tsum_basis b h, mul_pow, hsNorm_sq_eq_tsum_basis b hB]
    calc ∑' i, ‖(A ∘L B) (b i)‖ ^ 2
        ≤ ∑' i, ‖A‖ ^ 2 * ‖B (b i)‖ ^ 2  := Summable.tsum_le_tsum hle hsum ((hB_sum.mul_left (‖A‖ ^ 2)))
      _ = ‖A‖ ^ 2 * ∑' i, ‖B (b i)‖ ^ 2 := tsum_mul_left
  have h1 := hsNorm_nonneg (A ∘L B) h
  have h2 : 0 ≤ ‖A‖ * hsNorm B hB := mul_nonneg (norm_nonneg A) (hsNorm_nonneg B hB)
  nlinarith [hsq, h1, h2]

/-- Right composition by a bounded operator: Hilbert--Schmidt membership and
norm bound. -/
lemma isHilbertSchmidt_comp_bounded_right (A B : E →L[ℝ] E)
    (hA : IsHilbertSchmidt A) :
    IsHilbertSchmidt (A ∘L B) ∧
      ∀ h, hsNorm (A ∘L B) h ≤ ‖B‖ * hsNorm A hA := by
  obtain ⟨hBA, hbound⟩ := isHilbertSchmidt_comp_bounded_left (B†) (A†)
    (ps_isHilbertSchmidt_adjoint A hA)
  have hrew : (A ∘L B)† = B† ∘L A† := ContinuousLinearMap.adjoint_comp A B
  have hAB : IsHilbertSchmidt (A ∘L B) := by
    have := ps_isHilbertSchmidt_adjoint (B† ∘L A†) hBA
    rwa [← hrew, ContinuousLinearMap.adjoint_adjoint] at this
  refine ⟨hAB, fun h => ?_⟩
  calc hsNorm (A ∘L B) h
      = hsNorm ((A ∘L B)†) (ps_isHilbertSchmidt_adjoint (A ∘L B) h) :=
        (hsNorm_adjoint_eq (A ∘L B) h).symm
    _ ≤ ‖B†‖ * hsNorm (A†) (ps_isHilbertSchmidt_adjoint A hA) := by
        have hh : IsHilbertSchmidt ((A ∘L B)†) := ps_isHilbertSchmidt_adjoint (A ∘L B) h
        have hh' : IsHilbertSchmidt (B† ∘L A†) := by rwa [hrew] at hh
        calc hsNorm ((A ∘L B)†) hh
            = hsNorm (B† ∘L A†) hh' := hsNorm_congr_op hrew hh hh'
          _ ≤ ‖B†‖ * hsNorm (A†) (ps_isHilbertSchmidt_adjoint A hA) := hbound hh'
    _ = ‖B‖ * hsNorm A hA := by rw [norm_adjoint_eq', hsNorm_adjoint_eq]

/-- Left composition norm bound for a given Hilbert--Schmidt proof. -/
lemma hsNorm_comp_left_le {A B : E →L[ℝ] E} (hB : IsHilbertSchmidt B)
    (hAB : IsHilbertSchmidt (A ∘L B)) :
    hsNorm (A ∘L B) hAB ≤ ‖A‖ * hsNorm B hB :=
  (isHilbertSchmidt_comp_bounded_left A B hB).2 hAB

/-- Right composition norm bound for a given Hilbert--Schmidt proof. -/
lemma hsNorm_comp_right_le {A B : E →L[ℝ] E} (hA : IsHilbertSchmidt A)
    (hAB : IsHilbertSchmidt (A ∘L B)) :
    hsNorm (A ∘L B) hAB ≤ ‖B‖ * hsNorm A hA :=
  (isHilbertSchmidt_comp_bounded_right A B hA).2 hAB

end HSCalculus


section HSHolder

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Cauchy--Schwarz for summable square sequences of nonnegative reals. -/
lemma summable_mul_of_sq_summable {ι : Type*} {a b : ι → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i)
    (ha : Summable fun i => a i ^ 2) (hb : Summable fun i => b i ^ 2) :
    Summable fun i => a i * b i := by
  refine summable_of_sum_le (c := Real.sqrt (∑' i, a i ^ 2) * Real.sqrt (∑' i, b i ^ 2))
    (fun i => mul_nonneg (ha0 i) (hb0 i)) ?_
  intro s
  have hcs : (∑ i ∈ s, a i * b i) ^ 2 ≤
      (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq s a b
  have hs0 : 0 ≤ ∑ i ∈ s, a i * b i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (ha0 i) (hb0 i)
  have hA : ∑ i ∈ s, a i ^ 2 ≤ ∑' i, a i ^ 2 :=
    Summable.sum_le_tsum s (fun i _ => sq_nonneg _) ha
  have hB : ∑ i ∈ s, b i ^ 2 ≤ ∑' i, b i ^ 2 :=
    Summable.sum_le_tsum s (fun i _ => sq_nonneg _) hb
  have hAA : 0 ≤ ∑' i, a i ^ 2 := tsum_nonneg (fun i => sq_nonneg _)
  have hBB : 0 ≤ ∑' i, b i ^ 2 := tsum_nonneg (fun i => sq_nonneg _)
  have hle : (∑ i ∈ s, a i * b i) ^ 2 ≤
      (Real.sqrt (∑' i, a i ^ 2) * Real.sqrt (∑' i, b i ^ 2)) ^ 2 := by
    calc (∑ i ∈ s, a i * b i) ^ 2
        ≤ (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) := hcs
      _ ≤ (∑' i, a i ^ 2) * (∑' i, b i ^ 2) :=
          mul_le_mul hA hB (Finset.sum_nonneg fun i _ => sq_nonneg _) hAA
      _ = (Real.sqrt (∑' i, a i ^ 2) * Real.sqrt (∑' i, b i ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hAA, Real.sq_sqrt hBB]
  have hR0 : 0 ≤ Real.sqrt (∑' i, a i ^ 2) * Real.sqrt (∑' i, b i ^ 2) := by positivity
  nlinarith [hle, hs0, hR0]

/-- Pre-Hilbert--Schmidt inner product of two Hilbert--Schmidt operators,
evaluated along a fixed Hilbert basis. -/
noncomputable def hsInner {ι : Type*} (b : HilbertBasis ι ℝ E)
    (U V : E →L[ℝ] E) : ℝ :=
  ∑' i, ⟪U (b i), V (b i)⟫_ℝ

/-- Absolute convergence of the Hilbert--Schmidt inner product series. -/
lemma hsInner_summable_norm {ι : Type*} (b : HilbertBasis ι ℝ E)
    {U V : E →L[ℝ] E} (hU : IsHilbertSchmidt U) (hV : IsHilbertSchmidt V) :
    Summable fun i => |⟪U (b i), V (b i)⟫_ℝ| := by
  have hU2 : Summable fun i => ‖U (b i)‖ ^ 2 := ps_IsHilbertSchmidt_summable_along hU b
  have hV2 : Summable fun i => ‖V (b i)‖ ^ 2 := ps_IsHilbertSchmidt_summable_along hV b
  have hmul : Summable fun i => ‖U (b i)‖ * ‖V (b i)‖ :=
    summable_mul_of_sq_summable (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hU2 hV2
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun i => ?_) hmul
  exact abs_real_inner_le_norm (U (b i)) (V (b i))

/-- Cauchy--Schwarz inequality for the Hilbert--Schmidt inner product. -/
lemma hsInner_cauchy_schwarz {ι : Type*} (b : HilbertBasis ι ℝ E)
    {U V : E →L[ℝ] E} (hU : IsHilbertSchmidt U) (hV : IsHilbertSchmidt V) :
    |hsInner b U V| ≤ hsNorm U hU * hsNorm V hV := by
  have hUnorm : Summable fun i => |⟪U (b i), V (b i)⟫_ℝ| :=
    hsInner_summable_norm b hU hV
  have hU2 : Summable fun i => ‖U (b i)‖ ^ 2 := ps_IsHilbertSchmidt_summable_along hU b
  have hV2 : Summable fun i => ‖V (b i)‖ ^ 2 := ps_IsHilbertSchmidt_summable_along hV b
  have hmul : Summable fun i => ‖U (b i)‖ * ‖V (b i)‖ :=
    summable_mul_of_sq_summable (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hU2 hV2
  have hUnorm' : Summable fun i => ‖⟪U (b i), V (b i)⟫_ℝ‖ := by
    simpa [Real.norm_eq_abs] using hUnorm
  have h1 : |hsInner b U V| ≤ ∑' i, |⟪U (b i), V (b i)⟫_ℝ| := by
    unfold hsInner
    have := norm_tsum_le_tsum_norm hUnorm'
    simpa [Real.norm_eq_abs] using this
  have h2 : ∑' i, |⟪U (b i), V (b i)⟫_ℝ| ≤ ∑' i, ‖U (b i)‖ * ‖V (b i)‖ := by
    refine Summable.tsum_le_tsum (fun i => ?_) hUnorm hmul
    exact abs_real_inner_le_norm (U (b i)) (V (b i))
  have h3 : ∑' i, ‖U (b i)‖ * ‖V (b i)‖ ≤
      Real.sqrt (∑' i, ‖U (b i)‖ ^ 2) * Real.sqrt (∑' i, ‖V (b i)‖ ^ 2) := by
    refine Real.tsum_le_of_sum_le (f := fun i => ‖U (b i)‖ * ‖V (b i)‖)
      (fun i => mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
    intro s
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖U (b i)‖) (fun i => ‖V (b i)‖)
    have hA : ∑ i ∈ s, ‖U (b i)‖ ^ 2 ≤ ∑' i, ‖U (b i)‖ ^ 2 :=
      Summable.sum_le_tsum s (fun i _ => sq_nonneg _) hU2
    have hB : ∑ i ∈ s, ‖V (b i)‖ ^ 2 ≤ ∑' i, ‖V (b i)‖ ^ 2 :=
      Summable.sum_le_tsum s (fun i _ => sq_nonneg _) hV2
    have hAA : 0 ≤ ∑' i, ‖U (b i)‖ ^ 2 := tsum_nonneg (fun i => sq_nonneg _)
    have hBB : 0 ≤ ∑' i, ‖V (b i)‖ ^ 2 := tsum_nonneg (fun i => sq_nonneg _)
    have hs0 : 0 ≤ ∑ i ∈ s, ‖U (b i)‖ * ‖V (b i)‖ :=
      Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hR0 : 0 ≤ Real.sqrt (∑' i, ‖U (b i)‖ ^ 2) * Real.sqrt (∑' i, ‖V (b i)‖ ^ 2) := by
      positivity
    have hle : (∑ i ∈ s, ‖U (b i)‖ * ‖V (b i)‖) ^ 2 ≤
        (Real.sqrt (∑' i, ‖U (b i)‖ ^ 2) * Real.sqrt (∑' i, ‖V (b i)‖ ^ 2)) ^ 2 := by
      calc (∑ i ∈ s, ‖U (b i)‖ * ‖V (b i)‖) ^ 2
          ≤ (∑ i ∈ s, ‖U (b i)‖ ^ 2) * (∑ i ∈ s, ‖V (b i)‖ ^ 2) := hcs
        _ ≤ (∑' i, ‖U (b i)‖ ^ 2) * (∑' i, ‖V (b i)‖ ^ 2) :=
            mul_le_mul hA hB (Finset.sum_nonneg fun i _ => sq_nonneg _) hAA
        _ = (Real.sqrt (∑' i, ‖U (b i)‖ ^ 2) * Real.sqrt (∑' i, ‖V (b i)‖ ^ 2)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hAA, Real.sq_sqrt hBB]
    nlinarith [hle, hs0, hR0]
  have hUeq : ∑' i, ‖U (b i)‖ ^ 2 = hsNorm U hU ^ 2 :=
    (hsNorm_sq_eq_tsum_basis b hU).symm
  have hVeq : ∑' i, ‖V (b i)‖ ^ 2 = hsNorm V hV ^ 2 :=
    (hsNorm_sq_eq_tsum_basis b hV).symm
  rw [hUeq, hVeq] at h3
  have hU0 := hsNorm_nonneg U hU
  have hV0 := hsNorm_nonneg V hV
  have hsqrtU : Real.sqrt (hsNorm U hU ^ 2) = hsNorm U hU := Real.sqrt_sq hU0
  have hsqrtV : Real.sqrt (hsNorm V hV ^ 2) = hsNorm V hV := Real.sqrt_sq hV0
  rw [hsqrtU, hsqrtV] at h3
  exact h1.trans (h2.trans h3)


/-- The Hilbert--Schmidt inner product of an operator with itself is its
squared Hilbert--Schmidt norm. -/
lemma hsInner_self_eq {ι : Type*} (b : HilbertBasis ι ℝ E)
    {U : E →L[ℝ] E} (hU : IsHilbertSchmidt U) :
    hsInner b U U = hsNorm U hU ^ 2 := by
  unfold hsInner
  have hfun : (fun i => ⟪U (b i), U (b i)⟫_ℝ) = fun i => ‖U (b i)‖ ^ 2 := by
    funext i
    rw [real_inner_self_eq_norm_sq]
  rw [hfun]
  exact (hsNorm_sq_eq_tsum_basis b hU).symm

/-- Summability of the (non-absolute) Hilbert--Schmidt inner product series. -/
lemma hsInner_summable {ι : Type*} (b : HilbertBasis ι ℝ E)
    {U V : E →L[ℝ] E} (hU : IsHilbertSchmidt U) (hV : IsHilbertSchmidt V) :
    Summable fun i => ⟪U (b i), V (b i)⟫_ℝ :=
  (hsInner_summable_norm b hU hV).of_abs

/-- Additivity of the Hilbert--Schmidt inner product in the second argument. -/
lemma hsInner_add_right {ι : Type*} (b : HilbertBasis ι ℝ E)
    {U V W : E →L[ℝ] E} (hU : IsHilbertSchmidt U) (hV : IsHilbertSchmidt V)
    (hW : IsHilbertSchmidt W) :
    hsInner b U (V + W) = hsInner b U V + hsInner b U W := by
  unfold hsInner
  have h1 := hsInner_summable b hU hV
  have h2 := hsInner_summable b hU hW
  have hfun : (fun i => ⟪U (b i), (V + W) (b i)⟫_ℝ) =
      fun i => ⟪U (b i), V (b i)⟫_ℝ + ⟪U (b i), W (b i)⟫_ℝ := by
    funext i
    change ⟪U (b i), V (b i) + W (b i)⟫_ℝ = _
    rw [inner_add_right]
  rw [hfun, Summable.tsum_add h1 h2]

/-- Additivity of the Hilbert--Schmidt inner product in the first argument. -/
lemma hsInner_add_left {ι : Type*} (b : HilbertBasis ι ℝ E)
    {U V W : E →L[ℝ] E} (hU : IsHilbertSchmidt U) (hV : IsHilbertSchmidt V)
    (hW : IsHilbertSchmidt W) :
    hsInner b (U + V) W = hsInner b U W + hsInner b V W := by
  unfold hsInner
  have h1 := hsInner_summable b hU hW
  have h2 := hsInner_summable b hV hW
  have hfun : (fun i => ⟪(U + V) (b i), W (b i)⟫_ℝ) =
      fun i => ⟪U (b i), W (b i)⟫_ℝ + ⟪V (b i), W (b i)⟫_ℝ := by
    funext i
    change ⟪U (b i) + V (b i), W (b i)⟫_ℝ = _
    rw [inner_add_left]
  rw [hfun, Summable.tsum_add h1 h2]

/-- Hilbert--Schmidt inner product of two self-adjoint rank-one operators. -/
lemma hsInner_rankOne_self {ι : Type*} (b : HilbertBasis ι ℝ E) (x y : E) :
    hsInner b (InnerProductSpace.rankOne ℝ x x) (InnerProductSpace.rankOne ℝ y y) =
      ⟪x, y⟫_ℝ ^ 2 := by
  unfold hsInner
  have hterm : (fun i => ⟪InnerProductSpace.rankOne ℝ x x (b i),
        InnerProductSpace.rankOne ℝ y y (b i)⟫_ℝ) =
      fun i => ⟪x, y⟫_ℝ * (⟪x, b i⟫_ℝ * ⟪b i, y⟫_ℝ) := by
    funext i
    rw [InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
      inner_smul_left, inner_smul_right]
    simp
    rw [real_inner_comm (b i) y]
    ring
  have hsum : Summable fun i => ⟪x, b i⟫_ℝ * ⟪b i, y⟫_ℝ :=
    b.summable_inner_mul_inner x y
  rw [hterm, tsum_mul_left, b.tsum_inner_mul_inner x y, sq]

/-- Hilbert--Schmidt norm of a self-adjoint rank-one operator. -/
lemma hsNorm_rankOne_self {ι : Type*} (b : HilbertBasis ι ℝ E) (x : E)
    (hx : IsHilbertSchmidt (InnerProductSpace.rankOne ℝ x x)) :
    hsNorm (InnerProductSpace.rankOne ℝ x x) hx = ‖x‖ ^ 2 := by
  have hsq := hsNorm_sq_eq_tsum_basis b hx
  have hsum : (∑' i, ‖InnerProductSpace.rankOne ℝ x x (b i)‖ ^ 2) = ‖x‖ ^ 4 := by
    have hfun : (fun i => ‖InnerProductSpace.rankOne ℝ x x (b i)‖ ^ 2) =
        fun i => ‖x‖ ^ 2 * ‖⟪b i, x⟫_ℝ‖ ^ 2 := by
      funext i
      rw [InnerProductSpace.rankOne_apply, real_inner_comm x (b i)]
      simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    rw [hfun, tsum_mul_left, b.tsum_norm_inner_sq x]
    ring
  have hsq' : hsNorm (InnerProductSpace.rankOne ℝ x x) hx ^ 2 = (‖x‖ ^ 2) ^ 2 := by
    rw [hsq, hsum]; ring
  nlinarith [hsNorm_nonneg (InnerProductSpace.rankOne ℝ x x) hx, sq_nonneg ‖x‖,
    norm_nonneg x]

/-- Finite sums of Hilbert--Schmidt operators are Hilbert--Schmidt. -/
lemma isHilbertSchmidt_finset_sum {κ : Type*} (s : Finset κ)
    (f : κ → E →L[ℝ] E) (hf : ∀ i ∈ s, IsHilbertSchmidt (f i)) :
    IsHilbertSchmidt (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHilbertSchmidt_zero (E := E)
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact ps_isHilbertSchmidt_add _ _ (hf a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Hilbert--Schmidt inner product against a finite sum, expanded. -/
lemma hsInner_finset_sum_right {κ ι : Type*} (b : HilbertBasis ι ℝ E)
    (s : Finset κ) (f : κ → E →L[ℝ] E) {U : E →L[ℝ] E}
    (hU : IsHilbertSchmidt U) (hf : ∀ i ∈ s, IsHilbertSchmidt (f i)) :
    hsInner b U (∑ i ∈ s, f i) = ∑ i ∈ s, hsInner b U (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hsInner]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hsumHS : IsHilbertSchmidt (∑ i ∈ s, f i) :=
        isHilbertSchmidt_finset_sum s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hfa : IsHilbertSchmidt (f a) := hf a (Finset.mem_insert_self a s)
      rw [hsInner_add_right b hU hfa hsumHS, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]



/-- Additivity of the Hilbert--Schmidt inner product in the first argument. -/
lemma hsInner_finset_sum_left {κ ι : Type*} (b : HilbertBasis ι ℝ E)
    (s : Finset κ) (f : κ → E →L[ℝ] E) {U : E →L[ℝ] E}
    (hU : IsHilbertSchmidt U) (hf : ∀ i ∈ s, IsHilbertSchmidt (f i)) :
    hsInner b (∑ i ∈ s, f i) U = ∑ i ∈ s, hsInner b (f i) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hsInner]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hsumHS : IsHilbertSchmidt (∑ i ∈ s, f i) :=
        isHilbertSchmidt_finset_sum s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hfa : IsHilbertSchmidt (f a) := hf a (Finset.mem_insert_self a s)
      rw [hsInner_add_left b hfa hsumHS hU,
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Hilbert--Schmidt inner product against a self-adjoint rank-one operator. -/
lemma hsInner_rankOne_self_right {ι : Type*} (b : HilbertBasis ι ℝ E)
    {X : E →L[ℝ] E} (hX : IsHilbertSchmidt X) (v : E) :
    hsInner b X (InnerProductSpace.rankOne ℝ v v) = ⟪(X†) v, v⟫_ℝ := by
  unfold hsInner
  have hfun : (fun i => ⟪X (b i), InnerProductSpace.rankOne ℝ v v (b i)⟫_ℝ) =
      fun i => ⟪(X†) v, b i⟫_ℝ * ⟪b i, v⟫_ℝ := by
    funext i
    rw [InnerProductSpace.rankOne_apply, inner_smul_right,
      ← ContinuousLinearMap.adjoint_inner_right X (b i) v]
    rw [show ⟪v, b i⟫_ℝ = ⟪b i, v⟫_ℝ from real_inner_comm (b i) v]
    rw [show ⟪b i, (X†) v⟫_ℝ = ⟪(X†) v, b i⟫_ℝ from (real_inner_comm (b i) ((X†) v)).symm]
    ring
  rw [hfun, b.tsum_inner_mul_inner ((X†) v) v]

/-- Summability of the double family `⟪B e_j, B e_k⟫²` along a Hilbert basis
whenever `B` is Schatten-4. -/
lemma summable_inner_comp_sq_prod {ι : Type*} (b : HilbertBasis ι ℝ E)
    (B : E →L[ℝ] E) (hB : IsHilbertSchmidt (B† ∘L B)) :
    Summable fun p : ι × ι => ⟪B (b p.1), B (b p.2)⟫_ℝ ^ 2 := by
  let g : ι → ι → ℝ := fun j k => ⟪B (b j), B (b k)⟫_ℝ ^ 2
  have hg_first : ∀ j, Summable fun k => g j k := by
    intro j
    have h1 : Summable fun k => |⟪b k, (B† ∘L B) (b j)⟫_ℝ| ^ 2 := by
      simpa [sq_abs] using b.summable_norm_inner_sq ((B† ∘L B) (b j))
    refine h1.congr (fun k => ?_)
    simp only [g]
    have h : |⟪b k, (B†) (B (b j))⟫_ℝ| = |⟪B (b j), B (b k)⟫_ℝ| := by
      rw [ContinuousLinearMap.adjoint_inner_right B (b k) (B (b j)), real_inner_comm (B (b j)) (B (b k))]
    rw [show (B† ∘L B) (b j) = (B†) (B (b j)) from rfl]
    simp only [sq_abs, h]
  have hrow : ∀ j, (∑' k, g j k) = ‖(B† ∘L B) (b j)‖ ^ 2 := by
    intro j
    rw [← b.tsum_norm_inner_sq ((B† ∘L B) (b j))]
    apply tsum_congr
    intro k
    simp only [g]
    have h : ⟪B (b j), B (b k)⟫_ℝ = ⟪b k, (B†) (B (b j))⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_right B (b k) (B (b j))]
      exact (real_inner_comm (B (b j)) (B (b k))).symm
    rw [h]
    change ⟪b k, (B†) (B (b j))⟫_ℝ ^ 2 = ‖⟪b k, (B†) (B (b j))⟫_ℝ‖ ^ 2
    rw [Real.norm_eq_abs, sq_abs]
  refine (summable_prod_of_nonneg (f := fun p : ι × ι => g p.1 p.2)
    (fun _ => sq_nonneg _)).2 ⟨hg_first, ?_⟩
  have heq : (fun j => ∑' k, g j k) = fun j => ‖(B† ∘L B) (b j)‖ ^ 2 := funext hrow
  rw [heq]
  exact ps_IsHilbertSchmidt_summable_along hB b

/-- Double Parseval identity for the composition square:
`∑_{j,k} ⟪B e_j, B e_k⟫² = ‖B†B‖_HS²`. -/
lemma tsum_tsum_inner_comp_sq {ι : Type*} (b : HilbertBasis ι ℝ E)
    (B : E →L[ℝ] E) (hB : IsHilbertSchmidt (B† ∘L B)) :
    (∑' j, ∑' k, ⟪B (b j), B (b k)⟫_ℝ ^ 2) =
      hsNorm (B† ∘L B) hB ^ 2 := by
  let g : ι → ι → ℝ := fun j k => ⟪B (b j), B (b k)⟫_ℝ ^ 2
  have hg_first : ∀ j, Summable fun k => g j k := by
    intro j
    have hprod := summable_inner_comp_sq_prod b B hB
    exact hprod.comp_injective (i := fun k : ι => ((j, k) : ι × ι))
      (fun a b h => congrArg Prod.snd h)
  have hrow : ∀ j, (∑' k, g j k) = ‖(B† ∘L B) (b j)‖ ^ 2 := by
    intro j
    rw [← b.tsum_norm_inner_sq ((B† ∘L B) (b j))]
    apply tsum_congr
    intro k
    simp only [g]
    have h : ⟪B (b j), B (b k)⟫_ℝ = ⟪b k, (B†) (B (b j))⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_right B (b k) (B (b j))]
      exact (real_inner_comm (B (b j)) (B (b k))).symm
    rw [h]
    change ⟪b k, (B†) (B (b j))⟫_ℝ ^ 2 = ‖⟪b k, (B†) (B (b j))⟫_ℝ‖ ^ 2
    rw [Real.norm_eq_abs, sq_abs]
  have houter : Summable fun j => ∑' k, g j k := by
    have heq : (fun j => ∑' k, g j k) = fun j => ‖(B† ∘L B) (b j)‖ ^ 2 := funext hrow
    rw [heq]
    exact ps_IsHilbertSchmidt_summable_along hB b
  have hprod : Summable (fun p : ι × ι => g p.1 p.2) :=
    (summable_prod_of_nonneg (f := fun p : ι × ι => g p.1 p.2)
      (fun _ => sq_nonneg _)).2 ⟨hg_first, houter⟩
  have hswap : (∑' j, ∑' k, g j k) = ∑' k, ∑' j, g j k :=
    (Summable.tsum_comm hprod).symm
  calc (∑' j, ∑' k, ⟪B (b j), B (b k)⟫_ℝ ^ 2)
      = ∑' j, ∑' k, g j k := rfl
    _ = ∑' k, ∑' j, g j k := hswap
    _ = ∑' k, ∑' j, g k j := by
        apply tsum_congr; intro k; apply tsum_congr; intro j
        simp only [g, real_inner_comm (B (b j)) (B (b k))]
    _ = ∑' k, ‖(B† ∘L B) (b k)‖ ^ 2 := by
        apply tsum_congr; intro k; exact hrow k
    _ = hsNorm (B† ∘L B) hB ^ 2 := (hsNorm_sq_eq_tsum_basis b hB).symm

/-- **Noncommutative Holder for S4**: the product of two Schatten-4 operators
is Hilbert--Schmidt, with `‖AB‖_HS ≤ ‖A‖_{S4} ‖B‖_{S4}`. -/
theorem schatten4_comp_hs {A B : E →L[ℝ] E}
    (hA : IsSchatten4 A) (hB : IsSchatten4 B) :
    IsHilbertSchmidt (A ∘L B) ∧
      ∀ h, hsNorm (A ∘L B) h ≤ schatten4Norm A hA * schatten4Norm B hB := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E)
  let X : E →L[ℝ] E := A† ∘L A
  let Y : E →L[ℝ] E := B† ∘L B
  let Xj : ι → E →L[ℝ] E := fun j => InnerProductSpace.rankOne ℝ (B (b j)) (B (b j))
  have hXj : ∀ j, IsHilbertSchmidt (Xj j) := fun j =>
    isHilbertSchmidt_rankOne (B (b j)) (B (b j))
  have hX : IsHilbertSchmidt X := hA
  have hY : IsHilbertSchmidt Y := hB
  have hprodB := summable_inner_comp_sq_prod b B hB
  have hinner_one : ∀ j, Summable fun k => ⟪B (b j), B (b k)⟫_ℝ ^ 2 := fun j =>
    hprodB.comp_injective (i := fun k : ι => ((j, k) : ι × ι))
      (fun a c h => congrArg Prod.snd h)
  have houter_one : Summable fun j => ∑' k, ⟪B (b j), B (b k)⟫_ℝ ^ 2 :=
    hprodB.prod
  -- finite partial-sum bound
  have hF : ∀ F : Finset ι,
      ∑ i ∈ F, ‖(A ∘L B) (b i)‖ ^ 2 ≤ hsNorm X hX * hsNorm Y hY := by
    intro F
    let YF : E →L[ℝ] E := ∑ j ∈ F, Xj j
    have hYF : IsHilbertSchmidt YF := isHilbertSchmidt_finset_sum F Xj (fun j _ => hXj j)
    have hinner_F : hsInner b X YF = ∑ j ∈ F, ‖(A ∘L B) (b j)‖ ^ 2 := by
      have hstep := hsInner_finset_sum_right b F Xj hX (fun j _ => hXj j)
      rw [show (∑ j ∈ F, Xj j) = YF from rfl] at hstep
      rw [hstep]
      apply Finset.sum_congr rfl
      intro j _
      have hXR := hsInner_rankOne_self_right b hX (B (b j))
      have hXself : X† = X := by
        simp [X, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
      rw [hXR, hXself]
      have hinner : ⟪X (B (b j)), B (b j)⟫_ℝ =
          ⟪A (B (b j)), A (B (b j))⟫_ℝ := by
        change ⟪(A†) (A (B (b j))), B (b j)⟫_ℝ = _
        rw [ContinuousLinearMap.adjoint_inner_left]
      rw [hinner, real_inner_self_eq_norm_sq]
      rfl
    have hnormYF : hsNorm YF hYF ≤ hsNorm Y hY := by
      have hsqeq : hsNorm YF hYF ^ 2 = ∑ j ∈ F, ∑ k ∈ F, ⟪B (b j), B (b k)⟫_ℝ ^ 2 := by
        rw [← hsInner_self_eq b hYF]
        rw [show YF = ∑ j ∈ F, Xj j from rfl]
        rw [hsInner_finset_sum_right b F Xj hYF (fun j _ => hXj j)]
        apply Finset.sum_congr rfl
        intro j _
        have hstep2 : hsInner b YF (Xj j) = ∑ k ∈ F, hsInner b (Xj k) (Xj j) := by
          rw [show YF = ∑ k ∈ F, Xj k from rfl]
          exact hsInner_finset_sum_left b F Xj (hXj j) (fun k _ => hXj k)
        rw [hstep2]
        apply Finset.sum_congr rfl
        intro k _
        rw [hsInner_rankOne_self b (B (b k)) (B (b j))]
        rw [real_inner_comm (B (b k)) (B (b j))]
      have hle : ∑ j ∈ F, ∑ k ∈ F, ⟪B (b j), B (b k)⟫_ℝ ^ 2 ≤ hsNorm Y hY ^ 2 := by
        rw [show hsNorm Y hY ^ 2 = ∑' j, ∑' k, ⟪B (b j), B (b k)⟫_ℝ ^ 2 from
          (tsum_tsum_inner_comp_sq b B hB).symm]
        calc ∑ j ∈ F, ∑ k ∈ F, ⟪B (b j), B (b k)⟫_ℝ ^ 2
            ≤ ∑ j ∈ F, ∑' k, ⟪B (b j), B (b k)⟫_ℝ ^ 2 := by
              apply Finset.sum_le_sum
              intro j _
              exact Summable.sum_le_tsum F (fun k _ => sq_nonneg _) (hinner_one j)
          _ ≤ ∑' j, ∑' k, ⟪B (b j), B (b k)⟫_ℝ ^ 2 := by
              exact Summable.sum_le_tsum F
                (fun j _ => tsum_nonneg (fun k => sq_nonneg _)) houter_one
      have hsqle : hsNorm YF hYF ^ 2 ≤ hsNorm Y hY ^ 2 := hsqeq.trans_le hle
      have h1 := hsNorm_nonneg YF hYF
      have h2 := hsNorm_nonneg Y hY
      nlinarith
    have hcs := hsInner_cauchy_schwarz b hX hYF
    have hnonneg : 0 ≤ hsInner b X YF := by
      rw [hinner_F]; exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hle1 : hsInner b X YF ≤ hsNorm X hX * hsNorm YF hYF := (abs_le.mp hcs).2
    calc ∑ i ∈ F, ‖(A ∘L B) (b i)‖ ^ 2
        = hsInner b X YF := hinner_F.symm
      _ ≤ hsNorm X hX * hsNorm YF hYF := hle1
      _ ≤ hsNorm X hX * hsNorm Y hY := by
          apply mul_le_mul_of_nonneg_left hnormYF (hsNorm_nonneg X hX)
  -- summable squared basis norms
  have hsum : Summable fun i => ‖(A ∘L B) (b i)‖ ^ 2 :=
    summable_of_sum_le (c := hsNorm X hX * hsNorm Y hY) (fun i => sq_nonneg _) hF
  have hAB : IsHilbertSchmidt (A ∘L B) := ⟨ι, b, hsum⟩
  have htsum_le : ∑' i, ‖(A ∘L B) (b i)‖ ^ 2 ≤ hsNorm X hX * hsNorm Y hY :=
    Real.tsum_le_of_sum_le (f := fun i => ‖(A ∘L B) (b i)‖ ^ 2) (fun i => sq_nonneg _) hF
  refine ⟨hAB, fun h => ?_⟩
  have hsq : hsNorm (A ∘L B) h ^ 2 ≤
      (schatten4Norm A hA * schatten4Norm B hB) ^ 2 := by
    rw [hsNorm_sq_eq_tsum_basis b h]
    calc ∑' i, ‖(A ∘L B) (b i)‖ ^ 2
        ≤ hsNorm X hX * hsNorm Y hY := htsum_le
      _ = (schatten4Norm A hA * schatten4Norm B hB) ^ 2 := by
          unfold schatten4Norm
          rw [mul_pow, Real.sq_sqrt (hsNorm_nonneg X hX), Real.sq_sqrt (hsNorm_nonneg Y hY)]
  have h1 := hsNorm_nonneg (A ∘L B) h
  have h2 : 0 ≤ schatten4Norm A hA * schatten4Norm B hB :=
    mul_nonneg (schatten4Norm_nonneg A hA) (schatten4Norm_nonneg B hB)
  nlinarith

end HSHolder


section HSNormAls

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Triangle inequality for the Hilbert--Schmidt norm. -/
lemma hsNorm_add_le {A B : E →L[ℝ] E} (hA : IsHilbertSchmidt A)
    (hB : IsHilbertSchmidt B) (hAB : IsHilbertSchmidt (A + B)) :
    hsNorm (A + B) hAB ≤ hsNorm A hA + hsNorm B hB := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E)
  have h1 : Summable fun i => ‖A (b i)‖ ^ 2 := ps_IsHilbertSchmidt_summable_along hA b
  have h2 : Summable fun i => ‖B (b i)‖ ^ 2 := ps_IsHilbertSchmidt_summable_along hB b
  have h3 : Summable fun i => ‖(A + B) (b i)‖ ^ 2 :=
    ps_IsHilbertSchmidt_summable_along hAB b
  have hle : ∀ i, ‖(A + B) (b i)‖ ^ 2 ≤
      (‖A (b i)‖ + ‖B (b i)‖) ^ 2 := by
    intro i
    change ‖A (b i) + B (b i)‖ ^ 2 ≤ _
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  have hsum_rhs : Summable fun i => (‖A (b i)‖ + ‖B (b i)‖) ^ 2 := by
    have hfun : (fun i => (‖A (b i)‖ + ‖B (b i)‖) ^ 2) =
        fun i => ‖A (b i)‖ ^ 2 + 2 * (‖A (b i)‖ * ‖B (b i)‖) + ‖B (b i)‖ ^ 2 := by
      funext i; ring
    rw [hfun]
    have hcross : Summable fun i => ‖A (b i)‖ * ‖B (b i)‖ :=
      summable_mul_of_sq_summable (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) h1 h2
    exact (h1.add (hcross.mul_left 2)).add h2
  have hsq : hsNorm (A + B) hAB ^ 2 ≤ (hsNorm A hA + hsNorm B hB) ^ 2 := by
    rw [hsNorm_sq_eq_tsum_basis b hAB]
    have hstep : ∑' i, ‖(A + B) (b i)‖ ^ 2 ≤ ∑' i, (‖A (b i)‖ + ‖B (b i)‖) ^ 2 :=
      Summable.tsum_le_tsum hle h3 hsum_rhs
    have hsum2 : ∑' i, (‖A (b i)‖ + ‖B (b i)‖) ^ 2 =
        (∑' i, ‖A (b i)‖ ^ 2) + 2 * (∑' i, ‖A (b i)‖ * ‖B (b i)‖) +
          ∑' i, ‖B (b i)‖ ^ 2 := by
      have hfun : (fun i => (‖A (b i)‖ + ‖B (b i)‖) ^ 2) =
          fun i => ‖A (b i)‖ ^ 2 + 2 * (‖A (b i)‖ * ‖B (b i)‖) + ‖B (b i)‖ ^ 2 := by
        funext i; ring
      rw [hfun]
      have hcross : Summable fun i => ‖A (b i)‖ * ‖B (b i)‖ :=
        summable_mul_of_sq_summable (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) h1 h2
      rw [Summable.tsum_add (h1.add (hcross.mul_left 2)) h2,
        Summable.tsum_add h1 (hcross.mul_left 2), tsum_mul_left]
    have hcross_le : ∑' i, ‖A (b i)‖ * ‖B (b i)‖ ≤ hsNorm A hA * hsNorm B hB := by
      have h0 : ∑' i, ‖A (b i)‖ * ‖B (b i)‖ ≤
          Real.sqrt (∑' i, ‖A (b i)‖ ^ 2) * Real.sqrt (∑' i, ‖B (b i)‖ ^ 2) := by
        refine Real.tsum_le_of_sum_le (fun i => mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
        intro s
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖A (b i)‖) (fun i => ‖B (b i)‖)
        have hA : ∑ i ∈ s, ‖A (b i)‖ ^ 2 ≤ ∑' i, ‖A (b i)‖ ^ 2 :=
          Summable.sum_le_tsum s (fun i _ => sq_nonneg _) h1
        have hB : ∑ i ∈ s, ‖B (b i)‖ ^ 2 ≤ ∑' i, ‖B (b i)‖ ^ 2 :=
          Summable.sum_le_tsum s (fun i _ => sq_nonneg _) h2
        have hAA : 0 ≤ ∑' i, ‖A (b i)‖ ^ 2 := tsum_nonneg (fun i => sq_nonneg _)
        have hBB : 0 ≤ ∑' i, ‖B (b i)‖ ^ 2 := tsum_nonneg (fun i => sq_nonneg _)
        have hs0 : 0 ≤ ∑ i ∈ s, ‖A (b i)‖ * ‖B (b i)‖ :=
          Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
        have hR0 : 0 ≤ Real.sqrt (∑' i, ‖A (b i)‖ ^ 2) * Real.sqrt (∑' i, ‖B (b i)‖ ^ 2) := by
          positivity
        have hsqle : (∑ i ∈ s, ‖A (b i)‖ * ‖B (b i)‖) ^ 2 ≤
            (Real.sqrt (∑' i, ‖A (b i)‖ ^ 2) * Real.sqrt (∑' i, ‖B (b i)‖ ^ 2)) ^ 2 := by
          calc (∑ i ∈ s, ‖A (b i)‖ * ‖B (b i)‖) ^ 2
              ≤ (∑ i ∈ s, ‖A (b i)‖ ^ 2) * (∑ i ∈ s, ‖B (b i)‖ ^ 2) := hcs
            _ ≤ (∑' i, ‖A (b i)‖ ^ 2) * (∑' i, ‖B (b i)‖ ^ 2) :=
                mul_le_mul hA hB (Finset.sum_nonneg fun i _ => sq_nonneg _) hAA
            _ = (Real.sqrt (∑' i, ‖A (b i)‖ ^ 2) * Real.sqrt (∑' i, ‖B (b i)‖ ^ 2)) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt hAA, Real.sq_sqrt hBB]
        nlinarith [hsqle, hs0, hR0]
      have hsqA : Real.sqrt (∑' i, ‖A (b i)‖ ^ 2) = hsNorm A hA := by
        rw [← hsNorm_sq_eq_tsum_basis b hA, Real.sqrt_sq (hsNorm_nonneg A hA)]
      have hsqB : Real.sqrt (∑' i, ‖B (b i)‖ ^ 2) = hsNorm B hB := by
        rw [← hsNorm_sq_eq_tsum_basis b hB, Real.sqrt_sq (hsNorm_nonneg B hB)]
      rwa [hsqA, hsqB] at h0
    have hAeq : (∑' i, ‖A (b i)‖ ^ 2) = hsNorm A hA ^ 2 :=
      (hsNorm_sq_eq_tsum_basis b hA).symm
    have hBeq : (∑' i, ‖B (b i)‖ ^ 2) = hsNorm B hB ^ 2 :=
      (hsNorm_sq_eq_tsum_basis b hB).symm
    nlinarith [hstep, hsum2, hcross_le, hAeq, hBeq]
  have h1' := hsNorm_nonneg (A + B) hAB
  have h2' : 0 ≤ hsNorm A hA + hsNorm B hB := add_nonneg (hsNorm_nonneg A hA) (hsNorm_nonneg B hB)
  nlinarith

end HSNormAls


section PropagatorBasics

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- Strong continuity of the propagator family `s ↦ U_{s,0} x` on `[0,t]`. -/
lemma U_continuousOn_apply (D : LinearisedPropagatorData α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) (x : Lp ℝ 2 (vlasovMeasure f 0)) :
    ContinuousOn (fun s : ℝ => D.Ufam s 0 x) (Set.Icc 0 t) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [ht.1, ht.2]⟩
  have hInt : IntervalIntegrable (fun r : ℝ => D.Tfam r (D.Ufam r 0 x)) volume 0 t :=
    D.propagator.integrable 0 h0 t ht x
  have hprim := intervalIntegral.continuousOn_primitive_interval' hInt Set.left_mem_uIcc
  rw [Set.uIcc_of_le ht.1] at hprim
  refine ((continuousOn_const (c := x)).sub hprim).congr ?_
  intro s hs
  have hsp : s ∈ profileTimeInterval T := ⟨hs.1, hs.2.trans ht.2⟩
  exact (D.propagator.integral_eq 0 h0 s hsp x)

/-- `s ↦ U_{s,0} x` is continuous on `[0,t]` in norm, hence measurable. -/
lemma U_norm_continuousOn (D : LinearisedPropagatorData α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) (x : Lp ℝ 2 (vlasovMeasure f 0)) :
    ContinuousOn (fun s : ℝ => ‖D.Ufam s 0 x‖) (Set.Icc 0 t) :=
  (U_continuousOn_apply D ht x).norm

/-- Uniform operator-norm bound for the propagator `U_{s,0}` on the profile
time interval, by scalar Grönwall on the integral equation. -/
lemma U_norm_bound (hbase : C2Profile α T f) (D : LinearisedPropagatorData α T f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ profileTimeInterval T, ‖D.Ufam s 0‖ ≤ M := by
  have hTpos : 0 < T := hbase.hT
  have hmem : (T + 1 : ℝ) ∈ profileTimeInterval T := ⟨by linarith, le_rfl⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc).exists_bound_of_continuousOn
    (D.T_continuous :
      ContinuousOn D.Tfam (Set.Icc (0 : ℝ) (T + 1)))
  let MT : ℝ := max C 0
  have hMT0 : 0 ≤ MT := le_max_right _ _
  have hMT : ∀ r ∈ profileTimeInterval T, ‖D.Tfam r‖ ≤ MT := fun r hr =>
    (hC r hr).trans (le_max_left _ _)
  -- scalar Grönwall for each vector
  have hvec : ∀ x : Lp ℝ 2 (vlasovMeasure f 0), ∀ s ∈ Set.Icc (0 : ℝ) (T + 1),
      ‖D.Ufam s 0 x‖ ≤ ‖x‖ * Real.exp (MT * (T + 1)) := by
    intro x s hs
    have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith⟩
    have hsp : s ∈ profileTimeInterval T := hs
    let g : ℝ → ℝ := fun r => ‖D.Ufam r 0 x‖
    have hgcont : ContinuousOn g (Set.Icc (0 : ℝ) (T + 1)) :=
      U_norm_continuousOn D hmem x
    have hgnonneg : ∀ r ∈ Set.Icc (0 : ℝ) (T + 1), 0 ≤ g r := fun _ _ => norm_nonneg _
    have hbound : ∀ u ∈ Set.Icc (0 : ℝ) (T + 1),
        g u ≤ ‖x‖ + MT * ∫ r in (0 : ℝ)..u, g r := by
      intro u hu
      have hup : u ∈ profileTimeInterval T := hu
      have hInt : IntervalIntegrable (fun r : ℝ => D.Tfam r (D.Ufam r 0 x)) volume 0 u :=
        D.propagator.integrable 0 h0 u hup x
      have hIntnorm : IntervalIntegrable (fun r : ℝ => ‖D.Tfam r (D.Ufam r 0 x)‖)
          volume 0 u := hInt.norm
      have hIntg : IntervalIntegrable g volume 0 u :=
        (hgcont.mono (Set.Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu.1
      have heq := D.propagator.integral_eq 0 h0 u hup x
      have hstep1 : g u ≤ ‖x‖ + ‖∫ r in (0 : ℝ)..u, D.Tfam r (D.Ufam r 0 x)‖ := by
        change ‖D.Ufam u 0 x‖ ≤ _
        rw [heq]
        have h := norm_sub_le x (∫ r in (0 : ℝ)..u, D.Tfam r (D.Ufam r 0 x))
        simpa using h
      have hstep2 : ‖∫ r in (0 : ℝ)..u, D.Tfam r (D.Ufam r 0 x)‖ ≤
          ∫ r in (0 : ℝ)..u, ‖D.Tfam r (D.Ufam r 0 x)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hu.1
      have hstep3 : ∫ r in (0 : ℝ)..u, ‖D.Tfam r (D.Ufam r 0 x)‖ ≤
          ∫ r in (0 : ℝ)..u, MT * g r := by
        refine intervalIntegral.integral_mono_on hu.1 hIntnorm (hIntg.const_mul MT) ?_
        intro r hr
        exact (D.Tfam r).le_opNorm _ |>.trans
          (mul_le_mul_of_nonneg_right (hMT r ⟨hr.1, hr.2.trans hu.2⟩) (norm_nonneg _))
      have hstep4 : ∫ r in (0 : ℝ)..u, MT * g r = MT * ∫ r in (0 : ℝ)..u, g r :=
        intervalIntegral.integral_const_mul _ _
      calc g u ≤ ‖x‖ + ‖∫ r in (0 : ℝ)..u, D.Tfam r (D.Ufam r 0 x)‖ := hstep1
        _ ≤ ‖x‖ + ∫ r in (0 : ℝ)..u, ‖D.Tfam r (D.Ufam r 0 x)‖ := by linarith
        _ ≤ ‖x‖ + ∫ r in (0 : ℝ)..u, MT * g r := by linarith
        _ = ‖x‖ + MT * ∫ r in (0 : ℝ)..u, g r := by rw [hstep4]
    have hgron := hsvolterra_integral_gronwall_bound
      (g := g) (a := (0 : ℝ)) (b := T + 1) (A := ‖x‖) (K := MT)
      (by linarith) hMT0 hgcont hgnonneg hbound
    have hs' := hgron s hs
    rw [sub_zero] at hs'
    calc g s ≤ ‖x‖ * Real.exp (MT * s) := hs'
      _ ≤ ‖x‖ * Real.exp (MT * (T + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg x)
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hMT0)
  refine ⟨Real.exp (MT * (T + 1)), Real.exp_pos _ |>.le, fun s hs => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun x => ?_)
  have h := hvec x s ⟨hs.1, hs.2⟩
  calc ‖D.Ufam s 0 x‖ ≤ ‖x‖ * Real.exp (MT * (T + 1)) := h
    _ = Real.exp (MT * (T + 1)) * ‖x‖ := by ring

end PropagatorBasics


lemma sq_intervalIntegral_le {f : ℝ → ℝ} {A b : ℝ} (hab : A ≤ b)
    (hf : ContinuousOn f (Set.Icc A b)) (hf0 : ∀ x ∈ Set.Icc A b, 0 ≤ f x) :
    (∫ x in A..b, f x) ^ 2 ≤ (b - A) * ∫ x in A..b, (f x) ^ (2 : ℝ) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc A b)
  have hfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp [μ, Real.volume_Ioc, ENNReal.ofReal_lt_top]
  have hfμ : AEStronglyMeasurable f μ := by
    have hfi : ContinuousOn f (Set.Ioc A b) :=
      hf.mono (fun x hx => ⟨le_of_lt hx.1, hx.2⟩)
    have := hfi.aestronglyMeasurable (μ := volume) measurableSet_Ioc
    simpa [μ] using this
  obtain ⟨C, hC⟩ := (isCompact_Icc).exists_bound_of_continuousOn hf
  have hae_mem : ∀ᵐ x ∂μ, x ∈ Set.Ioc A b := ae_restrict_mem measurableSet_Ioc
  have hfLp : MemLp f (ENNReal.ofReal 2) μ := by
    refine MemLp.of_bound hfμ (max C 0) ?_
    filter_upwards [hae_mem] with x hx
    exact (hC x ⟨le_of_lt hx.1, hx.2⟩).trans (le_max_left _ _)
  have h1Lp : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal 2) μ :=
    MemLp.of_bound aestronglyMeasurable_const 1 (ae_of_all _ fun _ => by norm_num)
  have hpq : Real.HolderConjugate 2 2 := by
    rw [Real.holderConjugate_iff]; norm_num
  have hf0μ : 0 ≤ᵐ[μ] f := by
    filter_upwards [hae_mem] with x hx
    exact hf0 x ⟨le_of_lt hx.1, hx.2⟩
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hpq hf0μ
    (ae_of_all _ fun _ => (zero_le_one : (0:ℝ) ≤ 1)) hfLp h1Lp
  have hμIoc : μ Set.univ = ENNReal.ofReal (b - A) := by
    simp [μ, Real.volume_Ioc]
  have hba : 0 ≤ b - A := sub_nonneg.mpr hab
  have hInt1 : (∫ (y : ℝ), (1 : ℝ) ^ (2:ℝ) ∂μ) = b - A := by
    have : ∫ x, (1 : ℝ) ^ (2:ℝ) ∂μ = ∫ _ : ℝ, (1:ℝ) ∂μ := by simp
    rw [this, integral_const]
    simp [Measure.real, hμIoc, ENNReal.toReal_ofReal hba]
  have hIntf : (∫ (y : ℝ), f y * (1 : ℝ) ∂μ) = ∫ x in A..b, f x := by
    rw [intervalIntegral.integral_of_le hab]
    simp [μ]
  have hIntf2 : (∫ (y : ℝ), (f y) ^ (2 : ℝ) ∂μ) = ∫ x in A..b, (f x) ^ (2 : ℝ) := by
    rw [intervalIntegral.integral_of_le hab]
  have htest : (∫ (a : ℝ), (f a) ^ (2 : ℝ) ∂μ) = ∫ x in A..b, (f x) ^ (2 : ℝ) := hIntf2
  have htest2 : (∫ (a : ℝ), (1 : ℝ) ^ (2:ℝ) ∂μ) = b - A := hInt1
  have hholder' : ∫ x in A..b, f x ≤
      (∫ x in A..b, (f x) ^ (2:ℝ)) ^ ((1:ℝ)/2) * (b - A) ^ ((1:ℝ)/2) := by
    have h1 : (∫ (y : ℝ), f y * (1 : ℝ) ∂μ) = ∫ x in A..b, f x := hIntf
    calc ∫ x in A..b, f x
        = ∫ (y : ℝ), f y * (1 : ℝ) ∂μ := h1.symm
      _ ≤ (∫ (a : ℝ), f a ^ 2 ∂μ) ^ ((1:ℝ)/2) *
            (∫ (a : ℝ), (1 : ℝ) ^ 2 ∂μ) ^ ((1:ℝ)/2) := hholder
      _ = (∫ x in A..b, (f x) ^ (2:ℝ)) ^ ((1:ℝ)/2) * (b - A) ^ ((1:ℝ)/2) := by
          have hs1 : (∫ (a : ℝ), (f a) ^ (2:ℝ) ∂μ) ^ ((1:ℝ)/2) =
              (∫ x in A..b, (f x) ^ (2:ℝ)) ^ ((1:ℝ)/2) :=
            congrArg (fun t : ℝ => t ^ ((1:ℝ)/2)) htest
          have hs2 : (∫ (a : ℝ), (1 : ℝ) ^ (2:ℝ) ∂μ) ^ ((1:ℝ)/2) =
              (b - A) ^ ((1:ℝ)/2) := congrArg (fun t : ℝ => t ^ ((1:ℝ)/2)) htest2
          exact congrArg₂ (fun x y : ℝ => x * y) hs1 hs2
  have hfint0 : 0 ≤ ∫ x in A..b, f x :=
    intervalIntegral.integral_nonneg hab (fun x hx => hf0 x hx)
  have h2nn : 0 ≤ ∫ x in A..b, (f x) ^ (2:ℝ) :=
    intervalIntegral.integral_nonneg hab (fun x hx => Real.rpow_nonneg (hf0 x hx) 2)
  have hsq : (∫ x in A..b, f x) ^ 2 ≤
      ((∫ x in A..b, (f x) ^ (2:ℝ)) ^ ((1:ℝ)/2) * (b - A) ^ ((1:ℝ)/2)) ^ 2 :=
    pow_le_pow_left₀ hfint0 hholder' 2
  calc (∫ x in A..b, f x) ^ 2
      ≤ ((∫ x in A..b, (f x) ^ (2:ℝ)) ^ ((1:ℝ)/2) * (b - A) ^ ((1:ℝ)/2)) ^ 2 := hsq
    _ = (∫ x in A..b, (f x) ^ (2:ℝ)) * (b - A) := by
        rw [mul_pow]
        have h1 : ((∫ x in A..b, (f x) ^ (2:ℝ)) ^ ((1:ℝ)/2)) ^ 2 =
            ∫ x in A..b, (f x) ^ (2:ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h2nn]
          norm_num
        have h2 : ((b - A) ^ ((1:ℝ)/2)) ^ 2 = b - A := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hba]
          norm_num
        rw [h1, h2]
    _ = (b - A) * ∫ x in A..b, (f x) ^ (2:ℝ) := by ring


section PropagatorIntegral

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- The operator `K_t = ∫_0^t T_s ds` as a Bochner integral in the space of
bounded operators. -/
noncomputable def Kop (D : LinearisedPropagatorData α T f) (t : ℝ) :
    Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) :=
  ∫ s in (0 : ℝ)..t, D.Tfam s

lemma Kop_apply (D : LinearisedPropagatorData α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) (x : Lp ℝ 2 (vlasovMeasure f 0)) :
    Kop D t x = ∫ s in (0 : ℝ)..t, D.Tfam s x := by
  have hsub : Set.uIcc (0 : ℝ) t ⊆ profileTimeInterval T := by
    intro s hs
    rw [Set.uIcc_of_le ht.1] at hs
    exact ⟨hs.1, hs.2.trans ht.2⟩
  have hInt : IntervalIntegrable D.Tfam volume (0 : ℝ) t :=
    (D.T_continuous.mono hsub).intervalIntegrable
  exact ContinuousLinearMap.intervalIntegral_apply hInt x

/-- Pointwise integral form of `H_t := U_{t,0} - 1 + ∫_0^t T_s ds`:
it equals `- ∫_0^t T_s (U_{s,0} - 1) ds`. -/
lemma H_apply_eq (D : LinearisedPropagatorData α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) (x : Lp ℝ 2 (vlasovMeasure f 0)) :
    (D.Ufam t 0 - 1 + Kop D t) x =
      - ∫ s in (0 : ℝ)..t, D.Tfam s ((D.Ufam s 0 - 1) x) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [ht.1, ht.2]⟩
  have hIntU : IntervalIntegrable (fun s : ℝ => D.Tfam s (D.Ufam s 0 x)) volume 0 t :=
    D.propagator.integrable 0 h0 t ht x
  have hIntX : IntervalIntegrable (fun s : ℝ => D.Tfam s x) volume 0 t := by
    have hc : ContinuousOn (fun s : ℝ => D.Tfam s x) (Set.Icc (0 : ℝ) t) := by
      have hsub : Set.Icc (0 : ℝ) t ⊆ profileTimeInterval T := fun s hs =>
        ⟨hs.1, hs.2.trans ht.2⟩
      exact (D.T_continuous.mono hsub).clm_apply continuousOn_const
    have hc' : ContinuousOn (fun s : ℝ => D.Tfam s x) (Set.uIcc (0 : ℝ) t) := by
      rwa [Set.uIcc_of_le ht.1]
    exact hc'.intervalIntegrable
  have hIntD : IntervalIntegrable (fun s : ℝ => D.Tfam s ((D.Ufam s 0 - 1) x))
      volume 0 t := by
    have hfun : (fun s : ℝ => D.Tfam s ((D.Ufam s 0 - 1) x)) =
        fun s : ℝ => D.Tfam s (D.Ufam s 0 x) - D.Tfam s x := by
      funext s
      change (D.Tfam s) (D.Ufam s 0 x - x) = _
      rw [map_sub]
    rw [hfun]
    exact hIntU.sub hIntX
  have heq := D.propagator.integral_eq 0 h0 t ht x
  change D.Ufam t 0 x - x + (Kop D t) x = _
  rw [Kop_apply D ht x, heq]
  have hsub : (fun s : ℝ => D.Tfam s ((D.Ufam s 0 - 1) x)) =
      fun s : ℝ => D.Tfam s (D.Ufam s 0 x) - D.Tfam s x := by
    funext s
    change (D.Tfam s) (D.Ufam s 0 x - x) = _
    rw [map_sub]
  rw [hsub, intervalIntegral.integral_sub hIntU hIntX]
  abel

end PropagatorIntegral


section SchattenInputs

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- The two Schatten-4 inputs of the paper's proof of `lem:schatten`:
uniform `S_4` bounds for the generator `T_s`, and `S_4` bounds for the
propagator defect `U_{t,0}-1` and its adjoint. -/
structure SchattenInputs (D : LinearisedPropagatorData α T f) where
  C4 : ℝ
  hC4 : 0 ≤ C4
  hT4 : ∀ s ∈ profileTimeInterval T, IsSchatten4 (D.Tfam s)
  hT4_bound : ∀ s (hs : s ∈ profileTimeInterval T),
    schatten4Norm (D.Tfam s) (hT4 s hs) ≤ C4
  CU : ℝ
  hCU : 0 ≤ CU
  hU4 : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) T), IsSchatten4 (D.Ufam t 0 - 1)
  hU4_bound : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) T),
    schatten4Norm (D.Ufam t 0 - 1) (hU4 t ht) ≤ CU * t
  hU4adj : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) T), IsSchatten4 ((D.Ufam t 0 - 1)†)
  hU4adj_bound : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) T),
    schatten4Norm ((D.Ufam t 0 - 1)†) (hU4adj t ht) ≤ CU * t

/-- `H_t := U_{t,0} - 1 + ∫_0^t T_s ds` is Hilbert--Schmidt with
`‖H_t‖_HS ≤ C_4 C_U t²`, assuming the Schatten-4 inputs. -/
theorem H_isHilbertSchmidt (hbase : C2Profile α T f)
    (D : LinearisedPropagatorData α T f) (SI : SchattenInputs D)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    IsHilbertSchmidt (D.Ufam t 0 - 1 + Kop D t) ∧
      ∀ h, hsNorm (D.Ufam t 0 - 1 + Kop D t) h ≤ SI.C4 * SI.CU * t ^ 2 := by
  classical
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  have hTpos : 0 < T := hbase.hT
  have htp : t ∈ profileTimeInterval T := ⟨ht.1, by linarith [ht.2]⟩
  have hsp : ∀ s ∈ Set.Icc (0 : ℝ) t, s ∈ profileTimeInterval T := by
    intro s hs; exact ⟨hs.1, by linarith [hs.2, ht.2]⟩
  have hstT : ∀ s ∈ Set.Icc (0 : ℝ) t, s ∈ Set.Icc (0 : ℝ) T := by
    intro s hs; exact ⟨hs.1, hs.2.trans ht.2⟩
  let E := Lp ℝ 2 (vlasovMeasure f 0)
  let A : ℝ → E →L[ℝ] E := fun s => D.Tfam s ∘L (D.Ufam s 0 - 1)
  -- the Schatten-4 product bound
  have hA_HS : ∀ s ∈ Set.Icc (0 : ℝ) t, IsHilbertSchmidt (A s) := by
    intro s hs
    exact (schatten4_comp_hs (SI.hT4 s (hsp s hs)) (SI.hU4 s (hstT s hs))).1
  have hA_bound : ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ h,
      hsNorm (A s) h ≤ SI.C4 * (SI.CU * s) := by
    intro s hs h
    refine (schatten4_comp_hs (SI.hT4 s (hsp s hs)) (SI.hU4 s (hstT s hs))).2 h |>.trans ?_
    refine mul_le_mul (SI.hT4_bound s (hsp s hs)) (SI.hU4_bound s (hstT s hs)) ?_ SI.hC4
    exact schatten4Norm_nonneg _ _
  -- choose a Hilbert basis of L²
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E)
  have hA_sum : ∀ s ∈ Set.Icc (0 : ℝ) t,
      Summable fun i => ‖A s (b i)‖ ^ 2 := by
    intro s hs
    exact (hsvolterra_summable_and_tsum_le b
      ⟨hA_HS s hs, hA_bound s hs (hA_HS s hs)⟩).1
  have hA_tsum_bound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      (∑' i, ‖A s (b i)‖ ^ 2) ≤ (SI.C4 * (SI.CU * s)) ^ 2 := by
    intro s hs
    exact (hsvolterra_summable_and_tsum_le b
      ⟨hA_HS s hs, hA_bound s hs (hA_HS s hs)⟩).2
  -- continuity of the integrand in time for fixed basis vector
  have hA_cont : ∀ i, ContinuousOn (fun s => ‖A s (b i)‖) (Set.Icc (0 : ℝ) t) := by
    intro i
    have hUcont : ContinuousOn (fun s : ℝ => (D.Ufam s 0 - 1) (b i)) (Set.Icc (0 : ℝ) t) := by
      have h1 := U_continuousOn_apply D htp (b i)
      have h2 : (fun s : ℝ => (D.Ufam s 0 - 1) (b i)) =
          fun s : ℝ => D.Ufam s 0 (b i) - b i := by
        funext s
        change D.Ufam s 0 (b i) - b i = _
        rfl
      rw [h2]
      exact h1.sub continuousOn_const
    have hTcont : ContinuousOn (fun s : ℝ => D.Tfam s) (Set.Icc (0 : ℝ) t) :=
      D.T_continuous.mono (fun s hs => hsp s hs)
    exact (hTcont.clm_apply hUcont).norm
  -- pointwise estimate for each basis vector
  have hHi : ∀ i, ‖(D.Ufam t 0 - 1 + Kop D t) (b i)‖ ^ 2 ≤
      t * ∫ s in (0 : ℝ)..t, ‖A s (b i)‖ ^ 2 := by
    intro i
    have h1 : ‖(D.Ufam t 0 - 1 + Kop D t) (b i)‖ ≤
        ∫ s in (0 : ℝ)..t, ‖A s (b i)‖ := by
      have heq := H_apply_eq D htp (b i)
      rw [heq, norm_neg]
      exact intervalIntegral.norm_integral_le_integral_norm ht.1
    have hcs := sq_intervalIntegral_le (f := fun s => ‖A s (b i)‖) ht.1
      (hA_cont i) (fun s _ => norm_nonneg _)
    have hrpow : (fun s : ℝ => ‖A s (b i)‖ ^ (2 : ℝ)) =
        fun s : ℝ => ‖A s (b i)‖ ^ 2 := by
      funext s
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hrpow, sub_zero] at hcs
    calc ‖(D.Ufam t 0 - 1 + Kop D t) (b i)‖ ^ 2
        ≤ (∫ s in (0 : ℝ)..t, ‖A s (b i)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ t * ∫ s in (0 : ℝ)..t, ‖A s (b i)‖ ^ 2 := hcs
  -- finite partial-sum bound
  have hF : ∀ F : Finset ι,
      ∑ i ∈ F, ‖(D.Ufam t 0 - 1 + Kop D t) (b i)‖ ^ 2 ≤
        (SI.C4 * SI.CU * t ^ 2) ^ 2 := by
    intro F
    have hintA : ∀ i ∈ F, IntervalIntegrable (fun s : ℝ => ‖A s (b i)‖ ^ 2)
        volume (0 : ℝ) t := by
      intro i _
      have hc : ContinuousOn (fun s : ℝ => ‖A s (b i)‖ ^ 2) (Set.uIcc (0 : ℝ) t) := by
        have := (hA_cont i).pow 2
        rwa [Set.uIcc_of_le ht.1]
      exact hc.intervalIntegrable
    have hsum_int : (∑ i ∈ F, ∫ s in (0 : ℝ)..t, ‖A s (b i)‖ ^ 2) =
        ∫ s in (0 : ℝ)..t, ∑ i ∈ F, ‖A s (b i)‖ ^ 2 :=
      (intervalIntegral.integral_finsetSum (s := F) hintA).symm
    have hIntF : IntervalIntegrable (fun s : ℝ => ∑ i ∈ F, ‖A s (b i)‖ ^ 2)
        volume (0 : ℝ) t := by
      rw [← Finset.sum_fn F (fun i s => ‖A s (b i)‖ ^ 2)]
      exact IntervalIntegrable.sum F hintA
    have hrhs_int : IntervalIntegrable (fun s : ℝ => (SI.C4 * SI.CU * s) ^ 2)
        volume (0 : ℝ) t := by
      have hc : Continuous (fun s : ℝ => (SI.C4 * SI.CU * s) ^ 2) := by fun_prop
      exact hc.intervalIntegrable (0 : ℝ) t
    have hpt : ∀ s ∈ Set.Icc (0 : ℝ) t,
        (∑ i ∈ F, ‖A s (b i)‖ ^ 2) ≤ (SI.C4 * SI.CU * s) ^ 2 := by
      intro s hs
      calc ∑ i ∈ F, ‖A s (b i)‖ ^ 2
          ≤ ∑' i, ‖A s (b i)‖ ^ 2 :=
            Summable.sum_le_tsum F (fun i _ => sq_nonneg _) (hA_sum s hs)
        _ ≤ (SI.C4 * (SI.CU * s)) ^ 2 := hA_tsum_bound s hs
        _ = (SI.C4 * SI.CU * s) ^ 2 := by ring
    have hint_le : (∫ s in (0 : ℝ)..t, ∑ i ∈ F, ‖A s (b i)‖ ^ 2) ≤
        ∫ s in (0 : ℝ)..t, (SI.C4 * SI.CU * s) ^ 2 :=
      intervalIntegral.integral_mono_on ht.1 hIntF hrhs_int hpt
    have hpow_int : (∫ s in (0 : ℝ)..t, (SI.C4 * SI.CU * s) ^ 2) =
        (SI.C4 * SI.CU) ^ 2 * (t ^ 3 / 3) := by
      have hfun : (fun s : ℝ => (SI.C4 * SI.CU * s) ^ 2) =
          fun s : ℝ => (SI.C4 * SI.CU) ^ 2 * s ^ 2 := by
        funext s; ring
      rw [hfun, intervalIntegral.integral_const_mul, integral_pow 2]
      norm_num
    calc ∑ i ∈ F, ‖(D.Ufam t 0 - 1 + Kop D t) (b i)‖ ^ 2
        ≤ ∑ i ∈ F, t * ∫ s in (0 : ℝ)..t, ‖A s (b i)‖ ^ 2 :=
          Finset.sum_le_sum (fun i _ => hHi i)
      _ = t * ∑ i ∈ F, ∫ s in (0 : ℝ)..t, ‖A s (b i)‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ = t * ∫ s in (0 : ℝ)..t, ∑ i ∈ F, ‖A s (b i)‖ ^ 2 := by rw [hsum_int]
      _ ≤ t * ∫ s in (0 : ℝ)..t, (SI.C4 * SI.CU * s) ^ 2 := by
          exact mul_le_mul_of_nonneg_left hint_le ht.1
      _ = t * ((SI.C4 * SI.CU) ^ 2 * (t ^ 3 / 3)) := by rw [hpow_int]
      _ ≤ (SI.C4 * SI.CU * t ^ 2) ^ 2 := by
          have hC4CU : 0 ≤ SI.C4 * SI.CU := mul_nonneg SI.hC4 SI.hCU
          have ht0 : 0 ≤ t := ht.1
          nlinarith [sq_nonneg (SI.C4 * SI.CU), pow_nonneg ht0 2, sq_nonneg t,
            mul_nonneg hC4CU ht0, mul_nonneg (sq_nonneg (SI.C4 * SI.CU)) (pow_nonneg ht0 3)]
  -- assemble Hilbert--Schmidt membership and norm bound
  have hsumH : Summable fun i => ‖(D.Ufam t 0 - 1 + Kop D t) (b i)‖ ^ 2 :=
    summable_of_sum_le (c := (SI.C4 * SI.CU * t ^ 2) ^ 2) (fun i => sq_nonneg _) hF
  have hH_HS : IsHilbertSchmidt (D.Ufam t 0 - 1 + Kop D t) := ⟨ι, b, hsumH⟩
  refine ⟨hH_HS, fun h => ?_⟩
  have htsum_le : (∑' i, ‖(D.Ufam t 0 - 1 + Kop D t) (b i)‖ ^ 2) ≤
      (SI.C4 * SI.CU * t ^ 2) ^ 2 :=
    Real.tsum_le_of_sum_le (f := fun i => ‖(D.Ufam t 0 - 1 + Kop D t) (b i)‖ ^ 2)
      (fun i => sq_nonneg _) hF
  have hsq : hsNorm (D.Ufam t 0 - 1 + Kop D t) h ^ 2 ≤
      (SI.C4 * SI.CU * t ^ 2) ^ 2 := by
    rw [hsNorm_sq_eq_tsum_basis b h]
    exact htsum_le
  have hnn := hsNorm_nonneg (D.Ufam t 0 - 1 + Kop D t) h
  have hC4CU : 0 ≤ SI.C4 * SI.CU := mul_nonneg SI.hC4 SI.hCU
  have ht20 : 0 ≤ t ^ 2 := sq_nonneg t
  have hprod0 : 0 ≤ SI.C4 * SI.CU * t ^ 2 := mul_nonneg hC4CU ht20
  nlinarith

end SchattenInputs



section RemainderAlgebra

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- The adjoint of `K_t = ∫_0^t T_s ds` is `∫_0^t T_s^* ds`. -/
lemma adjoint_Kop (D : LinearisedPropagatorData α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    (Kop D t)† = ∫ s in (0 : ℝ)..t, (D.Tfam s)† := by
  have hsub : Set.uIcc (0 : ℝ) t ⊆ profileTimeInterval T := by
    intro s hs
    rw [Set.uIcc_of_le ht.1] at hs
    exact ⟨hs.1, hs.2.trans ht.2⟩
  have hcontAdj : ContinuousOn (fun s : ℝ => (D.Tfam s)†) (Set.uIcc (0 : ℝ) t) := by
    have hc : Continuous (fun A : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ]
        Lp ℝ 2 (vlasovMeasure f 0) => A†) :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous
    exact hc.comp_continuousOn (D.T_continuous.mono hsub)
  have hIntTadj : IntervalIntegrable (fun s : ℝ => (D.Tfam s)†) volume (0 : ℝ) t :=
    hcontAdj.intervalIntegrable
  refine ContinuousLinearMap.ext fun x => ?_
  apply ext_inner_right ℝ
  intro y
  have hIntTy : IntervalIntegrable (fun s : ℝ => D.Tfam s y) volume (0 : ℝ) t := by
    have hc : ContinuousOn (fun s : ℝ => D.Tfam s y) (Set.uIcc (0 : ℝ) t) :=
      (D.T_continuous.mono hsub).clm_apply continuousOn_const
    exact hc.intervalIntegrable
  have hIntTadjx : IntervalIntegrable (fun s : ℝ => ((D.Tfam s)†) x) volume (0 : ℝ) t := by
    have hc : ContinuousOn (fun s : ℝ => ((D.Tfam s)†) x) (Set.uIcc (0 : ℝ) t) :=
      hcontAdj.clm_apply continuousOn_const
    exact hc.intervalIntegrable
  have hL : ⟪((Kop D t)†) x, y⟫_ℝ = ∫ s in (0 : ℝ)..t, ⟪x, D.Tfam s y⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left (Kop D t) y x, Kop_apply D ht y]
    have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℝ x) hIntTy
    simpa [innerSL_apply_apply] using hcomm.symm
  have hR : ⟪(∫ s in (0 : ℝ)..t, (D.Tfam s)†) x, y⟫_ℝ =
      ∫ s in (0 : ℝ)..t, ⟪x, D.Tfam s y⟫_ℝ := by
    rw [ContinuousLinearMap.intervalIntegral_apply hIntTadj x]
    have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℝ y) hIntTadjx
    have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        innerSL ℝ y (((D.Tfam s)†) x) = ⟪x, D.Tfam s y⟫_ℝ := by
      intro s _
      rw [innerSL_apply_apply, real_inner_comm (((D.Tfam s)†) x) y,
        ContinuousLinearMap.adjoint_inner_left]
    have h2 : (∫ s in (0 : ℝ)..t, ⟪x, D.Tfam s y⟫_ℝ) =
        ((innerSL ℝ) y) (∫ s in (0 : ℝ)..t, ((D.Tfam s)†) x) := by
      rw [← intervalIntegral.integral_congr hcongr]
      exact hcomm
    rw [innerSL_apply_apply, real_inner_comm (∫ s in (0 : ℝ)..t, ((D.Tfam s)†) x) y] at h2
    exact h2.symm
  rw [hL, hR]

/-- `J_t = ∫_0^t (T_s + T_s^*) ds = K_t + K_t^*`. -/
lemma J_t_eq_Kop (D : LinearisedPropagatorData α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    J_t D.Tfam t = Kop D t + (Kop D t)† := by
  have hsub : Set.uIcc (0 : ℝ) t ⊆ profileTimeInterval T := by
    intro s hs
    rw [Set.uIcc_of_le ht.1] at hs
    exact ⟨hs.1, hs.2.trans ht.2⟩
  have hIntT : IntervalIntegrable D.Tfam volume (0 : ℝ) t :=
    (D.T_continuous.mono hsub).intervalIntegrable
  have hcontAdj : ContinuousOn (fun s : ℝ => (D.Tfam s)†) (Set.uIcc (0 : ℝ) t) := by
    have hc : Continuous (fun A : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ]
        Lp ℝ 2 (vlasovMeasure f 0) => A†) :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous
    exact hc.comp_continuousOn (D.T_continuous.mono hsub)
  have hIntTadj : IntervalIntegrable (fun s : ℝ => (D.Tfam s)†) volume (0 : ℝ) t :=
    hcontAdj.intervalIntegrable
  rw [J_t]
  change (∫ s in (0 : ℝ)..t, (D.Tfam s + (D.Tfam s)†)) = Kop D t + (Kop D t)†
  rw [intervalIntegral.integral_add hIntT hIntTadj]
  change (∫ s in (0 : ℝ)..t, D.Tfam s) + (∫ s in (0 : ℝ)..t, (D.Tfam s)†) =
    Kop D t + (Kop D t)†
  rw [adjoint_Kop D ht]
  rfl

/-- Algebraic identity: the adjoint covariance remainder is
`(U-1)^*(U-1) + H + H^*` with `H = U-1+K_t`. -/
lemma schattenAdjointRemainder_eq (D : LinearisedPropagatorData α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    schattenAdjointRemainder D t =
      (D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1) +
        ((D.Ufam t 0 - 1) + Kop D t) + ((D.Ufam t 0 - 1) + Kop D t)† := by
  have hJ := J_t_eq_Kop D ht
  have hadj1 : (D.Ufam t 0 - 1)† = (D.Ufam t 0)† - 1 := by ext x; simp
  have hadj2 : ((D.Ufam t 0 - 1) + Kop D t)† =
      ((D.Ufam t 0)† - 1) + (Kop D t)† := by ext x; simp [hadj1]
  unfold schattenAdjointRemainder
  rw [hJ, hadj1, hadj2]
  refine ContinuousLinearMap.ext fun x => ?_
  simp [A_t, U_t]
  abel

/-- Algebraic identity: the covariance remainder is
`(U-1)(U-1)^* + H + H^*` with `H = U-1+K_t`. -/
lemma schattenCovarianceRemainder_eq (D : LinearisedPropagatorData α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    schattenCovarianceRemainder D t =
      (D.Ufam t 0 - 1) ∘L (D.Ufam t 0 - 1)† +
        ((D.Ufam t 0 - 1) + Kop D t) + ((D.Ufam t 0 - 1) + Kop D t)† := by
  have hJ := J_t_eq_Kop D ht
  have hadj1 : (D.Ufam t 0 - 1)† = (D.Ufam t 0)† - 1 := by ext x; simp
  have hadj2 : ((D.Ufam t 0 - 1) + Kop D t)† =
      ((D.Ufam t 0)† - 1) + (Kop D t)† := by ext x; simp [hadj1]
  unfold schattenCovarianceRemainder
  rw [hJ, hadj1, hadj2]
  refine ContinuousLinearMap.ext fun x => ?_
  simp [Sigma_t, U_t]
  abel

end RemainderAlgebra


section SchattenRemainders

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

lemma adjointRemainder_bound (hbase : C2Profile α T f)
    (D : LinearisedPropagatorData α T f) (SI : SchattenInputs D)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    IsHilbertSchmidt (schattenAdjointRemainder D t) ∧
      ∀ h, hsNorm (schattenAdjointRemainder D t) h ≤
        (SI.CU ^ 2 + 2 * SI.C4 * SI.CU) * t ^ 2 := by
  classical
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  have htp : t ∈ profileTimeInterval T := ⟨ht.1, by linarith [ht.2]⟩
  have hCC_HS : IsHilbertSchmidt ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1)) :=
    SI.hU4 t ht
  have hH := H_isHilbertSchmidt hbase D SI ht
  have hH_HS : IsHilbertSchmidt ((D.Ufam t 0 - 1) + Kop D t) := hH.1
  have hHadj_HS : IsHilbertSchmidt (((D.Ufam t 0 - 1) + Kop D t)†) :=
    ps_isHilbertSchmidt_adjoint _ hH_HS
  have hsum1 : IsHilbertSchmidt
      ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1) + ((D.Ufam t 0 - 1) + Kop D t)) :=
    ps_isHilbertSchmidt_add _ _ hCC_HS hH_HS
  have hsum2 : IsHilbertSchmidt
      ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1) + ((D.Ufam t 0 - 1) + Kop D t) +
        ((D.Ufam t 0 - 1) + Kop D t)†) :=
    ps_isHilbertSchmidt_add _ _ hsum1 hHadj_HS
  have hEq := schattenAdjointRemainder_eq D htp
  refine ⟨by rw [hEq]; exact hsum2, ?_⟩
  intro h
  have hnormeq : hsNorm (schattenAdjointRemainder D t) h =
      hsNorm ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1) +
        ((D.Ufam t 0 - 1) + Kop D t) + ((D.Ufam t 0 - 1) + Kop D t)†) hsum2 :=
    hsNorm_congr_op hEq h hsum2
  have hCCnorm : hsNorm ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1)) hCC_HS ≤
      SI.CU ^ 2 * t ^ 2 := by
    have hsq : hsNorm ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1)) hCC_HS =
        schatten4Norm (D.Ufam t 0 - 1) (SI.hU4 t ht) ^ 2 := by
      have h1 : hsNorm ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1)) hCC_HS =
          hsNorm ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1)) (SI.hU4 t ht) :=
        hsNorm_congr_proof hCC_HS (SI.hU4 t ht)
      rw [h1]
      unfold schatten4Norm
      exact (Real.sq_sqrt (hsNorm_nonneg _ _)).symm
    rw [hsq]
    calc schatten4Norm (D.Ufam t 0 - 1) (SI.hU4 t ht) ^ 2
        ≤ (SI.CU * t) ^ 2 :=
          pow_le_pow_left₀ (schatten4Norm_nonneg _ _) (SI.hU4_bound t ht) 2
      _ = SI.CU ^ 2 * t ^ 2 := by ring
  have hHnorm : hsNorm ((D.Ufam t 0 - 1) + Kop D t) hH_HS ≤ SI.C4 * SI.CU * t ^ 2 :=
    hH.2 hH_HS
  have hHadjnorm : hsNorm (((D.Ufam t 0 - 1) + Kop D t)†) hHadj_HS ≤
      SI.C4 * SI.CU * t ^ 2 := by
    rw [hsNorm_adjoint_eq ((D.Ufam t 0 - 1) + Kop D t) hH_HS]
    exact hH.2 hH_HS
  have hstep1 := hsNorm_add_le hsum1 hHadj_HS hsum2
  have hstep2 := hsNorm_add_le hCC_HS hH_HS hsum1
  have hpoly : SI.CU ^ 2 * t ^ 2 + SI.C4 * SI.CU * t ^ 2 + SI.C4 * SI.CU * t ^ 2 =
      (SI.CU ^ 2 + 2 * SI.C4 * SI.CU) * t ^ 2 := by ring
  have H1 : hsNorm (schattenAdjointRemainder D t) h ≤
      hsNorm ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1) +
        ((D.Ufam t 0 - 1) + Kop D t) + ((D.Ufam t 0 - 1) + Kop D t)†) hsum2 :=
    le_of_eq hnormeq
  have H2 : hsNorm ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1) +
        ((D.Ufam t 0 - 1) + Kop D t) + ((D.Ufam t 0 - 1) + Kop D t)†) hsum2 ≤
      hsNorm ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1) +
        ((D.Ufam t 0 - 1) + Kop D t)) hsum1 +
        hsNorm (((D.Ufam t 0 - 1) + Kop D t)†) hHadj_HS := hstep1
  have H3 : hsNorm ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1) +
        ((D.Ufam t 0 - 1) + Kop D t)) hsum1 +
        hsNorm (((D.Ufam t 0 - 1) + Kop D t)†) hHadj_HS ≤
      (hsNorm ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1)) hCC_HS +
        hsNorm ((D.Ufam t 0 - 1) + Kop D t) hH_HS) +
        hsNorm (((D.Ufam t 0 - 1) + Kop D t)†) hHadj_HS :=
    add_le_add hstep2 le_rfl
  have H4 : (hsNorm ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1)) hCC_HS +
        hsNorm ((D.Ufam t 0 - 1) + Kop D t) hH_HS) +
        hsNorm (((D.Ufam t 0 - 1) + Kop D t)†) hHadj_HS ≤
      (SI.CU ^ 2 * t ^ 2 + SI.C4 * SI.CU * t ^ 2) + SI.C4 * SI.CU * t ^ 2 :=
    add_le_add (add_le_add hCCnorm hHnorm) hHadjnorm
  have H5 : (SI.CU ^ 2 * t ^ 2 + SI.C4 * SI.CU * t ^ 2) + SI.C4 * SI.CU * t ^ 2 ≤
      (SI.CU ^ 2 + 2 * SI.C4 * SI.CU) * t ^ 2 :=
    le_of_eq hpoly
  exact H1.trans (H2.trans (H3.trans (H4.trans H5)))


lemma covarianceRemainder_bound (hbase : C2Profile α T f)
    (D : LinearisedPropagatorData α T f) (SI : SchattenInputs D)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    IsHilbertSchmidt (schattenCovarianceRemainder D t) ∧
      ∀ h, hsNorm (schattenCovarianceRemainder D t) h ≤
        (SI.CU ^ 2 + 2 * SI.C4 * SI.CU) * t ^ 2 := by
  classical
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  have htp : t ∈ profileTimeInterval T := ⟨ht.1, by linarith [ht.2]⟩
  let C : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) :=
    D.Ufam t 0 - 1
  have hCadj : IsSchatten4 (C†) := SI.hU4adj t ht
  have hop : (C†)† ∘L (C†) = C ∘L (C†) := by
    rw [ContinuousLinearMap.adjoint_adjoint]
  have hCC_HS : IsHilbertSchmidt (C ∘L (C†)) := by
    rw [← hop]; exact hCadj
  have hH := H_isHilbertSchmidt hbase D SI ht
  have hH_HS : IsHilbertSchmidt ((D.Ufam t 0 - 1) + Kop D t) := hH.1
  have hHadj_HS : IsHilbertSchmidt (((D.Ufam t 0 - 1) + Kop D t)†) :=
    ps_isHilbertSchmidt_adjoint _ hH_HS
  have hsum1 : IsHilbertSchmidt
      (C ∘L (C†) + ((D.Ufam t 0 - 1) + Kop D t)) :=
    ps_isHilbertSchmidt_add _ _ hCC_HS hH_HS
  have hsum2 : IsHilbertSchmidt
      (C ∘L (C†) + ((D.Ufam t 0 - 1) + Kop D t) + ((D.Ufam t 0 - 1) + Kop D t)†) :=
    ps_isHilbertSchmidt_add _ _ hsum1 hHadj_HS
  have hEq := schattenCovarianceRemainder_eq D htp
  have hEq' : schattenCovarianceRemainder D t =
      C ∘L (C†) + ((D.Ufam t 0 - 1) + Kop D t) + ((D.Ufam t 0 - 1) + Kop D t)† := hEq
  refine ⟨by rw [hEq']; exact hsum2, ?_⟩
  intro h
  have hnormeq : hsNorm (schattenCovarianceRemainder D t) h =
      hsNorm (C ∘L (C†) + ((D.Ufam t 0 - 1) + Kop D t) +
        ((D.Ufam t 0 - 1) + Kop D t)†) hsum2 :=
    hsNorm_congr_op hEq' h hsum2
  have hCCnorm : hsNorm (C ∘L (C†)) hCC_HS ≤ SI.CU ^ 2 * t ^ 2 := by
    have hsq : hsNorm (C ∘L (C†)) hCC_HS = schatten4Norm (C†) hCadj ^ 2 := by
      have h1 : hsNorm ((C†)† ∘L (C†)) hCadj = hsNorm (C ∘L (C†)) hCC_HS :=
        hsNorm_congr_op hop hCadj hCC_HS
      rw [← h1]
      unfold schatten4Norm
      exact (Real.sq_sqrt (hsNorm_nonneg _ _)).symm
    rw [hsq]
    calc schatten4Norm (C†) hCadj ^ 2
        ≤ (SI.CU * t) ^ 2 :=
          pow_le_pow_left₀ (schatten4Norm_nonneg _ _) (SI.hU4adj_bound t ht) 2
      _ = SI.CU ^ 2 * t ^ 2 := by ring
  have hHnorm : hsNorm ((D.Ufam t 0 - 1) + Kop D t) hH_HS ≤ SI.C4 * SI.CU * t ^ 2 :=
    hH.2 hH_HS
  have hHadjnorm : hsNorm (((D.Ufam t 0 - 1) + Kop D t)†) hHadj_HS ≤
      SI.C4 * SI.CU * t ^ 2 := by
    rw [hsNorm_adjoint_eq ((D.Ufam t 0 - 1) + Kop D t) hH_HS]
    exact hH.2 hH_HS
  have hstep1 := hsNorm_add_le hsum1 hHadj_HS hsum2
  have hstep2 := hsNorm_add_le hCC_HS hH_HS hsum1
  have hpoly : SI.CU ^ 2 * t ^ 2 + SI.C4 * SI.CU * t ^ 2 + SI.C4 * SI.CU * t ^ 2 =
      (SI.CU ^ 2 + 2 * SI.C4 * SI.CU) * t ^ 2 := by ring
  have H1 : hsNorm (schattenCovarianceRemainder D t) h ≤
      hsNorm (C ∘L (C†) + ((D.Ufam t 0 - 1) + Kop D t) +
        ((D.Ufam t 0 - 1) + Kop D t)†) hsum2 := le_of_eq hnormeq
  have H2 : hsNorm (C ∘L (C†) + ((D.Ufam t 0 - 1) + Kop D t) +
        ((D.Ufam t 0 - 1) + Kop D t)†) hsum2 ≤
      hsNorm (C ∘L (C†) + ((D.Ufam t 0 - 1) + Kop D t)) hsum1 +
        hsNorm (((D.Ufam t 0 - 1) + Kop D t)†) hHadj_HS := hstep1
  have H3 : hsNorm (C ∘L (C†) + ((D.Ufam t 0 - 1) + Kop D t)) hsum1 +
        hsNorm (((D.Ufam t 0 - 1) + Kop D t)†) hHadj_HS ≤
      (hsNorm (C ∘L (C†)) hCC_HS +
        hsNorm ((D.Ufam t 0 - 1) + Kop D t) hH_HS) +
        hsNorm (((D.Ufam t 0 - 1) + Kop D t)†) hHadj_HS :=
    add_le_add hstep2 le_rfl
  have H4 : (hsNorm (C ∘L (C†)) hCC_HS +
        hsNorm ((D.Ufam t 0 - 1) + Kop D t) hH_HS) +
        hsNorm (((D.Ufam t 0 - 1) + Kop D t)†) hHadj_HS ≤
      (SI.CU ^ 2 * t ^ 2 + SI.C4 * SI.CU * t ^ 2) + SI.C4 * SI.CU * t ^ 2 :=
    add_le_add (add_le_add hCCnorm hHnorm) hHadjnorm
  have H5 : (SI.CU ^ 2 * t ^ 2 + SI.C4 * SI.CU * t ^ 2) + SI.C4 * SI.CU * t ^ 2 ≤
      (SI.CU ^ 2 + 2 * SI.C4 * SI.CU) * t ^ 2 := le_of_eq hpoly
  exact H1.trans (H2.trans (H3.trans (H4.trans H5)))

end SchattenRemainders



section MainReduction

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- **Reduction of `lem:schatten` to the Schatten-4 inputs.**  Under
`eq:base` and `1 < α ≤ 2`, the conclusion of `lemma_schatten` follows from
the packaged `S_4` bounds `SI` (uniform `S_4` bounds for `T_s`, for
`U_{t,0}-1`, and for its adjoint). -/
theorem lemma_schatten_reduction
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hbase : C2Profile α T f)
    (D : LinearisedPropagatorData α T f) (SI : SchattenInputs D) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    ∃ (hT : ∀ s ∈ profileTimeInterval T, IsSchatten4 (D.Tfam s))
      (hR : ∀ t ∈ Set.Icc (0 : ℝ) T,
        IsHilbertSchmidt (schattenAdjointRemainder D t) ∧
        IsHilbertSchmidt (schattenCovarianceRemainder D t))
      (hJ : ∀ t ∈ Set.Icc (0 : ℝ) T,
        IntervalIntegrable (fun s : ℝ => b_s D.Tfam s) volume 0 t)
      (C : ℝ), 0 ≤ C ∧
        (∀ s hs, schatten4Norm (D.Tfam s) (hT s hs) ≤ C) ∧
        (∀ t ht, hsNorm (schattenAdjointRemainder D t) (hR t ht).1 +
          hsNorm (schattenCovarianceRemainder D t) (hR t ht).2 ≤ C * t ^ 2) := by
  classical
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  have hTpos : 0 < T := hbase.hT
  have hMnonneg : 0 ≤ SI.CU ^ 2 + 2 * SI.C4 * SI.CU := by
    have h1 : 0 ≤ SI.CU ^ 2 := sq_nonneg _
    have h2 : 0 ≤ SI.C4 * SI.CU := mul_nonneg SI.hC4 SI.hCU
    linarith
  let Cst : ℝ := max SI.C4 (2 * (SI.CU ^ 2 + 2 * SI.C4 * SI.CU))
  have hCst0 : 0 ≤ Cst := le_trans SI.hC4 (le_max_left _ _)
  refine ⟨SI.hT4, ?_, ?_, Cst, hCst0, ?_, ?_⟩
  · intro t ht
    refine ⟨(adjointRemainder_bound hbase D SI ht).1,
      (covarianceRemainder_bound hbase D SI ht).1⟩
  · intro t ht
    have hsub : Set.uIcc (0 : ℝ) t ⊆ profileTimeInterval T := by
      intro s hs
      rw [Set.uIcc_of_le ht.1] at hs
      exact ⟨hs.1, by linarith [hs.2, ht.2]⟩
    have hcont : ContinuousOn (fun s : ℝ => b_s D.Tfam s) (Set.uIcc (0 : ℝ) t) := by
      have h1 : ContinuousOn (fun s : ℝ => D.Tfam s) (Set.uIcc (0 : ℝ) t) :=
        D.T_continuous.mono hsub
      have h2 : ContinuousOn (fun s : ℝ => (D.Tfam s)†) (Set.uIcc (0 : ℝ) t) := by
        have hc : Continuous (fun A : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ]
            Lp ℝ 2 (vlasovMeasure f 0) => A†) :=
          (ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous
        exact hc.comp_continuousOn h1
      exact h1.add h2
    exact hcont.intervalIntegrable
  · intro s hs
    exact (SI.hT4_bound s hs).trans (le_max_left _ _)
  · intro t ht
    have hmn : 0 ≤ SI.CU ^ 2 + 2 * SI.C4 * SI.CU := hMnonneg
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    have hRadj := (adjointRemainder_bound hbase D SI ht).2
      (show IsHilbertSchmidt (schattenAdjointRemainder D t) from
        (adjointRemainder_bound hbase D SI ht).1)
    have hRcov := (covarianceRemainder_bound hbase D SI ht).2
      (show IsHilbertSchmidt (schattenCovarianceRemainder D t) from
        (covarianceRemainder_bound hbase D SI ht).1)
    have hsum_le : hsNorm (schattenAdjointRemainder D t)
          (show IsHilbertSchmidt (schattenAdjointRemainder D t) from
            (adjointRemainder_bound hbase D SI ht).1) +
        hsNorm (schattenCovarianceRemainder D t)
          (show IsHilbertSchmidt (schattenCovarianceRemainder D t) from
            (covarianceRemainder_bound hbase D SI ht).1) ≤
        2 * ((SI.CU ^ 2 + 2 * SI.C4 * SI.CU) * t ^ 2) :=
      by simpa [two_mul] using add_le_add hRadj hRcov
    have h2le : 2 * (SI.CU ^ 2 + 2 * SI.C4 * SI.CU) ≤ Cst :=
      le_trans (le_max_right _ _) (le_refl Cst)
    calc hsNorm (schattenAdjointRemainder D t)
          (show IsHilbertSchmidt (schattenAdjointRemainder D t) from
            (adjointRemainder_bound hbase D SI ht).1) +
        hsNorm (schattenCovarianceRemainder D t)
          (show IsHilbertSchmidt (schattenCovarianceRemainder D t) from
            (covarianceRemainder_bound hbase D SI ht).1)
        ≤ 2 * ((SI.CU ^ 2 + 2 * SI.C4 * SI.CU) * t ^ 2) := hsum_le
      _ = (2 * (SI.CU ^ 2 + 2 * SI.C4 * SI.CU)) * t ^ 2 := by ring
      _ ≤ Cst * t ^ 2 := by
          exact mul_le_mul_of_nonneg_right h2le ht2

end MainReduction


end RieszChaos.ProofsB
