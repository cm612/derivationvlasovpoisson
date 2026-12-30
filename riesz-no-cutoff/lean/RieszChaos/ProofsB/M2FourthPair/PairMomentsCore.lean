module

public import RieszChaos.Setting.Empirical
public import RieszChaos.ProofsB.E4Inc.E4IncPhysRowPair
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped BigOperators ENNReal

namespace RieszChaos.ProofsB.M2PairFourth

universe u v

section Basic

variable {X : Type u} [MeasurableSpace X]

/-- Bounded measurable real functions are integrable on a probability space. -/
lemma integrable_of_bounded_prob {ν : Measure X} [IsProbabilityMeasure ν] {g : X → ℝ}
    (hg : Measurable g) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, |g x| ≤ C) : Integrable g ν :=
  Integrable.of_bound hg.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb x)

/-- Peel off coordinate `0` from a finite product integral. -/
lemma peel_integral {μ : Measure X} [IsProbabilityMeasure μ] (n : ℕ)
    (g : (Fin (n + 1) → X) → ℝ)
    (hg : Integrable g (Measure.pi fun _ : Fin (n + 1) => μ)) :
    ∫ Z : Fin (n + 1) → X, g Z ∂(Measure.pi fun _ : Fin (n + 1) => μ)
      = ∫ p : X × (Fin n → X), g (Fin.cons (α := fun _ : Fin (n + 1) => X) p.1 p.2)
          ∂(μ.prod (Measure.pi fun _ : Fin n => μ)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
  have hcons : ∀ Z : Fin (n + 1) → X, Fin.cons (e Z).1 (e Z).2 = Z := by
    intro Z
    have he : e Z = (Z 0, Fin.tail Z) := by
      ext
      · simp [e, MeasurableEquiv.piFinSuccAbove]
      · rfl
    rw [he]
    exact Fin.cons_self_tail Z
  have hcomp : (fun Z : Fin (n + 1) → X => g Z) =
      fun Z => (fun p : X × (Fin n → X) => g (Fin.cons (α := fun _ : Fin (n + 1) => X) p.1 p.2)) (e Z) := by
    funext Z
    exact (congrArg g (hcons Z)).symm
  have hg' : Integrable (fun p : X × (Fin n → X) => g (Fin.cons (α := fun _ : Fin (n + 1) => X) p.1 p.2))
      (μ.prod (Measure.pi fun _ : Fin n => μ)) := by
    refine (hmp.integrable_comp_emb e.measurableEmbedding).mp ?_
    have hcomp' : ((fun p : X × (Fin n → X) => g (Fin.cons (α := fun _ : Fin (n + 1) => X) p.1 p.2)) ∘ e) =
        fun Z : Fin (n + 1) → X => g Z := by
      funext Z
      exact (congrFun hcomp Z).symm
    rw [hcomp']
    exact hg
  rw [hcomp, hmp.integral_comp' (fun p : X × (Fin n → X) => g (Fin.cons (α := fun _ : Fin (n + 1) => X) p.1 p.2))]

end Basic

section IidMoments

variable {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- First moment of an i.i.d. centred sum. -/
lemma iid_sum_first (f : X → ℝ) (hf : Measurable f) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x, |f x| ≤ L) (hcent : ∫ x, f x ∂μ = 0) :
    ∀ n : ℕ, ∫ Z : Fin n → X, (∑ i : Fin n, f (Z i))
        ∂(Measure.pi fun _ : Fin n => μ) = 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hmeas : Measurable (fun Z : Fin (n + 1) → X => ∑ i : Fin n, f (Z i.succ)) := by
      exact Finset.measurable_sum _ (fun i _ => hf.comp (measurable_pi_apply i.succ))
    have hbound : ∀ Z : Fin (n + 1) → X, |∑ i : Fin n, f (Z i.succ)| ≤ (n : ℝ) * L := by
      intro Z
      calc |∑ i : Fin n, f (Z i.succ)| ≤ ∑ i : Fin n, |f (Z i.succ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, L := Finset.sum_le_sum (fun i _ => hL _)
        _ = (n : ℝ) * L := by simp
    have hg : Integrable (fun Z : Fin (n + 1) → X => ∑ i : Fin (n + 1), f (Z i))
        (Measure.pi fun _ : Fin (n + 1) => μ) := by
      have hm : Measurable (fun Z : Fin (n + 1) → X => ∑ i : Fin (n + 1), f (Z i)) :=
        Finset.measurable_sum _ (fun i _ => hf.comp (measurable_pi_apply i))
      refine integrable_of_bounded_prob (C := ((n + 1 : ℕ) : ℝ) * L) hm (by positivity) (fun Z => ?_)
      calc |∑ i : Fin (n + 1), f (Z i)| ≤ ∑ i : Fin (n + 1), |f (Z i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (n + 1), L := Finset.sum_le_sum (fun i _ => hL _)
        _ = ((n + 1 : ℕ) : ℝ) * L := by simp
    have hpeel := peel_integral n (fun Z : Fin (n + 1) → X => ∑ i : Fin (n + 1), f (Z i)) hg
    rw [hpeel]
    have hsplit : ∀ (p : X × (Fin n → X)),
        (∑ i : Fin (n + 1), f (Fin.cons (α := fun _ : Fin (n + 1) => X) p.1 p.2 i)) =
          f p.1 + ∑ i : Fin n, f (p.2 i) := by
      intro p
      rw [Fin.sum_univ_succ]
      rfl
    simp_rw [hsplit]
    have hFst : Integrable (fun p : X × (Fin n → X) => f p.1)
        (μ.prod (Measure.pi fun _ : Fin n => μ)) := by
      refine integrable_of_bounded_prob (C := L) (hf.comp measurable_fst) hL0 (fun p => hL p.1)
    have hSnd : Integrable (fun p : X × (Fin n → X) => ∑ i : Fin n, f (p.2 i))
        (μ.prod (Measure.pi fun _ : Fin n => μ)) := by
      have hmeass : Measurable (fun rest : Fin n → X => ∑ i : Fin n, f (rest i)) :=
        Finset.measurable_sum _ (fun i _ => hf.comp (measurable_pi_apply i))
      refine integrable_of_bounded_prob (C := (n : ℝ) * L)
        (hmeass.comp measurable_snd) (by positivity) (fun p => ?_)
      calc |∑ i : Fin n, f (p.2 i)| ≤ ∑ i : Fin n, |f (p.2 i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, L := Finset.sum_le_sum (fun i _ => hL _)
        _ = (n : ℝ) * L := by simp
    rw [integral_add hFst hSnd]
    have h1 : ∫ p : X × (Fin n → X), f p.1 ∂(μ.prod (Measure.pi fun _ : Fin n => μ))
        = ∫ x, f x ∂μ := by
      rw [integral_fun_fst, probReal_univ, one_smul]
    have h2 : ∫ p : X × (Fin n → X), (∑ i : Fin n, f (p.2 i))
        ∂(μ.prod (Measure.pi fun _ : Fin n => μ))
        = ∫ rest : Fin n → X, (∑ i : Fin n, f (rest i)) ∂(Measure.pi fun _ : Fin n => μ) := by
      have := integral_fun_snd (μ := μ) (ν := Measure.pi fun _ : Fin n => μ)
        (f := fun rest : Fin n → X => ∑ i : Fin n, f (rest i))
      simpa using this
    rw [h1, h2, ih, hcent, add_zero]

/-- Second moment of an i.i.d. centred sum. -/
lemma iid_sum_second (f : X → ℝ) (hf : Measurable f) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x, |f x| ≤ L) (hcent : ∫ x, f x ∂μ = 0) :
    ∀ n : ℕ, ∫ Z : Fin n → X, (∑ i : Fin n, f (Z i)) ^ 2
        ∂(Measure.pi fun _ : Fin n => μ) = (n : ℝ) * ∫ x, (f x) ^ 2 ∂μ := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have happrox := iid_sum_first f hf hL0 hL hcent n
    have hmeas : Measurable (fun rest : Fin n → X => ∑ i : Fin n, f (rest i)) :=
      Finset.measurable_sum _ (fun i _ => hf.comp (measurable_pi_apply i))
    have hS2int : Integrable (fun rest : Fin n → X => (∑ i : Fin n, f (rest i)) ^ 2)
        (Measure.pi fun _ : Fin n => μ) := by
      refine integrable_of_bounded_prob (C := ((n : ℝ) * L) ^ 2) (hmeas.pow_const 2) (by positivity) (fun rest => ?_)
      rw [abs_of_nonneg (sq_nonneg _)]
      have hb : |∑ i : Fin n, f (rest i)| ≤ (n : ℝ) * L := by
        calc |∑ i : Fin n, f (rest i)| ≤ ∑ i : Fin n, |f (rest i)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin n, L := Finset.sum_le_sum (fun i _ => hL _)
          _ = (n : ℝ) * L := by simp
      calc (∑ i : Fin n, f (rest i)) ^ 2 = (|∑ i : Fin n, f (rest i)|) ^ 2 := by
            rw [sq_abs]
        _ ≤ ((n : ℝ) * L) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
    have hfL : Integrable f μ := integrable_of_bounded_prob hf hL0 hL
    have hf2L : Integrable (fun x : X => (f x) ^ 2) μ := by
      refine integrable_of_bounded_prob (C := L ^ 2) (hf.pow_const 2) (sq_nonneg L) (fun x => ?_)
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hL x) 2
    -- integrability on the product
    let G1 : X × (Fin n → X) → ℝ := fun p => (f p.1) ^ 2
    let G2 : X × (Fin n → X) → ℝ := fun p => 2 * f p.1 * (∑ i : Fin n, f (p.2 i))
    let G3 : X × (Fin n → X) → ℝ := fun p => (∑ i : Fin n, f (p.2 i)) ^ 2
    have hsum_exp : ∀ (x : X) (rest : Fin n → X),
        (∑ i : Fin (n + 1), f (Fin.cons (α := fun _ : Fin (n + 1) => X) x rest i)) ^ 2 =
          (f x) ^ 2 + 2 * f x * (∑ i : Fin n, f (rest i)) +
            (∑ i : Fin n, f (rest i)) ^ 2 := by
      intro x rest
      rw [Fin.sum_univ_succ]
      change (f x + ∑ i : Fin n, f (rest i)) ^ 2 = _
      ring
    have hg : Integrable (fun Z : Fin (n + 1) → X => (∑ i : Fin (n + 1), f (Z i)) ^ 2)
        (Measure.pi fun _ : Fin (n + 1) => μ) := by
      have hm : Measurable (fun Z : Fin (n + 1) → X => (∑ i : Fin (n + 1), f (Z i)) ^ 2) :=
        (Finset.measurable_sum _ (fun i _ => hf.comp (measurable_pi_apply i))).pow_const 2
      refine integrable_of_bounded_prob (C := (((n + 1 : ℕ) : ℝ) * L) ^ 2) hm (by positivity) (fun Z => ?_)
      rw [abs_of_nonneg (sq_nonneg _)]
      have hb : |∑ i : Fin (n + 1), f (Z i)| ≤ ((n + 1 : ℕ) : ℝ) * L := by
        calc |∑ i : Fin (n + 1), f (Z i)| ≤ ∑ i : Fin (n + 1), |f (Z i)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin (n + 1), L := Finset.sum_le_sum (fun i _ => hL _)
          _ = ((n + 1 : ℕ) : ℝ) * L := by simp
      calc (∑ i : Fin (n + 1), f (Z i)) ^ 2 = (|∑ i : Fin (n + 1), f (Z i)|) ^ 2 := by
            rw [sq_abs]
        _ ≤ (((n + 1 : ℕ) : ℝ) * L) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [peel_integral n _ hg]
    have hsplit : ∀ (x : X) (rest : Fin n → X),
        (∑ i : Fin (n + 1), f (Fin.cons (α := fun _ : Fin (n + 1) => X) x rest i)) ^ 2 =
          G1 (x, rest) + G2 (x, rest) + G3 (x, rest) := by
      intro x rest
      exact hsum_exp x rest
    simp_rw [hsplit]
    have hG1m : Measurable G1 := (hf.pow_const 2).comp measurable_fst
    have hG2m : Measurable G2 := by
      have h1 : Measurable (fun p : X × (Fin n → X) => f p.1) := hf.comp measurable_fst
      exact (measurable_const.mul h1).mul (hmeas.comp measurable_snd)
    have hG3m : Measurable G3 := hmeas.comp measurable_snd |>.pow_const 2
    have hG1i : Integrable G1 (μ.prod (Measure.pi fun _ : Fin n => μ)) := by
      refine integrable_of_bounded_prob (C := L ^ 2) hG1m (sq_nonneg L) (fun p => ?_)
      simp only [G1]
      rw [abs_of_nonneg (sq_nonneg _)]
      calc (f p.1) ^ 2 = |f p.1| ^ 2 := by rw [sq_abs]
        _ ≤ L ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg (f p.1)) (hL p.1) 2
    have hG2i : Integrable G2 (μ.prod (Measure.pi fun _ : Fin n => μ)) := by
      refine integrable_of_bounded_prob (C := 2 * L * ((n : ℝ) * L)) hG2m (by positivity) (fun p => ?_)
      have hb : |∑ i : Fin n, f (p.2 i)| ≤ (n : ℝ) * L := by
        calc |∑ i : Fin n, f (p.2 i)| ≤ ∑ i : Fin n, |f (p.2 i)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin n, L := Finset.sum_le_sum (fun i _ => hL _)
          _ = (n : ℝ) * L := by simp
      rw [abs_mul, abs_mul, abs_two]
      have h1 : |f p.1| ≤ L := hL p.1
      have h0 : 0 ≤ (n : ℝ) * L := by positivity
      nlinarith [abs_nonneg (∑ i : Fin n, f (p.2 i)), h1, hb, hL0]
    have hG3i : Integrable G3 (μ.prod (Measure.pi fun _ : Fin n => μ)) := by
      refine integrable_of_bounded_prob (C := ((n : ℝ) * L) ^ 2) hG3m (by positivity) (fun p => ?_)
      rw [abs_of_nonneg (sq_nonneg _)]
      have hb : |∑ i : Fin n, f (p.2 i)| ≤ (n : ℝ) * L := by
        calc |∑ i : Fin n, f (p.2 i)| ≤ ∑ i : Fin n, |f (p.2 i)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin n, L := Finset.sum_le_sum (fun i _ => hL _)
          _ = (n : ℝ) * L := by simp
      calc (∑ i : Fin n, f (p.2 i)) ^ 2 = |∑ i : Fin n, f (p.2 i)| ^ 2 := by rw [sq_abs]
        _ ≤ ((n : ℝ) * L) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
    have step1 : (∫ p : X × (Fin n → X), G1 p + G2 p + G3 p
        ∂(μ.prod (Measure.pi fun _ : Fin n => μ)))
        = (∫ p : X × (Fin n → X), G1 p + G2 p
            ∂(μ.prod (Measure.pi fun _ : Fin n => μ))) +
          ∫ p : X × (Fin n → X), G3 p ∂(μ.prod (Measure.pi fun _ : Fin n => μ)) :=
      integral_add (f := fun p : X × (Fin n → X) => G1 p + G2 p)
        (g := fun p : X × (Fin n → X) => G3 p) (hG1i.add hG2i) hG3i
    have step2 : (∫ p : X × (Fin n → X), G1 p + G2 p
        ∂(μ.prod (Measure.pi fun _ : Fin n => μ)))
        = (∫ p : X × (Fin n → X), G1 p ∂(μ.prod (Measure.pi fun _ : Fin n => μ))) +
          ∫ p : X × (Fin n → X), G2 p ∂(μ.prod (Measure.pi fun _ : Fin n => μ)) :=
      integral_add (f := G1) (g := G2) hG1i hG2i
    rw [step1, step2]
    have hI1 : ∫ p : X × (Fin n → X), G1 p ∂(μ.prod (Measure.pi fun _ : Fin n => μ))
        = ∫ x, (f x) ^ 2 ∂μ := by
      have := integral_prod_mul (μ := μ) (ν := Measure.pi fun _ : Fin n => μ)
        (fun x => (f x) ^ 2) (fun _ => (1 : ℝ))
      simpa [G1] using this
    have hI2 : ∫ p : X × (Fin n → X), G2 p ∂(μ.prod (Measure.pi fun _ : Fin n => μ)) = 0 := by
      have hfun : G2 = fun p : X × (Fin n → X) => (2 * f p.1) * (∑ i : Fin n, f (p.2 i)) := by
        funext p; rfl
      rw [hfun]
      have := integral_prod_mul (μ := μ) (ν := Measure.pi fun _ : Fin n => μ)
        (fun x => 2 * f x) (fun rest => ∑ i : Fin n, f (rest i))
      rw [show (∫ p : X × (Fin n → X), (2 * f p.1) * (∑ i : Fin n, f (p.2 i))
            ∂(μ.prod (Measure.pi fun _ : Fin n => μ)))
          = (∫ x, 2 * f x ∂μ) * (∫ rest : Fin n → X, ∑ i : Fin n, f (rest i)
              ∂(Measure.pi fun _ : Fin n => μ)) from this]
      rw [integral_const_mul, hcent, mul_zero, zero_mul]
    have hI3 : ∫ p : X × (Fin n → X), G3 p ∂(μ.prod (Measure.pi fun _ : Fin n => μ))
        = ∫ rest : Fin n → X, (∑ i : Fin n, f (rest i)) ^ 2
            ∂(Measure.pi fun _ : Fin n => μ) := by
      have hfun : G3 = fun p : X × (Fin n → X) => (1 : ℝ) * (∑ i : Fin n, f (p.2 i)) ^ 2 := by
        funext p; simp [G3]
      rw [hfun]
      have := integral_prod_mul (μ := μ) (ν := Measure.pi fun _ : Fin n => μ)
        (fun _ : X => (1 : ℝ)) (fun rest => (∑ i : Fin n, f (rest i)) ^ 2)
      rw [show (∫ p : X × (Fin n → X), (1 : ℝ) * (∑ i : Fin n, f (p.2 i)) ^ 2
            ∂(μ.prod (Measure.pi fun _ : Fin n => μ)))
          = (∫ _x : X, (1 : ℝ) ∂μ) * (∫ rest : Fin n → X, (∑ i : Fin n, f (rest i)) ^ 2
              ∂(Measure.pi fun _ : Fin n => μ)) from this]
      rw [integral_const, probReal_univ, one_smul, one_mul]
    rw [hI1, hI2, hI3, ih]
    push_cast
    ring

end IidMoments

end RieszChaos.ProofsB.M2PairFourth
