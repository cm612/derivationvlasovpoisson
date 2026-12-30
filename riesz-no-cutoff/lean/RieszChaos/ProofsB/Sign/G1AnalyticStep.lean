module

public import RieszChaos.ProofsB.Sign.G1StepBound
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# G1: analytic one-step derivative bound for an update

This module formalises the scalar chain-rule step behind the weighted graph
majorant induction of TeX 1744–1756.  A path family `f k : (ι → ℝ) → ℝ`
is updated by
`u k y = f k y + ∑ p, g k p (f k y) (f p y)`.
If every pairwise summand `g k p` has derivative operator norm bounded by a
nonnegative link weight `w k p`, then the derivative of `u k` in any fixed
direction is bounded by
`|D f k v| + ∑ p, w k p (|D f k v| + |D f p v|)`,
and for the coordinate directions `e_j` this is exactly
`stepBound w B k {j}` whenever the zeroth-order bounds satisfy `1 ≤ B k ∅`.

The analytic input still missing for G1 is the identification of the actual
predicted-path update with such a smooth pair `(f, g)` and its `eq:links`
derivative bound (the `S4` link package and the higher-regularity `C2/C3`
results).
-/

@[expose] public section

open Finset BigOperators

universe u

namespace RieszChaos.ProofsB.G

variable {ι : Type u} [Fintype ι]

/-- Coordinate derivative of `f` in direction `e_j`. -/
noncomputable def coordDeriv [DecidableEq ι] (j : ι) (f : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single j (1 : ℝ))

/-- Analytic chain-rule step: if the pairwise summand `g k p` has derivative
norm bounded by `w k p`, the derivative of the updated family along any
direction satisfies the one-step bound. -/
theorem fderiv_update_bound
    (w : ι → ι → ℝ) (hw : ∀ a b, 0 ≤ w a b)
    (f : ι → (ι → ℝ) → ℝ)
    (g : ι → ι → ℝ → ℝ → ℝ)
    (hf : ∀ k, Differentiable ℝ (f k))
    (hg : ∀ k p, Differentiable ℝ (fun q : ℝ × ℝ => g k p q.1 q.2))
    (hg_bound : ∀ k p (s t : ℝ),
      ‖fderiv ℝ (fun q : ℝ × ℝ => g k p q.1 q.2) (s, t)‖ ≤ w k p)
    (k : ι) (x : ι → ℝ) (v : ι → ℝ) :
    |fderiv ℝ (fun y => f k y + ∑ p : ι, g k p (f k y) (f p y)) x v| ≤
      |fderiv ℝ (f k) x v| +
        ∑ p : ι, w k p * (|fderiv ℝ (f k) x v| + |fderiv ℝ (f p) x v|) := by
  classical
  let gp : ι → (ι → ℝ) → ℝ := fun p y => g k p (f k y) (f p y)
  have hgp_deriv : ∀ p, HasFDerivAt (gp p)
      ((fderiv ℝ (fun q : ℝ × ℝ => g k p q.1 q.2) (f k x, f p x)).comp
        ((fderiv ℝ (f k) x).prod (fderiv ℝ (f p) x))) x := by
    intro p
    have hpair : HasFDerivAt (fun y => (f k y, f p y))
        ((fderiv ℝ (f k) x).prod (fderiv ℝ (f p) x)) x :=
      (hf k x).hasFDerivAt.prodMk (hf p x).hasFDerivAt
    have hgd : HasFDerivAt (fun q : ℝ × ℝ => g k p q.1 q.2)
        (fderiv ℝ (fun q : ℝ × ℝ => g k p q.1 q.2) (f k x, f p x)) (f k x, f p x) :=
      (hg k p (f k x, f p x)).hasFDerivAt
    exact hgd.comp x hpair
  have hsumderiv : HasFDerivAt (fun y => ∑ p : ι, gp p y)
      (∑ p : ι, (fderiv ℝ (fun q : ℝ × ℝ => g k p q.1 q.2) (f k x, f p x)).comp
        ((fderiv ℝ (f k) x).prod (fderiv ℝ (f p) x))) x := by
    have hsumfun : (∑ p : ι, gp p) = fun y => ∑ p : ι, gp p y := by
      simpa using (Finset.sum_fn Finset.univ (fun p => gp p))
    have h0 := HasFDerivAt.sum (u := Finset.univ) (fun p _ => hgp_deriv p)
    rwa [hsumfun] at h0
  have htotal : HasFDerivAt (fun y => f k y + ∑ p : ι, gp p y)
      (fderiv ℝ (f k) x + ∑ p : ι,
        (fderiv ℝ (fun q : ℝ × ℝ => g k p q.1 q.2) (f k x, f p x)).comp
          ((fderiv ℝ (f k) x).prod (fderiv ℝ (f p) x))) x :=
    (hf k x).hasFDerivAt.add hsumderiv
  have hfun : (fun y => f k y + ∑ p : ι, g k p (f k y) (f p y)) =
      fun y => f k y + ∑ p : ι, gp p y := rfl
  rw [hfun, htotal.fderiv]
  have hsumapply : (∑ p : ι,
        (fderiv ℝ (fun q : ℝ × ℝ => g k p q.1 q.2) (f k x, f p x)).comp
          ((fderiv ℝ (f k) x).prod (fderiv ℝ (f p) x))) v =
      ∑ p : ι, ((fderiv ℝ (fun q : ℝ × ℝ => g k p q.1 q.2) (f k x, f p x)).comp
          ((fderiv ℝ (f k) x).prod (fderiv ℝ (f p) x))) v :=
    map_sum (ContinuousLinearMap.apply ℝ ℝ v) (fun p : ι =>
      (fderiv ℝ (fun q : ℝ × ℝ => g k p q.1 q.2) (f k x, f p x)).comp
        ((fderiv ℝ (f k) x).prod (fderiv ℝ (f p) x))) Finset.univ
  have haddapply : (fderiv ℝ (f k) x + ∑ p : ι,
        (fderiv ℝ (fun q : ℝ × ℝ => g k p q.1 q.2) (f k x, f p x)).comp
          ((fderiv ℝ (f k) x).prod (fderiv ℝ (f p) x))) v =
      fderiv ℝ (f k) x v + (∑ p : ι,
        (fderiv ℝ (fun q : ℝ × ℝ => g k p q.1 q.2) (f k x, f p x)).comp
          ((fderiv ℝ (f k) x).prod (fderiv ℝ (f p) x))) v :=
    map_add (ContinuousLinearMap.apply ℝ ℝ v) _ _
  rw [haddapply, hsumapply]
  have hterm : ∀ p : ι,
      |((fderiv ℝ (fun q : ℝ × ℝ => g k p q.1 q.2) (f k x, f p x)).comp
          ((fderiv ℝ (f k) x).prod (fderiv ℝ (f p) x))) v| ≤
        w k p * (|fderiv ℝ (f k) x v| + |fderiv ℝ (f p) x v|) := by
    intro p
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
    have h1 := ContinuousLinearMap.le_opNorm
      (fderiv ℝ (fun q : ℝ × ℝ => g k p q.1 q.2) (f k x, f p x))
      (fderiv ℝ (f k) x v, fderiv ℝ (f p) x v)
    have h2 : ‖(fderiv ℝ (f k) x v, fderiv ℝ (f p) x v)‖ ≤
        ‖fderiv ℝ (f k) x v‖ + ‖fderiv ℝ (f p) x v‖ := by
      rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _))
    have hb := hg_bound k p (f k x) (f p x)
    have h3 : ‖fderiv ℝ (fun q : ℝ × ℝ => g k p q.1 q.2) (f k x, f p x)
        (fderiv ℝ (f k) x v, fderiv ℝ (f p) x v)‖ ≤
        w k p * (‖fderiv ℝ (f k) x v‖ + ‖fderiv ℝ (f p) x v‖) :=
      le_trans h1 (mul_le_mul hb h2 (norm_nonneg _) (hw k p))
    simpa [Real.norm_eq_abs] using h3
  calc |fderiv ℝ (f k) x v + ∑ p : ι,
        ((fderiv ℝ (fun q : ℝ × ℝ => g k p q.1 q.2) (f k x, f p x)).comp
          ((fderiv ℝ (f k) x).prod (fderiv ℝ (f p) x))) v|
      ≤ |fderiv ℝ (f k) x v| +
          |∑ p : ι, ((fderiv ℝ (fun q : ℝ × ℝ => g k p q.1 q.2)
            (f k x, f p x)).comp ((fderiv ℝ (f k) x).prod
              (fderiv ℝ (f p) x))) v| := abs_add_le _ _
    _ ≤ |fderiv ℝ (f k) x v| +
          ∑ p : ι, |((fderiv ℝ (fun q : ℝ × ℝ => g k p q.1 q.2)
            (f k x, f p x)).comp ((fderiv ℝ (f k) x).prod
              (fderiv ℝ (f p) x))) v| := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ |fderiv ℝ (f k) x v| +
          ∑ p : ι, w k p *
            (|fderiv ℝ (f k) x v| + |fderiv ℝ (f p) x v|) := by
        gcongr with p
        exact hterm p

/-- Coordinate form of the analytic step, matching `stepBound w B k {j}`. -/
theorem coordDeriv_step_le
    [DecidableEq ι]
    (w : ι → ι → ℝ) (hw : ∀ a b, 0 ≤ w a b)
    (f : ι → (ι → ℝ) → ℝ)
    (g : ι → ι → ℝ → ℝ → ℝ)
    (hf : ∀ k, Differentiable ℝ (f k))
    (hg : ∀ k p, Differentiable ℝ (fun q : ℝ × ℝ => g k p q.1 q.2))
    (hg_bound : ∀ k p (s t : ℝ),
      ‖fderiv ℝ (fun q : ℝ × ℝ => g k p q.1 q.2) (s, t)‖ ≤ w k p)
    (x : ι → ℝ)
    (B : ι → Finset ι → ℝ)
    (hB0 : ∀ k, 1 ≤ B k ∅)
    (hB1 : ∀ k j, |coordDeriv j (f k) x| ≤ B k {j})
    (k j : ι) :
    |coordDeriv j (fun y => f k y + ∑ p : ι, g k p (f k y) (f p y)) x| ≤
      stepBound w B k {j} := by
  have h := fderiv_update_bound w hw f g hf hg hg_bound k x (Pi.single j 1)
  have h' : |coordDeriv j (fun y => f k y + ∑ p : ι, g k p (f k y) (f p y)) x| ≤
      |coordDeriv j (f k) x| +
        ∑ p : ι, w k p * (|coordDeriv j (f k) x| + |coordDeriv j (f p) x|) := by
    simpa [coordDeriv] using h
  have hstep := stepBound_singleton w B k j
  rw [hstep]
  refine le_trans h' ?_
  have hnonneg_j : ∀ q, 0 ≤ B q {j} := fun q => le_trans (abs_nonneg _) (hB1 q j)
  refine add_le_add (hB1 k j) (Finset.sum_le_sum fun p _ => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (hw k p)
  have h1 : |coordDeriv j (f k) x| ≤ B k {j} := hB1 k j
  have h2 : |coordDeriv j (f p) x| ≤ B p {j} := hB1 p j
  have hk0 : 1 ≤ B k ∅ := hB0 k
  have hp0 : 1 ≤ B p ∅ := hB0 p
  have hk1 : 0 ≤ B k {j} := hnonneg_j k
  have hp1 : 0 ≤ B p {j} := hnonneg_j p
  calc |coordDeriv j (f k) x| + |coordDeriv j (f p) x|
      ≤ B k {j} + B p {j} := add_le_add h1 h2
    _ ≤ B k {j} * B p ∅ + B p {j} * B k ∅ := by
        have hk' : B k {j} ≤ B k {j} * B p ∅ := by
          simpa [mul_one] using mul_le_mul_of_nonneg_left hp0 hk1
        have hp' : B p {j} ≤ B p {j} * B k ∅ := by
          simpa [mul_one] using mul_le_mul_of_nonneg_left hk0 hp1
        exact add_le_add hk' hp'
    _ = B p {j} * B k ∅ + B p ∅ * B k {j} := by ring

end RieszChaos.ProofsB.G
