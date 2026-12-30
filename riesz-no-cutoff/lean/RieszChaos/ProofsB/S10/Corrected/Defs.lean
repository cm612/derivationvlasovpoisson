module

public import RieszChaos.ProofsB.S10.S10Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Corrected space-time transport operator and JK normalisation (D1/D2)

This scratch module implements the corrected definitions requested by
`harness/PLAN-SIGN.md` A1/A2, kept separate from the legacy `mathcalT`
of `RieszChaos.ProofsB.S10` so that existing code still builds.

* `mathcalTs` is the space-time transport operator `𝒯 = D_N - ∂_u` on a
  function `F : ℝ → ℝ → Config N → Phase` of the base time `σ`, the offset
  `r`, and the initial configuration `Z`:
  `D_N F(s,u,Z) = ∂_σ F + phaseNewtonGenerator F`,
  hence `𝒯 F = phaseNewtonGenerator F + ∂_σ F - ∂_u F`.
  The `∂_σ` derivative is `derivWithin` on `profileTimeInterval T`, so it is
  one-sided at the endpoints of the time interval, as required by PLAN-SIGN A1.
* `backgroundVariationTs`, `testedVariationTs` are the variations of the
  predicted paths through `mathcalTs`, with the start time `s` also varying.
* `predictionJK K` is the matrix `J` scaled by a constant `K` chosen before
  `N` (D2).  `S5VariationInputJK c K` is the corresponding zero-remainder
  `c`-source variation interface suitable for B4.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S10Corrected

open RieszChaos
open RieszChaos.ProofsB.S10

/-! ## D1: the corrected space-time transport operator -/

/-- The corrected space-time transport derivative `𝒯 = D_N - ∂_u`.
`F σ r Z` is a phase-valued function of the base time `σ`, the offset `r`
and the initial configuration `Z`.  The base-time derivative is taken within
`profileTimeInterval T` (one-sided at the endpoints). -/
noncomputable def mathcalTs (α T : ℝ) (N : ℕ) (s u : ℝ) (Z : Config N)
    (F : ℝ → ℝ → Config N → Phase) : Phase :=
  phaseNewtonGenerator α N Z (F s u) +
    derivWithin (fun σ => F σ u Z) (profileTimeInterval T) s -
    deriv (fun r => F s r Z) u

/-- The Newton mark derivative on a function with values in a general
normed space `E`.  For `E = Phase` this is definitionally
`phaseNewtonGenerator`. -/
noncomputable def phaseNewtonGen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (N : ℕ) (Z : Config N) (F : Config N → E) : E :=
  ∑ k : Fin N,
    fderiv ℝ (fun z : Phase => F (Function.update Z k z)) (Z k)
      (velocity (Z k), newtonAccel α N Z k)

lemma phaseNewtonGenerator_eq_phaseNewtonGen {α : ℝ} {N : ℕ} {Z : Config N}
    (F : Config N → Phase) :
    phaseNewtonGenerator α N Z F = phaseNewtonGen α N Z F := rfl

/-- The corrected space-time operator `𝒯 = D_N - ∂_u` with values in a
general normed space `E`.  For `E = Phase` this is definitionally
`mathcalTs`. -/
noncomputable def mathcalTsGen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α T : ℝ) (N : ℕ) (s u : ℝ) (Z : Config N)
    (F : ℝ → ℝ → Config N → E) : E :=
  phaseNewtonGen α N Z (F s u) +
    derivWithin (fun σ => F σ u Z) (profileTimeInterval T) s -
    deriv (fun r => F s r Z) u

lemma mathcalTs_eq_mathcalTsGen {α T : ℝ} {N : ℕ} {s u : ℝ} {Z : Config N}
    (F : ℝ → ℝ → Config N → Phase) :
    mathcalTs α T N s u Z F = mathcalTsGen α T N s u Z F := rfl

/-- Variation of a background iterate under the corrected space-time operator:
the start time `s` and the offset `u` both vary in `F σ r Z'`. -/

noncomputable def backgroundVariationTs (α T : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (N : ℕ) (i j : Fin N)
    (t : ℕ) (k : Fin N) (u : ℝ) (Z : Config N) : Phase :=
  mathcalTs α T N s u Z
    (fun σ r Z' => backgroundPath α χ row Φ n σ N i j t k r Z')

/-- Variation of a tested iterate under the corrected space-time operator. -/
noncomputable def testedVariationTs (α T : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (N : ℕ) (i j start : Fin N)
    (t : ℕ) (u : ℝ) (Z : Config N) : Phase :=
  mathcalTs α T N s u Z
    (fun σ r Z' => testedPath α χ row Φ n σ N i j start t r Z')

/-- If the function is independent of the base-time variable `σ`, the
corrected operator reduces to the legacy `mathcalT` (which lacks `∂_σ`). -/
lemma mathcalTs_of_indep_time (α T : ℝ) (N : ℕ) (s u : ℝ) (Z : Config N)
    (F0 : ℝ → Config N → Phase) :
    mathcalTs α T N s u Z (fun _ r Z' => F0 r Z') =
      mathcalT α N u Z F0 := by
  unfold mathcalTs mathcalT
  simp

/-! ## D2: the scaled matrix `J^K = K * J` -/

/-- The kernel of `J^K`: `K` times the kernel of `predictionJ` (TeX 1576). -/
noncomputable def predictionJKernelK (K : ℝ) (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z z' : Phase) : ℝ :=
  K * predictionJKernel row N lval Φ s z z'

/-- The scaled matrix `J^K_{ik} = K J^l_{ik}` of TeX 1576, where the
sufficiently large constant `K` is chosen before `N` (PLAN-SIGN A2). -/
noncomputable def predictionJK (K : ℝ) (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (i k : Fin N) (Z : Config N) : ℝ :=
  K * predictionJ row N lval Φ s i k Z

lemma predictionJK_self_eq_zero (K : ℝ) (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (i : Fin N) (Z : Config N) :
    predictionJK K row N lval Φ s i i Z = 0 := by
  simp [predictionJK, predictionJ]

lemma predictionJK_comm (K : ℝ) (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (i k : Fin N) (Z : Config N) :
    predictionJK K row N lval Φ s i k Z =
      predictionJK K row N lval Φ s k i Z := by
  simp [predictionJK, predictionJ_comm]

lemma predictionJK_eq_kernel_of_ne {K : ℝ} (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (i k : Fin N) (Z : Config N)
    (hik : i ≠ k) :
    predictionJK K row N lval Φ s i k Z =
      (K / (N : ℝ)) * predictionJKernel row N lval Φ s (Z i) (Z k) := by
  simp [predictionJK, predictionJ, hik]
  ring

lemma predictionJK_nonneg {K : ℝ} (hK : 0 ≤ K) {row : ScalesRow}
    (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ}
    (hlval : lval = signB row N ∨ lval = signBPrime row N)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (i k : Fin N) (Z : Config N) :
    0 ≤ predictionJK K row N lval Φ s i k Z :=
  mul_nonneg hK (predictionJ_nonneg hrow hN hlval Φ s i k Z)

/-! ## Zero-remainder `c`-source variation interface with `J^K` (B4 target) -/

/-- Zero-remainder variation interface for the actual predicted paths under
the corrected space-time operator, with source constant `c` on the `W` terms
and the scaled matrix `J^K` in the recurrence.  This is the structure whose
non-emptiness is the goal of job B4 in PLAN-SIGN (with `c = 2`). -/
structure S5VariationInputJK (c K : ℝ) (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (N : ℕ) (i j : Fin N) (Z : Config N) (C0 C0' : ℝ) where
  delta : ℕ → Fin N → ℝ
  tau : ℕ → ℝ
  delta_nonneg : ∀ t k, k ∈ predictionIndexSet i j → 0 ≤ delta t k
  tau_nonneg : ∀ t, 0 ≤ tau t
  delta_bounds : ∀ t k, k ∈ predictionIndexSet i j →
    ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize (backgroundVariationTs α T χ row flow.Φ n s N i j t k u Z) u ≤
        delta t k
  tau_bounds : ∀ t, ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize (testedVariationTs α T χ row flow.Φ n s N i j i t u Z) u ≤ tau t
  delta_zero : ∀ k ∈ predictionIndexSet i j,
    delta 0 k ≤ C0 * ‖predictionDelta α f s N Z k‖
  delta_coarse : ∀ t < n - 1, ∀ k ∈ predictionIndexSet i j,
    delta (t + 1) k ≤
      c * predictionW α χ row N (signB row N) i j k Z +
        predictionBStar
          (fun k p => predictionJK K row N (signB row N) flow.Φ s k p Z)
          (predictionIndexSet i j) (delta t) k
  delta_final : ∀ k ∈ predictionIndexSet i j,
    delta n k ≤
      c * predictionW α χ row N (signBPrime row N) i j k Z +
        predictionBStar
          (fun k p => predictionJK K row N (signBPrime row N) flow.Φ s k p Z)
          (predictionIndexSet i j) (delta (n - 1)) k
  tau_zero : tau 0 ≤ C0' * ‖predictionDelta α f s N Z i‖
  tau_step : ∀ t < n,
    tau (t + 1) ≤ predictionSource α χ row N i j Z +
      (∑ k ∈ predictionIndexSet i j,
        predictionJK K row N (signB row N) flow.Φ s i k Z * delta n k) +
      (predictionRowSum
        (fun k p => predictionJK K row N (signB row N) flow.Φ s k p Z)
        (predictionIndexSet i j) i) * tau t

/-- The `c = 2` specialization of the zero-remainder `J^K` interface. -/
abbrev S5VariationInputJK2 (K : ℝ) (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (N : ℕ) (i j : Fin N) (Z : Config N) (C0 C0' : ℝ) :=
  S5VariationInputJK 2 K α T f χ row flow n s N i j Z C0 C0'

/-! ## Chain rule for the Newton mark derivative and `mathcalTs` -/

/-- Chain rule for the Newton mark derivative `phaseNewtonGen`. -/
theorem phaseNewtonGen_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} {N : ℕ} {Z : Config N}
    {A : Config N → Phase} {Q : Phase → E}
    (hA : ∀ k : Fin N,
      DifferentiableAt ℝ (fun z : Phase => A (Function.update Z k z)) (Z k))
    (hQ : DifferentiableAt ℝ Q (A Z)) :
    phaseNewtonGen α N Z (fun Z' => Q (A Z')) =
      fderiv ℝ Q (A Z) (phaseNewtonGen α N Z A) := by
  classical
  have hterm : ∀ k : Fin N,
      fderiv ℝ (fun z : Phase => Q (A (Function.update Z k z))) (Z k)
          (velocity (Z k), newtonAccel α N Z k) =
        fderiv ℝ Q (A Z)
          (fderiv ℝ (fun z : Phase => A (Function.update Z k z)) (Z k)
            (velocity (Z k), newtonAccel α N Z k)) := by
    intro k
    have hAk := hA k
    have hQ' : DifferentiableAt ℝ Q
        ((fun z : Phase => A (Function.update Z k z)) (Z k)) := by
      simpa using hQ
    have hcomp := fderiv_comp (Z k) hQ' hAk
    have hpt : (fun z : Phase => A (Function.update Z k z)) (Z k) = A Z := by
      simp
    have hcomp' : fderiv ℝ (fun z : Phase => Q (A (Function.update Z k z))) (Z k) =
        (fderiv ℝ Q (A Z)).comp
          (fderiv ℝ (fun z : Phase => A (Function.update Z k z)) (Z k)) := by
      simpa [Function.comp_def, hpt] using hcomp
    rw [hcomp']
    rfl
  unfold phaseNewtonGen
  calc ∑ k : Fin N,
        fderiv ℝ (fun z : Phase => Q (A (Function.update Z k z))) (Z k)
          (velocity (Z k), newtonAccel α N Z k)
      = ∑ k : Fin N, fderiv ℝ Q (A Z)
          (fderiv ℝ (fun z : Phase => A (Function.update Z k z)) (Z k)
            (velocity (Z k), newtonAccel α N Z k)) :=
        Finset.sum_congr rfl (fun k _ => hterm k)
    _ = fderiv ℝ Q (A Z) (∑ k : Fin N,
          fderiv ℝ (fun z : Phase => A (Function.update Z k z)) (Z k)
            (velocity (Z k), newtonAccel α N Z k)) := by
        rw [map_sum]

/-- Chain rule for the corrected space-time operator `mathcalTsGen`:
`𝒯 (Q ∘ A) = DQ(A) (𝒯 A)` on the nose (no additive defect), under the
differentiability of `A` in the marks, the base time, and the offset. -/
theorem mathcalTsGen_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α T : ℝ} {N : ℕ} {s u : ℝ} {Z : Config N}
    {A : ℝ → ℝ → Config N → Phase} {Q : Phase → E}
    (huniq : UniqueDiffWithinAt ℝ (profileTimeInterval T) s)
    (hQ : DifferentiableAt ℝ Q (A s u Z))
    (hA_mark : ∀ k : Fin N,
      DifferentiableAt ℝ (fun z : Phase => A s u (Function.update Z k z)) (Z k))
    (hA_σ : HasDerivWithinAt (fun σ => A σ u Z)
      (derivWithin (fun σ => A σ u Z) (profileTimeInterval T) s)
      (profileTimeInterval T) s)
    (hA_r : HasDerivAt (fun r => A s r Z)
      (deriv (fun r => A s r Z) u) u) :
    mathcalTsGen α T N s u Z (fun σ r Z' => Q (A σ r Z')) =
      fderiv ℝ Q (A s u Z) (mathcalTsGen α T N s u Z A) := by
  have hmark : phaseNewtonGen α N Z (fun Z' => Q (A s u Z')) =
      fderiv ℝ Q (A s u Z) (phaseNewtonGen α N Z (A s u)) :=
    phaseNewtonGen_comp hA_mark hQ
  have hQfd : HasFDerivAt Q (fderiv ℝ Q (A s u Z)) (A s u Z) := hQ.hasFDerivAt
  have hσcomp : HasDerivWithinAt (fun σ => Q (A σ u Z))
      (fderiv ℝ Q (A s u Z)
        (derivWithin (fun σ => A σ u Z) (profileTimeInterval T) s))
      (profileTimeInterval T) s := by
    have hcomp := hQfd.hasFDerivWithinAt.comp_hasDerivWithinAt s hA_σ
      (fun σ _ => Set.mem_univ (A σ u Z))
    simpa [Function.comp_def] using hcomp
  have hσeq : derivWithin (fun σ => Q (A σ u Z)) (profileTimeInterval T) s =
      fderiv ℝ Q (A s u Z)
        (derivWithin (fun σ => A σ u Z) (profileTimeInterval T) s) :=
    hσcomp.derivWithin huniq
  have hrcomp : HasDerivAt (fun r => Q (A s r Z))
      (fderiv ℝ Q (A s u Z) (deriv (fun r => A s r Z) u)) u := by
    have hcomp := hQfd.comp_hasDerivAt u hA_r
    simpa [Function.comp_def] using hcomp
  have hreq : deriv (fun r => Q (A s r Z)) u =
      fderiv ℝ Q (A s u Z) (deriv (fun r => A s r Z) u) := hrcomp.deriv
  unfold mathcalTsGen
  change phaseNewtonGen α N Z (fun Z' => Q (A s u Z')) +
      derivWithin (fun σ => Q (A σ u Z)) (profileTimeInterval T) s -
      deriv (fun r => Q (A s r Z)) u =
    fderiv ℝ Q (A s u Z)
      (phaseNewtonGen α N Z (A s u) +
        derivWithin (fun σ => A σ u Z) (profileTimeInterval T) s -
        deriv (fun r => A s r Z) u)
  rw [hmark, hσeq, hreq]
  simp only [map_add, map_sub]

/-- Component extraction: the position part of `mathcalTsGen` on a
phase-valued function is `mathcalTsGen` of the position component. -/
lemma position_mathcalTsGen {α T : ℝ} {N : ℕ} {s u : ℝ} {Z : Config N}
    {A : ℝ → ℝ → Config N → Phase}
    (huniq : UniqueDiffWithinAt ℝ (profileTimeInterval T) s)
    (hA_mark : ∀ k : Fin N,
      DifferentiableAt ℝ (fun z : Phase => A s u (Function.update Z k z)) (Z k))
    (hA_σ : HasDerivWithinAt (fun σ => A σ u Z)
      (derivWithin (fun σ => A σ u Z) (profileTimeInterval T) s)
      (profileTimeInterval T) s)
    (hA_r : HasDerivAt (fun r => A s r Z)
      (deriv (fun r => A s r Z) u) u) :
    mathcalTsGen α T N s u Z (fun σ r Z' => position (A σ r Z')) =
      position (mathcalTsGen α T N s u Z A) := by
  have h := mathcalTsGen_comp (α := α) (T := T) (N := N) (s := s) (u := u) (Z := Z)
    (A := A) (Q := (ContinuousLinearMap.fst ℝ Pos Pos : Phase →L[ℝ] Pos))
    huniq (ContinuousLinearMap.differentiableAt _) hA_mark hA_σ hA_r
  rw [ContinuousLinearMap.fderiv] at h
  simpa [position] using h

/-- Component extraction: the velocity part of `mathcalTsGen` on a
phase-valued function is `mathcalTsGen` of the velocity component. -/
lemma velocity_mathcalTsGen {α T : ℝ} {N : ℕ} {s u : ℝ} {Z : Config N}
    {A : ℝ → ℝ → Config N → Phase}
    (huniq : UniqueDiffWithinAt ℝ (profileTimeInterval T) s)
    (hA_mark : ∀ k : Fin N,
      DifferentiableAt ℝ (fun z : Phase => A s u (Function.update Z k z)) (Z k))
    (hA_σ : HasDerivWithinAt (fun σ => A σ u Z)
      (derivWithin (fun σ => A σ u Z) (profileTimeInterval T) s)
      (profileTimeInterval T) s)
    (hA_r : HasDerivAt (fun r => A s r Z)
      (deriv (fun r => A s r Z) u) u) :
    mathcalTsGen α T N s u Z (fun σ r Z' => velocity (A σ r Z')) =
      velocity (mathcalTsGen α T N s u Z A) := by
  have h := mathcalTsGen_comp (α := α) (T := T) (N := N) (s := s) (u := u) (Z := Z)
    (A := A) (Q := (ContinuousLinearMap.snd ℝ Pos Pos : Phase →L[ℝ] Pos))
    huniq (ContinuousLinearMap.differentiableAt _) hA_mark hA_σ hA_r
  rw [ContinuousLinearMap.fderiv] at h
  simpa [velocity] using h

end RieszChaos.ProofsB.S10Corrected
