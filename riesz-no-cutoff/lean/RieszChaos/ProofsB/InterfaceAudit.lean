module

public import RieszChaos.ProofsB.MassPathLoss
public import RieszChaos.Proofs.Propagator
public import RieszChaos.Loss.PathLossBackwardDefs

/-!
# Interface audit for `exists_backwardTest_terminal`

This file records three concrete, compile-checked ingredients for the
backward terminal test:

* the norm bound and terminal-data ODE identity for the Dyson propagator
  `pr_U` of `RieszChaos/Proofs/{Dyson,Propagator}.lean`;
* the exact change-of-variables identity rewriting the transposed
  pulled-back-kernel integral in physical Vlasov coordinates;
* the degenerate `A = 0` (hence `φ = 0`) case of
  `exists_backwardTest_terminal`.

The analytic gap left for a full proof is stated in `AUDIT.md`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace NNReal

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

section DysonTerminal

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- Uniform norm bound for the two-parameter Dyson propagator:
`‖U_{t,s}‖ ≤ ‖1‖ exp(M |t-s|)` when `‖T r‖ ≤ M`. -/
theorem pr_U_norm_le {T : ℝ → 𝔸} (hT : Continuous T) {M : ℝ} (hM : ∀ r, ‖T r‖ ≤ M)
    (s t : ℝ) :
    ‖pr_U T t s‖ ≤ ‖(1 : 𝔸)‖ * Real.exp (M * |t - s|) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set x : ℝ := M * |t - s| with hx
  have hpow : ∀ n : ℕ, (M * |t - s|) ^ n = x ^ n := fun n => by rw [hx]
  have hsum_norm : Summable fun n : ℕ => ‖pr_dyson T s n t‖ := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _)
      (fun n => pr_dyson_norm_le hT hM s n t) ?_
    have h2 : Summable fun n : ℕ => ‖(1 : 𝔸)‖ * (M * |t - s|) ^ n / n.factorial := by
      have h0 : Summable fun n : ℕ => ‖(1 : 𝔸)‖ * ((M * |t - s|) ^ n / n.factorial) :=
        (Real.summable_pow_div_factorial (M * |t - s|)).mul_left ‖(1 : 𝔸)‖
      have h0' : (fun n : ℕ => ‖(1 : 𝔸)‖ * ((M * |t - s|) ^ n / n.factorial)) =
          fun n : ℕ => ‖(1 : 𝔸)‖ * (M * |t - s|) ^ n / n.factorial := by
        funext n; exact mul_div_assoc' _ _ _
      rwa [h0'] at h0
    simpa [hpow] using h2
  have hsum_rhs : Summable fun n : ℕ => ‖(1 : 𝔸)‖ * x ^ n / n.factorial := by
    have h0 : Summable fun n : ℕ => ‖(1 : 𝔸)‖ * (x ^ n / n.factorial) :=
      (Real.summable_pow_div_factorial x).mul_left ‖(1 : 𝔸)‖
    have h0' : (fun n : ℕ => ‖(1 : 𝔸)‖ * (x ^ n / n.factorial)) =
        fun n : ℕ => ‖(1 : 𝔸)‖ * x ^ n / n.factorial := by
      funext n; exact mul_div_assoc' _ _ _
    rwa [h0'] at h0
  calc
    ‖pr_U T t s‖ = ‖∑' n : ℕ, pr_dyson T s n t‖ := rfl
    _ ≤ ∑' n : ℕ, ‖pr_dyson T s n t‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, ‖(1 : 𝔸)‖ * x ^ n / n.factorial := by
      refine Summable.tsum_le_tsum (fun n => ?_) hsum_norm hsum_rhs
      simpa [hpow] using pr_dyson_norm_le hT hM s n t
    _ = ‖(1 : 𝔸)‖ * ∑' n : ℕ, (x ^ n / n.factorial) := by
      simp_rw [mul_div_assoc]
      rw [tsum_mul_left]
    _ = ‖(1 : 𝔸)‖ * Real.exp x := by
      congr 1
      rw [Real.exp_eq_exp_ℝ]
      exact (congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) x).symm

/-- Terminal-data solution built from the Dyson propagator:
`t ↦ U_{t,s} x`. -/
noncomputable def pr_terminalSolution (T : ℝ → 𝔸) (s : ℝ) (x : 𝔸) (t : ℝ) : 𝔸 :=
  pr_U T t s * x

/-- The terminal-data Dyson solution equals `x` at the base point `s`. -/
theorem pr_terminalSolution_at_base (T : ℝ → 𝔸) (s : ℝ) (x : 𝔸) :
    pr_terminalSolution T s x s = x := by
  simp [pr_terminalSolution, pr_U_self]

/-- The terminal-data Dyson solution solves `W' = -T W`. -/
theorem pr_terminalSolution_hasDerivAt {T : ℝ → 𝔸} (hT : Continuous T) {M : ℝ}
    (hM : ∀ r, ‖T r‖ ≤ M) (s : ℝ) (x : 𝔸) (t : ℝ) :
    HasDerivAt (fun r => pr_terminalSolution T s x r)
      (-(T t * pr_terminalSolution T s x t)) t := by
  have h := (pr_W_hasDerivAt hT hM s t).mul_const x
  simpa [pr_terminalSolution, pr_U, neg_mul, mul_assoc] using h

/-- Norm bound for the terminal-data Dyson solution. -/
theorem pr_terminalSolution_norm_le {T : ℝ → 𝔸} (hT : Continuous T) {M : ℝ}
    (hM : ∀ r, ‖T r‖ ≤ M) (s : ℝ) (x : 𝔸) (t : ℝ) :
    ‖pr_terminalSolution T s x t‖ ≤ ‖(1 : 𝔸)‖ * Real.exp (M * |t - s|) * ‖x‖ := by
  calc
    ‖pr_terminalSolution T s x t‖ = ‖pr_U T t s * x‖ := rfl
    _ ≤ ‖pr_U T t s‖ * ‖x‖ := norm_mul_le _ _
    _ ≤ (‖(1 : 𝔸)‖ * Real.exp (M * |t - s|)) * ‖x‖ :=
      mul_le_mul_of_nonneg_right (pr_U_norm_le hT hM s t) (norm_nonneg _)

end DysonTerminal

section ChangeOfVariables

/-- Change of variables in the transposed pulled-back kernel integral:
for `t ∈ [0,T+1]`, integrating against the fixed measure `f_0 dz` equals
integrating the physical kernel against `f_t dy` after composing the test
with `Φ_{0,t}`. -/
theorem integral_transposedKernel_pulledBack_eq
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (z : Phase) (g : Phase → ℝ) :
    ∫ z', transposedKernel (pulledBackKernel α f Φ t) z z' * g z'
        ∂(vlasovMeasure f 0)
      = ∫ y, linearisedKernel α f t y (Φ t 0 z) * g (Φ 0 t y)
        ∂(vlasovMeasure f t) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T :=
    Set.mem_Icc.2 ⟨le_rfl, (Set.mem_Icc.1 ht).1.trans (Set.mem_Icc.1 ht).2⟩
  have hid := hframe.characteristics.identity
  have hcomp := hframe.characteristics.composition
  have hleft : ∀ z, Φ 0 t (Φ t 0 z) = z := fun z => by
    rw [hcomp 0 h0 t ht 0 h0 z, hid 0 h0 z]
  have hright : ∀ w, Φ t 0 (Φ 0 t w) = w := fun w => by
    rw [hcomp t ht 0 h0 t ht w, hid t ht w]
  have hrange : Set.range (Φ t 0) = Set.univ :=
    Set.eq_univ_of_forall fun w => ⟨Φ 0 t w, hright w⟩
  have emb : MeasurableEmbedding (Φ t 0) :=
    MeasurableEmbedding.of_measurable_inverse (hframe.pushes_measure t ht).measurable
      (by rw [hrange]; exact MeasurableSet.univ)
      (hframe.pushes_measure_backward t ht).measurable hleft
  have e := (hframe.pushes_measure t ht).integral_comp emb
    (fun y : Phase => linearisedKernel α f t y (Φ t 0 z) * g (Φ 0 t y))
  rw [← e]
  simp [transposedKernel, pulledBackKernel, hleft]

end ChangeOfVariables

section DegenerateEndpoint

/-- Degenerate case `A = 0` of `exists_backwardTest_terminal`: the only
`IsCbOneBound φ 0` test is `φ = 0`, and the zero backward test solves the
terminal problem with constant `0`. -/
theorem exists_backwardTest_terminal_bound_zero {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {φ : Phase → ℝ}
    (hφ : IsCbOneBound φ 0) (t₀ : ℝ) :
    ∃ a : ℝ → Phase → ℝ, IsBackwardTest 2 T f Φ a ∧ a t₀ = φ ∧
      ∀ t ∈ profileTimeInterval T, IsCbOneBound (a t) (1 * 0) := by
  have hzero : ∀ z : Phase, φ z = 0 := by
    intro z
    have hle : |φ z| + ‖fderiv ℝ φ z‖ ≤ 0 := hφ.2.2 z
    have h1 : 0 ≤ ‖fderiv ℝ φ z‖ := norm_nonneg _
    have h2 : |φ z| ≤ 0 := by linarith
    exact abs_eq_zero.mp (le_antisymm h2 (abs_nonneg _))
  have hEq : (fun _ : Phase => (0 : ℝ)) = φ := by
    funext z; exact (hzero z).symm
  refine ⟨fun _ _ => 0, isBackwardTest_zero, hEq, ?_⟩
  intro t ht
  simpa using (isCbOneBound_zero : IsCbOneBound (fun _ : Phase => (0 : ℝ)) 0)

end DegenerateEndpoint

section ModelAudit

/-- The existing zero-density witness `freeCharacteristic_isVlasovFrame`
does not satisfy `PathLossProfile`, because `PathLossProfile.positive`
requires strictly positive density at every phase point.  Thus the
combined hypothesis of `exists_backwardTest_terminal` is not witnessed by
that model; its non-vacuity is supplied by the existence results
`exists_strongProfile` / `exists_vlasovFrame`. -/
theorem zero_not_pathLossProfile {T : ℝ} (hT : 0 < T) :
    ¬ PathLossProfile T (fun _ _ => (0 : ℝ)) := by
  intro h
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [h.hT]⟩
  have hpos := h.positive 0 h0 (0 : Phase)
  exact lt_irrefl (0 : ℝ) hpos

/-- `profileTimeInterval T` is nonempty whenever `0 < T` (so `T > 0` in
`PathLossProfile` excludes an empty time domain). -/
theorem profileTimeInterval_nonempty_of_pos {T : ℝ} (hT : 0 < T) :
    (profileTimeInterval T).Nonempty :=
  ⟨0, le_rfl, by linarith⟩

end ModelAudit

end RieszChaos.ProofsB
