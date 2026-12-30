module

public import RieszChaos.ProofsB.S10.Corrected.Defs
public import RieszChaos.ProofsB.S10.Corrected.Transport
public import RieszChaos.ProofsB.S10.S10Recurrence
public import RieszChaos.ProofsB.S5.Variation.S5InitialVariationBound
public import RieszChaos.ProofsB.S5.Variation.S5InitialVariationResults
public import RieszChaos.ProofsB.S5.Local.S5IndependentDerivExplicit
public import RieszChaos.ProofsB.S5.Counterexample.NormalizedBackgroundStep

/-!
# m7: corrected S5 variation interface and the actual initial variation bound

This module isolates the remaining B1/B2 variation input for the corrected
space-time operator `mathcalTs` and the scaled matrix `predictionJK`.

* `M7VariationInputJK c K` is the corrected variation interface: it has the
  same fields as `S10Corrected.S5VariationInputJK c K` except that the source
  term in `tau_step` also carries the factor `c`.  For `c = 2` this is forced
  by `variationSize (V, ∫V) u ≤ 2 sup ‖V‖`: the `N = 2` configuration with
  empty `predictionIndexSet` refutes the coefficient-`1` form (see
  `M7Counterexample.lean`).
* `m7_initial_variation_ts_le`: the initial variation bound (B2) for the
  independent characteristic under `mathcalTs`, with the uniform explicit
  constant `m7InitC hbase`.  No additive remainder is needed because
  `mathcalTs` annihilates the time-translation defect.
* `m7_variationInputJK_of_steps`: the induction assembling a full
  `M7VariationInputJK c K` from the actual-path step bounds (B3).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10Corrected

/-! ## The explicit uniform initial constant -/

/-- The uniform constant of the corrected initial variation bound,
`1 + 2 K exp K` with `K = vlasovFieldLipConst hbase`. -/
noncomputable def m7InitC {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) : ℝ :=
  let K := vlasovFieldLipConst (α := α) (T := T) (f := f) hbase
  1 + 2 * (K * Real.exp K)

lemma m7InitC_nonneg {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) : 0 ≤ m7InitC hbase := by
  have hK1 := vlasovFieldLipConst_one_le (α := α) (T := T) (f := f) hbase
  have hK0 : 0 ≤ vlasovFieldLipConst (α := α) (T := T) (f := f) hbase :=
    le_trans zero_le_one hK1
  dsimp [m7InitC]
  positivity

lemma one_le_m7InitC {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) : 1 ≤ m7InitC hbase := by
  have hK1 := vlasovFieldLipConst_one_le (α := α) (T := T) (f := f) hbase
  have hK0 : 0 ≤ vlasovFieldLipConst (α := α) (T := T) (f := f) hbase :=
    le_trans zero_le_one hK1
  have hexp : 0 < Real.exp (vlasovFieldLipConst (α := α) (T := T) (f := f) hbase) :=
    Real.exp_pos _
  dsimp [m7InitC]
  nlinarith [mul_nonneg hK0 hexp.le]

/-! ## The `u = 0` value of `mathcalTs` on the independent path -/

/-- At `u = 0`, if the ambient offset derivative of the independent path
exists and equals the Vlasov field, then `mathcalTs` applied to the
independent path is `D_z Φ(s,s) · (0, Δ_k)`, i.e. `(0, Δ_k)`. -/
lemma mathcalTs_independentPath_zero_of_hasDerivAt
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {N : ℕ} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {Z : Config N} {k : Fin N}
    (hder : HasDerivAt (fun r : ℝ => independentPath Φ s r (Z k))
      (vlasovField α f s (Z k)) 0) :
    mathcalTs α T N s 0 Z (fun σ r Z' => independentPath Φ σ r (Z' k)) =
      (fderiv ℝ (fun z : Phase => Φ s s z) (Z k))
        (0, predictionDelta α f s N Z k) := by
  have hT : 0 ≤ T := le_trans hs.1 hs.2
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  unfold mathcalTs
  have hσ : derivWithin (fun σ : ℝ => independentPath Φ σ 0 (Z k))
      (profileTimeInterval T) s = 0 := by
    have huniq : UniqueDiffWithinAt ℝ (profileTimeInterval T) s :=
      (uniqueDiffOn_Icc (by linarith : (0 : ℝ) < T + 1)) s hsP
    have hconst : HasDerivWithinAt (fun σ : ℝ => independentPath Φ σ 0 (Z k)) 0
        (profileTimeInterval T) s := by
      refine (hasDerivWithinAt_const s (profileTimeInterval T) (Z k)).congr ?_ ?_
      · intro σ hσP
        simpa [independentPath] using hΦ.identity σ hσP (Z k)
      · simpa [independentPath] using hΦ.identity s hsP (Z k)
    exact hconst.derivWithin huniq
  have hgen : phaseNewtonGenerator α N Z
      (fun Z' : Config N => independentPath Φ s 0 (Z' k)) =
      (velocity (Z k), newtonAccel α N Z k) := by
    have hfun : (fun Z' : Config N => independentPath Φ s 0 (Z' k)) =
        fun Z' => Z' k := by
      funext Z'
      simpa [independentPath] using hΦ.identity s hsP (Z' k)
    rw [hfun]
    have h := phaseNewtonGenerator_single α Z (fun z : Phase => z) k
    have hfid : fderiv ℝ (fun z : Phase => z) (Z k) =
        ContinuousLinearMap.id ℝ Phase := by simp
    rw [hfid] at h
    simpa using h
  have hr : deriv (fun r : ℝ => independentPath Φ s r (Z k)) 0 =
      vlasovField α f s (Z k) := hder.deriv
  have hfid : fderiv ℝ (fun z : Phase => Φ s s z) (Z k) =
      ContinuousLinearMap.id ℝ Phase := by
    have hfun : (fun z : Phase => Φ s s z) = fun z : Phase => z := by
      funext z
      exact hΦ.identity s hsP z
    rw [hfun]
    simp
  rw [hgen, hσ, hr, hfid]
  simp [predictionDelta, vlasovField]

/-! ## Corrected initial variation bound (B2) -/

/-- **B2, corrected operator.** For `u ∈ [0, 1)`, `s ∈ [0, T]` and any mark
`k`, the initial variation of the independent characteristic under
`mathcalTs` is bounded by `m7InitC hbase * ‖Δ_k‖`, uniformly in `N, s, u, Z`.
The only extra hypothesis handles the corner `(s, u) = (0, 0)` for a general
characteristic family; it is automatic for the clamped `IsTimeDepFlow`. -/
theorem m7_variationSize_independentPathTs_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {N : ℕ} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {Z : Config N} {k : Fin N}
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hzero : s = 0 →
      HasDerivAt (fun r : ℝ => Φ r 0 (Z k)) (vlasovField α f 0 (Z k)) 0) :
    variationSize (mathcalTs α T N s u Z
      (fun σ r Z' => independentPath Φ σ r (Z' k))) u ≤
      m7InitC hbase * ‖predictionDelta α f s N Z k‖ := by
  have hT : 0 ≤ T := le_trans hs.1 hs.2
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hC0 := m7InitC_nonneg hbase
  have hC1 := one_le_m7InitC hbase
  rcases eq_or_lt_of_le hu0 with h0 | hpos
  · -- u = 0: the value is exactly `(0, Δ_k)`.
    have hu_eq : u = 0 := h0.symm
    subst hu_eq
    have hder : HasDerivAt (fun r : ℝ => independentPath Φ s r (Z k))
        (vlasovField α f s (Z k)) 0 := by
      rcases eq_or_lt_of_le hs.1 with hs0 | hspos
      · subst hs0
        simpa [independentPath] using hzero rfl
      · exact hasDerivAt_independentPath_zero_of_pos α f hΦ hs hT hspos (Z k)
    have hval := mathcalTs_independentPath_zero_of_hasDerivAt hΦ hs hder
    rw [hval]
    have hfid : fderiv ℝ (fun z : Phase => Φ s s z) (Z k) =
        ContinuousLinearMap.id ℝ Phase := by
      have hfun : (fun z : Phase => Φ s s z) = fun z : Phase => z := by
        funext z
        exact hΦ.identity s hsP z
      rw [hfun]
      simp
    rw [hfid]
    have hvar : variationSize ((0 : Pos), predictionDelta α f s N Z k) 0 =
        ‖predictionDelta α f s N Z k‖ := by
      simp [variationSize, position, velocity, div_zero]
    rw [ContinuousLinearMap.id_apply, hvar]
    calc ‖predictionDelta α f s N Z k‖
        = 1 * ‖predictionDelta α f s N Z k‖ := (one_mul _).symm
      _ ≤ m7InitC hbase * ‖predictionDelta α f s N Z k‖ :=
          mul_le_mul_of_nonneg_right hC1 (norm_nonneg _)
  · -- u > 0: the transport identity gives the pure velocity kick.
    have ht0 : 0 < s + u := by linarith [hs.1, hpos]
    have ht1 : s + u < T + 1 := by linarith [hs.2, hu1]
    have hval := mathcalTs_independentPath (N := N) (Z := Z) (k := k)
      hΦ hs ht0 ht1
    rw [hval]
    have hK1 := vlasovFieldLipConst_one_le (α := α) (T := T) (f := f) hbase
    have hK0 : 0 ≤ vlasovFieldLipConst (α := α) (T := T) (f := f) hbase :=
      le_trans zero_le_one hK1
    have hexp : 0 ≤ Real.exp (vlasovFieldLipConst (α := α) (T := T) (f := f) hbase) :=
      (Real.exp_pos _).le
    have hL : ‖fderiv ℝ (fun w : Phase => Φ (s + u) s w) (Z k) -
        ContinuousLinearMap.id ℝ Phase‖ ≤
        (vlasovFieldLipConst (α := α) (T := T) (f := f) hbase *
          Real.exp (vlasovFieldLipConst (α := α) (T := T) (f := f) hbase)) * u := by
      have h := norm_fderiv_independentPath_sub_id_le_explicit (α := α) (T := T)
        (f := f) (Φ := Φ) hbase hΦ hs hT hu0 hu1.le u ⟨hu0, le_rfl⟩ (Z k)
      simpa [independentPath, mul_assoc] using h
    have hvar := variationSize_fderiv_zero_delta_le α Φ (N := N) s u Z k
      (predictionDelta α f s N Z k) (mul_nonneg hK0 hexp) hu0 hu1.le hL
    simpa [m7InitC, predictionDelta, mul_assoc] using hvar

/-- Initial bound for the actual background variation at `t = 0`. -/
theorem m7_backgroundVariationTs_zero_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {k : Fin N} {u : ℝ} {Z : Config N}
    (hbase : BaseProfile α T f) (hrow : IsSignScaleRow row) (hN : 2 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hu0 : 0 ≤ u) (huH : u ≤ signH row N)
    (hzero : s = 0 →
      HasDerivAt (fun r : ℝ => flow.Φ r 0 (Z k))
        (vlasovField α f 0 (Z k)) 0) :
    variationSize
        (backgroundVariationTs α T χ row flow.Φ n s N i j 0 k u Z) u ≤
      m7InitC hbase * ‖predictionDelta α f s N Z k‖ := by
  have hu1 : u < 1 := lt_of_le_of_lt huH (signH_lt_one_of_two_le row hrow hN)
  have h := m7_variationSize_independentPathTs_le (Φ := flow.Φ) hbase
    flow.characteristic hs hu0 hu1 (Z := Z) (k := k) hzero
  simpa [backgroundVariationTs, backgroundPath, independentPath] using h

/-- Initial bound for the actual tested variation at `t = 0`. -/
theorem m7_testedVariationTs_zero_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j start : Fin N} {u : ℝ} {Z : Config N}
    (hbase : BaseProfile α T f) (hrow : IsSignScaleRow row) (hN : 2 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hu0 : 0 ≤ u) (huH : u ≤ signH row N)
    (hzero : s = 0 →
      HasDerivAt (fun r : ℝ => flow.Φ r 0 (Z start))
        (vlasovField α f 0 (Z start)) 0) :
    variationSize
        (testedVariationTs α T χ row flow.Φ n s N i j start 0 u Z) u ≤
      m7InitC hbase * ‖predictionDelta α f s N Z start‖ := by
  have hu1 : u < 1 := lt_of_le_of_lt huH (signH_lt_one_of_two_le row hrow hN)
  have h := m7_variationSize_independentPathTs_le (Φ := flow.Φ) hbase
    flow.characteristic hs hu0 hu1 (Z := Z) (k := start) hzero
  simpa [testedVariationTs, testedPath, independentPath] using h

/-! ## The corrected variation structure with the factor `c` on both sources -/

/-- Corrected variation interface for the actual paths under `mathcalTs` and
the scaled matrix `J^K = K * J`.  It differs from
`S10Corrected.S5VariationInputJK c K` only in that `tau_step` also carries the
factor `c` on `predictionSource`.  For `c = 2` this is the exact form
suggested by `variationSize (V, ∫V) u ≤ 2 sup ‖V‖`; the `N = 2` configuration
with empty `predictionIndexSet` refutes the coefficient-`1` form. -/
structure M7VariationInputJK (c K : ℝ) (α T : ℝ) (f : ℝ → Phase → ℝ)
    (χ : ℝ → ℝ) (row : ScalesRow) (flow : IndependentVlasovFlow α T f)
    (n : ℕ) (s : ℝ) (N : ℕ) (i j : Fin N) (Z : Config N) (C0 C0' : ℝ) where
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
    tau (t + 1) ≤
      c * predictionSource α χ row N i j Z +
        (∑ k ∈ predictionIndexSet i j,
          predictionJK K row N (signB row N) flow.Φ s i k Z * delta n k) +
        (predictionRowSum
          (fun k p => predictionJK K row N (signB row N) flow.Φ s k p Z)
          (predictionIndexSet i j) i) * tau t

lemma m7_predictionSource_nonneg (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (N : ℕ) (i j : Fin N) (Z : Config N) :
    0 ≤ predictionSource α χ row N i j Z := by
  unfold predictionSource
  positivity

lemma m7_predictionW_nonneg (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ)
    (lval : ℝ) (i j k : Fin N) (Z : Config N) :
    0 ≤ predictionW α χ row N lval i j k Z := by
  unfold predictionW
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  refine mul_nonneg (by positivity) ?_
  refine add_nonneg (add_nonneg ?_ (norm_nonneg _)) (norm_nonneg _)
  exact Finset.sum_nonneg fun p _ => norm_nonneg _

/-- Every `S5VariationInputJK c K` with `c ≥ 1` is a corrected variation
input.  (The reverse implication fails for `N = 2`, see
`M7Counterexample.lean`.) -/
def S5VariationInputJK.toM7 {c K : ℝ} {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {row : ScalesRow} {flow : IndependentVlasovFlow α T f}
    {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N} {Z : Config N} {C0 C0' : ℝ}
    (hc : 1 ≤ c)
    (h : S5VariationInputJK c K α T f χ row flow n s N i j Z C0 C0') :
    M7VariationInputJK c K α T f χ row flow n s N i j Z C0 C0' where
  delta := h.delta
  tau := h.tau
  delta_nonneg := h.delta_nonneg
  tau_nonneg := h.tau_nonneg
  delta_bounds := h.delta_bounds
  tau_bounds := h.tau_bounds
  delta_zero := h.delta_zero
  delta_coarse := h.delta_coarse
  delta_final := h.delta_final
  tau_zero := h.tau_zero
  tau_step := fun t ht => by
    have hsrc := m7_predictionSource_nonneg α χ row N i j Z
    have hle := h.tau_step t ht
    have hmul : predictionSource α χ row N i j Z ≤
        c * predictionSource α χ row N i j Z := by
      nlinarith [hsrc]
    linarith

end RieszChaos.ProofsB.S11Migrate.M7
