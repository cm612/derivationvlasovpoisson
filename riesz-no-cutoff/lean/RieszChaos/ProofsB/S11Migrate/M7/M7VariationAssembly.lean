module

public import RieszChaos.ProofsB.S11Migrate.M7.M7VariationRecurrence
public import RieszChaos.ProofsB.IndependentFlowSupport

/-!
# m7: conditional B4 assembly from the explicit B3 step inputs

This module states the **exact remaining analytic input** (B3) for the
corrected `S5VariationInput`:

* `M7BackgroundSteps c K` — the background step inequality under the
  corrected space-time operator `mathcalTs` and the scaled matrix
  `predictionJK K`;
* `M7TestedSteps c K` — the tested step inequality under `mathcalTs`,
  with coefficient `c` on `predictionSource`.

For the clamped-flow representative, the initial `t = 0` bounds with
constant `m7InitC hbase` are unconditional (`m7VariationCore`).  Combining
them with the step inputs by induction gives a full
`M7VariationInputJK c K 2` construction for minimal `c = 2` (or any
`c, K` with the corresponding step inputs).  No claim is made that
`M7BackgroundSteps`/`M7TestedSteps` are proved here; they are the
differentiation-under-integral and perturbed-argument content of B3.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10Corrected

/-- Explicit background step input (B3, background side). -/
def M7BackgroundSteps (c K : ℝ) (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (N : ℕ) (i j : Fin N) (Z : Config N) : Prop :=
  ∀ (t : ℕ) (delta : Fin N → ℝ),
    (∀ k ∈ predictionIndexSet i j, 0 ≤ delta k) →
    (∀ k ∈ predictionIndexSet i j, ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize (backgroundVariationTs α T χ row flow.Φ n s N i j t k u Z) u ≤
        delta k) →
    ∀ k ∈ predictionIndexSet i j, ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize
          (backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k u Z) u ≤
        c * predictionW α χ row N
            (if t + 1 = n then signBPrime row N else signB row N) i j k Z +
          predictionBStar
            (fun k p => predictionJK K row N
              (if t + 1 = n then signBPrime row N else signB row N) flow.Φ s k p Z)
            (predictionIndexSet i j) delta k

/-- Explicit tested step input (B3, tested side). -/
def M7TestedSteps (c K : ℝ) (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (N : ℕ) (i j : Fin N) (Z : Config N) : Prop :=
  ∀ (t : ℕ) (delta : Fin N → ℝ) (tau : ℝ),
    (∀ k ∈ predictionIndexSet i j, 0 ≤ delta k) → 0 ≤ tau →
    (∀ k ∈ predictionIndexSet i j, ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize (backgroundVariationTs α T χ row flow.Φ n s N i j n k u Z) u ≤
        delta k) →
    (∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize (testedVariationTs α T χ row flow.Φ n s N i j i t u Z) u ≤
        tau) →
    ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize
          (testedVariationTs α T χ row flow.Φ n s N i j i (t + 1) u Z) u ≤
        c * predictionSource α χ row N i j Z +
          (∑ k ∈ predictionIndexSet i j,
            predictionJK K row N (signB row N) flow.Φ s i k Z * delta k) +
          (predictionRowSum
            (fun k p => predictionJK K row N (signB row N) flow.Φ s k p Z)
            (predictionIndexSet i j) i) * tau

/-- For the clamped flow, the `u = 0` ambient offset derivative of the
independent path at time `0` exists and equals the Vlasov field. -/
lemma m7_clamped_zero_hasDerivAt
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    {Φ : ℝ → ℝ → Phase → Phase}
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) Φ)
    (z : Phase) :
    HasDerivAt (fun r : ℝ => Φ r 0 z) (vlasovField α f 0 z) 0 := by
  have hmem0 : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [hbase.hT]⟩
  have hfield : flowClampedRieszField α T f 0 = rieszField α f 0 := by
    funext x
    unfold flowClampedRieszField
    rw [flowClamp_eq_of_mem hmem0]
  have hder := hclamped.deriv 0 z 0
  have hself := hclamped.self 0 z
  rw [hself] at hder
  have hval : CoulombCutoff.vlasovField (flowClampedRieszField α T f) 0 z =
      vlasovField α f 0 z := by
    simp [CoulombCutoff.vlasovField, RieszChaos.vlasovField, hfield,
      velocity, position]
  rwa [hval] at hder

/-- Conditional B4 assembly: the clamped-flow initial bound plus the
explicit B3 step inputs produce a full `M7VariationInputJK c K`. -/
theorem m7_variationInputJK_of_clamped_steps
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ}
    (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ)
    (hn : 1 ≤ n) {c K : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K)
    {N : ℕ} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {i j : Fin N} (Z : Config N) (hN : 2 ≤ N) (hij : i ≠ j)
    (hbg : M7BackgroundSteps c K α T f χ row flow n s N i j Z)
    (htau : M7TestedSteps c K α T f χ row flow n s N i j Z) :
    Nonempty (M7VariationInputJK c K α T f χ row flow n s N i j Z
      (m7InitC hbase) (m7InitC hbase)) := by
  have hN1 : 1 ≤ N := by omega
  have hC0 : 0 ≤ m7InitC hbase := m7InitC_nonneg hbase
  refine ⟨m7_variationInputJK_of_steps (hrow := hrow) hN hn hK hc hC0 hC0
    ?_ ?_ hbg htau⟩
  · -- initial background bound from the uniform B2 estimate
    intro k _hk u hu
    exact m7_backgroundVariationTs_zero_le (χ := χ) (row := row)
      (n := n) (s := s) (N := N)
      (i := i) (j := j) (k := k) (Z := Z) (u := u)
      hbase hrow hN hs hu.1 hu.2
      (fun hs0 => by
        subst hs0
        exact m7_clamped_zero_hasDerivAt hbase hclamped (Z k))
  · -- initial tested bound
    intro u hu
    exact m7_testedVariationTs_zero_le (χ := χ) (row := row)
      (n := n) (s := s) (N := N)
      (i := i) (j := j) (start := i) (Z := Z) (u := u)
      hbase hrow hN hs hu.1 hu.2
      (fun hs0 => by
        subst hs0
        exact m7_clamped_zero_hasDerivAt hbase hclamped (Z i))

end RieszChaos.ProofsB.S11Migrate.M7
