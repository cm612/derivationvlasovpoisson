module

public import RieszChaos.ProofsB.S11.M2.M2BareInt

/-!
# m2: the `bare_decomp` field of `S11Input`

Unconditional proof of `S11Input.bare_decomp` under the hypotheses of the
frozen `eq:transcost` statement, in both the `i` and `j` versions.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology

namespace RieszChaos.ProofsB.S11.M2

open RieszChaos
open RieszChaos.ProofsB.S10

/-- `S11Input.bare_decomp` under the official hypotheses of `eq:transcost`. -/
theorem m2_bare_decomp_proved
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {C0 : ℝ}
    (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hC0 : 0 ≤ C0) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (i j : Fin N), i ≠ j →
        ∃ (ci cj : Config N → Fin N → ℝ),
          (∀ (Z : Config N) (p : Fin N), 0 ≤ ci Z p) ∧
          (∀ Z : Config N, PredictionGood 1 α T f χ flow s N Z →
            ∑ p : Fin N, ci Z p ≤ C * (N : ℝ) ^ η / (N : ℝ)) ∧
          (∀ (W : Config N) (z : Phase) (p : Fin N),
            ci (Function.update W j z) p = ci W p) ∧
          (∀ p : Fin N, Measurable (fun Z' : Config N => ci Z' p)) ∧
          (∀ p : Fin N, Integrable (fun Z' : Config N => ci Z' p) (productLaw f s N)) ∧
          (∀ Z : Config N, PredictionGood 1 α T f χ flow s N Z →
            trpredBare α f χ row N flow.Φ s n i j Z C0 =
              ∑ p : Fin N, ci Z p * wbpKPair α (Z p) (Z j)) ∧
          (∀ (Z : Config N) (p : Fin N), 0 ≤ cj Z p) ∧
          (∀ Z : Config N, PredictionGood 1 α T f χ flow s N Z →
            ∑ p : Fin N, cj Z p ≤ C * (N : ℝ) ^ η / (N : ℝ)) ∧
          (∀ (W : Config N) (z : Phase) (p : Fin N),
            cj (Function.update W i z) p = cj W p) ∧
          (∀ p : Fin N, Measurable (fun Z' : Config N => cj Z' p)) ∧
          (∀ p : Fin N, Integrable (fun Z' : Config N => cj Z' p) (productLaw f s N)) ∧
          (∀ Z : Config N, PredictionGood 1 α T f χ flow s N Z →
            trpredBare α f χ row N flow.Φ s n j i Z C0 =
              ∑ p : Fin N, cj Z p * wbpKPair α (Z p) (Z i)) := by
  intro η hη
  obtain ⟨C, hC0', hev⟩ := bareCoeff_sum_eventually (n := n) (C0 := C0)
    hbase hframe hχ hrow hα hd hs hC0 η hη
  refine ⟨C, hC0', ?_⟩
  filter_upwards [hev, eventually_ge_atTop (1 : ℕ)] with N hsumN hN
  intro i j hij
  let ci : Config N → Fin N → ℝ :=
    fun Z p => bareCoeff α χ row N flow.Φ s n i j Z C0 p
  let cj : Config N → Fin N → ℝ :=
    fun Z p => bareCoeff α χ row N flow.Φ s n j i Z C0 p
  refine ⟨ci, cj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Z p
    exact bareCoeff_nonneg α χ row flow.Φ s n i j Z hN hrow hC0 p
  · intro Z hgood
    exact hsumN i j hij Z hgood
  · intro W z p
    exact bareCoeff_update_of_ne α χ row flow.Φ s n i j W z C0 p hij
  · intro p
    exact measurable_bareCoeff flow α χ row s n i j C0 p
  · intro p
    exact integrable_bareCoeff (n := n) (C0 := C0) hbase hframe hχ hrow hα hd hs hC0 hN p
  · intro Z hgood
    exact trpredBare_eq_sum_bareCoeff α f χ row flow.Φ s n i j Z C0
  · intro Z p
    exact bareCoeff_nonneg α χ row flow.Φ s n j i Z hN hrow hC0 p
  · intro Z hgood
    exact hsumN j i (Ne.symm hij) Z hgood
  · intro W z p
    exact bareCoeff_update_of_ne α χ row flow.Φ s n j i W z C0 p (Ne.symm hij)
  · intro p
    exact measurable_bareCoeff flow α χ row s n j i C0 p
  · intro p
    exact integrable_bareCoeff (n := n) (C0 := C0) hbase hframe hχ hrow hα hd hs hC0 hN p
  · intro Z hgood
    exact trpredBare_eq_sum_bareCoeff α f χ row flow.Φ s n j i Z C0

end RieszChaos.ProofsB.S11.M2
