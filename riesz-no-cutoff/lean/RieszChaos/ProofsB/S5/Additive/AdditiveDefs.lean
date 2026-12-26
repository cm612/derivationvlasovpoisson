module

public import RieszChaos.ProofsB.S10.S10Defs
public import RieszChaos.ProofsB.S5.Variation.S5InitialVariationResults

/-!
# Additive form of the S5 variation input

The pure initial fields `delta_zero` / `tau_zero` of `S5VariationInput`
(`ProofsB/S10/S10Defs.lean`) are refuted for a general characteristic
family at `N = 1` by `S5/Counterexample/CounterexampleFinal.lean`: when
`predictionDelta = 0` and the time-translation defect is nonzero, no
pure bound `C |Δ|` can hold.  The unconditional initial estimate
`S10.initialVariationBounds_le` has the additive form
`C1 |Δ_k| + C2 (1 + |v_k|)`.

This file defines the minimal corrected additive interface:
`S5VariationInputAdd` has the same fields as `S5VariationInput`, except
that the two initial fields carry explicit nonnegative remainders
`Rdelta k`, `Rtau`.  The old structure embeds with zero remainder, and
an additive structure with zero remainder gives the old one.

`S5InitialVariationAdd` states the same additive initial bounds directly
for the actual background and tested paths at `t = 0`, and
`initialVariationAdd_le` produces it from the unconditional estimate.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S5Additive

open RieszChaos
open RieszChaos.ProofsB.S10

/-! ## The additive input structure -/

/-- The additive/defect form of `S5VariationInput`: the same predicted-path
variation data, with explicit initial remainders `Rdelta k` and `Rtau`:
`delta 0 k ≤ C0 |Δ_k| + Rdelta k`, `tau 0 ≤ C0' |Δ_i| + Rtau`.
The old `S5VariationInput` is the special case `Rdelta = 0`, `Rtau = 0`. -/
structure S5VariationInputAdd (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (N : ℕ) (i j : Fin N) (Z : Config N) (C0 C0' : ℝ) where
  delta : ℕ → Fin N → ℝ
  tau : ℕ → ℝ
  Rdelta : Fin N → ℝ
  Rtau : ℝ
  delta_nonneg : ∀ t k, k ∈ predictionIndexSet i j → 0 ≤ delta t k
  tau_nonneg : ∀ t, 0 ≤ tau t
  Rdelta_nonneg : ∀ k, k ∈ predictionIndexSet i j → 0 ≤ Rdelta k
  Rtau_nonneg : 0 ≤ Rtau
  delta_bounds : ∀ t k, k ∈ predictionIndexSet i j →
    ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize (backgroundVariation α χ row flow.Φ n s N i j t k u Z) u ≤
        delta t k
  tau_bounds : ∀ t, ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize (testedVariation α χ row flow.Φ n s N i j i t u Z) u ≤ tau t
  delta_zero : ∀ k ∈ predictionIndexSet i j,
    delta 0 k ≤ C0 * ‖predictionDelta α f s N Z k‖ + Rdelta k
  delta_coarse : ∀ t < n - 1, ∀ k ∈ predictionIndexSet i j,
    delta (t + 1) k ≤
      predictionW α χ row N (signB row N) i j k Z +
        predictionBStar
          (fun k p => predictionJ row N (signB row N) flow.Φ s k p Z)
          (predictionIndexSet i j) (delta t) k
  delta_final : ∀ k ∈ predictionIndexSet i j,
    delta n k ≤
      predictionW α χ row N (signBPrime row N) i j k Z +
        predictionBStar
          (fun k p => predictionJ row N (signBPrime row N) flow.Φ s k p Z)
          (predictionIndexSet i j) (delta (n - 1)) k
  tau_zero : tau 0 ≤ C0' * ‖predictionDelta α f s N Z i‖ + Rtau
  tau_step : ∀ t < n,
    tau (t + 1) ≤ predictionSource α χ row N i j Z +
      (∑ k ∈ predictionIndexSet i j,
        predictionJ row N (signB row N) flow.Φ s i k Z * delta n k) +
      (predictionRowSum
        (fun k p => predictionJ row N (signB row N) flow.Φ s k p Z)
        (predictionIndexSet i j) i) * tau t

/-! ## Embedding the old structure at zero remainder -/

/-- Every old `S5VariationInput` is an additive input with `Rdelta = 0`,
`Rtau = 0`. -/
def S5VariationInput.toAdd {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    {N : ℕ} {i j : Fin N} {Z : Config N} {C0 C0' : ℝ}
    (h : S5VariationInput α T f χ row flow n s N i j Z C0 C0') :
    S5VariationInputAdd α T f χ row flow n s N i j Z C0 C0' where
  delta := h.delta
  tau := h.tau
  Rdelta := fun _ => 0
  Rtau := 0
  delta_nonneg := h.delta_nonneg
  tau_nonneg := h.tau_nonneg
  Rdelta_nonneg := fun _ _ => le_rfl
  Rtau_nonneg := le_rfl
  delta_bounds := h.delta_bounds
  tau_bounds := h.tau_bounds
  delta_zero := fun k hk => by simpa using h.delta_zero k hk
  delta_coarse := h.delta_coarse
  delta_final := h.delta_final
  tau_zero := by simpa using h.tau_zero
  tau_step := h.tau_step

/-- An additive input whose remainders vanish is the old `S5VariationInput`
with the same constants. -/
def S5VariationInputAdd.toOldOfZeroRemainder {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {row : ScalesRow} {flow : IndependentVlasovFlow α T f}
    {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N} {Z : Config N} {C0 C0' : ℝ}
    (h : S5VariationInputAdd α T f χ row flow n s N i j Z C0 C0')
    (hRd : ∀ k ∈ predictionIndexSet i j, h.Rdelta k = 0)
    (hRt : h.Rtau = 0) :
    S5VariationInput α T f χ row flow n s N i j Z C0 C0' where
  delta := h.delta
  tau := h.tau
  delta_nonneg := h.delta_nonneg
  tau_nonneg := h.tau_nonneg
  delta_bounds := h.delta_bounds
  tau_bounds := h.tau_bounds
  delta_zero := fun k hk => by
    have hk0 := h.delta_zero k hk
    rw [hRd k hk] at hk0
    simpa using hk0
  delta_coarse := h.delta_coarse
  delta_final := h.delta_final
  tau_zero := by
    have h0 := h.tau_zero
    rw [hRt] at h0
    simpa using h0
  tau_step := h.tau_step

/-! ## Additive initial variation predicate for actual paths -/

/-- The additive initial variation statement for the actual background and
tested paths at `t = 0`: the exact `delta_zero`/`tau_zero` content with
remainders `Rdelta`, `Rtau`. -/
def S5InitialVariationAdd (α _T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (Z : Config N) (C0 C0' : ℝ)
    (Rdelta : Fin N → ℝ) (Rtau : ℝ) : Prop :=
  (∀ k ∈ predictionIndexSet i j, ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
    variationSize (backgroundVariation α χ row Φ n s N i j 0 k u Z) u ≤
      C0 * ‖predictionDelta α f s N Z k‖ + Rdelta k) ∧
  (∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
    variationSize (testedVariation α χ row Φ n s N i j i 0 u Z) u ≤
      C0' * ‖predictionDelta α f s N Z i‖ + Rtau)

/-- The pure initial predicate is the zero-remainder instance. -/
lemma S5InitialVariationInput.toAdd {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {row : ScalesRow} {Φ : ℝ → ℝ → Phase → Phase}
    {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N} {Z : Config N} {C0 C0' : ℝ}
    (h : S5InitialVariationInput α T f χ row Φ n s N i j Z C0 C0') :
    S5InitialVariationAdd α T f χ row Φ n s N i j Z C0 C0'
      (fun _ => 0) 0 := by
  refine ⟨fun k hk u hu => ?_, fun u hu => ?_⟩
  · simpa using h.1 k hk u hu
  · simpa using h.2 u hu

/-- From an additive `S5VariationInputAdd`, the actual initial variations
satisfy `S5InitialVariationAdd` with the same remainders. -/
theorem S5VariationInputAdd.initialVariationAdd {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {row : ScalesRow} {flow : IndependentVlasovFlow α T f}
    {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N} {Z : Config N} {C0 C0' : ℝ}
    (h : S5VariationInputAdd α T f χ row flow n s N i j Z C0 C0') :
    S5InitialVariationAdd α T f χ row flow.Φ n s N i j Z C0 C0'
      h.Rdelta h.Rtau := by
  constructor
  · intro k hk u hu
    exact le_trans (h.delta_bounds 0 k hk u hu) (h.delta_zero k hk)
  · intro u hu
    exact le_trans (h.tau_bounds 0 u hu) h.tau_zero

/-- Unconditional additive initial estimate for the actual background and
tested paths: `Rdelta k = C2 (1 + |v_k|)`, `Rtau = C2 (1 + |v_i|)`.
This is `initialVariationBounds_le` repackaged in the exact additive
interface `S5InitialVariationAdd`. -/
theorem initialVariationAdd_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    (hrow : IsSignScaleRow row) (hN : 2 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T) (Z : Config N) :
    ∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧
      S5InitialVariationAdd α T f χ row Φ n s N i j Z C1 C1
        (fun k => C2 * (1 + ‖velocity (Z k)‖))
        (C2 * (1 + ‖velocity (Z i)‖)) := by
  obtain ⟨C1, C2, hC1, hC2, hbg, hti, _htj⟩ :=
    initialVariationBounds_le (α := α) (T := T) (f := f) (χ := χ)
      (row := row) (Φ := Φ) (n := n) (s := s) (N := N) (i := i) (j := j)
      hα hf hΦ hrow hN hs hT Z
  refine ⟨C1, C2, hC1, hC2, ?_, ?_⟩
  · intro k hk u hu
    exact hbg k hk u hu
  · intro u hu
    exact hti u hu

end RieszChaos.ProofsB.S5Additive
