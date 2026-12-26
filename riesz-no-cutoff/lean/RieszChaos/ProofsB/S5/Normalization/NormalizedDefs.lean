module

public import RieszChaos.ProofsB.S5.Additive.AdditiveDefs
public import RieszChaos.ProofsB.S5.Additive.AdditiveRecurrence

/-!
# Normalization of the additive S5 variation input

The accepted `N = 3` counterexample (`not_nonempty_S5VariationInputAdd_Zthree`)
shows that the auxiliary interface `S5VariationInputAdd` cannot be inhabited
with a unit source constant: at `Zthree` the variation size of the first
background iterate is `2 * predictionW`, while the recurrence only allows
`predictionW`.

The paper (TeX 1622) bounds the *velocity* variation `v` and notes that the
same `v` bounds the position variation divided by `u`.  Since Lean's
`variationSize w u = ‖velocity w‖ + ‖position w‖ / u` is the *sum* of the two
components, the natural quantity is `delta = 2 * v`; the recurrence
`v_{t+1} ≤ W + B^* v` becomes
`delta_{t+1} ≤ 2 * W + B^* delta` because `B^*` is linear.

This file introduces the one-parameter family `S5VariationInputAddC c` with
source constant `c`:

* `c = 1` is the old (`S5VariationInputAdd`) normalization: the old structure
  embeds definitionally, and maps back at zero remainder;
* `c = 2` is the minimal correction compatible with the explicit `N = 3`
  configuration (`NormalizedZthree.lean`);
* the propagated error is the matching `predictionVerrC c`, whose two source
  terms carry the factor `c` while the `C delta` term does not.

Everything is proved for general `c`, so no statement about `N` is specialized
to `c = 2`; the factor `c` is a constant and no power of `N` changes.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators

namespace RieszChaos.ProofsB.S5AdditiveNorm

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S5Additive

/-! ## Nonnegativity of the source vector `predictionW` -/

lemma predictionW_nonneg {α : ℝ} (χ : ℝ → ℝ) (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    (lval : ℝ) (i j k : Fin N) (Z : Config N) :
    0 ≤ predictionW α χ row N lval i j k Z := by
  unfold predictionW
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have h1 : 0 ≤ 1 / (N : ℝ) := by positivity
  refine mul_nonneg h1 ?_
  refine add_nonneg (add_nonneg ?_ (norm_nonneg _)) (norm_nonneg _)
  exact Finset.sum_nonneg fun p _ => norm_nonneg _

/-! ## The propagated background error with a general source constant -/

/-- The propagated error `V^{err}` of TeX 1622 with source constant `c`:
the two `W`-terms are multiplied by `c`, the `C delta` term is unchanged.
At `c = 1` this is exactly `predictionVerr`. -/
noncomputable def predictionVerrC (c : ℝ) (α : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (N : ℕ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (n : ℕ)
    (i j : Fin N) (Z : Config N) (Cdelta : ℝ) : Fin N → ℝ :=
  let I := predictionIndexSet i j
  let J0 : Fin N → Fin N → ℝ := fun k p => predictionJ row N (signB row N) Φ s k p Z
  let J1 : Fin N → Fin N → ℝ := fun k p => predictionJ row N (signBPrime row N) Φ s k p Z
  let Wb : Fin N → ℝ := fun k => predictionW α χ row N (signB row N) i j k Z
  let Wbp : Fin N → ℝ := fun k => predictionW α χ row N (signBPrime row N) i j k Z
  let Δ : Fin N → ℝ := fun k => ‖predictionDelta α f s N Z k‖
  fun k => c * (Wbp k +
      predictionBStar J1 I
        (fun p => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r Wb p) k)
    + Cdelta * predictionBStar J1 I
        (predictionBStarPow J0 I (n - 1) Δ) k

/-- The propagated error plus the propagated initial remainder. -/
noncomputable def predictionVerrAddC (c : ℝ) (α : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (N : ℕ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (n : ℕ)
    (i j : Fin N) (Z : Config N) (Cdelta : ℝ) (R : Fin N → ℝ) : Fin N → ℝ :=
  fun k => predictionVerrC c α f χ row N Φ s n i j Z Cdelta k
    + predictionBStar
        (fun k p => predictionJ row N (signBPrime row N) Φ s k p Z)
        (predictionIndexSet i j)
        (predictionBStarPow
          (fun k p => predictionJ row N (signB row N) Φ s k p Z)
          (predictionIndexSet i j) (n - 1) R) k

lemma predictionVerrC_one (α : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (N : ℕ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (n : ℕ)
    (i j : Fin N) (Z : Config N) (Cdelta : ℝ) :
    predictionVerrC 1 α f χ row N Φ s n i j Z Cdelta =
      predictionVerr α f χ row N Φ s n i j Z Cdelta := by
  funext k
  simp [predictionVerrC, predictionVerr, one_mul]

lemma predictionVerrAddC_one (α : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (N : ℕ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (n : ℕ)
    (i j : Fin N) (Z : Config N) (Cdelta : ℝ) (R : Fin N → ℝ) :
    predictionVerrAddC 1 α f χ row N Φ s n i j Z Cdelta R =
      predictionVerrAdd α f χ row N Φ s n i j Z Cdelta R := by
  funext k
  simp [predictionVerrAddC, predictionVerrAdd, predictionVerrC_one]

lemma predictionVerrAddC_zero (c : ℝ) (α : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (N : ℕ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (n : ℕ)
    (i j : Fin N) (Z : Config N) (Cdelta : ℝ) :
    predictionVerrAddC c α f χ row N Φ s n i j Z Cdelta (fun _ => 0) =
      predictionVerrC c α f χ row N Φ s n i j Z Cdelta := by
  funext k
  unfold predictionVerrAddC
  have hpow := predictionBStarPow_zero_vec
    (fun k p => predictionJ row N (signB row N) Φ s k p Z)
    (predictionIndexSet i j) (n - 1)
  rw [hpow, predictionBStar_zero_vec]
  simp

lemma predictionVerrAddC_one_zero (α : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (N : ℕ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (n : ℕ)
    (i j : Fin N) (Z : Config N) (Cdelta : ℝ) :
    predictionVerrAddC 1 α f χ row N Φ s n i j Z Cdelta (fun _ => 0) =
      predictionVerr α f χ row N Φ s n i j Z Cdelta := by
  rw [predictionVerrAddC_one, predictionVerrAdd_zero]

/-! ## The one-parameter additive variation structure -/

/-- The additive/defect form of `S5VariationInput` with source constant `c`.
It has the same fields as `S5VariationInputAdd`, except that the two source
terms in `delta_coarse` and `delta_final` carry the factor `c`.
`S5VariationInputAdd` is the special case `c = 1`. -/
structure S5VariationInputAddC (c : ℝ) (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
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
      c * predictionW α χ row N (signB row N) i j k Z +
        predictionBStar
          (fun k p => predictionJ row N (signB row N) flow.Φ s k p Z)
          (predictionIndexSet i j) (delta t) k
  delta_final : ∀ k ∈ predictionIndexSet i j,
    delta n k ≤
      c * predictionW α χ row N (signBPrime row N) i j k Z +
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

/-! ## The delta half of the structure -/

/-- The `delta`/`Rdelta` fields of `S5VariationInputAddC`, separated from the
tested-particle fields so that the consistency of the explicit `N = 3`
configuration can be stated for the part which the accepted counterexample
refuted. -/
structure S5VariationDeltaCore (c : ℝ) (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ)
    (N : ℕ) (i j : Fin N) (Z : Config N) (C0 : ℝ) where
  delta : ℕ → Fin N → ℝ
  Rdelta : Fin N → ℝ
  delta_nonneg : ∀ t k, k ∈ predictionIndexSet i j → 0 ≤ delta t k
  Rdelta_nonneg : ∀ k, k ∈ predictionIndexSet i j → 0 ≤ Rdelta k
  delta_bounds : ∀ t k, k ∈ predictionIndexSet i j →
    ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize (backgroundVariation α χ row Φ n s N i j t k u Z) u ≤
        delta t k
  delta_zero : ∀ k ∈ predictionIndexSet i j,
    delta 0 k ≤ C0 * ‖predictionDelta α f s N Z k‖ + Rdelta k
  delta_coarse : ∀ t < n - 1, ∀ k ∈ predictionIndexSet i j,
    delta (t + 1) k ≤
      c * predictionW α χ row N (signB row N) i j k Z +
        predictionBStar
          (fun k p => predictionJ row N (signB row N) Φ s k p Z)
          (predictionIndexSet i j) (delta t) k
  delta_final : ∀ k ∈ predictionIndexSet i j,
    delta n k ≤
      c * predictionW α χ row N (signBPrime row N) i j k Z +
        predictionBStar
          (fun k p => predictionJ row N (signBPrime row N) Φ s k p Z)
          (predictionIndexSet i j) (delta (n - 1)) k

/-- Projection of a full additive input to its delta half. -/
def S5VariationInputAddC.toDeltaCore {c : ℝ} {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {row : ScalesRow} {flow : IndependentVlasovFlow α T f}
    {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N} {Z : Config N} {C0 C0' : ℝ}
    (h : S5VariationInputAddC c α T f χ row flow n s N i j Z C0 C0') :
    S5VariationDeltaCore c α T f χ row flow.Φ n s N i j Z C0 where
  delta := h.delta
  Rdelta := h.Rdelta
  delta_nonneg := h.delta_nonneg
  Rdelta_nonneg := h.Rdelta_nonneg
  delta_bounds := h.delta_bounds
  delta_zero := h.delta_zero
  delta_coarse := h.delta_coarse
  delta_final := h.delta_final

/-! ## Specialization to the old structures -/

/-- The old `S5VariationInput` is the `c = 1` zero-remainder instance of the
parameterized family. -/
def S5VariationInput.toAddC_one {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    {N : ℕ} {i j : Fin N} {Z : Config N} {C0 C0' : ℝ}
    (h : S5VariationInput α T f χ row flow n s N i j Z C0 C0') :
    S5VariationInputAddC 1 α T f χ row flow n s N i j Z C0 C0' where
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
  delta_coarse := fun t ht k hk => by
    have := h.delta_coarse t ht k hk
    simpa [one_mul] using this
  delta_final := fun k hk => by
    have := h.delta_final k hk
    simpa [one_mul] using this
  tau_zero := by simpa using h.tau_zero
  tau_step := h.tau_step

/-- The `c = 1` family with zero remainder is the old `S5VariationInput`. -/
def S5VariationInputAddC.toOld_of_one {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    {N : ℕ} {i j : Fin N} {Z : Config N} {C0 C0' : ℝ}
    (h : S5VariationInputAddC 1 α T f χ row flow n s N i j Z C0 C0')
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
  delta_coarse := fun t ht k hk => by
    have := h.delta_coarse t ht k hk
    simpa [one_mul] using this
  delta_final := fun k hk => by
    have := h.delta_final k hk
    simpa [one_mul] using this
  tau_zero := by
    have h0 := h.tau_zero
    rw [hRt] at h0
    simpa using h0
  tau_step := h.tau_step

/-- The old additive structure `S5VariationInputAdd` is the `c = 1` instance
of the parameterized family. -/
def S5VariationInputAdd.toAddC_one {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    {N : ℕ} {i j : Fin N} {Z : Config N} {C0 C0' : ℝ}
    (h : S5VariationInputAdd α T f χ row flow n s N i j Z C0 C0') :
    S5VariationInputAddC 1 α T f χ row flow n s N i j Z C0 C0' where
  delta := h.delta
  tau := h.tau
  Rdelta := h.Rdelta
  Rtau := h.Rtau
  delta_nonneg := h.delta_nonneg
  tau_nonneg := h.tau_nonneg
  Rdelta_nonneg := h.Rdelta_nonneg
  Rtau_nonneg := h.Rtau_nonneg
  delta_bounds := h.delta_bounds
  tau_bounds := h.tau_bounds
  delta_zero := h.delta_zero
  delta_coarse := fun t ht k hk => by
    have := h.delta_coarse t ht k hk
    simpa [one_mul] using this
  delta_final := fun k hk => by
    have := h.delta_final k hk
    simpa [one_mul] using this
  tau_zero := h.tau_zero
  tau_step := h.tau_step

/-- The `c = 1` family is the old additive structure. -/
def S5VariationInputAddC.toAdd_of_one {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    {N : ℕ} {i j : Fin N} {Z : Config N} {C0 C0' : ℝ}
    (h : S5VariationInputAddC 1 α T f χ row flow n s N i j Z C0 C0') :
    S5VariationInputAdd α T f χ row flow n s N i j Z C0 C0' where
  delta := h.delta
  tau := h.tau
  Rdelta := h.Rdelta
  Rtau := h.Rtau
  delta_nonneg := h.delta_nonneg
  tau_nonneg := h.tau_nonneg
  Rdelta_nonneg := h.Rdelta_nonneg
  Rtau_nonneg := h.Rtau_nonneg
  delta_bounds := h.delta_bounds
  tau_bounds := h.tau_bounds
  delta_zero := h.delta_zero
  delta_coarse := fun t ht k hk => by
    have := h.delta_coarse t ht k hk
    simpa [one_mul] using this
  delta_final := fun k hk => by
    have := h.delta_final k hk
    simpa [one_mul] using this
  tau_zero := h.tau_zero
  tau_step := h.tau_step

/-- Monotonicity in the source constant: a smaller `c` gives a stronger
interface, so every structure with constant `c₁` is one with `c₂ ≥ c₁`. -/
def S5VariationInputAddC.mono {c₁ c₂ : ℝ} {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {row : ScalesRow} {flow : IndependentVlasovFlow α T f}
    {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N} {Z : Config N} {C0 C0' : ℝ}
    (h : S5VariationInputAddC c₁ α T f χ row flow n s N i j Z C0 C0')
    (hle : c₁ ≤ c₂)
    (hW : ∀ lval k, k ∈ predictionIndexSet i j →
      0 ≤ predictionW α χ row N lval i j k Z) :
    S5VariationInputAddC c₂ α T f χ row flow n s N i j Z C0 C0' where
  delta := h.delta
  tau := h.tau
  Rdelta := h.Rdelta
  Rtau := h.Rtau
  delta_nonneg := h.delta_nonneg
  tau_nonneg := h.tau_nonneg
  Rdelta_nonneg := h.Rdelta_nonneg
  Rtau_nonneg := h.Rtau_nonneg
  delta_bounds := h.delta_bounds
  tau_bounds := h.tau_bounds
  delta_zero := h.delta_zero
  delta_coarse := fun t ht k hk => by
    have h1 := h.delta_coarse t ht k hk
    have h2 := mul_le_mul_of_nonneg_right hle (hW (signB row N) k hk)
    linarith
  delta_final := fun k hk => by
    have h1 := h.delta_final k hk
    have h2 := mul_le_mul_of_nonneg_right hle (hW (signBPrime row N) k hk)
    linarith
  tau_zero := h.tau_zero
  tau_step := h.tau_step

/-- Every old additive input (with its remainders) is a `c = 1` family member,
hence a `c = 2` member: the corrected normalization is weaker than the old
interface, so nothing proved under the old interface is lost. -/
def S5VariationInputAdd.toAddC {c : ℝ} {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    {N : ℕ} {i j : Fin N} {Z : Config N} {C0 C0' : ℝ}
    (h : S5VariationInputAdd α T f χ row flow n s N i j Z C0 C0')
    (hle : 1 ≤ c) (hN : 1 ≤ N) :
    S5VariationInputAddC c α T f χ row flow n s N i j Z C0 C0' :=
  (S5VariationInputAdd.toAddC_one h).mono hle
    (fun lval k _ => predictionW_nonneg χ row hN lval i j k Z)

end RieszChaos.ProofsB.S5AdditiveNorm
