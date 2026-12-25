module

public import ChaosF.Section9.Proofs.OmiRegularPairs
public import ChaosF.Section9.Proofs.MacC
public import ChaosF.Section9.Proofs.OmiInnerPairs
public import ChaosF.Section9.Proofs.OmiBounded
public import ChaosF.Section9.Proofs.OmiMixed
public import ChaosF.Section9.Proofs.OmiFar
public import ChaosF.Section9.Proofs.OmiProjection
public import ChaosF.Section9.LongDefs
public import ChaosF.Section4.StepNodes
public import ChaosF.Section9.LongNodes

/-! # Part F, Section 9.2: the work on the omitted labels (L11180-11300), statements

On the inner step `j` the list is a union `S` of bounded physical components disjoint from `𝓤 = I.J`, missing `≤ Λ P_I` labels.  A pair is omitted if at least one label is outside `S`.  With `d_- = min(d, b)` (here `d`, `b = N^{-0.391223}`,
so `d_- = b`), the omitted pairs are split into: the projections; the pairs at distance `≥ d_-` (absolute row); the pairs inside `𝓤` (`macro_score`); the pairs with exactly one label in `𝓤`; the pairs without a label in `𝓤`, in the bounded
components and in the exceptional regular ones.  `omitted_work` in `Section4/Frame.lean` is the assembly.
-/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical
open scoped ENNReal

namespace S9

open S3 (sc eb)

/-- **The projections** (L11196): the centred score of `K^R` differs from the raw one by `O(τ)`, by spatial integration. -/
theorem near_projections (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ u ∈ Icc 0 T, ∀ z z' : Phase,
      |centredScore E.f (nearK E χ N) u z z' - pairScore E.f (nearK E χ N) u z z'| ≤ C * scTau N * (1 + ‖z.2‖ + ‖z'.2‖) :=
  ChaosF.Proofs.omi_near_projections χ hχ T pad Cf cf

/-- **The absolute row at distances from `d_-` to `2τ`** (L11198-11208), and up to one with `|K_ε|` for the exterior bounds, integrated in time along the physical path. -/
theorem far_rows (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ m mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ i, ∀ t₁ ∈ Icc 0 te, ∀ t₂ ∈ Icc t₁ te, let Λ := C * logScale N ^ m
        (∫ u in t₁..t₂, ∑ i' ∈ Finset.univ.filter (fun i' => i' ≠ i ∧ dm N ≤ ‖(Z u i).1 - (Z u i').1‖ ∧ ‖(Z u i).1 - (Z u i').1‖ ≤ 2 * scTau N), charge N * ‖E.K N ((Z u i).1 - (Z u i').1)‖) ≤
            Λ * (t₂ - t₁ + (N : ℝ) ^ (-10 : ℝ)) * (scTau N + likelihoodScale N * charge N / dm N ^ 2) ∧
        (∫ u in t₁..t₂, ∑ i' ∈ Finset.univ.filter (fun i' => i' ≠ i ∧ dm N ≤ ‖(Z u i).1 - (Z u i').1‖), charge N * ‖E.K N ((Z u i).1 - (Z u i').1)‖) ≤ Λ * (t₂ - t₁ + (N : ℝ) ^ (-10 : ℝ)) :=
  ChaosF.Proofs.omi_far_rows T pad Cf cf a ha

/-- **Pairs with exactly one label in `𝓤`** (L11224-11234): absolute impulse below `d_-`, per block. -/
theorem mixed_pairs (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (Z : ℝ → Config N), E.Solution Z → ∀ te ∈ Icc 0 T, ∀ R : Run N, R.Valid E Z te pad Cf cf r →
      ∀ l < nSteps (blockLen T N) te, (∫ u in (startOf (blockLen T N) l)..(endOf (blockLen T N) te l), ∑ i ∈ R.U E Z te l,
        ∑ i' ∈ Finset.univ.filter (fun i' => i' ∉ R.U E Z te l ∧ ‖(Z u i).1 - (Z u i').1‖ ≤ dm N), charge N * ‖E.K N ((Z u i).1 - (Z u i').1)‖) ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scBigH N) :=
  ChaosF.Proofs.omi_mixed_pairs T pad Cf cf r hr

/-- **Bounded sets** (`I:wbglobal` with `r F ≤ C s²`, L11236-11238): the internal `F ω` of a set of at most `m₁` labels with exterior impulse `E'` on an interval of length at most one. -/
theorem bounded_set (m₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, Cutoff E.ζ → BetaRange E.β → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (Z : ℝ → Config N), E.Solution Z → ∀ a b : ℝ, a ≤ b → b ≤ a + 1 → ∀ B : Finset (Fin N), B.card ≤ m₁ → ∀ E' : ℝ,
      (∫ u in a..b, ∑ i ∈ B, ‖charge N • ∑ i' ∈ Finset.univ.filter (fun i' => i' ∉ B), E.K N ((Z u i).1 - (Z u i').1)‖) ≤ E' →
        (∫ u in a..b, ∑ i ∈ B, ∑ i' ∈ B.filter (fun i' => i < i'), Fω E (Z u) i i') ≤ C * logScale N * ((charge N / E.ε N) + Real.sqrt ((charge N / E.ε N)) * E' + (charge N / E.ε N) * (b - a)) :=
  ChaosF.Proofs.omi_bounded_set m₁

/-- **Pairs outside `𝓤`** (L11240-11276): for lists missing `≤ Λ P_I` labels, the sum over all steps of `F ω` over the omitted pairs at distance `< d_-` without a label in `𝓤`: bounded omitted components (their number is counted by
`contact_count`), and the exceptional regular components, `≤ Λ p` labels on each step, with the regular crossings of Section 3. -/
theorem regular_pairs (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) (m₁ : ℕ) :
    ∃ mt : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r →
        ∀ S : ℕ → Finset (Fin N), (∀ j < nSteps (innerLen T N) te, (R.inner E Z te j).IsList Z (C' * logScale N ^ m') m₁ (S j)) →
          ∑ j ∈ Finset.range (nSteps (innerLen T N) te), (let I := R.inner E Z te j
            ∫ u in I.a..I.b, ∑ i ∈ (S j)ᶜ \ I.J, ∑ i' ∈ ((S j)ᶜ \ I.J).filter (fun i' => i < i' ∧ ‖(Z u i).1 - (Z u i').1‖ < dm N), Fω E (Z u) i i') ≤ (N : ℝ) ^ (-c) * likelihoodScale N :=
  ChaosF.Proofs.omi_regular_uniform T pad Cf cf a ha r hr m₁

/-- **Pairs inside `𝓤`** (L11212-11218): `macro_score` summed over the longer intervals, with the distances above `d_-` restored. -/
theorem inner_pairs (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) :
    ∃ c : ℝ, 0 < c ∧ ∃ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r →
        |∑ l ∈ Finset.range (nSteps (blockLen T N) te), ∫ u in (startOf (blockLen T N) l)..(endOf (blockLen T N) te l),
          charge N * ∑ i ∈ R.U E Z te l, ∑ i' ∈ (R.U E Z te l).filter (fun i' => i < i' ∧ ‖(Z u i).1 - (Z u i').1‖ < dm N), pairScore E.f (E.K N) u (Z u i) (Z u i')| ≤ (N : ℝ) ^ (-c) * likelihoodScale N :=
  ChaosF.Proofs.omi_inner_pairs ζ hζ T pad Cf cf a ha r hr (ChaosF.Proofs.mac_macro_score S9.ready_tested S9.exists_long_history S9.long_conclusion S9.long_score S9.long_compare ζ hζ T pad Cf cf a ha r hr)

end S9

end ChaosF
