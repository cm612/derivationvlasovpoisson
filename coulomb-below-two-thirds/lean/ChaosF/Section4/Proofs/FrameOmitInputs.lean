module
public import ChaosF.Section9.LongDefs
public import ChaosF.Gen.EnvVel

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Classical
open scoped ENNReal
open ChaosF.S9

/-- Exact frozen Section 9 statements, as explicit inputs to avoid
an import cycle through Frame. -/
def FrameOmitProjectionInput : Prop :=
  ∀ (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf : ℝ),
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ u ∈ Icc 0 T, ∀ z z' : Phase,
      |centredS E.s E.f (nearK E χ N) u z z' - pairS E.s (nearK E χ N) u z z'| ≤ C * scTau N * (1 + ‖z.2‖ + ‖z'.2‖)


def FrameOmitFarInput : Prop :=
  ∀ (T pad Cf cf a : ℝ) (ha : 0 < a),
    ∃ C : ℝ, 0 < C ∧ ∃ m mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ i, ∀ t₁ ∈ Icc 0 te, ∀ t₂ ∈ Icc t₁ te, let Λ := C * logScale N ^ m
        (∫ u in t₁..t₂, ∑ i' ∈ Finset.univ.filter (fun i' => i' ≠ i ∧ dm N ≤ ‖(Z u i).1 - (Z u i').1‖ ∧ ‖(Z u i).1 - (Z u i').1‖ ≤ 2 * scTau N), charge N * ‖E.K N ((Z u i).1 - (Z u i').1)‖) ≤
            Λ * (t₂ - t₁ + (N : ℝ) ^ (-10 : ℝ)) * (scTau N + likelihoodScale N * charge N / dm N ^ 2) ∧
        (∫ u in t₁..t₂, ∑ i' ∈ Finset.univ.filter (fun i' => i' ≠ i ∧ dm N ≤ ‖(Z u i).1 - (Z u i').1‖), charge N * ‖E.K N ((Z u i).1 - (Z u i').1)‖) ≤ Λ * (t₂ - t₁ + (N : ℝ) ^ (-10 : ℝ))


def FrameOmitMixedInput : Prop :=
  ∀ (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos),
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (Z : ℝ → Config N), E.Solution Z → ∀ te ∈ Icc 0 T, ∀ R : Run N, R.Valid E Z te pad Cf cf r →
      ∀ l < nSteps (blockLen T N) te, (∫ u in (startOf (blockLen T N) l)..(endOf (blockLen T N) te l), ∑ i ∈ R.U E Z te l,
        ∑ i' ∈ Finset.univ.filter (fun i' => i' ∉ R.U E Z te l ∧ ‖(Z u i).1 - (Z u i').1‖ ≤ dm N), charge N * ‖E.K N ((Z u i).1 - (Z u i').1)‖) ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scBigH N)


def FrameOmitRegularInput : Prop :=
  ∀ (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) (C' : ℝ) (m' m₁ : ℕ),
    ∃ c : ℝ, 0 < c ∧ ∃ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r →
        ∀ S : ℕ → Finset (Fin N), (∀ j < nSteps (innerLen T N) te, (R.inner E Z te j).IsList Z (C' * logScale N ^ m') m₁ (S j)) →
          ∑ j ∈ Finset.range (nSteps (innerLen T N) te), (let I := R.inner E Z te j
            ∫ u in I.a..I.b, ∑ i ∈ (S j)ᶜ \ I.J, ∑ i' ∈ ((S j)ᶜ \ I.J).filter (fun i' => i < i' ∧ ‖(Z u i).1 - (Z u i').1‖ < dm N), Fω E (Z u) i i') ≤ (N : ℝ) ^ (-c) * likelihoodScale N


def FrameOmitInnerInput : Prop :=
  ∀ (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos),
    ∃ c : ℝ, 0 < c ∧ ∃ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r →
        |∑ l ∈ Finset.range (nSteps (blockLen T N) te), ∫ u in (startOf (blockLen T N) l)..(endOf (blockLen T N) te l),
          charge N * ∑ i ∈ R.U E Z te l, ∑ i' ∈ (R.U E Z te l).filter (fun i' => i < i' ∧ ‖(Z u i).1 - (Z u i').1‖ < dm N), pairS E.s (E.K N) u (Z u i) (Z u i')| ≤ (N : ℝ) ^ (-c) * likelihoodScale N


/-- Companion target needed for the frozen quantifier order of
Frame.omitted_work: the test-count exponent for regular pairs must
be chosen before the constants of the further sublist. The construction
of regular_pairs uses the fixed canonical inner catalogue, so this
should be retained as an auxiliary conclusion of that proof.
It is not a new assumption of the frozen regular_pairs statement. -/
def FrameOmitRegularUniformInput : Prop :=
  ∀ (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) (m₁ : ℕ),
    ∃ mt : ℕ,∀ (C' : ℝ) (m' : ℕ),∃ c : ℝ,0 < c ∧ ∃ N₀ : ℕ,
      ∀ E : Env,E.Good pad Cf cf→E.T=T→∀ N≥N₀,2≤N→
      Tested (N:=N) E a mt fun Z te=>∀ R : Run N,R.Valid E Z te pad Cf cf r→
        ∀ S : ℕ→Finset (Fin N),(∀ j < nSteps (innerLen T N) te,(R.inner E Z te j).IsList Z (C'*logScale N^m') m₁ (S j))→
          ∑ j∈Finset.range (nSteps (innerLen T N) te),(let I := R.inner E Z te j
            ∫ u in I.a..I.b,∑ i∈(S j)ᶜ \ I.J,∑ i'∈((S j)ᶜ \ I.J).filter
              (fun i'=>i < i' ∧ ‖(Z u i).1-(Z u i').1‖ < dm N), Fω E (Z u) i i')≤(N:ℝ)^(-c)*likelihoodScale N

theorem frame_omit_regular_of_uniform (h : FrameOmitRegularUniformInput) : FrameOmitRegularInput := by
  intro T pad Cf cf a ha r hr C' m' m₁
  obtain ⟨mt,hmt⟩ := h T pad Cf cf a ha r hr m₁
  obtain ⟨c,hc,N₀,hN⟩ := hmt C' m'
  exact ⟨c,hc,mt,N₀,hN⟩

end ChaosF.Proofs
