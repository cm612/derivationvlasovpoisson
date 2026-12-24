module

public import ChaosF.Section2.Proofs.ImpFinal
public import ChaosF.Section2.Proofs.ExtFinal
public import ChaosF.Section2.ExteriorDefs

/-! # Part F, Section 2: the exterior force, Lemma `lem:exterior` (nodes F-X1 to F-X6)

Source: `Coulomb-739.tex` L564-692.  The lemma is stated for general exponents `d = N^(-δd)`, `h = N^(-δh)`, `p = N^θ` with the strict inequalities which the
proof uses (`ExteriorExponents`); `exteriorExponents_inner` and `exteriorExponents_outer` check them for `(h, d)` and for the auxiliary outer pair `(h₁, d₁)`.
"Omit `O_L(p)` receivers" is a finite set `R` of labels, depending on the configuration.  The supremum over the step is given by a family of bounds `s i`.
The classes `S` of sources are arbitrary finite sets, prescribed before the configuration.
-/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical
open scoped ENNReal

/-- **Lemma `lem:exterior`, instantaneous part**: `ext:Y` and the bounded absolute rows, at a fixed time, under the product law at that time. -/
theorem exterior_instantaneous (χ ζ : ℝ → ℝ) (hχ : RadialCutoff χ) (hζ : Cutoff ζ) (δd δh : ℝ)
    (hexp : ExteriorExponents (100315 * eta) δd δh) (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ β : ℝ, BetaRange β → ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ t ∈ Icc 0 T, ∀ S : Finset (Fin N), ∃ G : Set (Config N), SampleGood a 1 (productLaw f t N) G ∧ ∀ Z ∈ G,
        let d := (N : ℝ) ^ (-δd)
        let Y := outRow (outForce χ ζ (coreRadius β N) d) f t Z S
        (∀ i, ‖Y i‖ ≤ C * logScale N ^ m * (likelihoodScale N * charge N / d ^ 2)) ∧
        (∑ i, ‖Y i‖ ^ 2 ≤ C * logScale N ^ m / d) ∧
        ∀ i, ∑ k ∈ S.erase i, charge N * ‖outForce χ ζ (coreRadius β N) d ((Z i).1 - (Z k).1)‖ ≤ C :=
  ChaosF.exterior_instantaneous_proof χ ζ hχ hζ δd δh hexp T pad Cf cf a ha

/-- **Lemma `lem:exterior`, integrated part**: `ext:A` and `ext:max` on a step of length at most `h`, in either time direction, along the Vlasov characteristics from
independent marks at `a`; also with the terminal restriction `|X_i(b) - X_k(b)| > L² h` and the actual conditional mean subtracted.
One event for both families; the sources are never removed. -/
theorem exterior_impulse (χ ζ : ℝ → ℝ) (hχ : RadialCutoff χ) (hζ : Cutoff ζ) (δd δh : ℝ)
    (hexp : ExteriorExponents (100315 * eta) δd δh) (T pad Cf cf a₀ : ℝ) (ha₀ : 0 < a₀) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ β : ℝ, BetaRange β → ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, |b - a| ≤ (N : ℝ) ^ (-δh) → ∀ S : Finset (Fin N),
      ∃ G : Set (Config N), SampleGood a₀ 1 (productLaw f a N) G ∧ ∀ Z ∈ G,
        let d := (N : ℝ) ^ (-δd)
        let h := (N : ℝ) ^ (-δh)
        let Kout := outForce χ ζ (coreRadius β N) d
        ExteriorImpulseBounds (C * logScale N ^ m) h d a b (fun u i => outRow Kout f u (fun j => φ u a (Z j)) S i) ∧
        ExteriorImpulseBounds (C * logScale N ^ m) h d a b (outRowTerminal Kout f φ a b (logScale N ^ 2 * h) · Z S) :=
  ChaosF.Proofs.exterior_impulse_proof χ ζ hχ hζ δd δh hexp T pad Cf cf a₀ ha₀

end ChaosF
