module

public import ChaosF.Section7.Proofs.ArrHatTrim
public import ChaosF.Section7.Proofs.ArrHatCoarse

/-! # Two inputs for the translated tuple test -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7
open scoped ENNReal

def arr_hat_Guarded (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ) (χ : ℝ → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N →
    F.Setup L.I.a P Bs T pad Cf cf N →
    (∃ R, OutRestart P F L R) → F.OffGood N L.I.a a fun Zh ξ =>
      let Z := shift Zh ξ
      ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
      (∀ i, ‖ξ i‖ ≤ 1) ∧ ∀ z ≤ scRho N, ∀ i ∉ O, ∀ j ∉ O,
        Fine F L false Z (arr_hat_y F L χ Zh Z) κ z (Icc L.I.b L.T') i j →
        arr_hat_Guard F L Bs χ Zh j i ∧ arr_hat_visit F L χ (κ*z) j i (Zh,ξ)

def arr_hat_Mass (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ) (χ : ℝ → ℝ) : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N →
    F.Setup L.I.a P Bs T pad Cf cf N → (∃ R, OutRestart P F L R) →
    IsProbabilityMeasure (curJointLaw F N L.I.a) ∧
    ∀ Q Q' : (Fin (n+2) → Phase) → Prop, MeasurableSet {w | Q' w} →
      (∀ w (ξ : Pos), ‖ξ‖ ≤ 3 → Q w → Q' (Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2))) →
      ∀ m : ℝ, 0 ≤ m → (N : ℝ≥0∞) ^ (n+2) *
        (Measure.pi fun _ : Fin (n+2) => RepulsiveChaos.markLaw F.E.f L.I.a)
          (arr_probe_coarse N F L.I.a L.I.b L.T' Q') ≤ ENNReal.ofReal m →
      ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ k : ℕ,
        curJointLaw F N L.I.a (arr_hat_bad (arr_hat_event F L Bs χ (κ*z) Q) k) ≤
          ENNReal.ofReal ((C * (z / scRf N) ^ 2 * m) ^ k / k.factorial)

end ChaosF.Proofs
