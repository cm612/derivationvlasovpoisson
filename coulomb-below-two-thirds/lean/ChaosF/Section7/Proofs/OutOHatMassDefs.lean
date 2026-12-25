module

public import ChaosF.Section7.Proofs.ArrHatMass

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7
open scoped ENNReal

/-- The translated pair event with its sources frozen on a disjoint colour. -/
def out_o_hat_event {N : ℕ} (F : Pred) (L : Restart N) (Bs : ℕ → ℝ) (χ : ℝ → ℝ) (r : ℝ)
    (J : Finset (Fin N)) (Q : Config N → (Fin 2 → Phase) → Prop)
    (m : Fin 2 → Fin N) (p : arr_hat_Space N) : Prop :=
  (∀ i, ‖p.2 i‖ ≤ 1) ∧ arr_hat_Guard F L Bs χ p.1 (m 1) (m 0) ∧
  arr_hat_visit F L χ r (m 1) (m 0) p ∧
  (Q (shift p.1 p.2) fun a => shift p.1 p.2 (m a)) ∧ ∀ i, m i ∉ J

/-- Joint mass of disjoint translated pairs whose additional test depends on the frozen sources. -/
def out_o_hat_Mass (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ) (χ : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N →
    F.Setup L.I.a P Bs T pad Cf cf N → (∃ R, OutRestart P F L R) →
    IsProbabilityMeasure (curJointLaw F N L.I.a) ∧
    ∀ J : Finset (Fin N), ∀ Q Q' : Config N → (Fin 2 → Phase) → Prop,
      MeasurableSet {p : Config N × (Fin 2 → Phase) | Q' p.1 p.2} →
      (∀ X Y : Config N, (∀ i ∈ J, X i = Y i) → Q' X = Q' Y) →
      (∀ X w (ξ : Pos), ‖ξ‖ ≤ 3 → Q X w →
        Q' X (Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2))) →
      ∀ m : ℝ, 0 ≤ m → (∀ X, (N : ℝ≥0∞) ^ 2 *
        (Measure.pi fun _ : Fin 2 => RepulsiveChaos.markLaw F.E.f L.I.a)
          (arr_probe_coarse (n := 0) N F L.I.a L.I.b L.T' (Q' X)) ≤ ENNReal.ofReal m) →
      ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ k : ℕ,
        curJointLaw F N L.I.a (arr_hat_bad (n := 0) (out_o_hat_event F L Bs χ (κ*z) J Q) k) ≤
          ENNReal.ofReal ((C * (z / scRf N) ^ 2 * m) ^ k / k.factorial)

end ChaosF.Proofs
