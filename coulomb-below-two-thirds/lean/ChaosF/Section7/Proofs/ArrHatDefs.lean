module

public import ChaosF.Section7.OuterRestartDefs
public import ChaosF.Section7.Proofs.TasmMore

/-! # Translated tests on the two-stage law -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical MeasureTheory
open scoped ENNReal

noncomputable def arr_hat_y {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ → ℝ)
    (Zh Z : Config N) (i j : Fin N) (t : ℝ) :=
  ypos F L false Z i j t + if F.mult L.I.a Z i j = 0 then 0 else Qhat F L χ Zh Z i j t

abbrev arr_hat_Query := ∀ {N : ℕ}, Pred → Restart N → Config N → (Fin N → Fin N → ℝ → Pos) →
  (Λ Λ₁ c : ℝ) → (S₀ S : Finset (Fin N)) → Prop

def arr_hat_On (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf a : ℝ) (χ : ℝ → ℝ) (Q : arr_hat_Query) : Prop :=
  ∀ (Cl : ℝ) (ml : ℕ) (Ct : ℝ) (mt : ℕ), ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m N₀ : ℕ,
    ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N →
    OutRestart P F L (Cl * logScale N ^ ml) →
    F.OffGood N L.I.a a fun Zh ξ =>
      let Z := shift Zh ξ
      ∀ S₀ : Finset (Fin N), L.I.Prices F.E false (Cl * logScale N ^ ml) S₀ Z →
      (∀ i, ∑ l ∈ S₀.erase i, min 1 (L.I.Bker F.E false L.I.d (Z i) (Z l)) ≤ Cl * logScale N ^ ml) →
      ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
        ∀ S ⊆ S₀ \ O, Q F L Z (arr_hat_y F L χ Zh Z) (Ct * logScale N ^ mt) (C * logScale N ^ m) c S₀ S

def arr_hat_Class (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ) (χ : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (a : ℝ), 0 < a → ∀ (q₀ : ℕ) (C₁ : ℝ) (m₁ : ℕ),
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N →
      F.Setup L.I.a P Bs T pad Cf cf N → (∃ R, OutRestart P F L R) →
      ∀ (ι : Type) [Fintype ι], (Fintype.card ι : ℝ) ≤ (N : ℝ) ^ q₀ → (Fintype.card ι : ℝ) ≤ C₁ * (Real.log N) ^ m₁ →
      ∀ (Q Q' : ι → (Fin (n + 2) → Phase) → Prop) (M : ι → ℝ),
        (∀ e, MeasurableSet {w | Q' e w} ∧
          (∀ w (ξ : Pos), ‖ξ‖ ≤ 3 → Q e w → Q' e (Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2))) ∧
          0 ≤ M e ∧
          (N : ℝ≥0∞) ^ (n + 2) * (Measure.pi fun _ : Fin (n + 2) => RepulsiveChaos.markLaw F.E.f L.I.a)
            {w | Q' e w ∧ scBf N / 4 ≤ ‖(F.E.φ F.α L.I.a (w 0) - F.E.φ F.α L.I.a (w 1)).2‖ ∧
              ∃ t ∈ Icc F.α F.θ, L.I.b - scRf N / scBf N ≤ t ∧ t ≤ L.T' + scRf N / scBf N ∧
              ‖(F.E.φ t L.I.a (w 0) - F.E.φ t L.I.a (w 1)).1‖ ≤ 20 * scRf N} ≤ ENNReal.ofReal (M e)) →
        F.OffGood N L.I.a a fun Zh ξ =>
          let Z := shift Zh ξ
          ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * (Real.log N) ^ m * likelihoodScale N ∧
            ∀ e, ∀ z ∈ shells F.E N, ∀ 𝒮 : Finset (Fin (n + 2) → Fin N),
              (∀ τ ∈ 𝒮, ∀ i, τ i ∉ O) →
              (∀ τ ∈ 𝒮, Function.Injective τ ∧ Fine F L false Z (arr_hat_y F L χ Zh Z) κ z (Icc L.I.b L.T') (τ 0) (τ 1) ∧
                Q e fun r => Z (τ r)) →
              ∀ D : ℕ, (∀ v : Fin N, (𝒮.filter fun τ => ∃ i, τ i = v).card ≤ D) →
                (𝒮.card : ℝ) ≤ C * ((z / scRf N) ^ 2 * M e) * D

def arr_hat_Triple (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ) (χ : ℝ → ℝ) : Prop :=
  ∀ (a : ℝ), 0 < a → ∀ (q₀ : ℕ) (C₁ : ℝ) (m₁ : ℕ),
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N →
      F.Setup L.I.a P Bs T pad Cf cf N → (∃ R, OutRestart P F L R) →
      ∀ (ι : Type) [Fintype ι], (Fintype.card ι : ℝ) ≤ (N : ℝ) ^ q₀ → (Fintype.card ι : ℝ) ≤ C₁ * (Real.log N) ^ m₁ →
      ∀ (t₁ t₂ r V U : ι → ℝ),
        (∀ e, F.α ≤ t₁ e ∧ t₁ e ≤ t₂ e ∧ t₂ e ≤ F.α + scTau N ∧ 0 < r e ∧ 0 < U e ∧ r e ≤ (t₂ e - t₁ e) * U e ∧
          2 * (V e + Cf * scTau N * r e) ≤ U e) →
        F.OffGood N L.I.a a fun Zh ξ =>
          let Z := shift Zh ξ
          ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
            ∀ e, ∀ z ∈ shells F.E N, ∀ 𝒮 : Finset (Fin 3 → Fin N),
              (∀ τ ∈ 𝒮, ∀ i, τ i ∉ O) →
              (∀ τ ∈ 𝒮, Function.Injective τ ∧ Fine F L false Z (arr_hat_y F L χ Zh Z) κ z (Icc L.I.b L.T') (τ 0) (τ 1) ∧
                tasm_Q F N L.I.a (t₁ e) (t₂ e) (r e) (V e) fun k => Z (τ k)) →
              ∀ D : ℕ, (∀ v : Fin N, (𝒮.filter fun τ => ∃ i, τ i = v).card ≤ D) →
                (𝒮.card : ℝ) ≤ C * logScale N ^ m * (z / scRf N) ^ 2 *
                  ((N : ℝ) ^ 3 * scTau N * scRf N ^ 2 * ((t₂ e - t₁ e) * r e ^ 2 * (U e * min 1 (U e ^ 3)))) * D

end ChaosF.Proofs
