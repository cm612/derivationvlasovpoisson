module
public import ThermalChaos.Chaos.Long.Mass
public import ThermalChaos.Chaos.Prelude.Marginal

@[expose] public section
namespace ThermalChaos.ChaosProofs
open ThermalChaos MeasureTheory InformationTheory Set
open scoped ENNReal

theorem long_time_tv_of (g : Geometry) (hg : ValidGeometry g) (β Cρ a : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 < A)
    (hloss : LongLossEstimate g .attract β Cρ a A)
    (hEnt : ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
      ∀ ρ : Position g → ℝ,
      Equilibrium g .attract β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 3 ≤ N →
        ∀ G : Set (Config g N),
          G = commonLevel g .attract a ρ A (Tlong A N) N (MstarSqrt κ N) →
          MeasurableSet G ∧ SymmetricEvent g G ∧
          (∀ Z ∈ G, ENNReal.ofReal (Tlong A N) < lifetime g .attract Z) ∧
          0 < initialLaw g β ρ N G ∧
          ∫⁻ Z in G, (leastLevel g .attract a ρ A (Tlong A N) Z : ℝ≥0∞) ∂initialLaw g β ρ N ≤
            ENNReal.ofReal C * initialLaw g β ρ N G ∧
          ∀ t ∈ Icc 0 (Tlong A N),
            klDiv (conditionalF g .attract β ρ G t) (Q g β ρ N) ≤
              ENNReal.ofReal (C * Real.sqrt (Real.log N))) :
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∃ N₁ : ℕ, ∀ ρ : Position g → ℝ,
      Equilibrium g .attract β Cρ ρ → ∀ N : ℕ, N₁ ≤ N → 3 ≤ N →
        ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ N, (k:ℝ) * Real.sqrt (Real.log N) ≤ η * N →
          ∀ t ∈ Icc 0 (Tlong A N),
            tvDist (marginal g hk (F g .attract β ρ N t)) (Q g β ρ k) / 2 ≤ ε := by
  intro ε hε
  obtain ⟨κe, hκe, hent⟩ := hEnt
  obtain ⟨κm, hκm, hmass⟩ := long_time_mass_proof g hg β Cρ a hβ hCρ hrow A hA hloss
  set κ := min κe κm with hκ
  have hκ0 : 0 < κ := lt_min hκe hκm
  obtain ⟨C, hC, N₀, hE⟩ := hent κ hκ0 (min_le_left _ _)
  obtain ⟨N₁, hM⟩ := hmass κ hκ0 (min_le_right _ _) (ε / 2) (by linarith)
  refine ⟨ε ^ 2 / (4 * C), by positivity, max (max N₀ N₁) 3, fun ρ heq N hN hN3 k hk1 hk hkη t ht => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN2 : 2 ≤ N := by omega
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hE ρ heq N hN0 hN3 _ rfl
  have hl : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hmg := marginal_tv_general g hg .attract β Cρ (Tlong A N) hβ hCρ ρ heq N hN2 _ h1 h2 h4
    (C * Real.sqrt (Real.log N)) (by positivity) h6 k hk1 hk t ht
  have hmass' := hM ρ heq N hN1 hN3
  have hq : (initialLaw g β ρ N (commonLevel g .attract a ρ A (Tlong A N) N (MstarSqrt κ N))ᶜ).toReal ≤
      ε / 2 := ENNReal.toReal_le_of_le_ofReal (by linarith) hmass'
  refine hmg.trans ?_
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsq : Real.sqrt (C * Real.sqrt (Real.log N) * k / N) ≤ ε / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    have : C * Real.sqrt (Real.log N) * k / N = C * ((k:ℝ) * Real.sqrt (Real.log N)) / N := by ring
    rw [this, div_le_iff₀ hNp]
    calc C * ((k:ℝ) * Real.sqrt (Real.log N)) ≤ C * (ε ^ 2 / (4 * C) * N) := by gcongr
      _ = (ε / 2) ^ 2 * N := by field_simp; ring
  linarith

end ThermalChaos.ChaosProofs
