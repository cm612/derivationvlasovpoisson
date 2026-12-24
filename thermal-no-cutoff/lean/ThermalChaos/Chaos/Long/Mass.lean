module
public import ThermalChaos.Chaos.Prelude.Arithmetic

@[expose] public section
namespace ThermalChaos.ChaosProofs
open ThermalChaos MeasureTheory Set Filter
open scoped ENNReal Topology

theorem long_time_mass_proof (g : Geometry) (hg : ValidGeometry g) (β Cρ a : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 < A)
    (hloss : LongLossEstimate g .attract β Cρ a A) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ ε : ℝ, 0 < ε → ∃ N₁ : ℕ,
      ∀ ρ : Position g → ℝ, Equilibrium g .attract β Cρ ρ → ∀ N : ℕ, N₁ ≤ N → 3 ≤ N →
        initialLaw g β ρ N (commonLevel g .attract a ρ A (Tlong A N) N (MstarSqrt κ N))ᶜ ≤
          ENNReal.ofReal ε := by
  obtain ⟨c,C,hc,hC,N₀,hLoss⟩ := hloss
  refine ⟨1/(2*C),by positivity,fun κ hκ hκ' ε hε=>?_⟩
  have hCκ : C*κ≤1/2 := by
    have h := (le_div_iff₀ (by positivity : 0<2*C)).mp hκ'
    nlinarith
  obtain ⟨N₁,hlim⟩ := lt_loss_tendsto c C A κ hc hC hA hκ hCκ ε hε
  have hlog : Tendsto (fun N : ℕ=>Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hS : Tendsto (fun N : ℕ=>Real.sqrt (Real.log N)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hlog
  have hM : Tendsto (fun N : ℕ=>⌊κ*Real.sqrt (Real.log N)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (hS.const_mul_atTop hκ)
  obtain ⟨N₂,hN₂⟩ := eventually_atTop.mp (hM.eventually (eventually_ge_atTop (1:ℕ)))
  refine ⟨max N₀ (max N₁ N₂),fun ρ heq N hN hN3=>?_⟩
  have hn0 : N₀≤N := (le_max_left _ _).trans hN
  have hn1 : N₁≤N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hn2 : N₂≤N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hM1 : 1≤MstarSqrt κ N := by unfold MstarSqrt; exact_mod_cast (hN₂ N hn2)
  have hE : (commonLevel g .attract a ρ A (Tlong A N) N (MstarSqrt κ N))ᶜ =
      {Z | stopTime g .attract a ρ (MstarSqrt κ N) A Z ≤ ENNReal.ofReal (Tlong A N)} := by
    ext Z
    simp [commonLevel,not_lt]
  rw [hE]
  exact (hLoss (Tlong A N) (Tlong_pos A hA N hN3).le ρ heq N hn0 (by omega) _ hM1).trans
    (ENNReal.ofReal_le_ofReal (hlim N hn1 hN3))

end ThermalChaos.ChaosProofs
