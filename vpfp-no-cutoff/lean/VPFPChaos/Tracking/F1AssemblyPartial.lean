module

public import VPFPChaos.Tracking.F1LastStops
public import VPFPChaos.Tracking.F1.Existence
public import VPFPChaos.Tracking.F1.InitRestrict
public import VPFPChaos.Tracking.F1.EnergyZeroMax

/-!
# Block F1: assembly modulo the uniform positive-diffusivity energy estimate

This file records the exact remaining analytic input for block F1:
the uniform maximal-energy estimate `trkF1_energy_max_uniform`.  Assuming it,
the existing existence, initial-restriction and `ν = 0` estimates together with
the last-stop bound of `F1LastStops.lean` assemble the frozen `trkF1All` statement.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F1

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- The uniform F1 maximal-energy estimate, with the constant chosen before all data. -/
def trkF1_energy_max_uniform (T C0 m κ : ℝ) : Prop :=
  ∃ Ce : ℝ, 0 < Ce ∧
    ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → 0 ≤ ν → ν ≤ 1 →
    ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
      (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
      IsData T C0 m κ ν fIn W E γ →
    ∀ (n : ℕ), (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) →
      (n : ℝ) ≤ (N : ℝ) →
    ∀ Z : Config n × Noise n → ℝ → Config n,
      (∀ᵐ ω ∂(sampleLaw n fIn W), trkF1_IsSolN N ν T ω.1 ω.2 (Z ω)) →
      (∫⁻ ω : Config n × Noise n,
          (⨆ t ∈ Icc (0 : ℝ) T, trkF1_energy N (Z ω) t) ∂(sampleLaw n fIn W))
        ≤ ENNReal.ofReal Ce

/-- **Block F1 assembly** from the uniform maximal-energy estimate. -/
theorem trkF1All_of_energy_max_uniform
    (hE : ∀ (T C0 m κ : ℝ), 0 < T → 3 < m → 0 < κ → trkF1_energy_max_uniform T C0 m κ) :
    trkF1All := by
  classical
  intro T C0 m κ hT hm hκ φ hφ
  obtain ⟨M0, Cinit, hM0pos, hCinitpos, hinit⟩ :=
    trkF1_initRestrict_bound T C0 m κ hT hm hκ
  obtain ⟨Ce, hCepos, hEmax⟩ := hE T C0 m κ hT hm hκ
  obtain ⟨Clast, hClastpos, hlast⟩ :=
    trkF1_last_stops_bound (T := T) (C0 := C0) (m := m) (κ := κ)
      hT hm hκ M0 Ce hCepos.le
  let C : ℝ := max (max Cinit Ce) Clast
  have hCpos : 0 < C := by
    dsimp [C]
    have : Cinit ≤ max (max Cinit Ce) Clast :=
      (le_max_left Cinit Ce).trans (le_max_left _ _)
    linarith
  have hCge_init : Cinit ≤ C := (le_max_left Cinit Ce).trans (le_max_left _ _)
  have hCge_energy : Ce ≤ C := (le_max_right Cinit Ce).trans (le_max_left _ _)
  have hCge_last : Clast ≤ C := le_max_right _ _
  refine ⟨M0, hM0pos, C, hCpos, ?_⟩
  intro b hb N ν hN hν0 hν1 fIn W E γ hD n hnlo hnhi
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- global existence without collisions
    exact trkF1_existence T C0 m κ hT hm hκ N n hN hnlo hnhi ν hν0 hν1
      fIn W E γ hD
  · -- initial restriction failure probability
    refine (hinit b hb N ν hN hν0 hν1 fIn W E γ hD n hnlo hnhi).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    exact div_le_div_of_nonneg_right hCge_init hNr.le
  · -- maximal energy estimate over arbitrary a.e. solutions
    intro Z hZ
    have hbound := hEmax N ν hN hν0 hν1 fIn W E γ hD n hnlo hnhi Z hZ
    refine hbound.trans ?_
    apply ENNReal.ofReal_le_ofReal hCge_energy
  · -- last three stop conditions
    intro Z hZ
    have hEm := hEmax N ν hN hν0 hν1 fIn W E γ hD n hnlo hnhi Z hZ
    have hbound := hlast b hb N ν hN hν0 hν1 fIn W E γ hD n hnlo hnhi Z hZ hEm
    refine hbound.trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    exact div_le_div_of_nonneg_right hCge_last hNr.le

end VPFPChaos.Tracking.F1
