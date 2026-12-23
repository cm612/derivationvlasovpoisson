module

public import CoulombCutoff.Long.Statement
public import CoulombCutoff.Long.S1Intro.Remark2i
public import CoulombCutoff.Setting.DatumExample
public import CoulombCutoff.Infra.VP.NonVacuity
public import CoulombCutoff.Infra.VP.Characteristics
public import CoulombCutoff.Infra.Flow.Existence
public import CoulombCutoff.Infra.Probability.Entropy

/-!
# The hypotheses of the long theorems are satisfiable

For both signs there are a datum of the class of rev3, a classical solution of Vlasov-Poisson with this
datum, its characteristics, and, for every `β ∈ [1/2, 14/25]` and every `N ≥ 2`, a cut-off kernel and a
particle flow. The dispersion hypothesis (`eq:disp`), needed for `β > 67/120`, holds for some `T₀, c > 0`
(Remark 2(i)); for `β ≤ 67/120` the theorems need no such hypothesis and every `T` is allowed.
So `long_main_holds`, `visits_holds`, `log_correction_holds` and `paths_holds` are not empty.

Main declaration: `long_hypotheses_satisfiable`.
-/

@[expose] public section

namespace CoulombCutoff

/-- The hypotheses of `LongMainStatement` are satisfiable, for both signs and all `β`, `N`. -/
theorem long_hypotheses_satisfiable :
    ∃ C₀ : ℝ, ∀ ω ∈ ({1, -1} : Set ℝ), ∃ (W : Phase → ℝ) (n : ℝ) (fin : Phase → ℝ),
      IsLongDatum W n fin ∧
      ∃ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f ∧ f 0 = fin ∧
        (∃ T₀ c : ℝ, 0 < T₀ ∧ 0 < c ∧ DispersionHyp ω f T₀ c) ∧
        (∃ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f φ) ∧
        ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25), ∀ N : ℕ, 2 ≤ N →
          ∃ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε ∧
            ∃ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ := by
  obtain ⟨C₀, hC⟩ := maxCutoffKernel_isCutoffKernel
  refine ⟨C₀, fun ω hω => ?_⟩
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  obtain ⟨c, M, B, fin, hfin⟩ := exists_isShortDatum
  obtain ⟨n, hn⟩ := hfin.isLongDatum
  obtain ⟨f, hf, hf0⟩ := exists_vpSolution_of_isShortDatum hω' c M B fin hfin
  obtain ⟨T₀, c', hT₀, hc', hdisp⟩ := remark2i_dispersion ω hω fin n fin hn
  refine ⟨fin, n, fin, hn, f, hf, hf0, ⟨T₀, c', hT₀, hc', hdisp f hf hf0⟩,
    exists_vlasovCharacteristic hω' hf, fun β _ N hN => ?_⟩
  have hε : 0 < cutoffScale β N := by
    unfold cutoffScale
    have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    positivity
  have hK := hC ω hω _ hε
  have hC₀ : 0 ≤ C₀ := nonneg_of_mul_nonneg_left hK.lipConst_nonneg (by positivity)
  exact ⟨_, hK, exists_particleFlow hε hC₀ hK⟩

end CoulombCutoff
