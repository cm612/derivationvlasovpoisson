module

public import ThermalChaos.Final.MotionLift

/-! # The empirical measure for the moving profiles (`rem:motion`, TeX L195-201 with the moving reference)

`moving_empirical`: the proof of `empirical_paths_of` for the moving initial law `movingInitial`, with the moving
reference lift `ext_movingRef`; the bad event is that of `MotionClaim` (the moving path error), the lift comparison is
`ext_move_lift_bound`, and the independent part is `iid_chebyshev` applied to `Φ ∘ ext_movingRef`. -/

@[expose] public section
namespace ThermalChaos
open MeasureTheory Set
open scoped ENNReal

/-- **Empirical measure for the moving profiles.** For `ε > 0` there is `N₁`, independent of the profile `(a, a')`, such
that for every equilibrium `ρ`, every `N ≥ N₁` and every bounded Lipschitz functional `Φ` of the paths, the moving initial
law gives the empirical measure of the moving paths probability at most `ε` of deviating from the moving reference limit. -/
theorem moving_empirical (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ T L : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hT : 0 < T) (hL : 0 ≤ L) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₁ : ℕ, ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₁ ≤ N → 2 ≤ N →
      ∀ (a a' : ℝ → Pos), MotionProfile g a a' → ∀ Φ : (ℝ → LiftPhase) → ℝ, PathBL T L Φ →
        AEStronglyMeasurable (fun z : Phase g => Φ (ext_movingRef g s ρ a a' z)) (phaseLaw g β ρ) →
        movingInitial g β ρ N a a'
          {Z | ε < |(q N * ∑ i, Φ (livePath g s Z i)) -
            ∫ z, Φ (ext_movingRef g s ρ a a' z) ∂phaseLaw g β ρ|} ≤ ENNReal.ofReal ε := by
  obtain ⟨C, α, hC, hα, N₀, hMC⟩ := moving_claim g hg β Cρ T hβ hCρ hT
  obtain ⟨NP, hNP⟩ := PathsProofs.eventual_pow_small C α (ε / 2) hC hα (by positivity)
  obtain ⟨NE, hNE⟩ := PathsProofs.eventual_pow_small (1 + L * (T + 1) * C) (1 / 3) (ε / 2)
    (by positivity) (by norm_num) (by positivity)
  obtain ⟨NI, hNI⟩ := PathsProofs.eventual_pow_small (4 / ε ^ 2) 1 (ε / 2) (by positivity) (by norm_num) (by positivity)
  refine ⟨max N₀ (max NP (max NE NI)), fun ρ heq N hN0 hN2 a a' ha Φ hΦ hm => ?_⟩
  have hN0' : N₀ ≤ N := (le_max_left _ _).trans hN0
  have hNP' : NP ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN0)
  have hNE' : NE ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN0))
  have hNI' : NI ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN0))
  have hbad := ((hMC a a' ha).2.2 s ρ heq).1 N hN0' hN2
  letI := FlowProofs.fe_phase_probability g hg s β Cρ hβ hCρ ρ heq
  have hI := PathsProofs.iid_chebyshev (phaseLaw g β ρ) (fun z => Φ (ext_movingRef g s ρ a a' z)) hm
    (fun x => hΦ.1 _) N (by omega) ε hε
  let e := PathsProofs.motionConfigEquiv g N (a 0) (a' 0)
  change (initialLaw g β ρ N).map e _ ≤ _
  rw [e.map_apply]
  set G := {Z : Config g N | ¬ survives g s T (shiftConfig g (a 0) (a' 0) Z) ∨
    movingPathError g s ρ a a' T Z > C * (N : ℝ) ^ (-1 / 3 : ℝ)} with hG
  set E := {Z : Config g N | ε / 2 < |q N * ∑ i, Φ (ext_movingRef g s ρ a a' (Z i)) -
    ∫ z, Φ (ext_movingRef g s ρ a a' z) ∂phaseLaw g β ρ|} with hE
  have hGb : initialLaw g β ρ N G ≤ ENNReal.ofReal (ε / 2) :=
    hbad.trans (ENNReal.ofReal_le_ofReal (hNP N hNP' hN2))
  have hEb : initialLaw g β ρ N E ≤ ENNReal.ofReal (ε / 2) := by
    refine hI.trans (ENNReal.ofReal_le_ofReal ?_)
    have hh' := hNI N hNI' hN2
    rw [Real.rpow_neg_one] at hh'
    have he : (4 / ε ^ 2) * (N : ℝ)⁻¹ = 4 / (ε ^ 2 * N) := by field_simp
    rwa [he] at hh'
  refine le_trans (measure_mono (t := G ∪ E) ?_) ?_
  · intro Z hz
    simp only [Set.mem_preimage, Set.mem_setOf_eq] at hz
    by_contra hn
    have hG' : Z ∉ G := fun h => hn (Or.inl h)
    have hE' : Z ∉ E := fun h => hn (Or.inr h)
    have hs' : survives g s T (shiftConfig g (a 0) (a' 0) Z) := by
      by_contra hh
      exact hG' (Or.inl hh)
    have hs : survives g s T Z := (PathsProofs.motion_survives_iff g hg s a a' ha Z T).mp hs'
    have hp : movingPathError g s ρ a a' T Z ≤ C * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
      have h2 := hG'
      simp only [hG, Set.mem_setOf_eq, not_or, not_lt, not_not] at h2
      have he : (-1 : ℝ) / 3 = -(1 / 3 : ℝ) := by ring
      simpa only [he] using h2.2
    have hinv := (moving_path_invariance g hg s ρ a a' ha N hN2 T hT Z hs).1
    have hdiff := ext_move_lift_bound g hg s β Cρ T L hβ hCρ hT hL ρ heq a a' ha N hN2 Z hs Φ hΦ
    rw [← hinv] at hdiff
    have hb : L * (T + 1) * movingPathError g s ρ a a' T Z ≤ ε / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hp (mul_nonneg hL (by linarith : (0 : ℝ) ≤ T + 1))
      have h2 := hNE N hNE' hN2
      have h3 : 0 ≤ (N : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      nlinarith
    have hE2 : |q N * ∑ i, Φ (ext_movingRef g s ρ a a' (Z i)) -
        ∫ z, Φ (ext_movingRef g s ρ a a' z) ∂phaseLaw g β ρ| ≤ ε / 2 := le_of_not_gt hE'
    have hsum := abs_sub_le (q N * ∑ i, Φ (livePath g s (shiftConfig g (a 0) (a' 0) Z) i))
      (q N * ∑ i, Φ (ext_movingRef g s ρ a a' (Z i))) (∫ z, Φ (ext_movingRef g s ρ a a' z) ∂phaseLaw g β ρ)
    have hfin : |(q N * ∑ i, Φ (livePath g s (shiftConfig g (a 0) (a' 0) Z) i)) -
        ∫ z, Φ (ext_movingRef g s ρ a a' z) ∂phaseLaw g β ρ| ≤ ε := by
      linarith
    exact absurd hz (not_lt.mpr hfin)
  · calc initialLaw g β ρ N (G ∪ E) ≤ initialLaw g β ρ N G + initialLaw g β ρ N E := measure_union_le _ _
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hGb hEb
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
          congr 1
          ring

end ThermalChaos
