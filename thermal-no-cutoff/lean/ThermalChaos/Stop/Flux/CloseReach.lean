module

public import ThermalChaos.Stop.Flux.CrossingEstimate

/-! Gate E2b, block A.  `closeReach_exit` (A8b, frozen statement in `Stop/Flux.lean`, TeX L647): an exit through
condition (iv), some distance `≤ q²`, is a close encounter at scale `b = q²` (`closeEncounter`), since the
initial requirements keep all distances `> 4q` at time `0`; then `crossing_estimate` at `b = q²` gives
`N² q⁴ + N q² = q² + q ≤ 2/N`. -/

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem cr_pairDist_symm {N : ℕ} (g : Geometry) (X : Fin N → Position g) (i j : Fin N) :
    pairDist g X i j = pairDist g X j i := by
  unfold pairDist
  exact (GreenProofs.gf_symm g (X j).val (X i).val).symm

/-- `closeReach_exit` (A8b, frozen statement in `Stop/Flux.lean`), from `crossing_estimate` at `b = q²`. -/
theorem closeReach_exit_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ T : ℝ, 0 ≤ T → ∀ ρ : Position g → ℝ,
      Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M : ℝ, 1 ≤ M →
        initialLaw g β ρ N (exitEvent g s a ρ M A T N (fun _ Y => CloseReach g (configPos Y))) ≤
          ENNReal.ofReal (timeWeight C M A T / N) := by
  obtain ⟨C₁, hC₁, N₁, hP⟩ := crossing_estimate_proof g hg s β Cρ a hβ hCρ hrow A hA
  refine ⟨2 * C₁, by positivity, N₁, fun T hT ρ heq N hN hN2 M hM => ?_⟩
  have hqpos : 0 < q N := by unfold q; exact inv_pos.2 (Nat.cast_pos.2 (by omega))
  have hqle : q N ≤ 1 := by
    unfold q; exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N))
  have hNq : (N:ℝ) * q N = 1 := by
    unfold q
    have : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    field_simp
  have hq2 : 0 < q N ^ 2 := by positivity
  have hq2le : q N ^ 2 ≤ q N := by nlinarith
  have hρ := heq.density
  -- the exit through (iv) is a close encounter at scale `q²`
  have hsub : exitEvent g s a ρ M A T N (fun _ Y => CloseReach g (configPos Y)) ⊆
      closeEncounter g s a ρ M A T N (q N ^ 2) := by
    rintro Z ⟨hinit, t, ht0, htT, hst, hsurv, hcr⟩
    have htpos : 0 < t := by
      rcases eq_or_lt_of_le ht0 with h0 | h0
      · subst h0
        rw [liveFlow_zero g hg s Z hsurv] at hcr
        obtain ⟨i, j, hij, hd⟩ := hcr
        have h4 := hinit.2.2.2 i j hij
        exfalso
        have : q N ^ 2 ≤ q N := hq2le
        linarith
      · exact h0
    have hpos : 0 < stopTime g s a ρ M A Z := by
      rw [hst]; exact ENNReal.ofReal_pos.2 htpos
    obtain ⟨i, j, hij, hd⟩ := hcr
    refine ⟨hpos, t, ht0, htT, le_of_eq hst.symm, hsurv, ?_⟩
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j, h, hd⟩
    · refine ⟨j, i, h, ?_⟩
      rw [← cr_pairDist_symm]
      exact hd
  have h1 := measure_mono (μ := initialLaw g β ρ N) hsub
  have h2 := hP T hT ρ heq N hN hN2 M hM (q N ^ 2) hq2 hq2le
  refine h1.trans (h2.trans (ENNReal.ofReal_le_ofReal ?_))
  -- numerics: `N² (q²)² + N q² = q² + q ≤ 2 q = 2/N`
  have hW0 : 0 ≤ timeWeight C₁ M A T := by
    unfold timeWeight
    have : 0 ≤ 1 + T := by linarith
    positivity
  have hWP : 2 * timeWeight C₁ M A T ≤ timeWeight (2 * C₁) M A T := by
    unfold timeWeight
    have hMe : 0 ≤ C₁ * M * Real.exp (A * T) := by
      have : 0 ≤ M := by linarith
      positivity
    have hexp : Real.exp (C₁ * M * Real.exp (A * T)) ≤ Real.exp (2 * C₁ * M * Real.exp (A * T)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have h1T : 0 ≤ C₁ * (1 + T) := by
      have : 0 ≤ 1 + T := by linarith
      positivity
    calc 2 * (C₁ * (1 + T) * Real.exp (C₁ * M * Real.exp (A * T)))
        = 2 * (C₁ * (1 + T)) * Real.exp (C₁ * M * Real.exp (A * T)) := by ring
      _ ≤ 2 * (C₁ * (1 + T)) * Real.exp (2 * C₁ * M * Real.exp (A * T)) :=
          mul_le_mul_of_nonneg_left hexp (by linarith)
      _ = 2 * C₁ * (1 + T) * Real.exp (2 * C₁ * M * Real.exp (A * T)) := by ring
  have hsum : (N:ℝ)^2 * (q N ^ 2) ^ 2 + N * (q N ^ 2) = q N ^ 2 + q N := by
    calc (N:ℝ)^2 * (q N ^ 2) ^ 2 + N * (q N ^ 2) = ((N:ℝ) * q N) ^ 2 * q N ^ 2 + ((N:ℝ) * q N) * q N := by ring
      _ = q N ^ 2 + q N := by rw [hNq]; ring
  have hdiv : timeWeight (2 * C₁) M A T / N = timeWeight (2 * C₁) M A T * q N := by
    unfold q
    rw [div_eq_mul_inv]
  rw [hsum, hdiv]
  have hq2q : q N ^ 2 + q N ≤ 2 * q N := by nlinarith
  calc timeWeight C₁ M A T * (q N ^ 2 + q N)
      ≤ timeWeight C₁ M A T * (2 * q N) := mul_le_mul_of_nonneg_left hq2q hW0
    _ = (2 * timeWeight C₁ M A T) * q N := by ring
    _ ≤ timeWeight (2 * C₁) M A T * q N := mul_le_mul_of_nonneg_right hWP hqpos.le

end ThermalChaos.StopProofs
