module

public import ThermalChaos.Final.Claims

/-! # Close encounters for the moving profiles (EncountersClaim analogue, TeX `rem:motion`)

The two encounter sentences of `EncountersClaim` (with `initialLaw`) hold for the moving initial law `movingInitial`,
uniformly in the profile `(a, a')`. They are the close-encounter and tagged-particle bounds of `MotionClaim`
(the last conjunct of its repel/attract clause), converted by arithmetic into the `ε`-form. -/

@[expose] public section
namespace ThermalChaos
open MeasureTheory Set
open scoped ENNReal

/-- **Encounters for the moving profiles.** For every `ε > 0` there are `δ₀, η > 0` and `N₁`, independent of the profile
`(a, a')`, the equilibrium `ρ` and `N ≥ N₁`, such that the moving initial law gives probability at most `ε` to close
encounters at scale `δ/N` with `δ ≤ δ₀`, and to tagged-particle bad events with `b ≤ η N^{-1/2}`. -/
theorem moving_encounters (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ T : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hT : 0 < T) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ₀ η : ℝ, 0 < δ₀ ∧ 0 < η ∧ ∃ N₁ : ℕ, ∀ (a a' : ℝ → Pos), MotionProfile g a a' →
      ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₁ ≤ N → 2 ≤ N →
        (∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
            movingInitial g β ρ N a a' {Z | closeBad g s T (δ / N) Z} ≤ ENNReal.ofReal ε) ∧
        ∀ (i : Fin N) (b : ℝ), 0 < b → b ≤ η * (N : ℝ) ^ (-(1 / 2 : ℝ)) →
          movingInitial g β ρ N a a' {Z | taggedBad g s i T b Z} ≤ ENNReal.ofReal ε := by
  obtain ⟨C, α, hC, hα, N₀, hMC⟩ := moving_claim g hg β Cρ T hβ hCρ hT
  set κ : ℝ := ε / (4 * C) with hκdef
  have hκ : 0 < κ := by positivity
  set d : ℝ := min 1 (κ ^ (1 / α)) with hddef
  have hd : 0 < d := lt_min one_pos (Real.rpow_pos_of_pos hκ _)
  have hdκ : d ≤ κ ^ (1 / α) := min_le_right _ _
  have hd1 : d ≤ 1 := min_le_left _ _
  obtain ⟨NP, hNP⟩ := PathsProofs.eventual_pow_small 1 α κ one_pos hα hκ
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / d)
  refine ⟨d / 2, Real.sqrt κ, by positivity, Real.sqrt_pos.mpr hκ, max NP (M + 1), ?_⟩
  intro a a' ha ρ heq N hN1 hN2
  have hNP' : NP ≤ N := (le_max_left _ _).trans hN1
  have hM' : M + 1 ≤ N := (le_max_right _ _).trans hN1
  have hNpos : (0 : ℝ) < N := by positivity
  have hMN : (M : ℝ) < N := by exact_mod_cast (Nat.lt_of_lt_of_le (Nat.lt_succ_self M) hM')
  have hNd : 2 < (N : ℝ) * d := by
    have h1 : 2 / d < (N : ℝ) := lt_trans hM (by linarith)
    rwa [div_lt_iff₀ hd] at h1
  have hinv : (N : ℝ)⁻¹ ≤ d / 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hNpos]
    nlinarith
  have hpow : (N : ℝ) ^ (-α) * 1 ≤ κ := by
    have := hNP N hNP' hN2
    simpa using this
  have hkey := (hMC a a' ha).2.2 s ρ heq
  constructor
  · intro δ hδ hδ₀
    have hδ1 : δ ≤ 1 := by linarith
    have hb := hkey.2 N hN2 |>.1 δ hδ hδ1
    refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
    have hsum : δ + (N : ℝ)⁻¹ ≤ d := by linarith
    have hpos : 0 ≤ δ + (N : ℝ)⁻¹ := by positivity
    have hpowα : (δ + (N : ℝ)⁻¹) ^ α ≤ κ := by
      calc (δ + (N : ℝ)⁻¹) ^ α ≤ d ^ α := Real.rpow_le_rpow hpos hsum hα.le
        _ ≤ (κ ^ (1 / α)) ^ α := Real.rpow_le_rpow hd.le hdκ hα.le
        _ = κ := by rw [← Real.rpow_mul hκ.le, one_div_mul_cancel hα.ne', Real.rpow_one]
    have hCκ : C * κ = ε / 4 := by rw [hκdef]; field_simp
    nlinarith
  · intro i b hb hbη
    have hb' := (hkey.2 N hN2).2 i b hb
    refine hb'.trans (ENNReal.ofReal_le_ofReal ?_)
    set t : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ)) with htdef
    have ht0 : 0 ≤ t := Real.rpow_nonneg hNpos.le _
    have ht2 : t ^ 2 = (N : ℝ)⁻¹ := by
      rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      norm_num [Real.rpow_neg_one]
    have hb2 : b ^ 2 ≤ κ * (N : ℝ)⁻¹ := by
      have h1 : b ^ 2 ≤ (Real.sqrt κ * t) ^ 2 := pow_le_pow_left₀ hb.le hbη 2
      have h2 : (Real.sqrt κ * t) ^ 2 = κ * (N : ℝ)⁻¹ := by
        rw [mul_pow, Real.sq_sqrt hκ.le, ht2]
      linarith
    have hNb : (N : ℝ) * b ^ 2 ≤ κ := by
      have := mul_le_mul_of_nonneg_left hb2 hNpos.le
      rwa [← mul_assoc, mul_comm (N : ℝ) κ, mul_assoc, mul_inv_cancel₀ hNpos.ne', mul_one] at this
    have hCκ : C * (κ + κ) = ε / 2 := by rw [hκdef]; field_simp; ring
    have hbound : (N : ℝ) * b ^ 2 + (N : ℝ) ^ (-α) ≤ κ + κ := by
      have := hpow
      rw [mul_one] at this
      linarith
    nlinarith [hbound, hC]

end ThermalChaos
