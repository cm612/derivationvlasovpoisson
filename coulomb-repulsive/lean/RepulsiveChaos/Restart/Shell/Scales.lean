module
public import RepulsiveChaos.Restart.Shell.Base

@[expose] public section
namespace RepulsiveChaos
open CoulombCutoff MeasureTheory Set Filter

/-- (SC1) Order of the scales for `N ≥ N₀`. -/
theorem shell_scale_facts (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ late : Bool,
      spacingD N ≤ radiusR δ N ∧ radiusR δ N ≤ avgTau δ N ∧ coreRadius δ N ≤ radiusR δ N ∧
      avgTau δ N ≤ 1 ∧ (N:ℝ)^(-5:ℝ) ≤ coreRadius δ N ∧
      lagStart δ N late ≤ lagEnd δ N late ∧ radiusR δ N ≤ lagEnd δ N late ∧
      lagEnd δ N late ≤ avgTau δ N ∧ spacingD N ≤ lagEnd δ N late := by
  refine ⟨1, fun N hN late => ?_⟩
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hδ0 : 0 ≤ δ := hδ.le
  have e1 : spacingD N ≤ radiusR δ N := by
    unfold spacingD radiusR; exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have e2 : radiusR δ N ≤ avgTau δ N := by
    unfold radiusR avgTau; exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have e3 : coreRadius δ N ≤ radiusR δ N := by
    unfold coreRadius radiusR; exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have e4 : avgTau δ N ≤ 1 := by
    unfold avgTau; exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have e5 : (N:ℝ)^(-5:ℝ) ≤ coreRadius δ N := by
    unfold coreRadius; exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hR0 : 0 ≤ radiusR δ N := by unfold radiusR; positivity
  have hle : radiusR δ N ≤ lagEnd δ N late := by cases late <;> simp [lagEnd, e2]
  have hlag : lagEnd δ N late ≤ avgTau δ N := by cases late <;> simp [lagEnd, e2]
  have hs : lagStart δ N late ≤ lagEnd δ N late := by
    cases late <;> simp [lagStart, lagEnd, e2, hR0]
  exact ⟨e1, e2, e3, e4, e5, hs, hle, hlag, e1.trans hle⟩

/-- (SC2) For a valid shell, `ell = r/lagEnd ∈ [N^{-6}, 1]` and `lagEnd r² = m/N`. -/
theorem shell_ell_range (δ σ Csh : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (late : Bool) (sh : RestartShell), sh.Valid δ σ N Csh →
      (N:ℝ)^(-6:ℝ) ≤ shellEll δ N late sh.r ∧ shellEll δ N late sh.r ≤ 1 ∧
      shellMass δ N late sh.r/N = lagEnd δ N late*sh.r^2 := by
  obtain ⟨N₀, hN₀⟩ := shell_scale_facts δ hδ hδ'
  refine ⟨N₀ + 1, fun N hN late sh hV => ?_⟩
  have hN' : N₀ ≤ N := by omega
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  obtain ⟨-, -, -, hs4, -, -, hs7, hs8, -⟩ := hN₀ N hN' late
  obtain ⟨hr0, hrR, hr5, -⟩ := hV
  have hL0 : 0 < lagEnd δ N late := lt_of_lt_of_le hr0 (hrR.trans hs7)
  have hN0 : (N:ℝ) ≠ 0 := ne_of_gt (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · unfold shellEll
    rw [le_div_iff₀ hL0]
    calc (N:ℝ)^(-6:ℝ) * lagEnd δ N late ≤ (N:ℝ)^(-6:ℝ) :=
          mul_le_of_le_one_right (by positivity) (hs8.trans hs4)
      _ ≤ (N:ℝ)^(-5:ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ ≤ sh.r := hr5
  · unfold shellEll
    rw [div_le_one hL0]
    exact hrR.trans hs7
  · unfold shellMass
    field_simp

end RepulsiveChaos
