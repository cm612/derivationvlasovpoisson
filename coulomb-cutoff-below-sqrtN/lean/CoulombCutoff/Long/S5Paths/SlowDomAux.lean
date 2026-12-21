module

public import CoulombCutoff.Long.S5Paths.MultiplicityAux

@[expose] public section

namespace CoulombCutoff

/-- On restarting from the actual marks, the position error grows linearly from zero.
The factor of elapsed time is needed when comparing the actual and reference near tubes. -/
theorem slowDom_position_error {N : ℕ} (pd : PathData N) (Z₀ : Config N)
    (hΦ : IsParticleFlow pd.Kε pd.Φ)
    {ω : ℝ} {f : ℝ → Phase → ℝ} (hφ : IsVlasovCharacteristic ω f pd.φ)
    {B Cs Lip ts a s : ℝ} (hLip0 : 0 ≤ Lip)
    (hLip : ∀ t ∈ Set.Icc (-1 : ℝ) (pd.T + 1), ∀ u ∈ Set.Icc (-1 : ℝ) (pd.T + 1),
      ∀ z z' : Phase, ‖pd.φ t u z - pd.φ t u z'‖ ≤ Lip * ‖z - z'‖)
    (hcomp : ∀ t u r z, pd.φ t u (pd.φ u r z) = pd.φ t r z)
    (hstop : pd.BeforeStop B Cs ts Z₀) (hTs : ts ≤ pd.T)
    (ha : 0 ≤ a) (hs : s ∈ Set.Icc (0 : ℝ) (ts - a)) (j : Fin N) :
    ‖pd.errPos Z₀ a s j‖ ≤ (1 + 2 * Lip) * (Cs * etaScale pd.β N) * s := by
  let E := (1 + 2 * Lip) * (Cs * etaScale pd.β N)
  have he (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) (ts - a)) :
      phaseDist (pd.Φ (a + r) Z₀ j) (pd.φ (a + r) a (pd.Φ a Z₀ j)) ≤ E :=
    multAux_stab hLip hLip0 hcomp (fun t ht k => (hstop t ht).2 k) hTs ha
      (by linarith [hr.1]) (by linarith [hr.2]) j
  have he0 : pd.errPos Z₀ a 0 j = 0 := by
    simp [PathData.errPos, refPos, hφ.self]
  have h := multAux_errPos_lip pd hΦ hφ Z₀ a (ts - a) E j he s hs 0
    ⟨le_rfl, hs.1.trans hs.2⟩
  simpa only [he0, sub_zero, abs_of_nonneg hs.1] using h

/-- Two such errors control the enlargement of any actual contact tube in restarted marks. -/
theorem slowDom_reference_tube {N : ℕ} (pd : PathData N) (Z₀ : Config N) (j k : Fin N)
    {a s E r : ℝ}
    (hj : ‖pd.errPos Z₀ a s j‖ ≤ E * s) (hk : ‖pd.errPos Z₀ a s k‖ ≤ E * s)
    (hr : ‖(pd.Φ (a + s) Z₀ j).1 - (pd.Φ (a + s) Z₀ k).1‖ ≤ r) :
    ‖refPos pd.φ a s (pd.Φ a Z₀ j) - refPos pd.φ a s (pd.Φ a Z₀ k)‖ ≤
      r + 2 * E * s := by
  let X := (pd.Φ (a + s) Z₀ j).1 - (pd.Φ (a + s) Z₀ k).1
  let Y := refPos pd.φ a s (pd.Φ a Z₀ j) - refPos pd.φ a s (pd.Φ a Z₀ k)
  have hY : Y = X + (pd.errPos Z₀ a s k - pd.errPos Z₀ a s j) := by
    dsimp [X, Y, PathData.errPos]
    abel
  change ‖Y‖ ≤ _
  rw [hY]
  linarith only [norm_add_le X (pd.errPos Z₀ a s k - pd.errPos Z₀ a s j),
    norm_sub_le (pd.errPos Z₀ a s k) (pd.errPos Z₀ a s j), hj, hk, hr]

end CoulombCutoff
