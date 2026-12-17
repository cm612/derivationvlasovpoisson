module

public import CoulombCutoff.Long.S5Paths.Defs

/-!
# rev3 §5.8: the numerology of Section 5 (node B.5.12, Q20/Q21)

All exponent inequalities that the proofs of §5 use are stated (and proved, they are linear
arithmetic) as explicit real inequalities in the exponents of `L = N^{1/42}`; the exponent of a
quantity `L^x` is `x`.  Notation: `Q = 21(1-β) = -log_L η`, `h = -log_L H`, `z_* = z`,
`θ = eTheta + h/2 - 3z/2`, `w = -log_L W`, `γ_1 = (eV + θ - h - 3 max(w,0))/2`.
Ranges: standard (`β ≤ 67/120`): `Q ∈ [9.275, 10.5]`, `h ∈ [0, 4.26]`, `z ∈ [0, 0.47]`;
extended (`67/120 < β ≤ 14/25`): `Q ∈ [9.24, 9.275)`, `h ∈ [0, 4.02]`, `z ∈ [0, 0.75]`
(rev3 L1580-1590, L1686-1750, L1942-1965, `h = 0 ∨ z = 0`: global scales have `h = 0`, local scales
`z_* ≤ ...`; the proofs below do not use it).

The paper's remaining numerology involving `ℳ`, `π` and `a` (`N π ≲ L^{-7}`, `L^{9.268-Q}
log² N = o(L^{-δ})`) is stated only where its exponents are printed; the rest is absorbed in the
`≼`-conventions.

Main declarations: `QExp_std`, `QExp_ext`, `theta_range_std`, `theta_range_ext`, `gamma1_ge_h`,
`gamma1_add_w_le`, `exponent_inequalities` (the conjunction).
-/

@[expose] public section

namespace CoulombCutoff

/-- `Q ∈ [9.275, 10.5]` for `1/2 ≤ β ≤ 67/120` (rev3 L1580). -/
theorem QExp_std {β : ℝ} (h1 : 1 / 2 ≤ β) (h2 : β ≤ 67 / 120) :
    9.275 ≤ QExp β ∧ QExp β ≤ 10.5 := by
  unfold QExp; constructor <;> linarith

/-- `Q ∈ [9.24, 9.275]` for `67/120 < β ≤ 14/25` (rev3 L1942). -/
theorem QExp_ext {β : ℝ} (h1 : 67 / 120 < β) (h2 : β ≤ 14 / 25) :
    9.24 ≤ QExp β ∧ QExp β ≤ 9.275 := by
  unfold QExp; constructor <;> linarith

/-- `θ ≤ 3.56` in the standard range, `θ ∈ [0.005, 3.14]` in the extended range. -/
theorem theta_range_std {h z : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 4.26) (z0 : 0 ≤ z) (z1 : z ≤ 0.47) :
    (stdRange.eTheta + h / 2 - 3 * z / 2) ≤ 3.56 := by
  simp only [stdRange]; linarith

/-- rev3 L1942-1965: `θ ∈ [0.005, 3.14]` in the extended range. -/
theorem theta_range_ext {h z : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 4.02) (z0 : 0 ≤ z) (z1 : z ≤ 0.75) :
    0.005 ≤ (extRange.eTheta + h / 2 - 3 * z / 2) ∧
      (extRange.eTheta + h / 2 - 3 * z / 2) ≤ 3.14 := by
  simp only [extRange]; constructor <;> linarith

/-- `γ_1 ≥ h` for `W ≥ V` (`w ≤ (eV + θ)/3 - h`), standard range (rev3 L1857). -/
theorem gamma1_ge_h {h z w : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 4.26) (z0 : 0 ≤ z) (z1 : z ≤ 0.47)
    (hw : w ≤ (stdRange.eV + (stdRange.eTheta + h / 2 - 3 * z / 2)) / 3 - h) :
    h ≤ (stdRange.eV + (stdRange.eTheta + h / 2 - 3 * z / 2) - h - 3 * max w 0) / 2 := by
  simp only [stdRange] at *
  rcases le_total w 0 with h2 | h2
  · rw [max_eq_right h2]; linarith
  · rw [max_eq_left h2]; linarith

/-- `γ_1 + w ≤ 7.81` (standard range; rev3 L1857-1860). -/
theorem gamma1_add_w_le {h z w : ℝ} (h0 : 0 ≤ h) (z0 : 0 ≤ z) :
    (stdRange.eV + (stdRange.eTheta + h / 2 - 3 * z / 2) - h - 3 * max w 0) / 2 + w ≤ 7.81 := by
  simp only [stdRange]
  rcases le_total w 0 with h2 | h2
  · rw [max_eq_right h2]; linarith
  · rw [max_eq_left h2]; linarith

/-- `2θ + w ≤ 8.07 + h/6 - 3.5 z` for `w ≤ (eV + θ)/3 - h` (standard range; rev3 L1862). -/
theorem two_theta_add_w {h z w : ℝ}
    (hw : w ≤ (stdRange.eV + (stdRange.eTheta + h / 2 - 3 * z / 2)) / 3 - h) :
    2 * (stdRange.eTheta + h / 2 - 3 * z / 2) + w ≤ 8.07 + h / 6 - 3.5 * z := by
  simp only [stdRange] at *; linarith

/-- The exponents of `N η³` : `42 - 3Q ≤ 14.175` (std) and `≤ 14.28` (ext). -/
theorem N_eta_cube {Q : ℝ} (hQ : 9.275 ≤ Q) : 42 - 3 * Q ≤ 14.175 := by linarith

/-- Extended range: `42 - 3Q ≤ 14.28`. -/
theorem N_eta_cube_ext {Q : ℝ} (hQ : 9.24 ≤ Q) : 42 - 3 * Q ≤ 14.28 := by linarith

/-- `L^δ η ≤ N^{-1/5} = L^{-8.4}` (rev3 L1700). -/
theorem delta_eta {Q : ℝ} (hQ : 9.24 ≤ Q) : deltaPath + (-Q) ≤ -8.4 := by
  unfold deltaPath; linarith

/-- `H b/ξ ≤ L^{-0.57}` (standard range; exponents `-h - 12.5 + Q + θ`). -/
theorem Hb_over_xi {Q h z : ℝ} (hQ : Q ≤ 10.5) (h0 : 0 ≤ h) (z0 : 0 ≤ z) :
    -h + stdRange.eb + Q + (stdRange.eTheta + h / 2 - 3 * z / 2) ≤ -0.57 := by
  simp only [stdRange]; linarith

/-- `N H³ η⁴ V³/ξ ≤ L^{-0.015}`: `42 - 4Q - eV - θ + Q + θ = 27.81 - 3Q`. -/
theorem NH3_eta4_V3 {Q : ℝ} (hQ : 9.275 ≤ Q) : 42 - 4 * Q - stdRange.eV + Q ≤ -0.015 := by
  simp only [stdRange]; linarith

/-- `N H³ min(U³,1) η³ ≤ L^{1.395 - 3 z_*}` (std range, `H min(U,1) = L^{-z-4.26}`). -/
theorem NH3_min_eta3 {Q z : ℝ} (hQ : 9.275 ≤ Q) :
    42 - 3 * (z + stdRange.zOff) - 3 * Q ≤ 1.395 - 3 * z := by
  simp only [stdRange]; linarith

/-- The `𝒫`-count exponent of the third-particle step:
`84 - 4·4.26 - 8Q + 5.72 + 4δ - 5.008 < 0` (rev3 L1888-1892). -/
theorem Pcount_exponent {Q : ℝ} (hQ : 9.275 ≤ Q) :
    84 - 4 * 4.26 - 8 * Q + 5.72 + 4 * deltaPath - 5.008 < 0 := by
  unfold deltaPath; linarith

/-- All exponent inequalities of §5 (B.5.12) in one statement for the standard range. -/
theorem exponent_inequalities {β : ℝ} (h1 : 1 / 2 ≤ β) (h2 : β ≤ 67 / 120) :
    9.275 ≤ QExp β ∧ QExp β ≤ 10.5 ∧ 42 - 3 * QExp β ≤ 14.175 ∧
      deltaPath + (-QExp β) ≤ -8.4 := by
  obtain ⟨a, b⟩ := QExp_std h1 h2
  exact ⟨a, b, N_eta_cube a, delta_eta (by linarith)⟩

end CoulombCutoff
