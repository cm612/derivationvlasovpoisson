module

public import CoulombCutoff.Long.S5Paths.Defs

/-!
# rev3 §5.8: the numerology of Section 5 (node B.5.12, Q20/Q21)

All exponent inequalities that the proofs of §5 use are stated (and proved: they are linear
arithmetic) as explicit real inequalities in the exponents of `L = N^{1/42}`; the exponent of a
quantity `L^x` is `x`.  Notation: `Q = 21(1-β) = -log_L η`, `h = -log_L H`, `z = z_*`,
`u = log_L U`, `w = -log_L W`, `θ = eTheta + h/2 - 3z/2` (`PathRange.thetaE`),
`γ_1 = (eV + θ - h - 3 max(w,0))/2` (`PathRange.gammaE`), `δ = deltaPath`, `-log_L ε = 42 - 2Q`
(`N ε = η^{-2}`).  The scale relation `z_* = h - min(u, 0) - zOff` (definition of `z_*`) is the
hypothesis `h - min u 0 = z + zOff`.
Ranges (`StdExp`, `ExtExp`): standard (`β ≤ 67/120`): `Q ∈ [9.275, 10.5]`, `h ∈ [0, 4.26]`,
`z ∈ [0, 0.47]`; extended (`67/120 < β ≤ 14/25`): `Q ∈ [9.24, 9.275]`, `h ∈ [0, 4.02]`,
`z ∈ [0, 0.75]` (rev3 L1578-1584, L1704-1711, L1950-1960).  That every path scale has exponents
in these ranges (`z_* = 0` locally, `h = 0` globally, L1704-1707) is `scale_exponents`.

Contents, by place of use:
* `p ≤ L^{5.0052}` / `p ≤ L^{5.2082}` (L1583, L1952): `aExp_le_std`, `aExp_le_ext`.
* deduction of `eq:pathcount` (L1727-1750; L1962-1963): `b_over_eta`,
  `pathcount_theta_term_std/ext` (`L^{-1.465}`, `L^{-0.04}`), `pathcount_M_term_std/ext`
  (`L^{9.268-Q}`, `L^{-0.009}`), `theta_add_z_lt_std/ext` (`θ < 5.008 - z_*`, net absorbed).
* slow partners (L1754-1774): `S_lt_U_std/ext`, `slow_Npi_std/ext` (`Nπ ≲ L^{-7}`),
  `slow_pair_std/ext` (`N²Aπ/ℳ = o(1)`; `Pcount_exponent` is the printed bound).
* the kernel `B` (L1776-1802): `NH3_eta4_V3(_ext)`, `Hb_over_xi(_ext)`,
  `kernel_sup_std/ext` (`‖B‖_∞ ≤ L^{-δ} ξ`).
* third particles (L1806-1918; L1957-2015): `gamma1_ge_h(_ext)`, `gamma1_add_w_le(_ext)`
  (`7.81`, `7.72`), `pathK_std/ext` (`eq:pathK`, `L^{-0.015}`, `L^{-0.03}`), `KW_exponent_std/ext`
  and `l_add_Hxi_le_KW` (`l + Hξ ≲ KW`, the hypothesis of the first estimate, L1849),
  `F_second_exponent`, `F_term_std/ext` (`L^{9.24-Q-3h/4-2.25z_*}`), `two_theta_add_w(_ext)`,
  `NH3_min_eta3`, `n_over_P_std/ext` (`𝒫/n ≤ L^{0.005+z_*}`, `n log N = o(𝒫)`),
  `third_particle_cost_std` (the combined `L^{-0.025}`), `third_particle_cost_ext` (`L^{-0.38}`),
  `ext_other_term` (`L^{1.10-h/2-z_*/2}`, `O(L^{-0.40})` for `h ≥ 3`), `ext_trivial_mult`,
  `near_labels_exponent`, `near_cost_ext` (`L^{-0.19} ξ`), `joint_term_ext` (`L^{-0.04-h}`,
  `L^{2.29-z_*}`), `ext_final` (`L^{-0.09}`).
* far field (L1914) and mid speeds (L1662-1669): `far_field_xi_std/ext`,
  `low_mid_exponent_std/ext`, `N_eta_cube(_ext)`, `delta_eta`.

Differs from the paper: the "`o(1)`" in `w = 4.02 + z_* - h + o(1)` (L2011) is the hypothesis
`4 + z - h ≤ w` (any loss below `0.02` in `w` is allowed); `θ`, `γ_1` are written with
`thetaE`, `gammaE` (definitionally the `PathRange` quantities, `theta_eq`, `gamma1_eq`).

Main declarations: `StdExp`, `ExtExp`, `PathRange.thetaE`, `PathRange.gammaE`,
`scale_exponents`, `etaScale_eq`, `l_add_Hxi_le_KW`, and the exponent lemmas listed above.
-/

@[expose] public section

namespace CoulombCutoff

namespace PathRange

/-- `θ` as a function of the exponents `h, z_*`: `θ = eTheta + h/2 - 3 z_*/2` (rev3 L1709, L1954). -/
noncomputable def thetaE (r : PathRange) (h z : ℝ) : ℝ := r.eTheta + h / 2 - 3 * z / 2

/-- `γ_1 = (eV + θ - h - 3 max(w, 0))/2` as a function of the exponents (rev3 L1820,
L1957-1958). -/
noncomputable def gammaE (r : PathRange) (h z w : ℝ) : ℝ :=
  (r.eV + r.thetaE h z - h - 3 * max w 0) / 2

/-- `θ` of a scale is `thetaE` of its exponents. -/
theorem theta_eq (r : PathRange) (N : ℕ) (H U : ℝ) :
    r.theta N H U = r.thetaE (hExpo N H) (r.zStar N H U) := rfl

/-- `γ_1` of a scale is `gammaE` of its exponents. -/
theorem gamma1_eq (r : PathRange) (N : ℕ) (H U w : ℝ) :
    r.gamma1 N H U w = r.gammaE (hExpo N H) (r.zStar N H U) w := rfl

end PathRange

/-- The exponent ranges of the standard range (rev3 L1579, L1705): `Q ∈ [9.275, 10.5]`,
`h ∈ [0, 4.26]`, `z_* ∈ [0, 0.47]`. -/
def StdExp (Q h z : ℝ) : Prop :=
  9.275 ≤ Q ∧ Q ≤ 10.5 ∧ 0 ≤ h ∧ h ≤ 4.26 ∧ 0 ≤ z ∧ z ≤ 0.47

/-- The exponent ranges of the extended range (rev3 L1952-1959): `Q ∈ [9.24, 9.275]`,
`h ∈ [0, 4.02]`, `z_* ∈ [0, 0.75]`. -/
def ExtExp (Q h z : ℝ) : Prop :=
  9.24 ≤ Q ∧ Q ≤ 9.275 ∧ 0 ≤ h ∧ h ≤ 4.02 ∧ 0 ≤ z ∧ z ≤ 0.75

/-! ### The basic ranges -/

/-- `Q ∈ [9.275, 10.5]` for `1/2 ≤ β ≤ 67/120` (rev3 L1579). -/
theorem QExp_std {β : ℝ} (h1 : 1 / 2 ≤ β) (h2 : β ≤ 67 / 120) :
    9.275 ≤ QExp β ∧ QExp β ≤ 10.5 := by
  unfold QExp; constructor <;> linarith

/-- `Q ∈ [9.24, 9.275]` for `67/120 < β ≤ 14/25` (rev3 L1952). -/
theorem QExp_ext {β : ℝ} (h1 : 67 / 120 < β) (h2 : β ≤ 14 / 25) :
    9.24 ≤ QExp β ∧ QExp β ≤ 9.275 := by
  unfold QExp; constructor <;> linarith

/-- `p ≤ L^{5.0052}` in the standard range (rev3 L1583): `a = a_0 + 10κ ≤ 5.0052`. -/
theorem aExp_le_std {β κ : ℝ} (h2 : β ≤ 67 / 120) (hκ : κ < 1 / 100000) : aExp β κ ≤ 5.0052 := by
  unfold aExp aZero aStar yExp
  have : max ((42 + 4 * (42 * β - 21)) / 11) ((29 * (42 * β - 21) - 21) / 10) ≤ 5.005 :=
    max_le (by linarith) (by linarith)
  linarith

/-- `p ≤ L^{5.2082}` in the extended range (rev3 L1952): `a = a_0 + 10κ ≤ 5.2082`. -/
theorem aExp_le_ext {β κ : ℝ} (h2 : β ≤ 14 / 25) (hκ : κ < 1 / 100000) : aExp β κ ≤ 5.2082 := by
  unfold aExp aZero aStar yExp
  have : max ((42 + 4 * (42 * β - 21)) / 11) ((29 * (42 * β - 21) - 21) / 10) ≤ 5.208 :=
    max_le (by linarith) (by linarith)
  linarith

/-- `θ ≤ 3.56` in the standard range (rev3 L1734). -/
theorem theta_range_std {h z : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 4.26) (z0 : 0 ≤ z) (z1 : z ≤ 0.47) :
    (stdRange.eTheta + h / 2 - 3 * z / 2) ≤ 3.56 := by
  simp only [stdRange]; linarith

/-- rev3 L1959-1960: `θ ∈ [0.005, 3.14]` in the extended range. -/
theorem theta_range_ext {h z : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 4.02) (z0 : 0 ≤ z) (z1 : z ≤ 0.75) :
    0.005 ≤ (extRange.eTheta + h / 2 - 3 * z / 2) ∧
      (extRange.eTheta + h / 2 - 3 * z / 2) ≤ 3.14 := by
  simp only [extRange]; constructor <;> linarith

/-- The exponents of `N η³` : `42 - 3Q ≤ 14.175` (std, rev3 L1669). -/
theorem N_eta_cube {Q : ℝ} (hQ : 9.275 ≤ Q) : 42 - 3 * Q ≤ 14.175 := by linarith

/-- Extended range: `42 - 3Q ≤ 14.28` (rev3 L1959). -/
theorem N_eta_cube_ext {Q : ℝ} (hQ : 9.24 ≤ Q) : 42 - 3 * Q ≤ 14.28 := by linarith

/-- `L^δ η ≤ N^{-1/5} = L^{-8.4}` (rev3 L1656-1658). -/
theorem delta_eta {Q : ℝ} (hQ : 9.24 ≤ Q) : deltaPath + (-Q) ≤ -8.4 := by
  unfold deltaPath; linarith

/-- Mid speeds (rev3 L1662-1669): `N η³ L^{-3·4.73} ≤ L^{-0.015}`. -/
theorem low_mid_exponent_std {Q : ℝ} (hQ : 9.275 ≤ Q) : 42 - 3 * Q - 3 * stdRange.eSlow ≤ -0.015 := by
  simp only [stdRange]; linarith

/-- Mid speeds, extended range (rev3 L1957-1959): `N η³ L^{-3·4.77} ≤ L^{-0.03}`. -/
theorem low_mid_exponent_ext {Q : ℝ} (hQ : 9.24 ≤ Q) : 42 - 3 * Q - 3 * extRange.eSlow ≤ -0.03 := by
  simp only [extRange]; linarith

/-! ### Deduction of `eq:pathcount` (rev3 L1727-1750, L1962-1963) -/

/-- `b/η ≤ L^{-2}` (rev3 L1739-1742; `Q ≤ 10.5` covers both ranges). -/
theorem b_over_eta {Q : ℝ} (hQ : Q ≤ 10.5) : stdRange.eb + Q ≤ -2 ∧ extRange.eb + Q ≤ -2 := by
  simp only [stdRange, extRange]; constructor <;> linarith

/-- The term `N η³ H² min(U³,1) L^{-2θ}` of rev3 L1739-1742 is `≤ L^{-1.465}` (standard range). -/
theorem pathcount_theta_term_std {Q h z u : ℝ} (hQ : 9.275 ≤ Q)
    (hm : h - min u 0 = z + stdRange.zOff) :
    42 - 3 * Q - 2 * h + 3 * min u 0 - 2 * stdRange.thetaE h z ≤ -1.465 := by
  simp only [PathRange.thetaE, stdRange] at *; linarith

/-- The term with `L^{-2θ}` is `≤ L^{-0.04}` in the extended range (rev3 L1962-1963). -/
theorem pathcount_theta_term_ext {Q h z u : ℝ} (hQ : 9.24 ≤ Q)
    (hm : h - min u 0 = z + extRange.zOff) :
    42 - 3 * Q - 2 * h + 3 * min u 0 - 2 * extRange.thetaE h z ≤ -0.04 := by
  simp only [PathRange.thetaE, extRange] at *; linarith

/-- `ℳ η/(UH) = L^{9.268 - Q}` and `9.268 - Q ≤ -0.007 < -δ` (standard range, rev3 L1739-1745):
the exponent of `ℳ η /(U H)` is `eP - z + max(u,0) - Q - u + h`. -/
theorem pathcount_M_term_std {Q h z u : ℝ} (hQ : 9.275 ≤ Q)
    (hm : h - min u 0 = z + stdRange.zOff) :
    stdRange.eP - z + max u 0 - Q - u + h ≤ -0.007 ∧ -0.007 < -deltaPath := by
  simp only [stdRange, deltaPath] at *
  refine ⟨?_, by norm_num⟩
  rcases le_total u 0 with hu | hu
  · rw [min_eq_left hu] at hm; rw [max_eq_right hu]; linarith
  · rw [min_eq_right hu] at hm; rw [max_eq_left hu]; linarith

/-- `ℳ η/(UH) ≤ L^{-0.009}` in the extended range (rev3 L1962). -/
theorem pathcount_M_term_ext {Q h z u : ℝ} (hQ : 9.24 ≤ Q)
    (hm : h - min u 0 = z + extRange.zOff) :
    extRange.eP - z + max u 0 - Q - u + h ≤ -0.009 ∧ -0.009 < -deltaPath := by
  simp only [extRange, deltaPath] at *
  refine ⟨?_, by norm_num⟩
  rcases le_total u 0 with hu | hu
  · rw [min_eq_left hu] at hm; rw [max_eq_right hu]; linarith
  · rw [min_eq_right hu] at hm; rw [max_eq_left hu]; linarith

/-- The net of size `exp(O(L^θ log N))` is absorbed: `θ < 5.008 - z_*` (rev3 L1749-1750;
standard range). -/
theorem theta_add_z_lt_std {Q h z : ℝ} (hs : StdExp Q h z) :
    stdRange.thetaE h z < stdRange.eP - z := by
  obtain ⟨-, -, h0, h1, z0, z1⟩ := hs
  simp only [PathRange.thetaE, stdRange]; linarith

/-- `θ < 5.211 - z_*` in the extended range (rev3 L1749-1750 with the constants of L1952). -/
theorem theta_add_z_lt_ext {Q h z : ℝ} (hs : ExtExp Q h z) :
    extRange.thetaE h z < extRange.eP - z := by
  obtain ⟨-, -, h0, h1, z0, z1⟩ := hs
  simp only [PathRange.thetaE, extRange]; linarith

/-! ### Slow partners and the kernel `B` (rev3 L1754-1802) -/

/-- `S ≪ U`: `-Q + θ + δ < -4.73` (rev3 L1763; standard range). -/
theorem S_lt_U_std {Q h z : ℝ} (hs : StdExp Q h z) :
    -Q + stdRange.thetaE h z + deltaPath < -stdRange.eSlow := by
  obtain ⟨q0, -, h0, h1, z0, z1⟩ := hs
  simp only [PathRange.thetaE, stdRange, deltaPath]; linarith

/-- `S ≪ U` in the extended range. -/
theorem S_lt_U_ext {Q h z : ℝ} (hs : ExtExp Q h z) :
    -Q + extRange.thetaE h z + deltaPath < -extRange.eSlow := by
  obtain ⟨q0, -, h0, h1, z0, z1⟩ := hs
  simp only [PathRange.thetaE, extRange, deltaPath]; linarith

/-- `N π ≲ L^{-7}`, `π = C H³ S⁴ η²`, `S = η L^{θ+δ}` (rev3 L1772; standard range). -/
theorem slow_Npi_std {Q h z : ℝ} (hs : StdExp Q h z) :
    42 - 3 * h - 2 * Q + 4 * (-Q + stdRange.thetaE h z + deltaPath) ≤ -7 := by
  obtain ⟨q0, -, h0, h1, z0, z1⟩ := hs
  simp only [PathRange.thetaE, stdRange, deltaPath]; linarith

/-- `N π ≲ L^{-7}` in the extended range. -/
theorem slow_Npi_ext {Q h z : ℝ} (hs : ExtExp Q h z) :
    42 - 3 * h - 2 * Q + 4 * (-Q + extRange.thetaE h z + deltaPath) ≤ -7 := by
  obtain ⟨q0, -, h0, h1, z0, z1⟩ := hs
  simp only [PathRange.thetaE, extRange, deltaPath]; linarith

/-- The `𝒫`-count exponent of the slow partners as printed:
`84 - 4·4.26 - 8Q + 5.72 + 4δ - 5.008 < 0` (rev3 L1772-1774). -/
theorem Pcount_exponent {Q : ℝ} (hQ : 9.275 ≤ Q) :
    84 - 4 * 4.26 - 8 * Q + 5.72 + 4 * deltaPath - 5.008 < 0 := by
  unfold deltaPath; linarith

/-- `N² A π/ℳ = o(1)` with `A = C H³ U min(U³,1) η²` (rev3 L1766-1774; standard range): the
exponent of `N² A π /ℳ` is negative (it is at most the printed one, `Pcount_exponent`). -/
theorem slow_pair_std {Q h z u : ℝ} (hs : StdExp Q h z) (hm : h - min u 0 = z + stdRange.zOff) :
    84 + (-3 * h + u + 3 * min u 0 - 2 * Q) +
        (-3 * h - 2 * Q + 4 * (-Q + stdRange.thetaE h z + deltaPath)) -
        (stdRange.eP - z + max u 0) ≤ 84 - 4 * 4.26 - 8 * Q + 5.72 + 4 * deltaPath - 5.008 := by
  obtain ⟨q0, -, h0, h1, z0, z1⟩ := hs
  simp only [PathRange.thetaE, stdRange, deltaPath] at *
  rcases le_total u 0 with hu | hu
  · rw [min_eq_left hu] at *; rw [max_eq_right hu]; linarith
  · rw [min_eq_right hu] at *; rw [max_eq_left hu]; linarith

/-- `N² A π/ℳ = o(1)` in the extended range (rev3 L1766-1774 with the constants of L1952). -/
theorem slow_pair_ext {Q h z u : ℝ} (hs : ExtExp Q h z) (hm : h - min u 0 = z + extRange.zOff) :
    84 + (-3 * h + u + 3 * min u 0 - 2 * Q) +
        (-3 * h - 2 * Q + 4 * (-Q + extRange.thetaE h z + deltaPath)) -
        (extRange.eP - z + max u 0) < -6 := by
  obtain ⟨q0, -, h0, h1, z0, z1⟩ := hs
  simp only [PathRange.thetaE, extRange, deltaPath] at *
  rcases le_total u 0 with hu | hu
  · rw [min_eq_left hu] at *; rw [max_eq_right hu]; linarith
  · rw [min_eq_right hu] at *; rw [max_eq_left hu]; linarith

/-- `N H³ η⁴ V³/ξ ≤ L^{-0.015}`: `42 - 4Q - eV - θ + Q + θ = 27.81 - 3Q` (rev3 L1776-1777). -/
theorem NH3_eta4_V3 {Q : ℝ} (hQ : 9.275 ≤ Q) : 42 - 4 * Q - stdRange.eV + Q ≤ -0.015 := by
  simp only [stdRange]; linarith

/-- `N H³ η⁴ V³/ξ ≤ L^{-0.03}` in the extended range (`V` with `14.31`, rev3 L1957-1958). -/
theorem NH3_eta4_V3_ext {Q : ℝ} (hQ : 9.24 ≤ Q) : 42 - 4 * Q - extRange.eV + Q ≤ -0.03 := by
  simp only [extRange]; linarith

/-- `H b/ξ ≤ L^{-0.57}` (standard range; exponents `-h - 12.5 + Q + θ`, rev3 L1799, L1907). -/
theorem Hb_over_xi {Q h z : ℝ} (hQ : Q ≤ 10.5) (h0 : 0 ≤ h) (z0 : 0 ≤ z) :
    -h + stdRange.eb + Q + (stdRange.eTheta + h / 2 - 3 * z / 2) ≤ -0.57 := by
  simp only [stdRange]; linarith

/-- `H b/ξ ≤ L^{-2.09}` in the extended range. -/
theorem Hb_over_xi_ext {Q h z : ℝ} (hQ : Q ≤ 9.275) (h0 : 0 ≤ h) (z0 : 0 ≤ z) :
    -h + extRange.eb + Q + extRange.thetaE h z ≤ -2.09 := by
  simp only [PathRange.thetaE, extRange]; linarith

/-- `‖B‖_∞ ≤ L^{-δ} ξ` (rev3 L1794-1800; standard range): `(N H η²)⁻¹ ≤ L^{-δ} ξ`, and
`η²/S = L^{-δ} ξ` exactly. -/
theorem kernel_sup_std {Q h z : ℝ} (hs : StdExp Q h z) :
    -(42 - h - 2 * Q) ≤ -deltaPath + (-Q - stdRange.thetaE h z) ∧
      -2 * Q - (-Q + stdRange.thetaE h z + deltaPath) = -deltaPath + (-Q - stdRange.thetaE h z) := by
  obtain ⟨q0, q1, h0, h1, z0, z1⟩ := hs
  simp only [PathRange.thetaE, stdRange, deltaPath]
  constructor
  · linarith
  · ring

/-- `‖B‖_∞ ≤ L^{-δ} ξ` in the extended range. -/
theorem kernel_sup_ext {Q h z : ℝ} (hs : ExtExp Q h z) :
    -(42 - h - 2 * Q) ≤ -deltaPath + (-Q - extRange.thetaE h z) ∧
      -2 * Q - (-Q + extRange.thetaE h z + deltaPath) = -deltaPath + (-Q - extRange.thetaE h z) := by
  obtain ⟨q0, q1, h0, h1, z0, z1⟩ := hs
  simp only [PathRange.thetaE, extRange, deltaPath]
  constructor
  · linarith
  · ring

/-! ### Third particles (rev3 L1806-1918) -/

/-- `γ_1 ≥ h` for `W ≥ V` (`w ≤ (eV + θ)/3 - h`), standard range (rev3 L1824). -/
theorem gamma1_ge_h {h z w : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 4.26) (z0 : 0 ≤ z) (z1 : z ≤ 0.47)
    (hw : w ≤ (stdRange.eV + (stdRange.eTheta + h / 2 - 3 * z / 2)) / 3 - h) :
    h ≤ (stdRange.eV + (stdRange.eTheta + h / 2 - 3 * z / 2) - h - 3 * max w 0) / 2 := by
  simp only [stdRange] at *
  rcases le_total w 0 with h2 | h2
  · rw [max_eq_right h2]; linarith
  · rw [max_eq_left h2]; linarith

/-- `γ_1 ≥ h` for `W ≥ V`, extended range (rev3 L1957-1958). -/
theorem gamma1_ge_h_ext {h z w : ℝ} (h1 : h ≤ 4.02) (z1 : z ≤ 0.75)
    (hw : w ≤ (extRange.eV + extRange.thetaE h z) / 3 - h) :
    h ≤ extRange.gammaE h z w := by
  simp only [PathRange.gammaE, PathRange.thetaE, extRange] at *
  rcases le_total w 0 with h2 | h2
  · rw [max_eq_right h2]; linarith
  · rw [max_eq_left h2]; linarith

/-- `γ_1 + w ≤ 7.81` (standard range; rev3 L1824). -/
theorem gamma1_add_w_le {h z w : ℝ} (h0 : 0 ≤ h) (z0 : 0 ≤ z) :
    (stdRange.eV + (stdRange.eTheta + h / 2 - 3 * z / 2) - h - 3 * max w 0) / 2 + w ≤ 7.81 := by
  simp only [stdRange]
  rcases le_total w 0 with h2 | h2
  · rw [max_eq_right h2]; linarith
  · rw [max_eq_left h2]; linarith

/-- `γ_1 + w ≤ 7.72` (extended range; rev3 L1960). -/
theorem gamma1_add_w_le_ext {h z w : ℝ} (h0 : 0 ≤ h) (z0 : 0 ≤ z) :
    extRange.gammaE h z w + w ≤ 7.72 := by
  simp only [PathRange.gammaE, PathRange.thetaE, extRange]
  rcases le_total w 0 with h2 | h2
  · rw [max_eq_right h2]; linarith
  · rw [max_eq_left h2]; linarith

/-- `eq:pathK`: `H min(W³,1)(Kη)²/(εξ) ≤ L^{-0.015}` (rev3 L1825-1827; standard range); the
exponent is `-h - 3max(w,0) - 2(γ_1 + Q) + (42 - 2Q) + Q + θ = 27.81 - 3Q`. -/
theorem pathK_std {Q h z w : ℝ} (hQ : 9.275 ≤ Q) :
    -h - 3 * max w 0 - 2 * (stdRange.gammaE h z w + Q) + (42 - 2 * Q) + Q + stdRange.thetaE h z ≤
      -0.015 := by
  simp only [PathRange.gammaE, PathRange.thetaE, stdRange]; linarith

/-- `eq:pathK` in the extended range: the gain is `L^{-0.03}` (rev3 L1963). -/
theorem pathK_ext {Q h z w : ℝ} (hQ : 9.24 ≤ Q) :
    -h - 3 * max w 0 - 2 * (extRange.gammaE h z w + Q) + (42 - 2 * Q) + Q + extRange.thetaE h z ≤
      -0.03 := by
  simp only [PathRange.gammaE, PathRange.thetaE, extRange]; linarith

/-- `l + Hξ ≲ KW` (rev3 L1849), exponent form, standard range: `K W = L^{-(γ_1 + w)}` dominates
`b = L^{-12.5}` and `Hξ = L^{-(h + Q + θ)}`. -/
theorem KW_exponent_std {Q h z w : ℝ} (hs : StdExp Q h z) :
    stdRange.gammaE h z w + w ≤ -stdRange.eb ∧
      stdRange.gammaE h z w + w ≤ h + Q + stdRange.thetaE h z := by
  obtain ⟨q0, q1, h0, h1, z0, z1⟩ := hs
  simp only [PathRange.gammaE, PathRange.thetaE, stdRange]
  rcases le_total w 0 with h2 | h2
  · rw [max_eq_right h2]; constructor <;> linarith
  · rw [max_eq_left h2]; constructor <;> linarith

/-- `l + Hξ ≲ KW`, exponent form, extended range. -/
theorem KW_exponent_ext {Q h z w : ℝ} (hs : ExtExp Q h z) :
    extRange.gammaE h z w + w ≤ -extRange.eb ∧
      extRange.gammaE h z w + w ≤ h + Q + extRange.thetaE h z := by
  obtain ⟨q0, q1, h0, h1, z0, z1⟩ := hs
  simp only [PathRange.gammaE, PathRange.thetaE, extRange]
  rcases le_total w 0 with h2 | h2
  · rw [max_eq_right h2]; constructor <;> linarith
  · rw [max_eq_left h2]; constructor <;> linarith

/-- Expanding `F = 1 + Kη/(Hξ)` (rev3 L1901-1905): `(Kη/(Hξ)) L^{θ-Q+γ_1-h+w} = L^{2θ-Q+w}`. -/
theorem F_second_exponent (Q h θ γ w : ℝ) :
    (-γ - Q - (-h - Q - θ)) + (θ - Q + γ - h + w) = 2 * θ - Q + w := by ring

/-- The first term of the `F`-cost: `θ - Q + γ_1 - h + w ≤ 9.24 - Q - 3h/4 - 2.25 z_*`
(rev3 L1901-1904; standard range). -/
theorem F_term_std {Q h z w : ℝ} :
    stdRange.thetaE h z - Q + stdRange.gammaE h z w - h + w ≤ 9.24 - Q - 3 * h / 4 - 2.25 * z := by
  simp only [PathRange.gammaE, PathRange.thetaE, stdRange]
  rcases le_total w 0 with h2 | h2
  · rw [max_eq_right h2]; linarith
  · rw [max_eq_left h2]; linarith

/-- The first term of the `F`-cost in the extended range: `≤ 8.85 - Q - 3h/4 - 2.25 z_*`. -/
theorem F_term_ext {Q h z w : ℝ} :
    extRange.thetaE h z - Q + extRange.gammaE h z w - h + w ≤ 8.85 - Q - 3 * h / 4 - 2.25 * z := by
  simp only [PathRange.gammaE, PathRange.thetaE, extRange]
  rcases le_total w 0 with h2 | h2
  · rw [max_eq_right h2]; linarith
  · rw [max_eq_left h2]; linarith

/-- `2θ + w ≤ 8.07 + h/6 - 3.5 z` for `w ≤ (eV + θ)/3 - h` (standard range; rev3 L1904). -/
theorem two_theta_add_w {h z w : ℝ}
    (hw : w ≤ (stdRange.eV + (stdRange.eTheta + h / 2 - 3 * z / 2)) / 3 - h) :
    2 * (stdRange.eTheta + h / 2 - 3 * z / 2) + w ≤ 8.07 + h / 6 - 3.5 * z := by
  simp only [stdRange] at *; linarith

/-- `2θ + w ≤ 7.41 + h/6 - 3.5 z` for `W ≥ V` in the extended range. -/
theorem two_theta_add_w_ext {h z w : ℝ} (hw : w ≤ (extRange.eV + extRange.thetaE h z) / 3 - h) :
    2 * extRange.thetaE h z + w ≤ 7.41 + h / 6 - 3.5 * z := by
  simp only [PathRange.thetaE, extRange] at *; linarith

/-- `N H³ min(U³,1) η³ ≤ L^{1.395 - 3 z_*}` (std range, `H min(U,1) = L^{-z-4.26}`, rev3 L1908). -/
theorem NH3_min_eta3 {Q z : ℝ} (hQ : 9.275 ≤ Q) :
    42 - 3 * (z + stdRange.zOff) - 3 * Q ≤ 1.395 - 3 * z := by
  simp only [stdRange]; linarith

/-- `𝒫/n ≤ L^{0.005 + z_*}` and `n log N = o(𝒫)` (rev3 L1881-1882, L1893; standard range):
`eP - (eN - z) = 0.005 + z` and `(eN - z) - eP ≤ -0.005`. -/
theorem n_over_P_std {z : ℝ} (z0 : 0 ≤ z) :
    stdRange.eP - (stdRange.eN - z) = 0.005 + z ∧ stdRange.eN - z - stdRange.eP ≤ -0.005 := by
  simp only [stdRange]; constructor <;> [ring_nf; linarith]

/-- `𝒫/n ≤ L^{0.005 + z_*}` and `n log N = o(𝒫)` in the extended range. -/
theorem n_over_P_ext {z : ℝ} (z0 : 0 ≤ z) :
    extRange.eP - (extRange.eN - z) = 0.005 + z ∧ extRange.eN - z - extRange.eP ≤ -0.005 := by
  simp only [extRange]; constructor <;> [ring_nf; linarith]

/-- **The combined `L^{-0.025}`** of the conclusion (rev3 L1892-1908; standard range, `W ≥ V`):
after division by `n N l W ξ` the four terms of
`C L^{0.01+z}(F L^{θ-Q+γ_1-h+w} + Hb/ξ + N H³ min(U³,1) η³ L^{-θ})` (with `F` expanded) are
each `≤ L^{-0.025}`. -/
theorem third_particle_cost_std {Q h z w : ℝ} (hs : StdExp Q h z)
    (hw : w ≤ (stdRange.eV + stdRange.thetaE h z) / 3 - h) :
    0.01 + z + (stdRange.thetaE h z - Q + stdRange.gammaE h z w - h + w) ≤ -0.025 ∧
      0.01 + z + (2 * stdRange.thetaE h z - Q + w) ≤ -0.025 ∧
      0.01 + z + (-h + stdRange.eb + Q + stdRange.thetaE h z) ≤ -0.025 ∧
      0.01 + z + (42 - 3 * (z + stdRange.zOff) - 3 * Q - stdRange.thetaE h z) ≤ -0.025 := by
  obtain ⟨q0, q1, h0, h1, z0, z1⟩ := hs
  have hF := F_term_std (Q := Q) (h := h) (z := z) (w := w)
  simp only [PathRange.gammaE, PathRange.thetaE, stdRange] at *
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **The `F`-cost in the extended range** (rev3 L1964-1968): `≲ L^{-0.38}`. -/
theorem third_particle_cost_ext {Q h z w : ℝ} (hs : ExtExp Q h z)
    (hw : w ≤ (extRange.eV + extRange.thetaE h z) / 3 - h) :
    0.01 + z + (extRange.thetaE h z - Q + extRange.gammaE h z w - h + w) ≤ -0.38 ∧
      0.01 + z + (2 * extRange.thetaE h z - Q + w) ≤ -0.38 := by
  obtain ⟨q0, q1, h0, h1, z0, z1⟩ := hs
  have hF := F_term_ext (Q := Q) (h := h) (z := z) (w := w)
  simp only [PathRange.gammaE, PathRange.thetaE, extRange] at *
  refine ⟨by linarith, by linarith⟩

/-- **The other term for `h ≥ 3`** (rev3 L1969-1971; extended range): after division,
`N H³ min(U³,1) η³ L^{-θ}` costs `L^{0.01+z}·L^{...} ≤ L^{1.10-h/2-z/2} ≤ L^{-0.40}`, and
`L^{0.01+z} Hb/ξ ≤ L^{-0.40}`. -/
theorem ext_other_term {Q h z : ℝ} (hs : ExtExp Q h z) (h3 : 3 ≤ h) :
    0.01 + z + (42 - 3 * (z + extRange.zOff) - 3 * Q - extRange.thetaE h z) ≤ 1.10 - h / 2 - z / 2 ∧
      1.10 - h / 2 - z / 2 ≤ -0.40 ∧
      0.01 + z + (-h + extRange.eb + Q + extRange.thetaE h z) ≤ -0.40 := by
  obtain ⟨q0, q1, h0, h1, z0, z1⟩ := hs
  simp only [PathRange.thetaE, extRange]
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **Trivial multiplicity** for `h < 3`, `l ≥ Hξ` (rev3 L1973-1974; extended range): the gain
`ε/l ≤ ε/(Hξ) = L^{-42+3Q+h+θ} ≤ L^{-14.175+h+θ}`, and it absorbs `n = ⌈L^{5.206-z_*}⌉`. -/
theorem ext_trivial_mult {Q h z : ℝ} (hs : ExtExp Q h z) (h3 : h < 3) :
    -(42 - 2 * Q) - (-h - Q - extRange.thetaE h z) ≤ -14.175 + h + extRange.thetaE h z ∧
      (extRange.eN - z) + (-14.175 + h + extRange.thetaE h z) < -3.3 := by
  obtain ⟨q0, q1, h0, h1, z0, z1⟩ := hs
  simp only [PathRange.thetaE, extRange]
  refine ⟨by linarith, by linarith⟩

/-- The count of nearby labels: `N L^{-6·6.35} = L^{3.9}` (rev3 L1976-1978). -/
theorem near_labels_exponent : (42 : ℝ) - 6 * 6.35 = 3.9 := by norm_num

/-- **Cost of the nearby labels** (rev3 L1978-1980; extended range): `C L^{3.9} η²/U ≲ L^{-0.19} ξ`,
i.e. `3.9 - 2Q - u ≤ -0.19 - Q - θ`, using `u ≥ min(u,0) = h - z_* - 4.02`. -/
theorem near_cost_ext {Q h z u : ℝ} (hs : ExtExp Q h z) (hm : h - min u 0 = z + extRange.zOff) :
    3.9 - 2 * Q - u ≤ -0.19 - Q - extRange.thetaE h z := by
  obtain ⟨q0, q1, h0, h1, z0, z1⟩ := hs
  have hu : min u 0 ≤ u := min_le_left u 0
  simp only [PathRange.thetaE, extRange] at *
  linarith

/-- **`N` times the joint probability** (rev3 L2006-2010; extended range, `h < 3`): with
`ρ = Hη`, `ρ' = Hξ`, `N ρ (ρ')² U³ ≤ L^{-0.04-h}`, and `N ρ (ρ')² U³ · U/D_1 ≤ L^{2.29-z_*}` for
`D_1 ≥ L^{-6.35}`. -/
theorem joint_term_ext {Q h z u : ℝ} (hs : ExtExp Q h z) (hm : h - min u 0 = z + extRange.zOff)
    (h3 : h < 3) :
    42 + (-h - Q) + 2 * (-h - Q - extRange.thetaE h z) + 3 * u ≤ -0.04 - h ∧
      42 + (-h - Q) + 2 * (-h - Q - extRange.thetaE h z) + 3 * u + (u + 6.35) ≤ 2.29 - z := by
  obtain ⟨q0, q1, h0, h1, z0, z1⟩ := hs
  simp only [PathRange.thetaE, extRange] at *
  have hu : u ≤ 0 := by
    by_contra hu
    rw [min_eq_right (le_of_lt (not_le.mp hu))] at hm
    linarith
  rw [min_eq_left hu] at hm
  refine ⟨by linarith, by linarith⟩

/-- **The final cost** (rev3 L2011-2015; extended range, `h < 3`, `W ≍ U`): with
`w ≥ 4.02 + z_* - h - 0.02` the cost `L^{0.01+z+θ-Q+γ_1-h+w+2.29-z}` is `≤ L^{-0.09}`. -/
theorem ext_final {Q h z w : ℝ} (hs : ExtExp Q h z) (h3 : h < 3) (hw : 4 + z - h ≤ w) :
    0.01 + z + (extRange.thetaE h z - Q + extRange.gammaE h z w - h + w) + (2.29 - z) ≤ -0.09 := by
  obtain ⟨q0, q1, h0, h1, z0, z1⟩ := hs
  have hw0 : 0 ≤ w := by linarith
  simp only [PathRange.gammaE, PathRange.thetaE, extRange]
  rw [max_eq_left hw0]
  linarith

/-- The integrated far-field error `O(H L^{-11.98}) = o(ξ)` (rev3 L1914; standard range):
`-h - 11.98 + Q + θ ≤ -0.05`. -/
theorem far_field_xi_std {Q h z : ℝ} (hs : StdExp Q h z) :
    -h - stdRange.eFar + Q + stdRange.thetaE h z ≤ -0.05 := by
  obtain ⟨q0, q1, h0, h1, z0, z1⟩ := hs
  simp only [PathRange.thetaE, stdRange]; linarith

/-- The integrated far-field error `O(H L^{-11.7}) = o(ξ)` in the extended range (rev3 L1958-1959). -/
theorem far_field_xi_ext {Q h z : ℝ} (hs : ExtExp Q h z) :
    -h - extRange.eFar + Q + extRange.thetaE h z ≤ -1.29 := by
  obtain ⟨q0, q1, h0, h1, z0, z1⟩ := hs
  simp only [PathRange.thetaE, extRange]; linarith

/-- Basic exponent inequalities of §5 for the standard range (B.5.12). -/
theorem exponent_inequalities {β : ℝ} (h1 : 1 / 2 ≤ β) (h2 : β ≤ 67 / 120) :
    9.275 ≤ QExp β ∧ QExp β ≤ 10.5 ∧ 42 - 3 * QExp β ≤ 14.175 ∧
      deltaPath + (-QExp β) ≤ -8.4 := by
  obtain ⟨a, b⟩ := QExp_std h1 h2
  exact ⟨a, b, N_eta_cube a, delta_eta (by linarith)⟩

/-! ### From the scales to the exponents -/

/-- `η = L^{-Q}` with `Q = 21(1 - β)` (rev3 L1579). -/
theorem etaScale_eq (β : ℝ) {N : ℕ} (hN : 0 < N) : etaScale β N = lScale N ^ (-QExp β) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold etaScale cutoffScale lScale QExp
  have h1 : (N : ℝ) * (N : ℝ) ^ (-β) = (N : ℝ) ^ (1 + -β) := by
    rw [Real.rpow_add hN', Real.rpow_one]
  rw [h1, ← Real.rpow_mul hN'.le, ← Real.rpow_mul hN'.le]
  congr 1; ring

/-- `L = N^{1/42} > 1` for `N ≥ 2`. -/
theorem one_lt_lScale {N : ℕ} (hN : 2 ≤ N) : 1 < lScale N := by
  unfold lScale
  exact Real.one_lt_rpow (by exact_mod_cast (show 1 < N by omega)) (by norm_num)

/-- **The exponents of a path scale** (rev3 L1704-1707: `z_* ∈ [0, 0.47]`, `z_* = 0` locally,
`h = 0` globally; `z_* ∈ [0, 0.75]` in the extended range, L1959): for `N ≥ 2`, every scale of
`IsPathScale` has `H, U > 0`, `h ∈ [0, zOff]`, `z_* ∈ [0, eSlow - zOff]`, `h = 0` or `z_* = 0`, and
`h - log_L min(U,1) = z_* + zOff`. -/
theorem scale_exponents {r : PathRange} (hr : r = stdRange ∨ r = extRange) {N : ℕ} (hN : 2 ≤ N)
    {T Δ U H a LJ : ℝ} (hs : IsPathScale r N T Δ U H a LJ) :
    0 < H ∧ 0 < U ∧ 0 ≤ hExpo N H ∧ hExpo N H ≤ r.zOff ∧ 0 ≤ r.zStar N H U ∧
      r.zStar N H U ≤ r.eSlow - r.zOff ∧ (hExpo N H = 0 ∨ r.zStar N H U = 0) ∧
      hExpo N H - Real.logb (lScale N) (min U 1) = r.zStar N H U + r.zOff := by
  have hL : 1 < lScale N := one_lt_lScale hN
  have hL0 : 0 < lScale N := by linarith
  have hr' : r.eR = -r.zOff ∧ 0 < r.zOff ∧ r.zOff ≤ r.eSlow := by
    rcases hr with rfl | rfl <;> norm_num [stdRange, extRange]
  obtain ⟨heR, hz0, hzs⟩ := hr'
  have hR0 : 0 < r.Rsc N := Real.rpow_pos_of_pos hL0 _
  have hR1 : r.Rsc N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL.le (by linarith)
  have hlogR : Real.logb (lScale N) (r.Rsc N) = r.eR := Real.logb_rpow hL0 hL.ne'
  have h2k : ∀ k : ℕ, (1 : ℝ) ≤ 2 ^ k := fun k => one_le_pow₀ (by norm_num)
  rcases hs with ⟨rfl, -, -, ⟨k, hU⟩, hUR⟩ | ⟨⟨k, hU⟩, -, rfl, -, -, -, -⟩
  · -- global scale: `H = 1`, `L^{-eSlow} ≤ U ≤ R ≤ 1`
    have hS0 : 0 < lScale N ^ (-r.eSlow) := Real.rpow_pos_of_pos hL0 _
    have hU0 : 0 < U := by rw [hU]; exact mul_pos hS0 (by positivity)
    have hUmin : min U 1 = U := min_eq_left (hUR.trans hR1)
    have hlo : -r.eSlow ≤ Real.logb (lScale N) U := by
      rw [← Real.logb_rpow hL0 hL.ne' (x := -r.eSlow)]
      exact Real.logb_le_logb_of_le hL hS0 (by rw [hU]; exact le_mul_of_one_le_right hS0.le (h2k k))
    have hhi : Real.logb (lScale N) U ≤ r.eR := by
      rw [← hlogR]; exact Real.logb_le_logb_of_le hL hU0 hUR
    have hz : r.zStar N 1 U = -Real.logb (lScale N) U - r.zOff := by
      simp only [PathRange.zStar, one_mul, hUmin]
    have hh : hExpo N 1 = 0 := by simp [hExpo]
    refine ⟨one_pos, hU0, by rw [hh], by rw [hh]; exact hz0.le, by rw [hz]; linarith,
      by rw [hz]; linarith, Or.inl hh, ?_⟩
    rw [hh, hz, hUmin]; ring
  · -- local scale: `U = R 2^k ≥ R`, `H = R / min(U,1)`
    have hU0 : 0 < U := by rw [hU]; exact mul_pos hR0 (by positivity)
    have hRU : r.Rsc N ≤ U := by rw [hU]; exact le_mul_of_one_le_right hR0.le (h2k k)
    have hm0 : 0 < min U 1 := lt_min hU0 one_pos
    have hRm : r.Rsc N ≤ min U 1 := le_min hRU hR1
    have hH0 : 0 < r.Rsc N / min U 1 := div_pos hR0 hm0
    have hlm1 : Real.logb (lScale N) (min U 1) ≤ 0 := by
      rw [← Real.logb_one (b := lScale N)]
      exact Real.logb_le_logb_of_le hL hm0 (min_le_right U 1)
    have hlm2 : r.eR ≤ Real.logb (lScale N) (min U 1) := by
      rw [← hlogR]; exact Real.logb_le_logb_of_le hL hR0 hRm
    have hz : r.zStar N (r.Rsc N / min U 1) U = 0 := by
      simp only [PathRange.zStar, div_mul_cancel₀ _ hm0.ne', hlogR]; linarith
    have hh : hExpo N (r.Rsc N / min U 1) = r.zOff + Real.logb (lScale N) (min U 1) := by
      simp only [hExpo, Real.logb_div hR0.ne' hm0.ne', hlogR]; linarith
    refine ⟨hH0, hU0, by rw [hh]; linarith, by rw [hh]; linarith, hz.ge, by rw [hz]; linarith,
      Or.inr hz, ?_⟩
    rw [hh, hz]; ring

/-- **`l + Hξ ≲ KW`** (rev3 L1849, the hypothesis of the first estimate, derived from
`KW_exponent_std/ext`): for `N ≥ 2`, every path scale, every `w` and `l ≤ b`,
`l + H ξ ≤ 2 K W` with `K = L^{-γ_1}`, `W = L^{-w}`. -/
theorem l_add_Hxi_le_KW {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) {N : ℕ} (hN : 2 ≤ N)
    {T Δ U H a LJ w l : ℝ} (hs : IsPathScale (rangeOf β) N T Δ U H a LJ)
    (hl : l ≤ (rangeOf β).bsc N) :
    l + H * (rangeOf β).xi β N H U ≤ 2 * ((rangeOf β).Ksc N H U w * lScale N ^ (-w)) := by
  have hL : 1 < lScale N := one_lt_lScale hN
  have hL0 : 0 < lScale N := by linarith
  have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  obtain ⟨hH0, -, h0, h1, z0, z1, -, -⟩ := scale_exponents hr hN hs
  set r := rangeOf β with hrdef
  set h := hExpo N H with hhdef
  set z := r.zStar N H U with hzdef
  -- the key exponent inequalities
  have key : r.gammaE h z w + w ≤ -r.eb ∧ r.gammaE h z w + w ≤ h + QExp β + r.thetaE h z := by
    rcases hr with hr | hr
    · have hβ' : β ≤ 67 / 120 := by
        by_contra hb
        have he : rangeOf β = extRange := by simp [rangeOf, hb]
        rw [hrdef, he] at hr
        exact absurd (congrArg PathRange.eP hr) (by norm_num [stdRange, extRange])
      obtain ⟨q0, q1⟩ := QExp_std hβ.1 hβ'
      rw [hr] at h1 z1 ⊢
      exact KW_exponent_std ⟨q0, q1, h0, by simpa [stdRange] using h1, z0,
        by norm_num [stdRange] at z1 ⊢; linarith⟩
    · have hβ' : 67 / 120 < β := by
        by_contra hb
        have he : rangeOf β = stdRange := by simp [rangeOf, not_lt.mp hb]
        rw [hrdef, he] at hr
        exact absurd (congrArg PathRange.eP hr) (by norm_num [stdRange, extRange])
      obtain ⟨q0, q1⟩ := QExp_ext hβ' hβ.2
      rw [hr] at h1 z1 ⊢
      exact KW_exponent_ext ⟨q0, q1, h0, by simpa [extRange] using h1, z0,
        by norm_num [extRange] at z1 ⊢; linarith⟩
  -- rewrite everything as powers of `L`
  have hKW : r.Ksc N H U w * lScale N ^ (-w) = lScale N ^ (-(r.gammaE h z w + w)) := by
    rw [PathRange.Ksc, PathRange.gamma1_eq, ← Real.rpow_add hL0]; congr 1; ring
  have hHL : H = lScale N ^ (-h) := by
    rw [hhdef, hExpo, neg_neg, Real.rpow_logb hL0 hL.ne' hH0]
  have hHxi : H * r.xi β N H U = lScale N ^ (-(h + QExp β + r.thetaE h z)) := by
    rw [PathRange.xi, etaScale_eq β (by omega), PathRange.theta_eq, ← hhdef, ← hzdef, hHL,
      ← Real.rpow_add hL0, ← Real.rpow_add hL0]
    congr 1; ring
  rw [hKW, hHxi]
  have e1 : l ≤ lScale N ^ (-(r.gammaE h z w + w)) :=
    hl.trans (Real.rpow_le_rpow_of_exponent_le hL.le (by linarith [key.1]))
  have e2 : lScale N ^ (-(h + QExp β + r.thetaE h z)) ≤ lScale N ^ (-(r.gammaE h z w + w)) :=
    Real.rpow_le_rpow_of_exponent_le hL.le (by linarith [key.2])
  linarith

end CoulombCutoff
