module

public import RieszChaos.ProofsB.Cut.CutMicroRows
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped BigOperators

/-- Integration by parts for the affine taper in the primitive. -/
theorem cut_asm_taper_ibp {h : ℝ} (hh : 0 < h) {L L' : ℝ → ℝ}
    (hc : ContinuousOn L (Icc 0 h))
    (hder : ∀ u ∈ Ioo 0 h, HasDerivAt L (L' u) u)
    (hint : IntervalIntegrable L' volume 0 h) :
    (∫ u in (0 : ℝ)..h, (1 - u / h) * L' u) = -L 0 + h⁻¹ * (∫ u in (0 : ℝ)..h, L u) := by
  let β (u : ℝ) := 1 - u / h
  have hcβ : Continuous β := continuous_const.sub (continuous_id.div_const h)
  have hdβ (u : ℝ) : HasDerivAt β (-h⁻¹) u := by
    simpa only [β, one_div, id_eq] using ((hasDerivAt_id u).div_const h).const_sub 1
  have hβint : IntervalIntegrable (fun _ : ℝ => -h⁻¹) volume 0 h :=
    intervalIntegrable_const
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := h) hcβ.continuousOn
    (by simpa only [uIcc_of_le hh.le] using hc) (fun u _ => hdβ u)
    (by simpa only [min_eq_left hh.le, max_eq_right hh.le] using hder) hβint hint
  change (∫ u in (0 : ℝ).._, (1 - u / _) * L' u) = _
  rw [h, intervalIntegral.integral_const_mul]
  dsimp [β]
  simp [div_self hh.ne']

theorem cut_asm_gate_zero {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) (N : ℕ) :
    cutEta χ row N 0 = 0 := by
  simp [cutEta, hχ.eq_one 0 le_rfl zero_le_one]

set_option maxHeartbeats 400000 in
/-- Pairwise offset integration for the switched multiplier. The boundary term
is the unswitched offset-zero value, since the gate vanishes there. -/
theorem cut_asm_pair_offsets (D : CutTrial) (n : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (s : ℝ) (i j : Fin N) (Z : Config N) (G V : ℝ → ℝ) :
    let h := signH D.row N
    let L := fun u => cutL D.χ D.row (cut_raw D n N) s i j u Z
    ContinuousOn L (Icc 0 h) →
    (∀ u ∈ Ioo 0 h, HasDerivAt L (V u) u) →
    IntervalIntegrable V volume 0 h →
    IntervalIntegrable G volume 0 h →
    (∫ u in (0 : ℝ)..h, (1 - u / h) * G u) =
      -cut_raw D n N s i j 0 Z + h⁻¹ * (∫ u in (0 : ℝ)..h, L u) +
        ∫ u in (0 : ℝ)..h, (1 - u / h) * (G u - V u) := by
  intro h L hLc hLd hv hg
  have hh : 0 < h := signH_pos D.row hN
  have hLi := cut_asm_taper_ibp hh hLc hLd hv
  have hL0 : L 0 = cut_raw D n N s i j 0 Z := by
    simp [L, cutL, cut_asm_gate_zero D.hχ]
  rw [hL0] at hLi
  have hβ : ContinuousOn (fun u : ℝ => 1 - u / h) (uIcc 0 h) :=
    (continuous_const.sub (continuous_id.div_const h)).continuousOn
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub (hg.continuousOn_mul hβ) (hv.continuousOn_mul hβ), hLi]
  ring

end RieszChaos.ProofsB
