module

public import VPFPChaos.Tracking.A4.A4Arithmetic

/-!
# A4 support: interpolation from `L^∞` and weighted `L¹` to `g₂`

For `p = q' ≥ 1`, a pointwise supremum bound `|g| ≤ U` and the weighted `L¹`
quantity `I = ∫ w |g|²` imply the weighted `L^{q'}` estimate for `|g|²`:
`(∫ w |g|^{2q'})^{1/q'} ≤ U^{2(1-1/q')} I^{1/q'}`.
This is the interpolation step used for `g₂` in `eq:back`; the remaining analytic
input in the application is the energy bound `ν ∫_0^t I(s) ds ≲ a⁻¹`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- Pointwise-to-weighted-`L^{q'}` interpolation for `|g|²`. -/
lemma trkA4_lintegral_interp_rpow_two {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (w : α → ℝ≥0∞) (g : α → ℝ) {U : ℝ} (hU : 0 ≤ U)
    (hg : ∀ x, |g x| ≤ U) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, w x * ENNReal.ofReal (|g x| ^ (2 * p)) ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (U ^ (2 * (1 - 1 / p))) *
        (∫⁻ x, w x * ENNReal.ofReal (|g x| ^ 2) ∂μ) ^ (1 / p) := by
  have hexp : (1 / p : ℝ) = 1 / p := rfl
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hexp_nn : 0 ≤ 1 / p := by positivity
  let c : ℝ := U ^ (2 * (p - 1))
  have hc_nn : 0 ≤ c := Real.rpow_nonneg hU _
  let cE : ℝ≥0∞ := ENNReal.ofReal c
  have hcE_ne : cE ≠ ⊤ := ENNReal.ofReal_ne_top
  -- pointwise estimate
  have hpt : ∀ x, w x * ENNReal.ofReal (|g x| ^ (2 * p)) ≤
      cE * (w x * ENNReal.ofReal (|g x| ^ 2)) := by
    intro x
    have hx_nn : 0 ≤ |g x| := abs_nonneg _
    have hxU : |g x| ≤ U := hg x
    have hsq_le : |g x| ^ 2 ≤ U ^ 2 := by
      exact pow_le_pow_left₀ hx_nn hxU 2
    have hsq_nn : 0 ≤ |g x| ^ 2 := sq_nonneg _
    have hp_ge : 1 ≤ p := hp
    have hpow := trkA4_rpow_le_const_mul_of_le hsq_nn hsq_le hp_ge
    have hpow' : (|g x| ^ 2) ^ p ≤ (U ^ 2) ^ (p - 1) * |g x| ^ 2 := hpow
    have hU2_eq : (U ^ 2) ^ (p - 1) = U ^ (2 * (p - 1)) := by
      rw [← Real.rpow_natCast U 2, ← Real.rpow_mul hU]
      congr 1
    rw [hU2_eq] at hpow'
    have hleft_eq : |g x| ^ (2 * p) = (|g x| ^ 2) ^ p := by
      rw [show (2 * p : ℝ) = (2 : ℝ) * p by norm_num,
        Real.rpow_mul hx_nn (2 : ℝ) p]
      change (|g x| ^ ((2 : ℕ) : ℝ)) ^ p = (|g x| ^ 2) ^ p
      rw [Real.rpow_natCast]
    have hmul : ENNReal.ofReal (|g x| ^ (2 * p)) ≤
        cE * ENNReal.ofReal (|g x| ^ 2) := by
      rw [hleft_eq]
      calc ENNReal.ofReal ((|g x| ^ 2) ^ p)
          ≤ ENNReal.ofReal (U ^ (2 * (p - 1)) * |g x| ^ 2) :=
            ENNReal.ofReal_le_ofReal hpow'
        _ = cE * ENNReal.ofReal (|g x| ^ 2) := by
            dsimp [cE, c]
            rw [ENNReal.ofReal_mul hc_nn]
    calc w x * ENNReal.ofReal (|g x| ^ (2 * p))
        ≤ w x * (cE * ENNReal.ofReal (|g x| ^ 2)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ≥0∞) ≤ w x)
      _ = cE * (w x * ENNReal.ofReal (|g x| ^ 2)) := by ring
  have hlint : (∫⁻ x, w x * ENNReal.ofReal (|g x| ^ (2 * p)) ∂μ) ≤
      cE * (∫⁻ x, w x * ENNReal.ofReal (|g x| ^ 2) ∂μ) := by
    calc (∫⁻ x, w x * ENNReal.ofReal (|g x| ^ (2 * p)) ∂μ)
        ≤ ∫⁻ x, cE * (w x * ENNReal.ofReal (|g x| ^ 2)) ∂μ :=
          lintegral_mono hpt
      _ = cE * (∫⁻ x, w x * ENNReal.ofReal (|g x| ^ 2) ∂μ) := by
          rw [lintegral_const_mul' _ _ hcE_ne]
  calc (∫⁻ x, w x * ENNReal.ofReal (|g x| ^ (2 * p)) ∂μ) ^ (1 / p)
      ≤ (cE * (∫⁻ x, w x * ENNReal.ofReal (|g x| ^ 2) ∂μ)) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hlint hexp_nn
    _ = cE ^ (1 / p) * (∫⁻ x, w x * ENNReal.ofReal (|g x| ^ 2) ∂μ) ^ (1 / p) :=
        ENNReal.mul_rpow_of_nonneg _ _ hexp_nn
    _ = ENNReal.ofReal (U ^ (2 * (1 - 1 / p))) *
          (∫⁻ x, w x * ENNReal.ofReal (|g x| ^ 2) ∂μ) ^ (1 / p) := by
        congr 1
        dsimp [cE, c]
        have hbase_nn : 0 ≤ U ^ (2 * (p - 1)) := Real.rpow_nonneg hU _
        rw [ENNReal.ofReal_rpow_of_nonneg hbase_nn hexp_nn]
        congr 1
        rw [← Real.rpow_mul hU]
        congr 1
        field_simp [hp_pos.ne']

/-- Corollary in the A4 notation: a sup bound `U` on `G(s,·)` gives the weighted
`L^{q'}` bound for `g₂` in terms of the weighted `L²` energy `∫ |G|² w`. -/
lemma trkA4_g2_interp_of_sup {φ : Pos → ℝ} {a : ℝ} {W : Measure C(ℝ≥0, Pos)}
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase} {m lam q' s t : ℝ}
    {y : Pos} {k : Fin 3} {U : ℝ} (hU : 0 ≤ U) (hp : 1 ≤ q')
    (hw : ∀ z : Phase, 0 ≤ trkA4_w m lam z)
    (hG : ∀ z : Phase, ‖trkA4_G φ a W Φ s t y k z‖ ≤ U) :
    trkA4_g φ a W Φ m lam q' 2 s t y k ≤
      ENNReal.ofReal (U ^ (2 * (1 - 1 / q'))) *
        (∫⁻ z : Phase, ENNReal.ofReal (trkA4_w m lam z) *
          ENNReal.ofReal (‖trkA4_G φ a W Φ s t y k z‖ ^ 2)) ^ (1 / q') := by
  unfold trkA4_g
  have hcongr : (fun z : Phase =>
        ENNReal.ofReal (‖trkA4_G φ a W Φ s t y k z‖ ^ (2 * q') *
          trkA4_w m lam z)) =
      fun z : Phase => ENNReal.ofReal (trkA4_w m lam z) *
        ENNReal.ofReal (‖trkA4_G φ a W Φ s t y k z‖ ^ (2 * q')) := by
    funext z
    rw [mul_comm (‖trkA4_G φ a W Φ s t y k z‖ ^ (2 * q'))]
    exact ENNReal.ofReal_mul (hw z)
  rw [show (2 : ℝ) * q' = 2 * q' from rfl]
  rw [hcongr]
  have h' := trkA4_lintegral_interp_rpow_two
    (μ := (volume : Measure Phase))
    (fun z : Phase => ENNReal.ofReal (trkA4_w m lam z))
    (fun z : Phase => ‖trkA4_G φ a W Φ s t y k z‖) hU
    (fun z => by simpa [Real.norm_eq_abs] using hG z) hp
  have hcongr2 : (fun z : Phase => ENNReal.ofReal (trkA4_w m lam z) *
        ENNReal.ofReal (‖trkA4_G φ a W Φ s t y k z‖ ^ (2 * q'))) =
      fun z : Phase => ENNReal.ofReal (trkA4_w m lam z) *
        ENNReal.ofReal (|‖trkA4_G φ a W Φ s t y k z‖| ^ (2 * q')) := by
    funext z
    rw [abs_of_nonneg (norm_nonneg _)]
  rw [hcongr2]
  have hcongr4 : (fun z : Phase => ENNReal.ofReal (trkA4_w m lam z) *
        ENNReal.ofReal (|‖trkA4_G φ a W Φ s t y k z‖| ^ 2)) =
      fun z : Phase => ENNReal.ofReal (trkA4_w m lam z) *
        ENNReal.ofReal (‖trkA4_G φ a W Φ s t y k z‖ ^ 2) := by
    funext z
    rw [abs_of_nonneg (norm_nonneg _)]
  rw [hcongr4] at h'
  exact h'

end VPFPChaos.Tracking.A4
