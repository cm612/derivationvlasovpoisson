module

public import VPFPChaos.Tracking.Interface.F3
public import VPFPChaos.Tracking.F3.SurvBound
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Block F3: Markov bound for the survival-bad event

From the definition `C_r(t) = ‖χ_t c(t)‖_{L^r(ℙ; ℓ_N^r)}` we derive the survival
probability bound `ℙ(t < τ, max_i |c_i(t)| ≥ B/2) ≤ N (2 C_r(t) / B)^r`, conditional on
the measurability of the `L^r` integrand.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F3

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- `ℓ_N^r` to the power `r` is the `N`-normalized sum of `r`-th powers. -/
lemma trkF3_ellNorm_rpow {N n : ℕ} {r : ℝ} (hr : 0 < r) (u : Fin n → ℝ≥0∞) :
    (trkF3_ellNorm N r u) ^ r = (N : ℝ≥0∞)⁻¹ * ∑ i : Fin n, u i ^ r := by
  unfold trkF3_ellNorm
  rw [← ENNReal.rpow_mul, one_div]
  rw [inv_mul_cancel₀ hr.ne', ENNReal.rpow_one]

/-- **Survival-bad Markov bound**: the F3 survival event is controlled by `C_r(t)` via
Markov's inequality. -/
theorem trkF3_survBad_markov
    {n : ℕ} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ) (E : ℝ → Pos → Pos)
    (Z : Config n × Noise n → ℝ → Config n) (t : ℝ)
    (hN : 2 ≤ N) (hb : 0 < b)
    (hmeas : AEMeasurable
      (fun ω : Config n × Noise n =>
        (ENNReal.ofReal (trkF1_chi φ m N b M0 T E (Z ω) t) *
          trkF3_ellNorm N (trkF3_r N) (fun i : Fin n =>
            ENNReal.ofReal ‖trkF1_c φ (trkF1_a N) N E (Z ω) t i‖)) ^
          (trkF3_r N))
      (sampleLaw n fIn W)) :
    (sampleLaw n fIn W) {ω | trkF3_survBad φ m N b M0 T E (Z ω) t} ≤
      (N : ℝ≥0∞) *
        (2 * trkF3_Cr φ m N b M0 T fIn W E Z (trkF3_r N) t /
          ENNReal.ofReal (trkF1_B b N)) ^ (trkF3_r N) := by
  classical
  let P : Measure (Config n × Noise n) := sampleLaw n fIn W
  let r : ℝ := trkF3_r N
  let B : ℝ := trkF1_B b N
  let A : ℝ≥0∞ := ENNReal.ofReal ((B / 2) ^ r)
  let ε : ℝ≥0∞ := (N : ℝ≥0∞)⁻¹ * A
  let g : Config n × Noise n → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal (trkF1_chi φ m N b M0 T E (Z ω) t) *
      trkF3_ellNorm N r (fun i : Fin n =>
        ENNReal.ofReal ‖trkF1_c φ (trkF1_a N) N E (Z ω) t i‖)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL1 : 1 ≤ trkF1_L N := trkF3_L_ge_one N
  have hLpos : 0 < trkF1_L N := lt_of_lt_of_le zero_lt_one hL1
  have hrpos : 0 < r := by
    dsimp [r, trkF3_r]
    exact Real.rpow_pos_of_pos hLpos _
  have hapos : 0 < trkF1_a N := trkF3_a_pos N hN
  have hBpos : 0 < B := by
    dsimp [B]
    unfold trkF1_B
    positivity
  have hBhalfpos : 0 < B / 2 := by positivity
  have hApos : 0 < (B / 2) ^ r := Real.rpow_pos_of_pos hBhalfpos r
  have hAne0 : A ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hApos
  have hAneTop : A ≠ ∞ := ENNReal.ofReal_ne_top
  have hNinv_ne0 : (N : ℝ≥0∞)⁻¹ ≠ 0 := by
    rw [ENNReal.inv_ne_zero]
    exact ENNReal.natCast_ne_top N
  have hNinv_neTop : (N : ℝ≥0∞)⁻¹ ≠ ∞ := by
    rw [ENNReal.inv_ne_top]
    have hN0 : N ≠ 0 := by omega
    exact_mod_cast hN0
  have hεne0 : ε ≠ 0 := mul_ne_zero hNinv_ne0 hAne0
  have hεneTop : ε ≠ ∞ := ENNReal.mul_ne_top hNinv_neTop hAneTop
  have hεpos : 0 < ε := pos_iff_ne_zero.mpr hεne0
  -- pointwise: the survival-bad event forces `ε ≤ g^r`
  have hsub : {ω | trkF3_survBad φ m N b M0 T E (Z ω) t} ⊆
      {ω | ε ≤ (g ω) ^ r} := by
    intro ω hω
    rcases hω with ⟨htlt, i, hi⟩
    have hchi : ENNReal.ofReal (trkF1_chi φ m N b M0 T E (Z ω) t) = 1 := by
      unfold trkF1_chi
      rw [if_pos htlt]
      norm_num
    have hci : ENNReal.ofReal (B / 2) ≤
        ENNReal.ofReal ‖trkF1_c φ (trkF1_a N) N E (Z ω) t i‖ := by
      exact ENNReal.ofReal_le_ofReal hi
    have hpow_i : ENNReal.ofReal ((B / 2) ^ r) ≤
        (ENNReal.ofReal ‖trkF1_c φ (trkF1_a N) N E (Z ω) t i‖) ^ r := by
      rw [← ENNReal.ofReal_rpow_of_nonneg hBhalfpos.le hrpos.le]
      exact ENNReal.rpow_le_rpow hci hrpos.le
    have hsum : ENNReal.ofReal ((B / 2) ^ r) ≤
        ∑ j : Fin n,
          (ENNReal.ofReal ‖trkF1_c φ (trkF1_a N) N E (Z ω) t j‖) ^ r := by
      refine le_trans hpow_i ?_
      exact Finset.single_le_sum (f := fun j : Fin n =>
        (ENNReal.ofReal ‖trkF1_c φ (trkF1_a N) N E (Z ω) t j‖) ^ r)
        (fun _ _ => bot_le) (Finset.mem_univ i)
    have hmult : ε ≤ (N : ℝ≥0∞)⁻¹ *
        ∑ j : Fin n,
          (ENNReal.ofReal ‖trkF1_c φ (trkF1_a N) N E (Z ω) t j‖) ^ r := by
      dsimp [ε, A]
      gcongr
    have hg_r : (g ω) ^ r =
        (N : ℝ≥0∞)⁻¹ *
          ∑ j : Fin n,
            (ENNReal.ofReal ‖trkF1_c φ (trkF1_a N) N E (Z ω) t j‖) ^ r := by
      dsimp [g]
      rw [hchi, one_mul, trkF3_ellNorm_rpow hrpos]
    change ε ≤ (g ω) ^ r
    rw [hg_r]
    exact hmult
  -- Markov's inequality applied to `g^r`
  have hmeas' : AEMeasurable (fun ω : Config n × Noise n => (g ω) ^ r) P := by
    have hfun : (fun ω : Config n × Noise n => (g ω) ^ r) =
        fun ω => (ENNReal.ofReal (trkF1_chi φ m N b M0 T E (Z ω) t) *
          trkF3_ellNorm N (trkF3_r N) (fun i : Fin n =>
            ENNReal.ofReal ‖trkF1_c φ (trkF1_a N) N E (Z ω) t i‖)) ^ (trkF3_r N) := by
      funext ω
      rfl
    rw [hfun]
    exact hmeas
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := P) hmeas' ε
  have hCr : (trkF3_Cr φ m N b M0 T fIn W E Z (trkF3_r N) t) ^ r =
      ∫⁻ ω, (g ω) ^ r ∂P := by
    dsimp [trkF3_Cr, g]
    rw [one_div]
    exact ENNReal.rpow_inv_rpow hrpos.ne' _
  have hP_le : P {ω | trkF3_survBad φ m N b M0 T E (Z ω) t} ≤
      P {ω | ε ≤ (g ω) ^ r} := measure_mono hsub
  have hmul : ε * P {ω | trkF3_survBad φ m N b M0 T E (Z ω) t} ≤
      ∫⁻ ω, (g ω) ^ r ∂P := by
    refine le_trans ?_ hmarkov
    gcongr
  have hQ : P {ω | trkF3_survBad φ m N b M0 T E (Z ω) t} ≤
      ε⁻¹ * (trkF3_Cr φ m N b M0 T fIn W E Z (trkF3_r N) t) ^ r := by
    have hcancel := ENNReal.inv_mul_cancel_left hεne0 hεneTop
      (b := P {ω | trkF3_survBad φ m N b M0 T E (Z ω) t})
    calc P {ω | trkF3_survBad φ m N b M0 T E (Z ω) t}
        = ε⁻¹ * (ε * P {ω | trkF3_survBad φ m N b M0 T E (Z ω) t}) := hcancel.symm
      _ ≤ ε⁻¹ * (trkF3_Cr φ m N b M0 T fIn W E Z (trkF3_r N) t) ^ r := by
          rw [hCr]
          gcongr
  -- identify `ε⁻¹ * C_r^r` with `N * (2 C_r / B)^r`
  have hDinv : (ENNReal.ofReal (B / 2))⁻¹ = ENNReal.ofReal (2 / B) := by
    rw [show 2 / B = (B / 2)⁻¹ by field_simp [hBpos.ne']]
    exact (ENNReal.ofReal_inv_of_pos hBhalfpos).symm
  have hA_def : A = (ENNReal.ofReal (B / 2)) ^ r := by
    dsimp [A]
    rw [ENNReal.ofReal_rpow_of_nonneg hBhalfpos.le hrpos.le]
  have hεinv : ε⁻¹ = (N : ℝ≥0∞) * ENNReal.ofReal ((2 / B) ^ r) := by
    dsimp [ε]
    rw [hA_def, ENNReal.mul_inv (Or.inl hNinv_ne0) (Or.inl hNinv_neTop)]
    rw [inv_inv, ← ENNReal.inv_rpow, hDinv,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hrpos.le]
  have hdiv_eq : (2 : ℝ≥0∞) * trkF3_Cr φ m N b M0 T fIn W E Z (trkF3_r N) t /
      ENNReal.ofReal B =
      ENNReal.ofReal (2 / B) *
        trkF3_Cr φ m N b M0 T fIn W E Z (trkF3_r N) t := by
    rw [div_eq_mul_inv, show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
      ENNReal.ofReal_div_of_pos hBpos, div_eq_mul_inv]
    ring
  have hfinal_eq :
      ε⁻¹ * (trkF3_Cr φ m N b M0 T fIn W E Z (trkF3_r N) t) ^ r =
        (N : ℝ≥0∞) *
          (2 * trkF3_Cr φ m N b M0 T fIn W E Z (trkF3_r N) t /
            ENNReal.ofReal (trkF1_B b N)) ^ r := by
    rw [hεinv]
    dsimp [B]
    rw [hdiv_eq]
    calc (N : ℝ≥0∞) * ENNReal.ofReal ((2 / B) ^ r) *
          (trkF3_Cr φ m N b M0 T fIn W E Z (trkF3_r N) t) ^ r
        = (N : ℝ≥0∞) *
            (ENNReal.ofReal (2 / B) ^ r *
              (trkF3_Cr φ m N b M0 T fIn W E Z (trkF3_r N) t) ^ r) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hrpos.le]
          ring
      _ = (N : ℝ≥0∞) *
            (ENNReal.ofReal (2 / B) *
              trkF3_Cr φ m N b M0 T fIn W E Z (trkF3_r N) t) ^ r := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hrpos.le]
  exact hQ.trans (le_of_eq hfinal_eq)

end VPFPChaos.Tracking.F3
