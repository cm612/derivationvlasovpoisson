module

public import RieszChaos.ProofsB.Cut.TriAssemble

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped ENNReal

/-- A fixed polynomial lower bound for every normalized E2 scale. -/
theorem cut_tri_factor_power (r : ScalesRow) {N : ℕ} (hN : 1 ≤ N) (a : Fin 3) :
    let E := max (2 * (r.Rstar : ℝ) * (1 + (r.d : ℝ)))
      ((r.Rstar : ℝ) * (1 + (r.d : ℝ)) + (r.m : ℝ) + 2 * (r.b : ℝ))
    (N : ℝ) ^ (-4 * (r.h : ℝ) - E) ≤ cut_tri_scale r N * cut_tri_factor r N a := by
  intro E
  have hN₁ : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hN₀ : 0 < (N : ℝ) := zero_lt_one.trans_le hN₁
  have hR := (signRstar_pos r hN).le
  have hb := signB_pos r hN
  have hm := signm_pos r hN
  have hθ := predictionTheta_pos r hN hb
  have hbase : signH r N ^ 4 ≤ cut_tri_scale r N := by
    unfold cut_tri_scale
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans
      ((le_add_of_nonneg_right (div_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hθ.le _))
        (sq_nonneg _))).trans
          (le_add_of_nonneg_right (Real.rpow_nonneg (div_nonneg hb.le hm.le) _)))
  have hh : (N : ℝ) ^ (-4 * (r.h : ℝ)) = signH r N ^ 4 := by
    unfold signH lengthScale
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN₀.le]
    congr 1
    ring
  have hR' : signRstar r N ^ (1 + (r.d : ℝ)) = (N : ℝ) ^ (-(r.Rstar : ℝ) * (1 + (r.d : ℝ))) := by
    unfold signRstar lengthScale
    rw [← Real.rpow_mul hN₀.le]
  have hR2 : (signRstar r N ^ (1 + (r.d : ℝ))) ^ 2 =
      (N : ℝ) ^ (-(2 * (r.Rstar : ℝ) * (1 + (r.d : ℝ)))) := by
    rw [hR', ← Real.rpow_natCast, ← Real.rpow_mul hN₀.le]
    congr 1
    ring
  have hM : signRstar r N ^ (1 + (r.d : ℝ)) * signM r N =
      (N : ℝ) ^ (-((r.Rstar : ℝ) * (1 + (r.d : ℝ)) + (r.m : ℝ) + 2 * (r.b : ℝ))) := by
    rw [hR']
    unfold signM signm signB lengthScale
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN₀.le, ← Real.rpow_add hN₀, ← Real.rpow_add hN₀]
    congr 1
    ring
  have hf : (N : ℝ) ^ (-E) ≤ cut_tri_factor r N a := by
    fin_cases a
    · change _ ≤ (signRstar r N ^ (1 + (r.d : ℝ)))^2
      rw [hR2]
      exact Real.rpow_le_rpow_of_exponent_le hN₁ (neg_le_neg (le_max_left _ _))
    · change _ ≤ (signRstar r N ^ (1 + (r.d : ℝ)))^2
      rw [hR2]
      exact Real.rpow_le_rpow_of_exponent_le hN₁ (neg_le_neg (le_max_left _ _))
    · change _ ≤ signRstar r N ^ (1 + (r.d : ℝ)) * signM r N
      rw [hM]
      exact Real.rpow_le_rpow_of_exponent_le hN₁ (neg_le_neg (le_max_right _ _))
  rw [show -4 * (r.h : ℝ) - E = -4 * (r.h : ℝ) + -E by ring, Real.rpow_add hN₀]
  exact mul_le_mul (hh.trans_le hbase) hf (Real.rpow_nonneg hN₀.le _) (hbase.trans' (pow_nonneg (signH_pos r hN).le 4))

/-- A polynomial pointwise cap times a sufficiently small complement
probability pays the exact normalized E2 rate. -/
theorem cut_tri_tail_budget {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (G : Set Ω) {F : Ω → ℝ} (r : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    (a : Fin 3) {A E : ℝ} (hA : 0 ≤ A)
    (hF : ∀ x, F x ≤ A * (N : ℝ)^E) :
    let P := max (2 * (r.Rstar : ℝ) * (1 + (r.d : ℝ)))
      ((r.Rstar : ℝ) * (1 + (r.d : ℝ)) + (r.m : ℝ) + 2 * (r.b : ℝ))
    μ Gᶜ ≤ ENNReal.ofReal ((N : ℝ) ^ (-(E + 4 * (r.h : ℝ) + P))) →
    (∫⁻ x in Gᶜ, ENNReal.ofReal (F x) ∂μ) ≤
      ENNReal.ofReal (A * (cut_tri_scale r N * cut_tri_factor r N a)) := by
  intro P hG
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hN)
  calc
    _ ≤ ∫⁻ _x in Gᶜ, ENNReal.ofReal (A * (N : ℝ)^E) ∂μ :=
      lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hF x)
    _ ≤ ENNReal.ofReal (A * (N : ℝ)^E) *
        ENNReal.ofReal ((N : ℝ) ^ (-(E + 4 * (r.h : ℝ) + P))) := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      exact mul_le_mul' le_rfl hG
    _ = ENNReal.ofReal (A * (N : ℝ) ^ (-4 * (r.h : ℝ) - P)) := by
      rw [← ENNReal.ofReal_mul (mul_nonneg hA (Real.rpow_nonneg hN₀.le _)), mul_assoc,
        ← Real.rpow_add hN₀]
      congr 2
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (cut_tri_factor_power r hN a) hA)

end RieszChaos.ProofsB
