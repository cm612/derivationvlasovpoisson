module
public import RepulsiveChaos.Blocks.RescaleDefs
public import RepulsiveChaos.Stress.Setting
public import RepulsiveChaos.Infra.ProfileMin

@[expose] public section
namespace RepulsiveChaos
open scoped RepulsiveChaos.MinProfile

/-! Algebra of the rescaled force (RS1, RS2). -/

lemma rs_core_pos (δ : ℝ) (N : ℕ) (hN : 2 ≤ N) : 0 < coreRadius δ N := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold coreRadius
  exact Real.rpow_pos_of_pos hN0 _

lemma rs_bump_pos (δ : ℝ) (N : ℕ) (hN : 2 ≤ N) : 0 < bumpW δ N := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold bumpW
  exact Real.rpow_pos_of_pos hN0 _

lemma rs_scatterS_sq (δ : ℝ) (N : ℕ) : scatterS δ N ^ 2 = charge N / coreRadius δ N := by
  unfold scatterS
  apply Real.sq_sqrt
  apply div_nonneg
  · unfold charge
    exact inv_nonneg.mpr (Nat.cast_nonneg N)
  · unfold coreRadius
    exact Real.rpow_nonneg (Nat.cast_nonneg N) _

/-- Norm of the Coulomb kernel at a nonzero point. -/
lemma rs_coulomb_norm (y : Pos) (hy : y ≠ 0) :
    ‖CoulombCutoff.coulombKernel 1 y‖ = (‖y‖ ^ 2)⁻¹ := by
  have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  unfold CoulombCutoff.coulombKernel
  rw [one_mul, norm_smul, norm_inv, norm_pow, norm_norm]
  field_simp

/-- Radial direction of `coreForce` for any cutoff `ε`, at nonzero `x`. -/
lemma rs_coreForce_radial_gen (ε σ : ℝ) (x : Pos) (hx : x ≠ 0) :
    coreForce ε σ x = (‖coreForce ε σ x‖ * ‖x‖⁻¹) • x := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  by_cases hle : ε ≤ ‖x‖
  · have hcf : coreForce ε σ x = (‖x‖ ^ 3)⁻¹ • x := by
      rw [coreForce, ite_eq_right hx, ite_eq_left hle]
      unfold CoulombCutoff.coulombKernel
      rw [one_mul]
    have hnn : ‖(‖x‖ ^ 3)⁻¹ • x‖ = (‖x‖ ^ 3)⁻¹ * ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [hcf, hnn]
    congr 1
    field_simp
  · have hlt : ‖x‖ < ε := not_le.mp hle
    have hε : 0 < ε := lt_of_le_of_lt (norm_nonneg x) hlt
    have hc0 : 0 ≤ ε ^ (-3 : ℝ) * (‖x‖ / ε) ^ (-σ) :=
      mul_nonneg (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg (div_nonneg hn.le hε.le) _)
    have hcf : coreForce ε σ x = (ε ^ (-3 : ℝ) * (‖x‖ / ε) ^ (-σ)) • x := by
      rw [coreForce, ite_eq_right hx, ite_eq_right hle]
    have hnn : ‖(ε ^ (-3 : ℝ) * (‖x‖ / ε) ^ (-σ)) • x‖
        = (ε ^ (-3 : ℝ) * (‖x‖ / ε) ^ (-σ)) * ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg hc0]
    rw [hcf, hnn]
    congr 1
    field_simp

/-- (RS1) Force scaling (algebra): if `p.lam = localLambda δ p.N`, `x ≠ 0`, `‖x‖ = core * r`, then `dimForce p r = (core/W²) * charge N * ‖coreForce core σ x‖` with `W = bumpW δ N`
(`coreForce` is `ε^{-2} r^{1-σ}` for `r < 1` and `‖x‖⁻²` for `r ≥ 1`; `lam = s²/W² = q/(core W²)`; `min(r^{1-σ}, r^{-2})` selects the branch).  Also at `x = 0` both sides vanish. -/
theorem dimForce_scaling (δ σ : ℝ) (p : StressParams) (hN : 2 ≤ p.N) (hσ : p.sigma = σ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hlam : p.lam = localLambda δ p.N)
    (x : Pos) :
    dimForce p (‖x‖/coreRadius δ p.N) = (coreRadius δ p.N/(bumpW δ p.N)^2)*charge p.N*‖coreForce (coreRadius δ p.N) σ x‖ := by
  subst hσ
  have hc : 0 < coreRadius δ p.N := rs_core_pos δ p.N hN
  have hW : 0 < bumpW δ p.N := rs_bump_pos δ p.N hN
  have hs2 := rs_scatterS_sq δ p.N
  have hg : ∀ r : ℝ, ProfileFamily.g p.N p.sigma r = min (r ^ (1 - p.sigma)) (r ^ (-2:ℝ)) :=
    fun _ => rfl
  unfold dimForce
  rw [hg, hlam]
  unfold localLambda
  rcases eq_or_ne x 0 with rfl | hx
  · have h1 : (1 - p.sigma) ≠ 0 := (by linarith : (0:ℝ) < 1 - p.sigma).ne'
    simp only [norm_zero, zero_div]
    rw [Real.zero_rpow h1, Real.zero_rpow (by norm_num : (-2:ℝ) ≠ 0), min_self, mul_zero]
    simp [coreForce]
  · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hr : 0 < ‖x‖ / coreRadius δ p.N := div_pos hn hc
    by_cases hle : coreRadius δ p.N ≤ ‖x‖
    · have hcf : coreForce (coreRadius δ p.N) p.sigma x = CoulombCutoff.coulombKernel 1 x := by
        rw [coreForce, ite_eq_right hx, ite_eq_left hle]
      have hr1 : 1 ≤ ‖x‖ / coreRadius δ p.N := (one_le_div hc).mpr hle
      have hmin : min ((‖x‖ / coreRadius δ p.N) ^ (1 - p.sigma)) ((‖x‖ / coreRadius δ p.N) ^ (-2:ℝ))
          = (‖x‖ / coreRadius δ p.N) ^ (-2:ℝ) :=
        min_eq_right (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith))
      have hr2 : (‖x‖ / coreRadius δ p.N) ^ (-2:ℝ) = (coreRadius δ p.N) ^ 2 / ‖x‖ ^ 2 := by
        rw [show (-2:ℝ) = -((2:ℕ):ℝ) by norm_num, Real.rpow_neg hr.le, Real.rpow_natCast]
        field_simp
      rw [hcf, rs_coulomb_norm x hx, hmin, hr2, hs2]
      field_simp
    · have hlt : ‖x‖ < coreRadius δ p.N := not_le.mp hle
      have hnle : ¬ coreRadius δ p.N ≤ ‖x‖ := hle
      have hc0 : 0 ≤ coreRadius δ p.N ^ (-3 : ℝ) * (‖x‖ / coreRadius δ p.N) ^ (-p.sigma) :=
        mul_nonneg (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg hr.le _)
      have hcf : coreForce (coreRadius δ p.N) p.sigma x
          = (coreRadius δ p.N ^ (-3 : ℝ) * (‖x‖ / coreRadius δ p.N) ^ (-p.sigma)) • x := by
        rw [coreForce, ite_eq_right hx, ite_eq_right hnle]
      have hnn : ‖(coreRadius δ p.N ^ (-3 : ℝ) * (‖x‖ / coreRadius δ p.N) ^ (-p.sigma)) • x‖
          = (coreRadius δ p.N ^ (-3 : ℝ) * (‖x‖ / coreRadius δ p.N) ^ (-p.sigma)) * ‖x‖ := by
        rw [norm_smul, Real.norm_of_nonneg hc0]
      have hr1 : ‖x‖ / coreRadius δ p.N ≤ 1 := (div_le_one hc).mpr hlt.le
      have hmin : min ((‖x‖ / coreRadius δ p.N) ^ (1 - p.sigma)) ((‖x‖ / coreRadius δ p.N) ^ (-2:ℝ))
          = (‖x‖ / coreRadius δ p.N) ^ (1 - p.sigma) :=
        min_eq_left (Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith))
      have hpow : (‖x‖ / coreRadius δ p.N) ^ (1 - p.sigma)
          = (‖x‖ / coreRadius δ p.N) * (‖x‖ / coreRadius δ p.N) ^ (-p.sigma) := by
        rw [show (1 - p.sigma) = 1 + -p.sigma by ring, Real.rpow_add hr, Real.rpow_one]
      have hcube : coreRadius δ p.N ^ (-3 : ℝ) = (coreRadius δ p.N ^ 3)⁻¹ := by
        rw [show (-3:ℝ) = -((3:ℕ):ℝ) by norm_num, Real.rpow_neg hc.le, Real.rpow_natCast]
      rw [hcf, hnn, hmin, hpow, hcube, hs2]
      field_simp

/-- (RS2) Direction: `coreForce core σ x = ‖coreForce core σ x‖ • ‖x‖⁻¹ • x` for `x ≠ 0` (radial force), so that `dimForce p r • relN` is the scaled physical pair force. -/
theorem coreForce_radial (δ σ : ℝ) (N : ℕ) (x : Pos) (hx : x ≠ 0) :
    coreForce (coreRadius δ N) σ x = (‖coreForce (coreRadius δ N) σ x‖*‖x‖⁻¹) • x :=
  rs_coreForce_radial_gen _ _ x hx

end RepulsiveChaos
