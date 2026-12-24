module
public import RepulsiveChaos.Fast.Impact.ShellSeries

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

/-- Radius shells summed with a convergent R^{-1/2} tail. The small-c
geometry is explicit, to share the same choice with the impact estimate. -/
theorem shell_budget_of_geometry {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho c L C K : ℝ) (hL : 0 ≤ L) (hC : 0 ≤ C) (hK : 1 ≤ K)
    (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1/2:ℝ) 1)
    (hσ : p.sigma ≤ 1/2)
    (hrow : ∀ τ ∈ Icc 0 (H*s), ∀ i : Fin n, (∑ j,shellQ p a H s rho c τ i j) ≤ L)
    (hgeom : ∀ τ ∈ Icc 0 (H*s), ∀ i j, 0 < goodDuration p a H s rho c τ i j →
      1/(K*goodDuration p a H s rho c τ i j) ≤ ‖scaledW a H τ i j‖ ∧ ‖scaledW a H τ i j‖ ≤ 2)
    (hCube : ∀ R > 0, ∀ k : Fin 3, ∀ offset : Pos, (∫⁻ τ in Icc 0 (H*s), ∑' b : Frame, ∑' Q : Frame,
      ENNReal.ofReal ((cubeMatrix p a (pressurePlane k) H τ b (cubeLabels a H τ R offset b Q)).det^(1/2:ℝ))) ≤
      ENNReal.ofReal (C*R*(stressJReal p a s)^(3/2:ℝ))) :
    (∫⁻ τ in Icc 0 (H*s), forceDirPart p a H s rho c
      (fun τ i l => (1/(p.N:ℝ) ≤ scaledR a H τ i l ∧ scaledR a H τ i l < 1 ∨
        1 ≤ scaledR a H τ i l) ∧ ‖scaledW a H τ i l‖ ≤ 1) τ) ≤
      ENNReal.ofReal (20736*L*C*K*((p.N:ℝ)^(p.sigma/2)*Real.sqrt p.lam*(stressJReal p a s)^(3/2:ℝ))) := by
  have hH1 := hH.choose_spec.2.1
  have hJ : 0 ≤ stressJReal p a s := ENNReal.toReal_nonneg
  have hconst : 0 ≤ 2304*L*C*K*(stressJReal p a s)^(3/2:ℝ) := by positivity
  have hterm (m : ℕ) : (∫⁻ τ in Icc 0 (H*s), forceDirPart p a H s rho c (shellPredicate p a H m) τ) ≤
      ENNReal.ofReal (2304*L*C*K*(stressJReal p a s)^(3/2:ℝ)) *
        ENNReal.ofReal (shellWeight p H m*shellRadius m) := by
    have hR := shellRadius_ge_one m
    have hb := shell_force_integral p a ha H s rho c (shellRadius m) L C K (shellWeight p H m) hR hL hC hK
      (shellWeight_nonneg p H m) hH hs hrho hrow hgeom (shellPredicate p a H m)
      (fun τ _ i l h => shellPredicate_radius p a H τ m i l h)
      (fun τ _ i l _ h => shellPredicate_force p a ha.valid H τ hH1 hσ m i l h)
      (hCube _ (by linarith))
    refine hb.trans_eq ?_
    rw [← ENNReal.ofReal_mul hconst]
    congr 1
    ring
  calc
    _ ≤ ∫⁻ τ in Icc 0 (H*s), ∑' m : ℕ, forceDirPart p a H s rho c (shellPredicate p a H m) τ :=
      lintegral_mono (forceDirPart_shell_cover p a H s rho c)
    _ = ∑' m : ℕ, ∫⁻ τ in Icc 0 (H*s), forceDirPart p a H s rho c (shellPredicate p a H m) τ :=
      lintegral_tsum (fun m => forceDirPart_aemeasurable p a ha H s rho c hH hs _ (shellPredicate_meas p a ha H s hH hs m))
    _ ≤ ∑' m : ℕ, ENNReal.ofReal (2304*L*C*K*(stressJReal p a s)^(3/2:ℝ))*
          ENNReal.ofReal (shellWeight p H m*shellRadius m) := ENNReal.tsum_le_tsum hterm
    _ ≤ ENNReal.ofReal (2304*L*C*K*(stressJReal p a s)^(3/2:ℝ))*
          ENNReal.ofReal (9*Real.sqrt (ell p H)*(p.N:ℝ)^(p.sigma/2)) := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_right (shellWeight_sum p H ha.valid) _
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul hconst]
      apply ENNReal.ofReal_le_ofReal
      have hle : Real.sqrt (ell p H) ≤ Real.sqrt p.lam := by
        apply Real.sqrt_le_sqrt
        unfold ell
        exact div_le_self ha.valid.2.2.2.2.2.2.2.1.le (by nlinarith)
      calc
        _ ≤ (2304*L*C*K*(stressJReal p a s)^(3/2:ℝ))*(9*Real.sqrt p.lam*(p.N:ℝ)^(p.sigma/2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num)) (by positivity)) hconst
        _ = _ := by ring

end RepulsiveChaos
