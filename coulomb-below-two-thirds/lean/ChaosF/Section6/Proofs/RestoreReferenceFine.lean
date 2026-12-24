module
public import ChaosF.Section6.Proofs.RestoreFineDerivative
public import ChaosF.Section6.Proofs.PairCapKernel
public import ChaosF.Section6.Proofs.RestoreTranslationVolume
public import ChaosF.Section6.Proofs.RestoreUniformFine
public import ChaosF.Setting.Sanity

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory ChaosF.Proofs
open scoped ENNReal

/-- Bounds suitable for translating the fine force on a segment away
from the origin; the extra inverse first power is integrable in 3D. -/
theorem restore_ref_fine_fderiv {ζ : ℝ → ℝ} (hζ : Cutoff ζ) (Bs : ℕ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε ρ : ℝ), 0 < ε → ε ≤ ρ →
      ∀ Kt : Pos → Pos, ContDiff ℝ (⊤ : ℕ∞) Kt →
      (∀ x, ‖fderiv ℝ Kt x‖ ≤ Bs 1 * ((ρ+‖x‖)^3)⁻¹) →
      ∀ x : Pos, x ≠ 0 →
        DifferentiableAt ℝ (fun y => coreForce ζ ε y-Kt y) x ∧
        ‖fderiv ℝ (fun y => coreForce ζ ε y-Kt y) x‖ ≤
          C*((max ε ‖x‖)^3)⁻¹*(1+ε/‖x‖) := by
  obtain ⟨C,hC,hcore⟩ := restore_core_fderiv hζ
  refine ⟨C+max 0 (Bs 1),by positivity,?_⟩
  intro ε ρ hε heρ Kt hKt hbound x hx
  have h1 := (restore_core_contDiffAt hζ hε hx).differentiableAt (by simp)
  have h2 := hKt.differentiable (by simp) x
  refine ⟨h1.sub h2,?_⟩
  change ‖fderiv ℝ (coreForce ζ ε - Kt) x‖ ≤ _
  rw [fderiv_sub h1 h2]
  have hρ := hε.trans_le heρ
  have hb := hbound x
  have hh : ‖fderiv ℝ Kt x‖ ≤ max 0 (Bs 1)*((max ε ‖x‖)^3)⁻¹ := by
    refine hb.trans ((mul_le_mul_of_nonneg_right (le_max_right 0 (Bs 1)) (by positivity)).trans ?_)
    apply mul_le_mul_of_nonneg_left _ (le_max_left _ _)
    apply inv_anti₀ (pow_pos (hε.trans_le (le_max_left _ _)) 3)
    exact pow_le_pow_left₀ (by positivity) (max_le (by linarith [norm_nonneg x]) (by linarith)) 3
  refine (norm_sub_le _ _).trans ?_
  calc
    _ ≤ C*((max ε ‖x‖)^3)⁻¹*(1+ε/‖x‖) +
        max 0 (Bs 1)*((max ε ‖x‖)^3)⁻¹ := add_le_add (hcore ε hε x hx) hh
    _ ≤ C*((max ε ‖x‖)^3)⁻¹*(1+ε/‖x‖) +
        max 0 (Bs 1)*((max ε ‖x‖)^3)⁻¹*(1+ε/‖x‖) :=
      add_le_add le_rfl (le_mul_of_one_le_right (by positivity) (by simp [div_nonneg hε.le (norm_nonneg x)]))
    _ = _ := by ring

/-- The fixed reference kernel plus the uniformly controlled change
of transition profile yields a bound uniform in the environment. -/
theorem restore_uniform_fine_weight (Bs : ℕ → ℝ) :
    ∃ C C₀ : ℝ, 0 < C ∧ 0 < C₀ ∧
      ∀ (E : Env) (Kt : Pos → Pos) (N : ℕ), Cutoff E.ζ →
      ∀ (hε : 0 < E.ε N) (heρ : E.ε N ≤ scRho N),
      IsSmoothed Bs (E.K N) (scRho N) Kt → ∀ d ≥ 0,
      ∃ G : Pos → ℝ, Measurable G ∧ (∀ x, 0 ≤ G x) ∧
        (∀ x y, ‖x-y‖ ≤ d → ‖fineK E Kt N x-fineK E Kt N y‖ ≤ G x+G y) ∧
        (∫⁻ x, ENNReal.ofReal (G x)) ≤ ENNReal.ofReal
          (16*Real.pi*(2+max 0 (Bs 0))*d + 8*C*d*(256*Real.pi*
            (Real.logb 2 ((2*scRho N)/(E.ε N))+2)+16*Real.pi) + C₀*d) := by
  obtain ⟨ζ₀,hζ₀⟩ := exists_cutoff
  obtain ⟨C,hC,href⟩ := restore_ref_fine_fderiv hζ₀ Bs
  obtain ⟨C₀,hC₀,hcorr⟩ := restore_uniform_core_correction
  refine ⟨C,C₀,hC,hC₀,?_⟩
  intro E Kt N hζ hε heρ hsm d hd
  let ε := E.ε N
  let ρ := scRho N
  let D (x : Pos) := coreForce ζ₀ ε x-Kt x
  let R (x : Pos) := coreForce E.ζ ε x-coreForce ζ₀ ε x
  let W := restoreTranslationKernel D C ε ρ d
  obtain ⟨V,hVm,hV₀,hV,hVi⟩ := hcorr E.ζ ζ₀ hζ hζ₀ ε hε d hd
  have hDm : Measurable D := ((pi_core_continuous hζ₀ hε).sub hsm.smooth.continuous).measurable
  have hWm := restore_translation_measurable hDm C ε ρ d
  have hW₀ := restore_translation_nonneg D C ε ρ d hC.le hε hd
  have hρ := hε.trans_le heρ
  have hder (x : Pos) : ‖fderiv ℝ Kt x‖ ≤ Bs 1*((ρ+‖x‖)^3)⁻¹ := by
    have hh := hsm.bounds 1 x
    simp only [norm_iteratedFDeriv_one,Nat.cast_one,ρ] at hh ⊢
    norm_num at hh
    exact hh
  have hsize (x : Pos) : ‖D x‖ ≤ (2+max 0 (Bs 0))*(‖x‖^2)⁻¹ := by
    by_cases hx : x = 0
    · subst x
      obtain ⟨g,hg⟩ := hsm.radial
      have h0 : Kt 0 = 0 := (hg 0).trans (smul_zero _)
      simp [D,coreForce,h0]
    · have hn := norm_pos_iff.mpr hx
      have hk := hsm.bounds 0 x
      simp only [norm_iteratedFDeriv_zero,Nat.cast_zero,add_zero] at hk
      rw [Real.rpow_neg (by positivity : 0 ≤ scRho N+‖x‖),Real.rpow_two] at hk
      have hfk : ‖Kt x‖ ≤ max 0 (Bs 0)*(‖x‖^2)⁻¹ := by
        refine hk.trans ((mul_le_mul_of_nonneg_right (le_max_right 0 (Bs 0)) (by positivity)).trans ?_)
        apply mul_le_mul_of_nonneg_left _ (le_max_left _ _)
        apply inv_anti₀ (pow_pos hn 2)
        exact pow_le_pow_left₀ hn.le (by linarith) 2
      have hc : ‖coreForce ζ₀ ε x‖ ≤ 2*(‖x‖^2)⁻¹ := by
        refine (cap_core_bound hζ₀ hε x).trans ?_
        rw [div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact inv_anti₀ (pow_pos hn 2) (pow_le_pow_left₀ hn.le (le_max_right _ _) 2)
      exact (norm_sub_le _ _).trans ((add_le_add hc hfk).trans_eq (by ring))
  have hzero (x : Pos) (hx : ρ ≤ ‖x‖) : D x = 0 := by
    unfold D
    rw [coreForce_eq_kernel hζ₀ hε (heρ.trans hx),hsm.outside x hx,sub_self]
  have hW := restore_translation_pointwise D C ε ρ d hC.le hε hd
    (href ε ρ hε heρ Kt hsm.smooth hder) hzero
  have hWi := restore_translation_mass D hDm C (2+max 0 (Bs 0)) ε ρ d hC.le
    (by positivity) hε heρ hd hsize
  refine ⟨fun x => W x+V x,hWm.add hVm,fun x => add_nonneg (hW₀ x) (hV₀ x),?_,?_⟩
  · intro x y hxy
    change ‖(coreForce E.ζ ε x-Kt x)-(coreForce E.ζ ε y-Kt y)‖ ≤ _
    have heq : (coreForce E.ζ ε x-Kt x)-(coreForce E.ζ ε y-Kt y) =
        (D x-D y)+(R x-R y) := by unfold D R; abel
    rw [heq]
    exact (norm_add_le _ _).trans ((add_le_add (hW x y hxy) (hV x y hxy)).trans_eq (by ring))
  · change (∫⁻ x, ENNReal.ofReal (W x+V x)) ≤ _
    rw [show (fun x : Pos => ENNReal.ofReal (W x+V x)) =
      (fun x => ENNReal.ofReal (W x)+ENNReal.ofReal (V x)) from
        funext fun x => ENNReal.ofReal_add (hW₀ x) (hV₀ x),
      lintegral_add_left hWm.ennreal_ofReal]
    have hlog : 0 ≤ Real.logb 2 (2*ρ/ε) :=
      Real.logb_nonneg (by norm_num : (1:ℝ) < 2) ((le_div_iff₀ hε).mpr (by linarith))
    exact (add_le_add hWi hVi).trans_eq (by
      rw [←ENNReal.ofReal_add (by positivity) (by positivity)])

end ChaosF.S6
