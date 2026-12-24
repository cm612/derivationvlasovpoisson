module
public import ChaosF.Section6.Proofs.RestoreFineDerivative
public import ChaosF.Section6.Proofs.RestoreTranslationVolume

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory ChaosF.Proofs
open scoped ENNReal

theorem restore_fine_size {F : Pred} {N : ℕ} {Bs : ℕ → ℝ}
    (hζ : Cutoff F.E.ζ) (hε : 0 < F.E.ε N) (hρ : F.E.ε N ≤ scRho N)
    (hs : IsSmoothed Bs (F.E.K N) (scRho N) F.Kt) (x : Pos) :
    ‖fineK F.E F.Kt N x‖ ≤ (2+max 0 (Bs 0))*(‖x‖^2)⁻¹ := by
  by_cases hx : x = 0
  · subst x
    obtain ⟨g,hg⟩ := hs.radial
    have h0 : F.Kt 0 = 0 := (hg 0).trans (smul_zero _)
    change ‖coreForce F.E.ζ (F.E.ε N) 0 - F.Kt 0‖ ≤ _
    simp [coreForce,h0]
  · have hh := cap_fine_bound hζ hs hε hρ x
    exact hh.trans (by
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply inv_anti₀ (pow_pos (norm_pos_iff.mpr hx) 2)
      exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2)

/-- A nonnegative majorant for translating the fine force, with its
Lebesgue mass bounded on the actual core and outer scales. -/
theorem restore_fine_weight {ζ : ℝ → ℝ} (hζ : Cutoff ζ) (Bs : ℕ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Pred) (N : ℕ), F.E.ζ = ζ →
      ∀ (hε : 0 < F.E.ε N) (heρ : F.E.ε N ≤ scRho N),
      IsSmoothed Bs (F.E.K N) (scRho N) F.Kt → ∀ d ≥ 0,
      ∃ G : Pos → ℝ, Measurable G ∧ (∀ x, 0 ≤ G x) ∧
        (∀ x y, ‖x-y‖ ≤ d → ‖fineK F.E F.Kt N x-fineK F.E F.Kt N y‖ ≤ G x+G y) ∧
        (∫⁻ x, ENNReal.ofReal (G x)) ≤ ENNReal.ofReal
          (16*Real.pi*(2+max 0 (Bs 0))*d + 8*C*d*(256*Real.pi*
            (Real.logb 2 ((2*scRho N)/(F.E.ε N))+2)+16*Real.pi)) := by
  obtain ⟨C,hC,hder⟩ := restore_fine_fderiv hζ Bs
  refine ⟨C,hC,?_⟩
  intro F N hcut hε heρ hsm d hd
  have hζF : Cutoff F.E.ζ := by rw [hcut]; exact hζ
  let D := fineK F.E F.Kt N
  let G := restoreTranslationKernel D C (F.E.ε N) (scRho N) d
  have hD : Measurable D := ((pi_core_continuous hζF hε).sub hsm.smooth.continuous).measurable
  have hdiff (x : Pos) (hx : x ≠ 0) :
      DifferentiableAt ℝ D x ∧ ‖fderiv ℝ D x‖ ≤
        C*((max (F.E.ε N) ‖x‖)^3)⁻¹*(1+F.E.ε N/‖x‖) := by
    have hs : IsSmoothed Bs (coreForce ζ (F.E.ε N)) (scRho N) F.Kt := by
      rw [←hcut]
      exact hsm
    have he : D = fun y => coreForce ζ (F.E.ε N) y - F.Kt y := by
      funext y
      change coreForce F.E.ζ (F.E.ε N) y - F.Kt y = _
      rw [hcut]
    rw [he]
    exact hder (F.E.ε N) (scRho N) hε heρ F.Kt hs x hx
  refine ⟨G,restore_translation_measurable hD _ _ _ _,restore_translation_nonneg D _ _ _ _ hC.le hε hd,?_,?_⟩
  · exact restore_translation_pointwise D _ _ _ _ hC.le hε hd hdiff
      (fun _ hx => cap_fine_support hζF hsm hε heρ hx)
  · exact restore_translation_mass D hD _ _ _ _ _ hC.le (by positivity) hε heρ hd
      (restore_fine_size hζF hε heρ hsm)

end ChaosF.S6
