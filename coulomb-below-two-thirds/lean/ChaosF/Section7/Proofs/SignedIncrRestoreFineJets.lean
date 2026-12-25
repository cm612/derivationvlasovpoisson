module

public import ChaosF.Section7.Proofs.SignedIncrRestoreCoreScale
public import ChaosF.Section4.FrameDefs
public import ChaosF.Section6.Proofs.PairCap

@[expose] public section
namespace ChaosF.S7
open S6 ChaosF.Proofs

/-- The fine force inherits the sharp derivative exponent at the inner
scale and Coulomb decay on the annulus. The constants are uniform in the
given quantitative core bound. -/
theorem signed_incr_restore_fine_jets (Cf : ℝ) (hCf : 0 ≤ Cf) (Bs : ℕ → ℝ)
    (j : ℕ) (hj : j ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Pred} {N : ℕ}, Cutoff F.E.ζ →
      CutoffBound Cf F.E.ζ → 0 < F.E.ε N → F.E.ε N ≤ scRho N →
      IsSmoothed Bs (F.E.K N) (scRho N) F.Kt → ∀ x : Pos, x ≠ 0 →
      ‖iteratedFDeriv ℝ j (fineK F.E F.Kt N) x‖ ≤
        C*((max (F.E.ε N) ‖x‖)^(2+j))⁻¹*
          (1+((F.E.ε N)/‖x‖)^(sigmaStar+(j:ℝ)-1)) := by
  obtain ⟨C,hC,hK⟩ := signed_incr_restore_core_scaled_jets Cf hCf j hj
  let B := max 0 (Bs j)
  have hB : 0 ≤ B := le_max_left _ _
  refine ⟨C+B,by positivity,?_⟩
  intro F N hζ hζb hε hερ hsm x hx
  let ε := F.E.ε N
  let ρ := scRho N
  let K := coreForce F.E.ζ ε
  have hε₀ : 0 < ε := hε
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hCore : ContDiffAt ℝ (j : ℕ) K x :=
    (restore_core_contDiffAt hζ hε₀ hx).of_le (by simp)
  have hSmooth : ContDiffAt ℝ (j : ℕ) F.Kt x :=
    (hsm.smooth.of_le (by simp)).contDiffAt
  have hK₀ := hK F.E.ζ hζ hζb ε hε₀ x hx
  have hB₀ := hsm.bounds j x
  have he : -(2+(j:ℝ)) = -((2+j:ℕ):ℝ) := by push_cast; ring
  rw [he,Real.rpow_neg (add_nonneg (hε.le.trans hερ) (norm_nonneg x)),Real.rpow_natCast] at hB₀
  let V := ((max ε ‖x‖)^(2+j))⁻¹
  let W := 1+(ε/‖x‖)^(sigmaStar+(j:ℝ)-1)
  have hV : 0 ≤ V := inv_nonneg.mpr (pow_nonneg (hε₀.le.trans (le_max_left _ _)) _)
  have hw : 1 ≤ W := le_add_of_nonneg_right (by positivity)
  have hB₁ : ‖iteratedFDeriv ℝ j F.Kt x‖ ≤ B*V := by
    have hM : max ε ‖x‖ ≤ ρ+‖x‖ :=
      max_le (by change ε ≤ ρ at hερ; linarith) (le_add_of_nonneg_left (hε.le.trans hερ))
    refine hB₀.trans ?_
    exact mul_le_mul (le_max_right _ _) (inv_anti₀ (pow_pos (hε₀.trans_le (le_max_left _ _)) _)
      (pow_le_pow_left₀ (hε₀.le.trans (le_max_left _ _)) hM _)) (inv_nonneg.mpr (pow_nonneg (add_nonneg (hε.le.trans hερ) (norm_nonneg x)) _)) hB
  change ‖iteratedFDeriv ℝ j (K-F.Kt) x‖ ≤ (C+B)*V*W
  rw [iteratedFDeriv_sub_apply hCore hSmooth]
  calc
    _ ≤ C*V*W+B*V := (norm_sub_le _ _).trans (add_le_add hK₀ hB₁)
    _ ≤ C*V*W+B*V*W := add_le_add le_rfl (le_mul_of_one_le_right (mul_nonneg hB hV) hw)
    _ = _ := by ring

end ChaosF.S7
