module

public import ChaosF.Section7.Proofs.SignedIncrUniformProjection
public import ChaosF.Section7.Proofs.SignedIncrProjectMass

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6
open scoped ENNReal RealInnerProductSpace

/-- Microscopic derivative occupation for a perturbed fine-force path.
A uniform minimum projection speed gives the inverse-square core cost. -/
theorem signed_incr_derivative_cap_uniform (Bs : ℕ → ℝ) (Cf : ℝ) (hCf : 0 ≤ Cf) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ζ : ℝ → ℝ), Cutoff ζ → CutoffBound Cf ζ →
    ∀ ε ρ : ℝ, 0 < ε → ε ≤ ρ →
    ∀ D : Pos → Pos, ContDiff ℝ (⊤ : ℕ∞) D →
    (∀ x, ‖fderiv ℝ D x‖ ≤ Bs 1*((ρ+‖x‖)^3)⁻¹) →
    ∀ (Y : ℝ → Pos) (e : Pos), ‖e‖ = 1 → ∀ (a b w : ℝ), 0<w →
    ∀ g' : ℝ → ℝ,
    (∀ t ∈ Icc a b, HasDerivAt (fun u => inner ℝ e (Y u)) (g' t) t) →
    (∀ t ∈ Icc a b, w ≤ g' t) →
    (∫⁻ t in Icc a b, ENNReal.ofReal ‖fderiv ℝ (fun x => coreForce ζ ε x-D x) (Y t)‖) ≤ 
      ENNReal.ofReal (C/(w*ε^2)) := by
  obtain ⟨K,hK,hkernel⟩ := signed_incr_project_kernel_uniform Bs Cf hCf
  let U := ∫⁻ t, signedIncrProjProfile t
  have hU : U < ⊤ := signed_incr_proj_profile_mass
  refine ⟨K*(U.toReal+1),by positivity,?_⟩
  intro ζ hζ hζb ε ρ hε hρ D hD hB Y e he a b w hw g' hd hs
  let g := fun t => inner ℝ e (Y t)/ε
  let J := Icc a b
  have hspeed : 0 < w/ε := div_pos hw hε
  have hh := signed_incr_projection_mass g (fun t => g' t/ε) a b (w/ε) hspeed
    (fun t ht => (hd t ht).div_const ε)
    (fun t ht => div_le_div_of_nonneg_right (hs t ht) hε.le) signedIncrProjProfile
  have hinv : (ENNReal.ofReal (w/ε))⁻¹ * ENNReal.ofReal (w/ε)=1 :=
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hspeed).ne' ENNReal.ofReal_ne_top
  have hmass : (∫⁻ t in J,signedIncrProjProfile (g t)) ≤ ENNReal.ofReal (ε/w)*U := by
    calc
      _ = (ENNReal.ofReal (w/ε))⁻¹ *
          (ENNReal.ofReal (w/ε)*(∫⁻ t in J,signedIncrProjProfile (g t))) := by
        rw [←mul_assoc,hinv,one_mul]
      _ ≤ (ENNReal.ofReal (w/ε))⁻¹*U := mul_le_mul' le_rfl hh
      _ = _ := by rw [←ENNReal.ofReal_inv_of_pos hspeed, inv_div]
  calc
    _ ≤ ∫⁻ t in J,ENNReal.ofReal (K/ε^3)*signedIncrProjProfile (g t) :=
      lintegral_mono fun t => hkernel ζ hζ hζb ε ρ hε hρ D hD hB e (Y t) he
    _ = ENNReal.ofReal (K/ε^3)*(∫⁻ t in J,signedIncrProjProfile (g t)) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (K/ε^3)*(ENNReal.ofReal (ε/w)*U) := mul_le_mul' le_rfl hmass
    _ ≤ ENNReal.ofReal (K*(U.toReal+1)/(w*ε^2)) := by
      rw [←ENNReal.ofReal_toReal hU.ne]
      rw [←ENNReal.ofReal_mul (by positivity : 0 ≤ ε/w),
        ←ENNReal.ofReal_mul (by positivity : 0 ≤ K/ε^3)]
      apply ENNReal.ofReal_le_ofReal
      have hP : 0 < w*ε^2 := by positivity
      calc
        _ = K*U.toReal/(w*ε^2) := by field_simp [hw.ne',hε.ne']
        _ ≤ _ := by
          rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hK.le) hP.le

end ChaosF.S7
