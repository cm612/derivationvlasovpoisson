module

public import RieszChaos.ProofsB.InfoGram.BoundedSpatialPotential
public import RieszChaos.ProofsB.Dense.TwoTimeConvolution

/-! # The two inverse-square factors have a uniform inverse-distance majorant -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set
open scoped ENNReal

/-- The Coulomb composition gains one full radial power, with a
constant controlled by only the spatial density cap and mass. -/
theorem infoGram_bounded_spatial_pair (ρ : Pos→ℝ) (hm : Measurable ρ)
    (hρ₀ : ∀ y,0≤ρ y) (hρ : Integrable ρ) (hMass : (∫ y,ρ y)=1)
    {F : ℝ} (hF : 0≤F) (hcap : ∀ y,ρ y≤F) (x y : Pos) (hxy : x≠y) :
    let A (p : Pos) := ‖p-x‖^(-(2:ℝ))
    let B (p : Pos) := ‖p-y‖^(-(2:ℝ))
    let C := F*(72*Real.pi)+2*(F*(4*Real.pi)+1)+1
    Integrable (fun p=> (A p+1)*(B p+1)*ρ p) ∧
      (∫ p,(A p+1)*(B p+1)*ρ p)≤C*(1+‖x-y‖⁻¹) := by
  intro A B C
  have hA₀ (p) : 0≤A p := Real.rpow_nonneg (norm_nonneg _) _
  have hB₀ (p) : 0≤B p := Real.rpow_nonneg (norm_nonneg _) _
  have hAm : Measurable A := by dsimp [A]; fun_prop
  have hBm : Measurable B := by dsimp [B]; fun_prop
  have hAB : (∫⁻ p : Pos,ENNReal.ofReal (A p*B p)) ≤ ENNReal.ofReal (72*Real.pi/‖x-y‖) := by
    have he (p : Pos) : A p*B p=(‖p-x‖^2*‖p-y‖^2)⁻¹ := by
      dsimp [A,B]
      simp only [Real.rpow_neg (norm_nonneg _),Real.rpow_two,mul_inv]
    simpa only [he] using RieszChaos.Proofs.dense_uncut_double_coulomb x y hxy
  have hw : (∫⁻ p : Pos,ENNReal.ofReal (A p*B p*ρ p)) ≤
      ENNReal.ofReal (F*(72*Real.pi/‖x-y‖)) := by
    calc
      _ ≤ ∫⁻ p,ENNReal.ofReal F*ENNReal.ofReal (A p*B p) := by
        apply lintegral_mono
        intro p
        change ENNReal.ofReal (A p*B p*ρ p) ≤ ENNReal.ofReal F*ENNReal.ofReal (A p*B p)
        rw [← ENNReal.ofReal_mul hF,mul_comm F]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hcap p) (mul_nonneg (hA₀ p) (hB₀ p)))
      _ ≤ _ := by
        have hM : Measurable (fun p : Pos=>ENNReal.ofReal (A p*B p)) :=
          ENNReal.measurable_ofReal.comp (hAm.mul hBm)
        rw [lintegral_const_mul _ hM, ENNReal.ofReal_mul hF]
        exact mul_le_mul' le_rfl hAB
  have hnn (p) : 0≤A p*B p*ρ p := mul_nonneg (mul_nonneg (hA₀ p) (hB₀ p)) (hρ₀ p)
  have hi : Integrable (fun p => A p*B p*ρ p) := by
    refine ⟨((hAm.mul hBm).mul hm).aestronglyMeasurable,?_⟩
    change (∫⁻ p, ‖A p*B p*ρ p‖ₑ) < ⊤
    simp_rw [Real.eNorm_eq_ofReal_abs,abs_of_nonneg (hnn _)]
    exact hw.trans_lt ENNReal.ofReal_lt_top
  have hval : (∫ p,A p*B p*ρ p) ≤ F*(72*Real.pi/‖x-y‖) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hnn)] at hw
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity [Real.pi_pos])).mp hw
  obtain ⟨hAi,hAb⟩ := infoGram_bounded_spatial_potential ρ hm hρ₀ hρ hMass hF hcap x
  obtain ⟨hBi,hBb⟩ := infoGram_bounded_spatial_potential ρ hm hρ₀ hρ hMass hF hcap y
  have hAlign (p : Pos) : (A p+1)*(B p+1)*ρ p = A p*B p*ρ p+ρ p*A p+ρ p*B p+ρ p := by ring
  have hAi' : Integrable (fun p=>ρ p*A p) := by simpa only [A,norm_sub_rev] using hAi
  have hBi' : Integrable (fun p=>ρ p*B p) := by simpa only [B,norm_sub_rev] using hBi
  have hAb' : (∫ p,ρ p*A p)≤F*(4*Real.pi)+1 := by simpa only [A,norm_sub_rev] using hAb
  have hBb' : (∫ p,ρ p*B p)≤F*(4*Real.pi)+1 := by simpa only [B,norm_sub_rev] using hBb
  simp_rw [hAlign]
  refine ⟨((hi.add hAi').add hBi').add hρ,?_⟩
  have e₁ := integral_add ((hi.add hAi').add hBi') hρ
  have e₂ := integral_add (hi.add hAi') hBi'
  have e₃ := integral_add hi hAi'
  simp only [Pi.add_apply] at e₁ e₂ e₃
  rw [e₁,e₂,e₃,hMass]
  have hn : 0≤‖x-y‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  have h1 : 0≤F*(72*Real.pi) := by positivity [Real.pi_pos]
  have h2 : 0≤2*(F*(4*Real.pi)+1)+1 := by positivity [Real.pi_pos]
  dsimp [C]
  rw [div_eq_mul_inv] at hval
  nlinarith only [hval,hAb',hBb',h1,h2, mul_nonneg h2 hn]

end RieszChaos.ProofsB
