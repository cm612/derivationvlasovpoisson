module
public import RieszChaos.ProofsB.InfoData.VariantScaledEncounter
public import RieszChaos.ProofsB.InfoGram.EncounterModel

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped RealInnerProductSpace Interval

/-- Uniform positive encounter for variant kernels sufficiently close
to the Coulomb exponent. No relation between the exponent defect and
the encounter radius is needed in this renormalized gain. The cutoff
condition is exactly the requirement that the crossing remains outside it. -/
theorem w1_variant_encounter_gain (Wmax : ℝ) (hmax : 1 ≤ Wmax) :
    ∃ θ c₁ : ℝ,0<θ ∧ θ<1/100 ∧ 0<c₁ ∧ c₁<1 ∧
    ∀ α ρ : ℝ,∀ χ : ℝ → ℝ,VariantTailCutoff χ → (7/4 ≤ α ∧ α ≤ 2) → 0 ≤ ρ → 
    2-α ≤ 1/(24576*Wmax)  → 
    ∀ (A₀ e w : Pos) (r a b ℓ : ℝ) (A Y : ℝ → Pos),
      ‖e‖=1 → inner ℝ e w=0 → 1 ≤ ‖w‖ → ‖w‖ ≤ Wmax → 
      1 ≤ inner ℝ A₀ e → ‖A₀‖ ≤ 2 → 0<r → 0<ℓ → r ≤ c₁*ℓ → ℓ ≤ a → ℓ ≤ b → 
      2*ρ ≤ r/4 → ContinuousOn A (Icc (-a) b) → ContinuousOn Y (Icc (-a) b) → 
      (∀ s∈Icc (-a) b,‖A s-A₀‖ ≤ θ) → 
      (∀ s∈Icc (-a) b,‖Y s-(r • e+s • w)‖ ≤ θ*(r+|s|)) → 
      (1/(16*Wmax))*r^(1-α)  ≤  (∫ s in (-a)..b,inner ℝ (A s) (variantKernel α ρ χ (Y s))) ∧
      (∀ s∈Icc (-a) b,(r+|s|)/4 ≤ ‖Y s‖) ∧ ‖Y 0‖ ≤ 2*r := by
  obtain ⟨θ,c₁,hθ,hθ',hc₁,hc₁',H⟩ := infoGram_model_uniform 1 2 Wmax (by norm_num) (by norm_num) hmax
  refine ⟨θ,c₁,hθ,hθ',hc₁,hc₁',?_⟩
  intro α ρ χ hχ hα hρ hnear A₀ e w r a b ℓ A Y he hor hw hW hAe hAC hr hℓ hrℓ ha hb hcut hA hY hAe' hYe'
  have hgeom : (∀ s∈Icc (-a) b,(r+|s|)/4 ≤ ‖Y s‖) ∧ ‖Y 0‖ ≤ 2*r := by
    constructor
    · intro s hs
      have hh := tb_Y0_lower r s ‖w‖ hr.le hw e w he hor rfl
      have hy := norm_sub_norm_le (r • e+s • w) (Y s)
      rw [norm_sub_rev] at hy
      have hθ'' := mul_le_mul_of_nonneg_right (show θ ≤ 1/4 by linarith) (show 0 ≤ r+|s| by positivity)
      linarith [hYe' s hs]
    · have H' := hYe' 0 ⟨by linarith,by linarith⟩
      rw [zero_smul,add_zero,abs_zero,add_zero] at H'
      have h' := norm_sub_norm_le (Y 0) (r • e)
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,he,mul_one] at h'
      linarith [mul_le_mul_of_nonneg_right (show θ ≤ 1/4 by linarith) hr.le]
  have hAb (s : ℝ) (hs : s∈Icc (-a) b) : ‖A s‖ ≤ 3 := by
    have H := norm_le_insert' (A s) A₀
    linarith [hAe' s hs,hAC]
  have HC := H A₀ e w r a b ℓ A Y he hor hw hW hAe hAC hr hℓ hrℓ ha hb hA hY hAe' hYe'
  have Hcompare := w1_variant_scaled_impulse_compare hχ hα hρ hr (by linarith) (by linarith) hcut
    A Y hA hY hAb hgeom.1
  have hd : 1536*(2-α) ≤ 1/(16*Wmax) := by
    calc
      _ ≤ 1536*(1/(24576*Wmax)) := mul_le_mul_of_nonneg_left hnear (by norm_num)
      _=_ := by ring
  have Hmain := mul_le_mul_of_nonneg_left HC (Real.rpow_nonneg hr.le (2-α))
  have heq : r^(2-α)*(1/(8*Wmax*r))=(1/(8*Wmax))*r^(1-α) := by
    have he' : r^(2-α)/r=r^(1-α) := by
      have H := (Real.rpow_sub hr (2-α) 1).symm
      rw [Real.rpow_one] at H
      convert H using 2 <;> ring
    calc
      _=(1/(8*Wmax))*(r^(2-α)/r) := by ring
      _=_ := by rw [he']
  change r^(2-α)*(1/(8*Wmax*r)) ≤ _ at Hmain
  rw [heq] at Hmain
  have Herror := mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg hr.le (1-α))
  have Hlower := (abs_le.mp Hcompare).1
  refine ⟨?_,hgeom⟩
  have htw : (1/(8*Wmax))*r^(1-α)=2*((1/(16*Wmax))*r^(1-α)) := by ring
  rw [htw] at Hmain
  linarith

end RieszChaos.ProofsB
