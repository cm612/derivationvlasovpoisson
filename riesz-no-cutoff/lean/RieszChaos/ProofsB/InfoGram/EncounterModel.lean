module

public import RieszChaos.Proofs.TbModel

/-! # Uniform encounter constants over a bounded range of relative speeds -/

@[expose] public section
namespace RieszChaos
open Set MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

/-- Normalize the relative speed by changing the crossing clock. The radius
and velocity tolerances are uniform for speeds between one and a fixed cap. -/
theorem infoGram_model_uniform (κ C Wmax : ℝ) (hκ : 0 < κ) (hC : 0 ≤ C) (hmax : 1 ≤ Wmax) :
    ∃ θ c₁ : ℝ, 0 < θ ∧ θ < 1/100 ∧ 0 < c₁ ∧ c₁ < 1 ∧
      ∀ (A₀ e w : Pos) (r a b ℓ : ℝ) (A Y : ℝ → Pos),
        ‖e‖ = 1 → ⟪e,w⟫_ℝ = 0 → 1 ≤ ‖w‖ → ‖w‖ ≤ Wmax →
        κ ≤ ⟪A₀,e⟫_ℝ → ‖A₀‖ ≤ C → 0 < r → 0 < ℓ → r ≤ c₁*ℓ → ℓ ≤ a → ℓ ≤ b →
        ContinuousOn A (Icc (-a) b) → ContinuousOn Y (Icc (-a) b) →
        (∀ s ∈ Icc (-a) b, ‖A s-A₀‖ ≤ θ) →
        (∀ s ∈ Icc (-a) b, ‖Y s-(r • e+s • w)‖ ≤ θ*(r+|s|)) →
        κ/(8*Wmax*r) ≤ ∫ s in (-a)..b, ⟪A s, rieszKernel 2 (Y s)⟫_ℝ := by
  obtain ⟨θ,c₀,c₁,hθ,hθs,hc₀,hc₁,hc₁s,H⟩ := tb_model κ C 1 hκ hC le_rfl
  refine ⟨θ,c₁,hθ,hθs,hc₁,hc₁s,?_⟩
  intro A₀ e w r a b ℓ A Y he hor hw hW hAe hAC hr hℓ hrℓ ha hb hA hY hAe' hYe'
  set W := ‖w‖
  have hWpos : 0 < W := by linarith
  let wn := W⁻¹ • w
  let p : ℝ → ℝ := fun s => s/W
  have hp (s) (hs : s ∈ Icc ((-a)*W) (b*W)) : p s ∈ Icc (-a) b :=
    ⟨(le_div_iff₀ hWpos).2 hs.1,(div_le_iff₀ hWpos).2 hs.2⟩
  have hpc : Continuous p := continuous_id.div_const W
  have hnorm : ‖wn‖ = 1 := by
    rw [show wn = W⁻¹ • w from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hWpos),
      ← show W = ‖w‖ from rfl,inv_mul_cancel₀ hWpos.ne']
  have hort : ⟪e,wn⟫_ℝ = 0 := by simp [wn,inner_smul_right,hor]
  have hscale : ℓ ≤ ℓ*W := le_mul_of_one_le_right hℓ.le hw
  have hrr : r ≤ c₁*(ℓ*W) := hrℓ.trans (mul_le_mul_of_nonneg_left hscale hc₁.le)
  have hclose (s) (hs : s ∈ Icc (-(a*W)) (b*W)) :
      ‖Y (p s)-(r • e+s • wn)‖ ≤ θ*(r+|s|) := by
    have hmem := hp s (by simpa only [neg_mul] using hs)
    have hcmp : |p s| ≤ |s| := by
      simp only [p,abs_div,abs_of_pos hWpos]
      exact div_le_self (abs_nonneg _) hw
    have heq : s • wn = p s • w := by simp [wn,p,smul_smul,div_eq_mul_inv]
    rw [heq]
    exact (hYe' (p s) hmem).trans (mul_le_mul_of_nonneg_left (by linarith [hcmp]) hθ.le)
  have hm : MapsTo p (Icc (-(a*W)) (b*W)) (Icc (-a) b) :=
    fun s hs => hp s (by simpa only [neg_mul] using hs)
  have H' := (H A₀ e wn r (a*W) (b*W) (ℓ*W) (A ∘ p) (Y ∘ p) he hort hnorm hAe hAC hr
    (mul_pos hℓ hWpos) hrr (mul_le_mul_of_nonneg_right ha hWpos.le)
    (mul_le_mul_of_nonneg_right hb hWpos.le) (hA.comp hpc.continuousOn hm)
    (hY.comp hpc.continuousOn hm) (fun s hs => hAe' _ (hm hs)) hclose).1
  have hsub : (∫ s in (-(a*W))..(b*W), ⟪A (p s),rieszKernel 2 (Y (p s))⟫_ℝ) =
      W * (∫ s in (-a)..b, ⟪A s,rieszKernel 2 (Y s)⟫_ℝ) := by
    rw [← neg_mul]
    simpa only [p, smul_eq_mul, mul_div_cancel_right₀ _ hWpos.ne'] using
      (intervalIntegral.integral_comp_div (f := fun s => ⟪A s,rieszKernel 2 (Y s)⟫_ℝ)
        (a := (-a)*W) (b := b*W) (c := W) hWpos.ne')
  change 2*(κ/(2*(1+1)^3))/r ≤ (∫ s in (-(a*W))..(b*W),
    ⟪A (p s),rieszKernel 2 (Y (p s))⟫_ℝ) at H'
  rw [hsub] at H'
  have H'' : κ/(8*W*r) ≤ ∫ s in (-a)..b, ⟪A s,rieszKernel 2 (Y s)⟫_ℝ := by
    rw [show κ/(8*W*r) = (2*(κ/(2*(1+1)^3))/r)/W by ring]
    exact (div_le_iff₀ hWpos).2 (by simpa only [mul_comm] using H')
  refine le_trans ?_ H''
  exact div_le_div_of_nonneg_left hκ.le (by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW (by norm_num)) hr.le)

end RieszChaos
