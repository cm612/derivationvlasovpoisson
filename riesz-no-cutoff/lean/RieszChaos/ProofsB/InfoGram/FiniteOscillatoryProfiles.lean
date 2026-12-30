module

public import RieszChaos.ProofsB.InfoData.PerturbScore
public import RieszChaos.ProofsB.InfoGram.OscillatoryStable

/-! # The transported velocity score can be made uniformly accurate by shrinking τ -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set
open scoped RealInnerProductSpace

theorem fixed_finite_shrunken_score (M : ℕ) (C : ℕ→ℝ) :
    ∃ τ₀ K : ℝ, 0<τ₀ ∧ 0<K ∧
      ∀ L : ℝ, 1≤L → ∀ (m ell : ℕ) (a : ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ),
      ∀ H : W1PerturbInput M m ell a C B h, ∀ η∈doubledParameterBox a ell,
      ∃ (f : ℝ→Phase→ℝ) (φ : ℝ→ℝ→Phase→Phase),
        f 0=w1PerturbDatum L B h η ∧ IsFixedClassicalVlasovOn 2 (τ₀/L) f ∧
        CoulombCutoff.IsVlasovCharacteristic 1 f φ ∧
        (∀ t∈fixedTimeInterval (τ₀/L),∀ z,f t z=w1PerturbDatum L B h η (φ 0 t z)) ∧
        (∀ t z,0<f t z) ∧ (∀ t,∫ z,f t z=1) ∧
        (∀ t x,|spatialDensity f t x|≤K ∧ ‖rieszField 2 f t x‖≤K ∧
          ‖fderiv ℝ (rieszField 2 f t) x‖≤K*L) ∧
        ∀ τ,0<τ→τ≤τ₀→∀ t∈fixedTimeInterval (τ/L),∀ z,
          ‖L⁻¹ • velocityScore f t z-Real.cos (L*(velocity z) 0) • infoGram_axis‖≤K*(L⁻¹+τ) := by
  obtain ⟨τ₀,K,hτ₀,hK,Hsol⟩ := w1_perturb_classical_global M C
  let D := 2+3*|C 1|+(1+K)
  let R := D*Real.exp ((1+K)*τ₀)+K
  have hD : 0≤D := by dsimp [D]; positivity
  have hR : 0≤R := by dsimp [R]; positivity
  let U := K+R
  have hU : 0<U := add_pos_of_pos_of_nonneg hK hR
  refine ⟨τ₀,U,hτ₀,hU,?_⟩
  intro L hL m ell a B h H η hη
  have hLp : 0<L := zero_lt_one.trans_le hL
  obtain ⟨f,φ,h0,hCl,hφ,hTr,hPos,hMass,hGc,hGd,hDG,hFields⟩ :=
    Hsol L hL m ell a B h H η hη
  have hKU : K≤U := le_add_of_nonneg_right hR
  refine ⟨f,φ,h0,hCl,hφ,hTr,hPos,hMass,fun t x=>⟨((hFields t x).1.trans hKU),
    ((hFields t x).2.1.trans hKU),((hFields t x).2.2.trans (mul_le_mul_of_nonneg_right hKU hLp.le))⟩,?_⟩
  intro τ hτ hτ' t ht z
  have hτL : τ/L≤τ₀/L := div_le_div_of_nonneg_right hτ' hLp.le
  have h := w1_perturb_score_on_flow H η hη L τ K hL hτ hK f φ hφ
    (fun s hs=>hTr s ⟨hs.1,hs.2.trans hτL⟩) hPos hGc hGd hDG
    (fun s x=>(hFields s x).2.1) (fun s x=>(hFields s x).2.2) t ht z
  have h₁ : (2+3*|C 1|)*Real.exp ((1+K)*τ)+(1+K)*Real.exp ((1+K)*τ)+K≤R := by
    rw [←add_mul]
    dsimp [R]
    change D*Real.exp ((1+K)*τ)+K ≤ D*Real.exp ((1+K)*τ₀)+K
    exact add_le_add (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ' (show 0≤1+K by positivity))) hD) le_rfl
  have hEq : L⁻¹ • (velocityScore f t z-(L*Real.cos (L*(velocity z) 0)) • infoGram_axis)=
      L⁻¹ • velocityScore f t z-Real.cos (L*(velocity z) 0) • infoGram_axis := by
    rw [smul_sub,smul_smul,←mul_assoc,inv_mul_cancel₀ hLp.ne',one_mul]
  change ‖velocityScore f t z-(L*Real.cos (L*(velocity z) 0)) • infoGram_axis‖≤_ at h
  rw [←hEq,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hLp.le)]
  calc
    _ ≤ L⁻¹*(R*(1+τ*L)) := mul_le_mul_of_nonneg_left (h.trans
      (mul_le_mul_of_nonneg_right h₁ (by positivity))) (inv_nonneg.mpr hLp.le)
    _ = R*(L⁻¹+τ) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK.le) (by positivity)

end RieszChaos.ProofsB
