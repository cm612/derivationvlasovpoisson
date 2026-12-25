module

public import RieszChaos.ProofsB.Mid.MidVariation

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Set MeasureTheory
open scoped ENNReal NNReal
set_option backward.isDefEq.respectTransparency false

/-- The first midpoint smallness inequality controls all three constants
needed in the common-velocity change of variables: displacement, fibre
Lipschitz constant, and spatial shell displacement. The Lipschitz estimate
is taken with its exact analytic scale; no extra power of N is used. -/
theorem mid_translation_scale_small {N : ℕ} {c ν L d C K : ℝ}
    (hN : 0<N) (hc : 0<c) (hν : 0<ν) (hL : 0≤L) (hL1 : L≤1)
    (hC : 0≤C) (hK : 0≤K)
    (hsmall : (1+C+K*C) * ((c^(-1+d)+L^3*c^(-2+d))/((N:ℝ)*ν))≤1/4)
    (A : Phase×Phase→Pos) (hAm : Measurable A)
    (hA : ∀ p,‖A p‖≤C*c^(-1+d)/ν)
    (hAlip : ∀ x x' w v v' : Pos,
      ‖A ((x,v),(x',v+w))-A ((x,v'),(x',v'+w))‖≤
        C*(L+L^3*c^(-2+d)/ν)*‖v-v'‖)
    (hsmallL : C*L/(N:ℝ)≤1/4) :
    ∀ lam : ℝ,0≤lam→lam≤1→
      let δ : Phase×Phase→Pos := fun p=> (lam/(N:ℝ)) • A p
      Measurable δ ∧
      (∀ x x' w,LipschitzWith (1/2 : ℝ≥0) (fun v=>δ ((x,v),(x',v+w)))) ∧
      (∀ p,‖δ p‖≤1) ∧
      (∀ p,K*L^3*‖δ p‖≤c/2) := by
  intro lam hlam hlam1 δ
  have hN0 : 0<(N:ℝ) := by exact_mod_cast hN
  let a := c^(-1+d)/((N:ℝ)*ν)
  let b := L^3*c^(-2+d)/((N:ℝ)*ν)
  have ha : 0≤a := by unfold a; positivity
  have hb : 0≤b := by unfold b; positivity
  have hs : (1+C+K*C)*(a+b)≤1/4 := by
    convert hsmall using 1
    unfold a b
    ring
  have hsA : C*a≤1/4 := by nlinarith [mul_nonneg hC hb,mul_nonneg (mul_nonneg hK hC) (add_nonneg ha hb)]
  have hsB : C*b≤1/4 := by nlinarith [mul_nonneg hC ha,mul_nonneg (mul_nonneg hK hC) (add_nonneg ha hb)]
  have hsK : K*C*b≤1/4 := by nlinarith [mul_nonneg (mul_nonneg hK hC) ha,mul_nonneg hC (add_nonneg ha hb)]
  have hnorm (p : Phase×Phase) : ‖δ p‖≤C*a := by
    change ‖(lam/(N:ℝ)) • A p‖≤_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have hh := mul_le_mul_of_nonneg_left (hA p) (show 0≤lam/(N:ℝ) by positivity)
    refine hh.trans ?_
    have hscale := mul_le_mul_of_nonneg_right hlam1 (show 0≤C*a by positivity)
    convert hscale using 1 <;> unfold a <;> ring
  refine ⟨(by change Measurable (fun p=>(lam/(N:ℝ)) • A p); exact hAm.const_smul (lam/(N:ℝ))),?_,fun p=>(hnorm p).trans (hsA.trans (by norm_num)),?_⟩
  · intro x x' w
    apply LipschitzWith.of_dist_le_mul
    intro v v'
    rw [dist_eq_norm,dist_eq_norm]
    change ‖(lam/(N:ℝ))•A ((x,v),(x',v+w))-(lam/(N:ℝ))•A ((x,v'),(x',v'+w))‖≤_
    rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have H := mul_le_mul_of_nonneg_left (hAlip x x' w v v') (show 0≤lam/(N:ℝ) by positivity)
    refine H.trans ?_
    have hsum : C*L/(N:ℝ)+C*b≤1/2 := by linarith
    have hprod := mul_le_mul_of_nonneg_right hlam1 (show 0≤(C*L/(N:ℝ)+C*b) by positivity)
    have hfinal := mul_le_mul_of_nonneg_right (hprod.trans (by simpa using hsum)) (norm_nonneg (v-v'))
    calc
      _ = lam*(C*L/(N:ℝ)+C*b)*‖v-v'‖ := by unfold b; ring
      _ ≤ (2:ℝ)⁻¹*‖v-v'‖ := hfinal
      _ = (1/2:ℝ)*‖v-v'‖ := by rw [one_div]
      _ = _ := by norm_cast
  · intro p
    refine (mul_le_mul_of_nonneg_left (hnorm p) (by positivity)).trans ?_
    have hpow : c^(-1+d)=c*c^(-2+d) := by
      calc
        _ = c^((1:ℝ)+(-2+d)) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add hc,Real.rpow_one]
    have hh := mul_le_mul_of_nonneg_left hsK hc.le
    have heq : K*L^3*(C*a)=c*(K*C*b) := by unfold a b; rw [hpow]; ring
    rw [heq]
    linarith

end RieszChaos.ProofsB
