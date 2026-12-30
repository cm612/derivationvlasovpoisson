module

public import RieszChaos.ProofsB.InfoData.PerturbInitial
public import RieszChaos.ProofsB.VariantSub.RelativeLogBounds

/-! # Uniform log convergence survives normalisation of finite backgrounds -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory

theorem fixed_bounded_background_log_modulus {M : ℕ} {C : ℕ→ℝ}
    {a L e : ℝ} {u v : Phase→ℝ}
    (hu : W1PerturbInput M 2 0 a C u (fun _ _=>0))
    (hv : W1PerturbInput M 2 0 a C v (fun _ _=>0))
    (he : 0≤e) (hd : ∀ z,|u z-v z|≤e) :
    ∀ z,|Real.log (w1PerturbDatum L u (fun _ _=>0) (0:ParameterSpace 0) z)-
          Real.log (w1PerturbDatum L v (fun _ _=>0) (0:ParameterSpace 0) z)| ≤ 2*e := by
  let W (b : Phase→ℝ) := w1PerturbWeight L b (fun _ _=>0) (0:ParameterSpace 0)
  let Z (b : Phase→ℝ) := ∫ z,W b z
  have hη : (0:ParameterSpace 0)∈doubledParameterBox a 0 := fun i=>Fin.elim0 i
  have props (b : Phase→ℝ) (hB : W1PerturbInput M 2 0 a C b (fun _ _=>0)) :
      0<Z b ∧ Integrable (W b) := by
    obtain ⟨hi,hp,_⟩ := w1_perturb_initial_mass hB 0 hη L
    have hp₀ : 0<W b 0/Z b := hp 0
    have hp' : 0<Z b := (div_pos_iff.mp hp₀).resolve_right (fun h=>
      not_lt_of_ge (Real.exp_pos _).le h.1) |>.2
    have heq : W b=(fun z=>w1PerturbDatum L b (fun _ _=>0) (0:ParameterSpace 0) z*Z b) := by
      funext z
      change _=W b z/Z b*Z b
      field_simp
    rw [heq]
    exact ⟨hp',hi.mul_const _⟩
  have hZ (b b' : Phase→ℝ) (hB : W1PerturbInput M 2 0 a C b (fun _ _=>0))
      (hB' : W1PerturbInput M 2 0 a C b' (fun _ _=>0)) (h : ∀ z,b z-b' z≤e) :
      Z b≤Real.exp e*Z b' := by
    unfold Z
    rw [←integral_const_mul]
    refine integral_mono (props b hB).2 ((props b' hB').2.const_mul _) (fun z=>?_)
    unfold W w1PerturbWeight
    simp only [Fin.sum_univ_zero,add_zero,←Real.exp_add,Real.exp_le_exp]
    linarith [h z]
  have hzlog (b b' : Phase→ℝ) (hB : W1PerturbInput M 2 0 a C b (fun _ _=>0))
      (hB' : W1PerturbInput M 2 0 a C b' (fun _ _=>0)) (h : ∀ z,b z-b' z≤e) :
      Real.log (Z b)-Real.log (Z b')≤e := by
    have hh := Real.log_le_log (props b hB).1 (hZ b b' hB hB' h)
    rw [Real.log_mul (Real.exp_pos _).ne' (props b' hB').1.ne',Real.log_exp] at hh
    linarith
  have hpart : |Real.log (Z u)-Real.log (Z v)|≤e :=
    abs_le.mpr ⟨by linarith only [hzlog v u hv hu (fun z=>by linarith [(abs_le.mp (hd z)).1])],
      hzlog u v hu hv (fun z=>(abs_le.mp (hd z)).2)⟩
  have hLog (b : Phase→ℝ) (hB : W1PerturbInput M 2 0 a C b (fun _ _=>0)) (z : Phase) :
      Real.log (w1PerturbDatum L b (fun _ _=>0) (0:ParameterSpace 0) z)=
        -japaneseBracket z+Real.sin (L*(velocity z) 0)+b z-Real.log (Z b) := by
    change Real.log (W b z/Z b)=_
    unfold W w1PerturbWeight
    rw [Real.log_div (Real.exp_pos _).ne' (props b hB).1.ne',Real.log_exp]
    simp
  intro z
  rw [hLog u hu,hLog v hv,show -japaneseBracket z+Real.sin (L*(velocity z) 0)+u z-Real.log (Z u)-
    (-japaneseBracket z+Real.sin (L*(velocity z) 0)+v z-Real.log (Z v))=
      (u z-v z)-(Real.log (Z u)-Real.log (Z v)) by ring]
  exact (abs_sub _ _).trans ((add_le_add (hd z) hpart).trans_eq (by ring))

end RieszChaos.ProofsB
