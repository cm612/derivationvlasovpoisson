module
public import RieszChaos.ProofsB.InfoData.VariantInitialWeights
public import RieszChaos.ProofsB.InfoData.PerturbUniformBracket

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory CoulombCutoff

/-- Positive lower density on every fixed compact, uniformly in the
frequency and all perturbation blocks, and uniform spatial upper cap
on short variants with bounded fields. -/
theorem w1_variant_compact_density (M : ℕ) (C : ℕ→ℝ) (T₀ R P : ℝ)
    (hT₀ : 0≤T₀) (hR : 0≤R) (hP : 0≤P) :
    ∃ A c : ℝ,0≤A ∧ 0<c ∧
      ∀ L : ℝ,1≤L→∀ (m ell : ℕ) (a : ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ),
      W1PerturbInput M m ell a C B h→∀ η∈doubledParameterBox a ell,
      ∀ (E : ℝ→Pos→Pos) (φ : ℝ→ℝ→Phase→Phase) (f : ℝ→Phase→ℝ),
      IsTimeDepFlow (CoulombCutoff.vlasovField E) φ→
      (∀ s∈Icc (-T₀) T₀,∀ x,‖E s x‖≤R)→
      (∀ t∈Icc (-T₀) T₀,∀ z,f t z=w1PerturbDatum L B h η (φ 0 t z))→
      (∀ t∈Icc (-T₀) T₀,∀ z,‖f t z‖≤A*w1PhaseWeight z) ∧
      ∀ t∈Icc (-T₀) T₀,∀ z,‖z‖≤P→c≤f t z := by
  obtain ⟨A₀,B₀,hA₀,hB₀,H⟩ := w1_variant_initial_weight_constants M C
  obtain ⟨U,hU,HU⟩ := w1_uniform_inverse_bracket hT₀ hR
  let J := ∫ z : Phase,Real.exp (-japaneseBracket z)
  have hJ : 0<J := MeasureTheory.integral_exp_pos w1_perturb_exp_integrable
  let Q := 1+3*C 0
  let P' := vlasovRadius T₀ R P
  let c := (Real.exp (-Q)*Real.exp (-(1+2*P')))/(Real.exp Q*J)
  have hc : 0<c := by unfold c; positivity
  refine ⟨A₀*U^10,c,by positivity,hc,?_⟩
  intro L hL m ell a B h Hinput η hη E φ f hφ hE htr
  have hi : Integrable (w1PerturbWeight L B h η) := by
    have hh : Continuous (w1PerturbWeight L B h η) := by
      unfold w1PerturbWeight
      apply Real.continuous_exp.comp
      have hv : Continuous (fun z : Phase=>(velocity z) 0) := by unfold velocity; fun_prop
      exact (((continuous_neg.comp japaneseBracket_continuous).add (Real.continuous_sin.comp (continuous_const.mul hv))).add
        Hinput.background_reg.continuous).add (continuous_finsetSum _ (fun i _=>continuous_const.mul (Hinput.bump_reg i).continuous))
    refine (w1_perturb_exp_integrable.const_mul (Real.exp Q)).mono' hh.aestronglyMeasurable (ae_of_all _ fun z=>?_ )
    rw [Real.norm_eq_abs,abs_of_pos (show 0<w1PerturbWeight L B h η z by unfold w1PerturbWeight; positivity)]
    exact (w1_perturb_weight_bounds Hinput η hη L z).2
  let Z := ∫ z,w1PerturbWeight L B h η z
  have hZ : 0<Z := MeasureTheory.integral_exp_pos hi
  have hZb : Z≤Real.exp Q*J := by
    unfold Z J
    rw [←integral_const_mul]
    exact integral_mono hi (w1_perturb_exp_integrable.const_mul _) (fun z=>(w1_perturb_weight_bounds Hinput η hη L z).2)
  refine ⟨?_,?_⟩
  · intro t ht z
    rw [htr t ht z]
    have H' := (H L hL m ell a B h Hinput η hη (φ 0 t z)).1
    have hcmp := HU E φ hE hφ t ht z
    have hW : w1PhaseWeight (φ 0 t z)≤U^10*w1PhaseWeight z := by
      unfold w1PhaseWeight
      rw [←div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ (pow_pos (japaneseBracket_pos _) _) (pow_pos (japaneseBracket_pos _) _),one_mul,←mul_pow]
      exact pow_le_pow_left₀ (japaneseBracket_pos z).le hcmp _
    exact H'.trans ((mul_le_mul_of_nonneg_left hW hA₀).trans_eq (by ring))
  · intro t ht z hz
    have h0 : (0:ℝ)∈Icc (-T₀) T₀ := ⟨by linarith,hT₀⟩
    have hy := norm_le_vlasovRadius (γ:=fun s=>φ s t z) (g:=fun s=>E s (φ s t z).1)
      hT₀ hR (fun s _=>hφ.deriv t z s) (fun s hs=>hE s hs _) ht h0 (ρ:=P) (by rw [hφ.self]; exact hz)
    have hj : japaneseBracket (φ 0 t z)≤1+2*P' := (w1_jb_norm_comparison _).2.trans (by unfold P'; linarith)
    have hw := (w1_perturb_weight_bounds Hinput η hη L (φ 0 t z)).1
    rw [htr t ht z]
    change c≤w1PerturbWeight L B h η (φ 0 t z)/Z
    unfold c
    exact div_le_div₀ (by unfold w1PerturbWeight; positivity) ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _)).trans hw)
      hZ hZb

end RieszChaos.ProofsB
