module
public import RieszChaos.ProofsB.InfoData.VariantNonlinearStability
public import RieszChaos.ProofsB.InfoData.VariantInitialLogContinuity

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory CoulombCutoff
open scoped NNReal

/-- Any two actual short variant solutions built from the admissible
perturbation inputs agree when their common initial density agrees.
The comparison is uniform in the active block and population kernel. -/
theorem w1_variant_common_stability (M : ℕ) (C : ℕ→ℝ) (R K A : ℝ)
    (hR : 0≤R) (hK : 0≤K) (hA : 0≤A) (hC : ∀ i,0≤C i) :
    ∃ τ : ℝ,0<τ ∧ ∀ L : ℝ,1≤L→
      ∀ α ρ : ℝ,∀ χ : ℝ→ℝ,VariantTailCutoff χ→(1<α ∧ α≤2)→0≤ρ→
      ∀ T : ℝ,0≤T→T≤τ/L→
      ∀ (f g : ℝ→Phase→ℝ) (φ ψ : ℝ→ℝ→Phase→Phase)
        (m ell : ℕ) (a : ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ),
      W1PerturbInput M m ell a C B h→∀ η∈doubledParameterBox a ell,
      ∀ (g₀ : Phase→ℝ) (P : ℝ),0≤P→
      IsTimeDepFlow (CoulombCutoff.vlasovField (variantRieszField α ρ χ f)) φ →
      IsTimeDepFlow (CoulombCutoff.vlasovField (variantRieszField α ρ χ g)) ψ →
      (∀ t,LipschitzWith (K*L).toNNReal (variantRieszField α ρ χ f t)) →
      (∀ t∈fixedTimeInterval T,Continuous (f t) ∧ Continuous (g t)) →
      (∀ t∈fixedTimeInterval T,∀ z,0<f t z ∧ 0<g t z) →
      (∀ t∈fixedTimeInterval T,∀ z,‖f t z‖≤A*w1PhaseWeight z ∧ ‖g t z‖≤A*w1PhaseWeight z) →
      (∀ t∈fixedTimeInterval T,∀ z,f t z=w1PerturbDatum L B h η (φ 0 t z) ∧ g t z=g₀ (ψ 0 t z)) →
      (∀ t∈fixedTimeInterval T,∀ x,‖variantRieszField α ρ χ f t x‖≤R ∧ ‖variantRieszField α ρ χ g t x‖≤R) →
      (∀ z,|Real.log (w1PerturbDatum L B h η z)-Real.log (g₀ z)|≤P) →
      ∀ t∈fixedTimeInterval T,∀ z,|Real.log (f t z)-Real.log (g t z)|≤2*P := by
  obtain ⟨Q,hQ,H⟩ := w1_variant_nonlinear_stability
  let B₀ := 3+3*C 1
  have hB₀ : 0≤B₀ := by unfold B₀; linarith [hC 1]
  let τ := min 1 (1/(2*(1+Q*A*B₀*Real.exp (1+K))))
  have hτ : 0<τ := lt_min (by norm_num) (by positivity)
  refine ⟨τ,hτ,?_⟩
  intro L hL α ρ χ hχ hα hρ T hT hTL f g φ ψ m ell a B h Hinput η hη g₀ P hP hφ hψ hLip hc hp hb htr hE hinit
  have hL0 : 0<L := zero_lt_one.trans_le hL
  let K' : NNReal := max 1 (K*L).toNNReal
  have hK' : (K':ℝ)≤(1+K)*L := by
    unfold K'
    rw [NNReal.coe_max,NNReal.coe_one,Real.coe_toNNReal _ (mul_nonneg hK hL0.le)]
    apply max_le
    · nlinarith
    · nlinarith
  have hT' : K'*T≤1+K := by
    have h₁ := mul_le_mul_of_nonneg_right hK' hT
    have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTL hL0.le) (show 0≤1+K by positivity)
    have he : L*(τ/L)=τ := by field_simp
    rw [he] at h₂
    have hτ1 : τ≤1 := min_le_left _ _
    have hτ' := mul_le_mul_of_nonneg_left hτ1 (show 0≤1+K by positivity)
    nlinarith
  have hsmall : Q*A*(B₀*L)*Real.exp ((K':ℝ)*T)*T≤1/2 := by
    have he := Real.exp_le_exp.mpr hT'
    have hLT : L*T≤τ := (mul_le_mul_of_nonneg_left hTL hL0.le).trans_eq (by field_simp)
    have hτ' : τ≤1/(2*(1+Q*A*B₀*Real.exp (1+K))) := min_le_right _ _
    have hsum : (Q*A*B₀*Real.exp (1+K))*τ≤1/2 := by
      have H' := (le_div_iff₀ (by positivity : 0<2*(1+Q*A*B₀*Real.exp (1+K)))).mp hτ'
      nlinarith
    calc
      _ = (Q*A*B₀)*(Real.exp ((K':ℝ)*T)*(L*T)) := by ring
      _ ≤ (Q*A*B₀)*(Real.exp (1+K)*τ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul he hLT (mul_nonneg hL0.le hT) (Real.exp_pos _).le) (by positivity)
      _ ≤ _ := by nlinarith
  have hlog : ∀ z w,|Real.log (w1PerturbDatum L B h η z)-Real.log (w1PerturbDatum L B h η w)|≤B₀*L*‖z-w‖ := by
    intro z w
    have hd : Differentiable ℝ (fun q=>Real.log (w1PerturbDatum L B h η q)) :=
      ((w1_perturb_contDiff Hinput η L).differentiable (by norm_num)).log
        (fun q=> ((w1_perturb_initial_mass Hinput η hη L).2.1 q).ne')
    rw [←Real.norm_eq_abs]
    apply convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun q _=>hd q) _ (mem_univ w) (mem_univ z)
    intro q _
    have H' := w1_perturb_log_deriv Hinput η hη L q
    rw [abs_of_nonneg hL0.le] at H'
    exact H'.trans (by unfold B₀; nlinarith [hC 1])
  exact (H α ρ χ hχ hα hρ T R A (B₀*L) P hT hR hA (by positivity) hP
    f g φ ψ (w1PerturbDatum L B h η) g₀ K' hφ hψ
    (lipschitzWith_vlasovField hLip) hc hp hb htr hE hlog hinit hsmall).2.2

end RieszChaos.ProofsB
