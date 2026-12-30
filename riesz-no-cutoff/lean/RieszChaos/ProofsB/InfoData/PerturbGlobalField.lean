module
public import RieszChaos.ProofsB.InfoData.PerturbLocal

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Finset

/-- The same constructive C¹ solution as PerturbLocal, with its
global clamped-field jet hypotheses exposed for the inverse
characteristic variation and score estimate. -/
theorem w1_perturb_classical_global (M : ℕ) (C : ℕ→ℝ) :
    ∃ τ K : ℝ,0<τ ∧ 0<K ∧
      ∀ L : ℝ,1≤L→∀ (m ell : ℕ) (a : ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ),
      ∀ H : W1PerturbInput M m ell a C B h,∀ η∈doubledParameterBox a ell,
      ∃ (f : ℝ→Phase→ℝ) (φ : ℝ→ℝ→Phase→Phase),
        f 0=w1PerturbDatum L B h η ∧ IsFixedClassicalVlasovOn 2 (τ/L) f ∧
        CoulombCutoff.IsVlasovCharacteristic 1 f φ ∧
        (∀ t∈fixedTimeInterval (τ/L),∀ z, f t z=w1PerturbDatum L B h η (φ 0 t z)) ∧
        (∀ t z,0<f t z) ∧ (∀ t,∫ z,f t z=1) ∧
        Continuous (fun p : ℝ×Pos=>CoulombCutoff.selfField 1 f p.1 p.2) ∧
        (∀ t,Differentiable ℝ (CoulombCutoff.selfField 1 f t)) ∧
        Continuous (fun p : ℝ×Pos=>fderiv ℝ (CoulombCutoff.selfField 1 f p.1) p.2) ∧
        ∀ t x,
          |spatialDensity f t x|≤K ∧ ‖rieszField 2 f t x‖≤K ∧
          ‖fderiv ℝ (rieszField 2 f t) x‖≤K*L := by
  obtain ⟨A,hA,hinit⟩ := w1_perturb_initial_local M C
  obtain ⟨δ,α,Cφ,hδ,hα,hα1,hCφ,hF⟩ :=
    CoulombCutoff.w1_exists_leFixedPoint_quantitative (ω:=1) (Or.inl rfl) (A:=A) (c:=1) (by norm_num)
  obtain ⟨D,hD,hbounds⟩ := CoulombCutoff.w1_class_linear_field_bound A 1 α (by norm_num) hα hα1
  let τ := min (δ/2) 1
  let K := D*(1+(3+3*|C 1|)*Cφ)
  have hτ : 0<τ := lt_min (by positivity) (by norm_num)
  have hK : 0<K := by unfold K; positivity
  refine ⟨τ,K,hτ,hK,?_⟩
  intro L hL m ell a B h H η hη
  have hL0 : 0<L := zero_lt_one.trans_le hL
  let b := 2+L+3*C 1
  have hb0 : 0≤b := by unfold b; linarith [H.const_nonneg 1]
  have hgrad : ∀ z, ‖fderiv ℝ (fun w=>Real.log (w1PerturbDatum L B h η w)) z‖≤b := by
    intro z
    simpa [b,abs_of_nonneg hL0.le] using w1_perturb_log_deriv H η hη L z
  have hd := hinit m ell a B h H η hη L
  obtain ⟨f,φ,hf,hφ,hfix⟩ := hF _ b hd hgrad
  have hclass := hf.isClassicalVPSolutionOn (ω:=1) (Or.inl rfl) hδ (by norm_num) hα hα1 hd hφ hfix
  have hT : 0<τ/L := div_pos hτ hL0
  have hTδ : τ/L<δ := (div_le_self hτ.le hL).trans_lt
    (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  obtain ⟨R,L₀,_,_,hbclass⟩ := CoulombCutoff.IsLEClass.selfField_bounds (ω:=1) (Or.inl rfl) (A:=A) (c:=1) (by norm_num)
  obtain ⟨K₁,_,hK₁⟩ := hbclass α (b*Cφ) hα hα1
  refine ⟨f,φ,?_,w1_fixedClassical_of_localClass hT hTδ (by norm_num) hα hf hclass,hφ,?_,hf.pos,hf.integral_eq_one,
    hf.continuous_selfField (by norm_num) hα,
    (fun t=>(hK₁ δ f hf t).2.2.1.differentiable one_ne_zero),
    hf.continuous_fderiv_selfField (Or.inl rfl) hδ.le (by norm_num) hα hα1,?_⟩
  · funext z
    rw [hfix,CoulombCutoff.clampLE_zero hδ.le,hφ.self]
  · intro t ht z
    rw [hfix,show CoulombCutoff.clampLE δ t=t from by
      unfold CoulombCutoff.clampLE
      rw [min_eq_right (ht.2.trans hTδ.le),max_eq_right (by linarith [ht.1])]]
  · intro t x
    have h := hbounds δ (b*Cφ) f (mul_nonneg hb0 (zero_le_one.trans hCφ)) hf t x
    rw [w1_riesz_coulomb_field]
    have hDK : D≤K := by
      unfold K
      exact le_mul_of_one_le_right hD.le (by
        have hx : 0≤(3+3*|C 1|)*Cφ := by positivity
        linarith)
    have hb : b≤(3+3*|C 1|)*L := by
      unfold b
      nlinarith only [hL,le_abs_self (C 1),mul_nonneg (abs_nonneg (C 1)) (sub_nonneg.mpr hL)]
    have hB : 1+b*Cφ≤(1+(3+3*|C 1|)*Cφ)*L := by
      calc
        _ ≤ 1+((3+3*|C 1|)*L)*Cφ := by linarith only [mul_le_mul_of_nonneg_right hb (zero_le_one.trans hCφ)]
        _ ≤ L+((3+3*|C 1|)*L)*Cφ := by linarith
        _ = _ := by ring
    exact ⟨h.1.trans hDK,h.2.1.trans hDK,h.2.2.trans
      ((mul_le_mul_of_nonneg_left hB hD.le).trans_eq (by unfold K; ring))⟩

end RieszChaos.ProofsB
