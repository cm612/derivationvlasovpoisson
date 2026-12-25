module
public import RieszChaos.ProofsB.InfoData.PerturbParamFamilyLip
public import RieszChaos.ProofsB.InfoData.PerturbFixedQParam

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ContDiff

/-- Exact outstanding nonlinear parameter upgrade. The family here
is the actual uniformly Lipschitz classical family, not a surrogate
reference or a freely selected collection of densities. K_L may
depend on L, M and the background constants, but not on m, ell, a,
the frozen blocks, population or time. No part of the frozen
statement is changed; this is a separately named proof obligation. -/
def W1ParameterJetUpgrade (M : ℕ) (C : ℕ→ℝ) : Prop :=
    ∀ τ K D : ℝ,0<τ→0<K→0<D→∀ L : ℝ,1≤L→∃ K_L : ℝ,1≤K_L ∧
    ∀ (m ell : ℕ) (a : ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ),
      W1PerturbInput M m ell a C B h →
      ∀ (f : ParameterSpace ell→ℝ→Phase→ℝ) (φ : ParameterSpace ell→ℝ→ℝ→Phase→Phase),
        (∀ η∈doubledParameterBox a ell,
          f η 0=w1PerturbDatum L B h η ∧ IsFixedClassicalVlasovOn 2 (τ/L) (f η) ∧
          CoulombCutoff.IsVlasovCharacteristic 1 (f η) (φ η) ∧
          (∀ t∈fixedTimeInterval (τ/L),∀ z,f η t z=w1PerturbDatum L B h η (φ η 0 t z)) ∧
          (∀ t z,0<f η t z) ∧ (∀ t,∫ z,f η t z=1) ∧
          Continuous (fun p : ℝ×Pos=>CoulombCutoff.selfField 1 (f η) p.1 p.2) ∧
          (∀ t,Differentiable ℝ (CoulombCutoff.selfField 1 (f η) t)) ∧
          Continuous (fun p : ℝ×Pos=>fderiv ℝ (CoulombCutoff.selfField 1 (f η) p.1) p.2) ∧
          ∀ t x,|spatialDensity (f η) t x|≤K ∧ ‖rieszField 2 (f η) t x‖≤K ∧
            ‖fderiv ℝ (rieszField 2 (f η) t) x‖≤K*L) →
        (∀ η∈doubledParameterBox a ell,∀ ξ∈doubledParameterBox a ell,∀ t∈fixedTimeInterval (τ/L),
          (∀ z,|Real.log (f η t z)-Real.log (f ξ t z)|≤D*(m:ℝ)^3*‖η-ξ‖) ∧
          (∀ z,‖φ η 0 t z-φ ξ 0 t z‖≤D*(m:ℝ)^3*‖η-ξ‖) ∧
          ∀ x,‖rieszField 2 (f η) t x-rieszField 2 (f ξ) t x‖≤D*(m:ℝ)^3*‖η-ξ‖) →
        ∀ t∈fixedTimeInterval (τ/L),W1ParameterLogJets (fun η=>f η t) a (K_L*(m:ℝ)^9)

/-- All the remaining finite-datum/score and fixedQ assembly,
with exactly the same selected classical family. Only the nonlinear
parameter-jet upgrade, named explicitly above, is assumed. -/
theorem w1_perturb_parameter_regularity_of_upgrade (M : ℕ) (C : ℕ→ℝ)
    (hupgrade : W1ParameterJetUpgrade M C) : W1PerturbParameterRegularity M C := by
  obtain ⟨τ,K,D,hτ,hK,hD,hfam⟩ := w1_perturb_parameter_family_lip M C
  obtain ⟨K₀,hK₀,hinit⟩ := w1_perturb_initial_param (M:=M) C
  let R := (2+3*|C 1|)*Real.exp ((1+K)*τ)+(1+K)*Real.exp ((1+K)*τ)+K
  have hR : 0≤R := by unfold R; positivity
  refine ⟨τ,K+R,hτ,by positivity,?_⟩
  intro L hL
  obtain ⟨K_L,hKL,hup⟩ := hupgrade τ K D hτ hK hD L hL
  refine ⟨K₀+6*K_L^3,by positivity,?_⟩
  intro m ell a B h H
  obtain ⟨f,φ,hf,hLip⟩ := hfam L hL m ell a B h H
  have hjet := hup m ell a B h H f φ hf hLip
  classical
  choose S hS using fun N=>exists_rieszParticleFlow 2 (by norm_num [IsRieszExponent]) N
  have hT := div_pos hτ (zero_lt_one.trans_le hL)
  refine ⟨f,S,?_,?_,?_⟩
  · intro η hη
    obtain ⟨h0,hcl,hφ,ht,hpos,hmass,hGc,hGd,hDG,hfields⟩ := hf η hη
    obtain ⟨hcd,hdec,Hs,hHs,hSLip⟩ := w1_phase_bootstrap M C L (τ/L) hL hT m ell a B h H
      η hη (f η) (φ η) h0 hcl hφ ht hpos hmass hGc hGd hDG ⟨K,hK,hfields⟩
    have hscore := w1_perturb_score_on_flow H η hη L τ K hL hτ hK
      (f η) (φ η) hφ ht hpos hGc hGd hDG
      (fun t x=>(hfields t x).2.1) (fun t x=>(hfields t x).2.2)
    refine ⟨⟨hT,h0,fun t _ z=>hpos t z,hcl,fun t _=>hmass t,
      w1_field_boundedLipschitz hK.le (zero_le_one.trans hL) hGd
        (fun t x=>(hfields t x).2.1) (fun t x=>(hfields t x).2.2),
      ⟨⟨R*(1+τ*L)+L,by positivity,?_⟩,Hs,hHs,hSLip⟩,hS⟩,
      (w1_perturb_contDiff H η L).of_le (by exact_mod_cast (show M≤M+10 by omega)),
      hcd,hdec⟩
    intro t htime z
    have h := hscore t htime z
    let v := (L*Real.cos (L*(velocity z) 0)) • EuclideanSpace.single (0:Fin 3) (1:ℝ)
    have hv : ‖v‖≤L := by
      unfold v
      simp only [norm_smul,PiLp.norm_single,Real.norm_eq_abs,abs_one,mul_one,abs_mul,
        abs_of_nonneg (zero_le_one.trans hL)]
      exact mul_le_of_le_one_right (zero_le_one.trans hL) (Real.abs_cos_le_one _)
    exact (norm_le_insert' (velocityScore (f η) t z) v).trans
      (by linarith [show ‖velocityScore (f η) t z-v‖≤R*(1+τ*L) from h])
  · intro η hη t ht
    obtain ⟨h0,hcl,hφ,htrans,hpos,hmass,hGc,hGd,hDG,hfields⟩ := hf η hη
    have hscore := w1_perturb_score_on_flow H η hη L τ K hL hτ hK
      (f η) (φ η) hφ htrans hpos hGc hGd hDG
      (fun t x=>(hfields t x).2.1) (fun t x=>(hfields t x).2.2)
    exact ⟨fun x=>⟨(hfields t x).1.trans (le_add_of_nonneg_right hR),
      (hfields t x).2.1.trans (le_add_of_nonneg_right hR),
      (hfields t x).2.2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hR)
        (zero_le_one.trans hL))⟩,
      fun z=>(hscore t ht z).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hK.le) (by positivity))⟩
  · intro choice N t hN ht
    exact w1_perturb_posterior_from_jets H.a_pos hK₀.le hKL t
      (fun η hη z=>(hf η hη).2.2.2.2.1 t z)
      (hinit L m ell a B h H) (hjet t ht) choice N hN

end RieszChaos.ProofsB
