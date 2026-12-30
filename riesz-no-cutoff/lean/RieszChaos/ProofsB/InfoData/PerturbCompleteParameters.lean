module
public import RieszChaos.ProofsB.InfoData.PerturbParameterFamilyJets
public import RieszChaos.ProofsB.InfoData.PerturbParameterReduction

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ContDiff

/-- The complete nonlinear manuscript parameter regularity statement.
The selected family is the actual kernel-checked parametric Picard
limit, and the posterior/fixed-Q assembly uses its certified jets. -/
theorem w1_perturb_parameter_regularity (M : ℕ) (C : ℕ→ℝ) : W1PerturbParameterRegularity M C := by
  obtain ⟨τ,K,hτ,hK,hfam⟩ := w1_perturb_parameter_family_jets M C
  obtain ⟨K₀,hK₀,hinit⟩ := w1_perturb_initial_param (M:=M) C
  let R := (2+3*|C 1|)*Real.exp ((1+K)*τ)+(1+K)*Real.exp ((1+K)*τ)+K
  have hR : 0≤R := by unfold R; positivity
  refine ⟨τ,K+R,hτ,by positivity,?_⟩
  intro L hL
  obtain ⟨K_L,hKL,hup⟩ := hfam L hL
  refine ⟨K₀+6*K_L^3,by positivity,?_⟩
  intro m ell a B h H
  obtain ⟨f,φ,hf,hjet⟩ := hup m ell a B h H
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
