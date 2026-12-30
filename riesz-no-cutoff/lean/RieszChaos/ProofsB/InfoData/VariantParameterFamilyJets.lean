module
public import RieszChaos.ProofsB.InfoData.VariantParamPicardFamily
public import RieszChaos.ProofsB.InfoData.VariantJointHigherRank
public import RieszChaos.ProofsB.InfoData.PerturbRescaledJetExtract
public import RieszChaos.ProofsB.InfoData.PerturbLogFromInverse

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter CoulombCutoff
open scoped ContDiff Topology NNReal

set_option maxHeartbeats 2500000 in
/-- Joint parameter-log jets of the actual variant Vlasov Picard limit,
uniform for all K_N, on the same short clock and doubled parameter box. -/
theorem w1_variant_parameter_family_jets (M : ℕ) (C : ℕ→ℝ) :
    ∃ τ R K : ℝ,0<τ ∧ 0≤R ∧ 0≤K ∧
    ∀ L : ℝ,1≤L→∃ K_L : ℝ,1≤K_L ∧
      ∀ α ρ : ℝ,∀ χ : ℝ→ℝ,VariantTailCutoff χ→(1<α ∧ α≤2)→0≤ρ→
      ∀ (m ell : ℕ) (a : ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ),
      W1PerturbInput M m ell a C B h →
      ∃ (f : ParameterSpace ell→ℝ→Phase→ℝ) (φ : ParameterSpace ell→ℝ→ℝ→Phase→Phase)
      (F : ParameterSpace ell→ℕ→ℝ→Phase→ℝ) (φn : ParameterSpace ell→ℕ→ℝ→ℝ→Phase→Phase),
      (∀ η∈w1ReserveBox a ell 0,
        (∀ t z,f η t z=w1PerturbDatum L B h η (φ η 0 (clampLE ((2*τ)/L) t) z)) ∧
        IsTimeDepFlow (vlasovField (variantRieszField α ρ χ (f η))) (φ η) ∧
        (∀ s t,MeasurePreserving (φ η s t) volume volume) ∧
        Continuous (fun p : ℝ×ℝ×Phase=>φ η p.1 p.2.1 p.2.2) ∧
        Continuous (fun p : ℝ×Phase=>f η p.1 p.2) ∧
        (∀ t z,0<f η t z) ∧ (∀ t,∫ z,f η t z=1) ∧
        (∀ t x,‖variantRieszField α ρ χ (f η) t x‖≤R) ∧
        (∀ t,LipschitzWith (K*L).toNNReal (variantRieszField α ρ χ (f η) t)) ∧
        F η 0=(fun _=>w1PerturbDatum L B h η) ∧
        (∀ n,F η (n+1)=fun t z=>w1PerturbDatum L B h η (φn η n 0 (clampLE ((2*τ)/L) t) z)) ∧
        (∀ n,IsTimeDepFlow (vlasovField (variantRieszField α ρ χ (F η n))) (φn η n)) ∧
        (∀ n t x,‖variantRieszField α ρ χ (F η n) t x‖≤R) ∧
        (∀ n t,Differentiable ℝ (variantRieszField α ρ χ (F η n) t)) ∧
        ∀ n t x,‖fderiv ℝ (variantRieszField α ρ χ (F η n) t) x‖≤K*L) ∧
      (TendstoUniformly (fun n (p : (w1ReserveBox a ell 0)×ℝ×Phase)=>φn p.1 n 0 (clampLE ((2*τ)/L) p.2.1) p.2.2)
        (fun p=>φ p.1 0 (clampLE ((2*τ)/L) p.2.1) p.2.2) atTop) ∧
      ∀ t∈fixedTimeInterval (τ/L),W1ParameterLogJets (fun η=>f η t) a (K_L*(m:ℝ)^9) := by
  obtain ⟨τ₀,R,K,hτ₀,hR,hK,hpic⟩ := w1_variant_param_picard_family M C
  let τ := τ₀/2
  have hτ : 0<τ := by positivity
  have htau : 2*τ=τ₀ := by unfold τ; ring
  refine ⟨τ,R,K,hτ,hR,hK,?_⟩
  intro L hL
  have hL0 : 0<L := zero_lt_one.trans_le hL
  let δ := τ₀/L
  have hδ : 0<δ := div_pos hτ₀ hL0
  obtain ⟨A₁,hA₁,hinit⟩ := w1_perturb_joint_initial_jets M C L
  obtain ⟨D₁,hD₁,hjets⟩ := W1VariantJointPicard.uniform_order_rank (J:=4) (by omega) hδ.le hR (mul_nonneg hK hL0.le) hA₁ 4 (by omega) le_rfl
  obtain ⟨K_L,hKL,hlog⟩ := w1_param_log_from_inverse_jets M C L D₁ hD₁
  refine ⟨K_L,hKL,?_⟩
  intro α ρ χ hχ hα hρ m ell a B h H
  have hm : 1≤m := by linarith [H.m_ge]
  obtain ⟨f,φ,F,φn,hF,hconv⟩ := hpic L hL α ρ χ hχ hα hρ m ell a B h H
  have hT : 0<τ/L := div_pos hτ hL0
  have hTδ : τ/L<δ := by
    apply (div_lt_div_iff_of_pos_right hL0).2
    unfold τ
    linarith
  let c := (m:ℝ)^9
  have hc : 0<c := pow_pos (by exact_mod_cast (show 0<m by omega)) _
  let scale : ParameterSpace ell→L[ℝ] ParameterSpace ell := c⁻¹ • ContinuousLinearMap.id ℝ (ParameterSpace ell)
  let s := scale ⁻¹' w1ReserveBox a ell 0
  have hs : IsOpen s := (w1_reserve_open a ell 0).preimage scale.continuous
  have hcv : Convex ℝ s := (w1_reserve_convex a ell 0).linear_preimage scale.toLinearMap
  let datum := fun q : ParameterSpace ell×Phase=>w1PerturbDatum L B h (scale q.1) q.2
  have heqdom : (w1_jointParamScale m ell) ⁻¹' w1ReserveBox a ell 0=s×ˢ (univ : Set Phase) := by
    ext q
    change scale q.1∈w1ReserveBox a ell 0 ↔ scale q.1∈w1ReserveBox a ell 0 ∧ q.2∈univ
    simp
  have hinit' := hinit m ell a B h H
  change ContDiffOn ℝ 4 datum ((w1_jointParamScale m ell) ⁻¹' w1ReserveBox a ell 0) ∧
    ∀ j≤4,∀ q∈((w1_jointParamScale m ell) ⁻¹' w1ReserveBox a ell 0),
      japaneseBracket q.2^10*‖iteratedFDeriv ℝ j datum q‖≤A₁ at hinit'
  rw [heqdom] at hinit'
  let P : W1VariantJointPicard 4 ell δ R (K*L) A₁ α ρ χ s :=
    { cutoff := hχ, exponent := hα, rho_nonneg := hρ
      datum := datum
      f := fun n p=>F (scale p) n
      φ := fun n p=>φn (scale p) n
      T_nonneg := hδ.le
      R_nonneg := hR
      K_nonneg := mul_nonneg hK (zero_le_one.trans hL)
      A_nonneg := hA₁
      s_open := hs
      s_convex := hcv
      datum_reg := hinit'.1
      datum_bound := hinit'.2
      initial := fun p hp t z=>congrFun (congrFun (hF (scale p) hp).2.2.2.2.2.2.2.2.2.1 t) z
      next := fun n p hp t z=>congrFun (congrFun ((hF (scale p) hp).2.2.2.2.2.2.2.2.2.2.1 n) t) z
      flow := fun n p hp=>(hF (scale p) hp).2.2.2.2.2.2.2.2.2.2.2.1 n
      amplitude := fun n p hp=>(hF (scale p) hp).2.2.2.2.2.2.2.2.2.2.2.2.1 n
      physical_deriv := fun n p hp=>(hF (scale p) hp).2.2.2.2.2.2.2.2.2.2.2.2.2.1 n
      physical_bound := fun n p hp=>(hF (scale p) hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2 n }
  have hscale (η : ParameterSpace ell) : scale (c • η)=η := by
    change c⁻¹ • (c • η)=η
    rw [smul_smul,inv_mul_cancel₀ hc.ne',one_smul]
  have hpath (n : ℕ) (t : ℝ) :
      ContDiffOn ℝ 4 (P.path n 0 (clampLE δ t)) ((w1_jointParamScale m ell) ⁻¹' w1ReserveBox a ell 0) ∧
      ∀ j : ℕ,1≤j→j≤4→∀ q∈((w1_jointParamScale m ell) ⁻¹' w1ReserveBox a ell 0),
      ‖iteratedFDeriv ℝ j (P.path n 0 (clampLE δ t)) q‖≤D₁^j := by
    rw [heqdom]
    refine ⟨(hjets P n).2.1.2.2.1 t,?_⟩
    intro j hj hj4 q hq
    exact (P.path_bound_clamp n j (fun _=>D₁) ((hjets P n).2.2.2 j hj hj4) t q hq.1).trans
      (le_self_pow₀ hD₁ (by omega))
  have Hextract (n : ℕ) (t : ℝ) := w1_rescaled_jet_extract m ell hm a D₁ hD₁
    (P.path n 0 (clampLE δ t)) (hpath n t).1 (hpath n t).2
  have he (n : ℕ) (t : ℝ) (z : Phase) :
      (fun η : ParameterSpace ell=>(P.path n 0 (clampLE δ t) (c • η,z)).2)=
        fun η=>φn η n 0 (clampLE δ t) z := by
    funext η
    change φn (scale (c • η)) n 0 (clampLE δ t) z=_
    rw [hscale]
  have hKc : 1≤D₁*c := one_le_mul_of_one_le_of_one_le hD₁ (one_le_pow₀ (by exact_mod_cast hm))
  have hlim := w1_actual_picard_limit ell a δ (D₁*c) H.a_pos hKc φn φ hconv
    (fun n t z=>he n t z ▸ (Hextract n t z).1)
    (fun j hj hj4 n t z η hη=>he n t z ▸ (Hextract n t z).2 j hj hj4 η hη)
  have hsub := (w1_doubled_subset_reserve H.a_pos ell).trans (w1_reserve_antitone H.a_pos ell (show 0≤3 by omega))
  have hclamp (t : ℝ) (ht : t∈fixedTimeInterval (τ/L)) : clampLE δ t=t := by
    unfold clampLE
    rw [min_eq_right (ht.2.trans hTδ.le),max_eq_right (by linarith [ht.1])]
  rw [htau]
  refine ⟨f,φ,F,φn,hF,hconv,?_⟩
  intro t ht
  have hc' (z : Phase) : ContDiffOn ℝ 3 (fun η=>φ η 0 t z) (doubledParameterBox a ell) := by
    simpa only [hclamp t ht] using (hlim t z).1
  have hb' (z : Phase) (j : ℕ) (hj : 1≤j) (hj3 : j≤3) (η : ParameterSpace ell) (hη : η∈doubledParameterBox a ell) :
      ‖iteratedFDerivWithin ℝ j (fun ξ=>φ ξ 0 t z) (doubledParameterBox a ell) η‖≤(D₁*(m:ℝ)^9)^j := by
    simpa only [hclamp t ht,c] using (hlim t z).2 j hj hj3 η hη
  have Hlog := hlog m ell a B h H (fun η z=>φ η 0 t z) hc' hb'
  intro z
  obtain ⟨hcd,hbd⟩ := Hlog z
  have he' : EqOn (fun η=>Real.log (f η t z))
      (fun η=>Real.log (w1PerturbDatum L B h η (φ η 0 t z))) (doubledParameterBox a ell) := by
    intro η hη
    dsimp only
    rw [(hF η (hsub hη)).1 t z,hclamp t ht]
  refine ⟨hcd.congr he',?_⟩
  intro j hj hj3 η hη
  rw [iteratedFDerivWithin_congr he' hη j]
  exact hbd j hj hj3 η hη

end RieszChaos.ProofsB
