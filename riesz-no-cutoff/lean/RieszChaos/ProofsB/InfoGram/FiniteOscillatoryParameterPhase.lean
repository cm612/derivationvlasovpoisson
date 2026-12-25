module

public import RieszChaos.ProofsB.InfoGram.FiniteOscillatoryPhaseSlice
public import RieszChaos.ProofsB.VariantSub.UniformPhaseRankLimit
public import RieszChaos.ProofsB.InfoData.PerturbParamPicardPrecise
public import RieszChaos.ProofsB.InfoData.PerturbPicardHigherRank
public import RieszChaos.ProofsB.InfoData.PerturbRescaledJetExtract
public import RieszChaos.ProofsB.InfoData.PerturbLogFromInverse
public import RieszChaos.ProofsB.InfoData.PerturbGlobalField

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter CoulombCutoff
open scoped ContDiff Topology

set_option maxHeartbeats 2500000 in
/-- Choose one actual nonlinear classical solution family with uniform
parameter-log jets on the manuscript's doubled box. The four joint
jets of the Picard iterates are auxiliary, and only three are passed
to the limit. All constants precede the frozen parameters. -/
theorem fixed_oscillatory_parameter_phase_jets (M : ℕ) (C : ℕ→ℝ) :
    ∃ τ K : ℝ,0<τ ∧ 0<K ∧
    ∀ L : ℝ,1≤L→∃ K_L D_L : ℝ,1≤K_L ∧ 1≤D_L ∧
    ∀ (m ell : ℕ) (a : ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ),
      W1PerturbInput M m ell a C B h →
      ∃ (f : ParameterSpace ell→ℝ→Phase→ℝ) (φ : ParameterSpace ell→ℝ→ℝ→Phase→Phase),
        (∀ η∈doubledParameterBox a ell,
          f η 0=w1PerturbDatum L B h η ∧ IsFixedClassicalVlasovOn 2 (τ/L) (f η) ∧
          IsVlasovCharacteristic 1 (f η) (φ η) ∧
          (∀ t∈fixedTimeInterval (τ/L),∀ z,f η t z=w1PerturbDatum L B h η (φ η 0 t z)) ∧
          (∀ t z,0<f η t z) ∧ (∀ t,∫ z,f η t z=1) ∧
          Continuous (fun p : ℝ×Pos=>selfField 1 (f η) p.1 p.2) ∧
          (∀ t,Differentiable ℝ (selfField 1 (f η) t)) ∧
          Continuous (fun p : ℝ×Pos=>fderiv ℝ (selfField 1 (f η) p.1) p.2) ∧
          ∀ t x,|RieszChaos.spatialDensity (f η) t x|≤K ∧ ‖rieszField 2 (f η) t x‖≤K ∧
            ‖fderiv ℝ (rieszField 2 (f η) t) x‖≤K*L) ∧
        (∀ t∈fixedTimeInterval (τ/L),W1ParameterLogJets (fun η=>f η t) a (K_L*(m:ℝ)^9)) ∧
        ∀ η∈doubledParameterBox a ell,∀ t∈fixedTimeInterval (τ/L),
          ContDiff ℝ 2 (φ η 0 t) ∧ ∀ z,
            ‖fderiv ℝ (φ η 0 t) z‖ ≤ D_L^2 ∧ ‖iteratedFDeriv ℝ 2 (φ η 0 t) z‖ ≤ D_L^2 := by
  obtain ⟨δ,α,Cφ,A,hδ,hα,hα1,hCφ,hA,hpic⟩ := w1_perturb_parameter_picard_precise M C
  obtain ⟨D,hD,hclassbound⟩ := w1_class_linear_field_bound A 1 α (by norm_num) hα hα1
  obtain ⟨R,L₀,hR,hL₀,hfield⟩ := IsLEClass.selfField_bounds («ω»:=1) (Or.inl rfl) (A:=A) (c:=1) (by norm_num)
  let τ := min (δ/2) 1
  let K := D*(1+(3+9*|C 1|)*Cφ)
  have hτ : 0<τ := lt_min (by positivity) (by norm_num)
  have hK : 0<K := by unfold K; positivity
  refine ⟨τ,K,hτ,hK,?_⟩
  intro L hL
  have hL0 : 0<L := zero_lt_one.trans_le hL
  obtain ⟨B₁,hB₁,hpic'⟩ := hpic L hL
  obtain ⟨K₁,hK₁,hfield'⟩ := hfield α (B₁*Cφ) hα hα1
  obtain ⟨A₁,hA₁,hinit⟩ := w1_perturb_joint_initial_jets M C L
  obtain ⟨D₁,hD₁,hjets⟩ := W1JointPicard.uniform_fourth_rank hδ.le hR.le hK₁ hA₁
  obtain ⟨K_L,hKL,hlog⟩ := w1_param_log_from_inverse_jets M C L D₁ hD₁
  refine ⟨K_L,D₁,hKL,hD₁,?_⟩
  intro m ell a B h H
  have hm : 1≤m := by linarith [H.m_ge]
  obtain ⟨f,φ,F,φn,hF,hconv⟩ := hpic' m ell a B h H
  have hT : 0<τ/L := div_pos hτ hL0
  have hTδ : τ/L<δ := (div_le_self hτ.le hL).trans_lt
    (lt_of_le_of_lt (min_le_left _ _) (by linarith))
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
  let P : W1JointPicard ell δ R K₁ A₁ s :=
    { datum := datum
      f := fun n p=>F (scale p) n
      φ := fun n p=>φn (scale p) n
      T_nonneg := hδ.le
      R_nonneg := hR.le
      K_nonneg := hK₁
      A_nonneg := hA₁
      s_open := hs
      s_convex := hcv
      datum_reg := hinit'.1
      datum_bound := hinit'.2
      initial := fun p hp t z=>congrFun (congrFun (hF (scale p) hp).2.2.2.2.1 t) z
      next := fun n p hp t z=>congrFun (congrFun ((hF (scale p) hp).2.2.2.2.2.1 n) t) z
      flow := fun n p hp=>(hF (scale p) hp).2.2.2.2.2.2.2 n
      amplitude := fun n p hp t x=>(hfield' δ (F (scale p) n) ((hF (scale p) hp).2.2.2.2.2.2.1 n) t).1 x
      physical_deriv := fun n p hp t=>(hfield' δ (F (scale p) n) ((hF (scale p) hp).2.2.2.2.2.2.1 n) t).2.2.1.differentiable one_ne_zero
      physical_bound := fun n p hp t x=>(hfield' δ (F (scale p) n) ((hF (scale p) hp).2.2.2.2.2.2.1 n) t).2.2.2.1 x }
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
  refine ⟨f,φ,?_,?_,?_⟩
  · intro η hη
    obtain ⟨hd,hf,hφ,hfix,_,_,_,_⟩ := hF η (hsub hη)
    have hclass := hf.isClassicalVPSolutionOn («ω»:=1) (Or.inl rfl) hδ (by norm_num) hα hα1 hd hφ hfix
    refine ⟨?_,w1_fixedClassical_of_localClass hT hTδ (by norm_num) hα hf hclass,hφ,?_,
      hf.pos,hf.integral_eq_one,hf.continuous_selfField (by norm_num) hα,
      (fun t=>(hfield' δ (f η) hf t).2.2.1.differentiable one_ne_zero),
      hf.continuous_fderiv_selfField (Or.inl rfl) hδ.le (by norm_num) hα hα1,?_⟩
    · funext z
      rw [hfix,clampLE_zero hδ.le,hφ.self]
    · intro t ht z
      rw [hfix,hclamp t ht]
    · intro t x
      have hb : 0≤B₁ := by rw [hB₁]; linarith [H.const_nonneg 1]
      have h := hclassbound δ (B₁*Cφ) (f η) (mul_nonneg hb (zero_le_one.trans hCφ)) hf t x
      rw [w1_riesz_coulomb_field]
      have hDK : D≤K := by
        unfold K
        exact le_mul_of_one_le_right hD.le (by linarith [mul_nonneg (by positivity : 0≤3+9*|C 1|) (zero_le_one.trans hCφ)])
      have hbL : B₁≤(3+9*|C 1|)*L := by
        rw [hB₁]
        nlinarith only [hL,le_abs_self (C 1),mul_nonneg (abs_nonneg (C 1)) (sub_nonneg.mpr hL)]
      have hB : 1+B₁*Cφ≤(1+(3+9*|C 1|)*Cφ)*L := by
        have H := mul_le_mul_of_nonneg_right hbL (zero_le_one.trans hCφ)
        nlinarith
      exact ⟨h.1.trans hDK,h.2.1.trans hDK,h.2.2.trans
        ((mul_le_mul_of_nonneg_left hB hD.le).trans_eq (by unfold K; ring))⟩
  · intro t ht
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
      rw [(hF η (hsub hη)).2.2.2.1 t z,hclamp t ht]
    refine ⟨hcd.congr he',?_⟩
    intro j hj hj3 η hη
    rw [iteratedFDerivWithin_congr he' hη j]
    exact hbd j hj hj3 η hη

  · let V := (doubledParameterBox a ell)×ℝ
    let g (n : ℕ) (p : V) := φn p.1 n 0 (clampLE δ p.2)
    let u (p : V) := φ p.1 0 (clampLE δ p.2)
    have hG (n : ℕ) (p : V) : ContDiff ℝ 4 (g n p) ∧
        ∀ j : ℕ,1≤j→j≤4→∀ z,‖iteratedFDeriv ℝ j (g n p) z‖≤D₁^j := by
      have hps : c • (p.1:ParameterSpace ell)∈s := by
        change scale (c • (p.1:ParameterSpace ell))∈w1ReserveBox a ell 0
        rw [hscale]
        exact hsub p.1.property
      have hh := hpath n p.2
      rw [heqdom] at hh
      have H := fixed_oscillatory_phase_slice hs (zero_le_one.trans hD₁)
        (P.path n 0 (clampLE δ p.2)) hh.1 hh.2 (c • (p.1:ParameterSpace ell)) hps
      have heq : (fun z=>(P.path n 0 (clampLE δ p.2) (c • (p.1:ParameterSpace ell),z)).2)=g n p :=
        funext fun z=>congrFun (he n p.2 z) p.1
      rwa [heq] at H
    have hCv : TendstoUniformly (fun n (p : V×Phase)=>g n p.1 p.2) (fun p=>u p.1 p.2) atTop := by
      rw [Metric.tendstoUniformly_iff] at hconv ⊢
      intro ε hε
      filter_upwards [hconv ε hε] with n hn p
      exact hn (⟨p.1.1,hsub p.1.1.property⟩,p.1.2,p.2)
    obtain ⟨hReg,hLim⟩ := variant_uniform_phase_rank_limit 2 g u
      (fun n p=>(hG n p).1.of_le (by norm_num)) (fun j=>D₁^j)
      (fun j=>pow_nonneg (zero_le_one.trans hD₁) j)
      (fun n p j hj h₃ z=>(hG n p).2 j hj (by omega) z) hCv
    intro η hη t ht
    let p : V := (⟨η,hη⟩,t)
    have hp : u p=φ η 0 t := by dsimp [u,p]; rw [hclamp t ht]
    have hb (j : ℕ) (hj : 1≤j) (hj' : j≤2) (z : Phase) :
        ‖iteratedFDeriv ℝ j (u p) z‖≤D₁^j :=
      le_of_tendsto (((hLim j hj').tendsto_at (p,z)).norm)
        (Filter.Eventually.of_forall (fun n=>(hG n p).2 j hj (by omega) z))
    rw [←hp]
    exact ⟨hReg p,fun z=>⟨(by rw [←norm_iteratedFDeriv_one]; exact
      (hb 1 le_rfl (by omega) z).trans (pow_le_pow_right₀ hD₁ (by omega))),
      hb 2 (by omega) le_rfl z⟩⟩

end RieszChaos.ProofsB
