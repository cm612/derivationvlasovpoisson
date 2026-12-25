module
public import RieszChaos.ProofsB.InfoData.PerturbNonlinearParamLip
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Calculus.TangentCone.Real

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory CoulombCutoff
open scoped ContDiff

theorem w1_fixedClassical_restrict {f : ℝ→Phase→ℝ} {T U : ℝ}
    (hT : 0<T) (hTU : T≤U) (hf : IsFixedClassicalVlasovOn 2 U f) :
    IsFixedClassicalVlasovOn 2 T f := by
  have hsub : fixedTimeInterval T⊆fixedTimeInterval U := Icc_subset_Icc le_rfl hTU
  have hsub' := Set.prod_mono hsub (Subset.rfl : (Set.univ : Set Phase)⊆_)
  refine ⟨hf.contDiffOn.mono hsub',fun t ht=>hf.integrable t (hsub ht),
    fun t ht=>hf.spatialDensity_integrable t (hsub ht),
    fun t ht=>hf.field_integrable t (hsub ht),?_⟩
  intro t ht z
  have hu : UniqueDiffOn ℝ (fixedTimeInterval T ×ˢ (Set.univ:Set Phase)) :=
    (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hm : (t,z) ∈ fixedTimeInterval T ×ˢ (Set.univ:Set Phase) := ⟨ht,mem_univ _⟩
  rw [fderivWithin_subset hsub' (hu (t,z) hm)
    (hf.contDiffOn.differentiableOn (by norm_num) (t,z) (hsub' hm))]
  exact hf.equation t (hsub ht) z

/-- The actual nonlinear short-time solutions and their inverse flows
can be selected as a common parameter family with a uniform Lipschitz
constant in the active parameters at the m³ scale. Shorten the common
τ only by a constant independent of L and the active block. This is
the zeroth/first difference-quotient precursor to eq:param-der. -/
theorem w1_perturb_parameter_family_lip (M : ℕ) (C : ℕ→ℝ) :
    ∃ τ K D : ℝ,0<τ ∧ 0<K ∧ 0<D ∧
    ∀ L : ℝ,1≤L→∀ (m ell : ℕ) (a : ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ),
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
        ∀ η∈doubledParameterBox a ell,∀ ξ∈doubledParameterBox a ell,∀ t∈fixedTimeInterval (τ/L),
          (∀ z,|Real.log (f η t z)-Real.log (f ξ t z)|≤D*(m:ℝ)^3*‖η-ξ‖) ∧
          (∀ z,‖φ η 0 t z-φ ξ 0 t z‖≤D*(m:ℝ)^3*‖η-ξ‖) ∧
          ∀ x,‖rieszField 2 (f η) t x-rieszField 2 (f ξ) t x‖≤D*(m:ℝ)^3*‖η-ξ‖ := by
  obtain ⟨τ₀,K,hτ₀,hK,hsol⟩ := w1_perturb_classical_global M C
  obtain ⟨D₀,hD₀,hinitLip⟩ := w1_initial_log_parameter_lipschitz M C
  let B₀ := 3+3*|C 1|
  let J := 8*Real.pi*K+2
  let U := Real.exp ((1+K)*τ₀)
  let τ := min τ₀ (1/(2*J*B₀*U))
  let D := 2*D₀*(1+J+U*τ₀*J)
  have hB₀ : 0<B₀ := by unfold B₀; positivity
  have hJ : 0<J := by unfold J; positivity
  have hU : 0<U := Real.exp_pos _
  have hτ : 0<τ := lt_min hτ₀ (by positivity)
  have hD : 0<D := by unfold D; positivity
  refine ⟨τ,K,D,hτ,hK,hD,?_⟩
  intro L hL m ell a B h H
  have hL0 := zero_lt_one.trans_le hL
  let T := τ/L
  let T₀ := τ₀/L
  have hT : 0<T := div_pos hτ hL0
  have hTT : T≤T₀ := div_le_div_of_nonneg_right (min_le_left _ _) hL0.le
  have hsub : fixedTimeInterval T⊆fixedTimeInterval T₀ := Icc_subset_Icc le_rfl hTT
  classical
  have hex (η : {η : ParameterSpace ell // η∈doubledParameterBox a ell}) :=
    hsol L hL m ell a B h H η η.property
  choose f φ hs using hex
  let F (η : ParameterSpace ell) := if hη : η∈doubledParameterBox a ell then f ⟨η,hη⟩ else fun _ _=>0
  let Φ (η : ParameterSpace ell) := if hη : η∈doubledParameterBox a ell then φ ⟨η,hη⟩ else fun _ _ z=>z
  have hF (η : ParameterSpace ell) (hη : η∈doubledParameterBox a ell) : F η=f ⟨η,hη⟩ := by simp [F,hη]
  have hΦ (η : ParameterSpace ell) (hη : η∈doubledParameterBox a ell) : Φ η=φ ⟨η,hη⟩ := by simp [Φ,hη]
  refine ⟨F,Φ,?_,?_⟩
  · intro η hη
    rw [hF η hη,hΦ η hη]
    obtain ⟨h0,hcl,hφ,htrans,hpos,hmass,hGc,hGd,hDG,hfield⟩ := hs ⟨η,hη⟩
    exact ⟨h0,w1_fixedClassical_restrict hT hTT hcl,hφ,fun t ht=>htrans t (hsub ht),
      hpos,hmass,hGc,hGd,hDG,hfield⟩
  · intro η hη ξ hξ
    rw [hF η hη,hF ξ hξ,hΦ η hη,hΦ ξ hξ]
    let i : {η : ParameterSpace ell // η∈doubledParameterBox a ell} := ⟨η,hη⟩
    let j : {η : ParameterSpace ell // η∈doubledParameterBox a ell} := ⟨ξ,hξ⟩
    obtain ⟨h0,hcl,hφ,htrans,hpos,hmass,hGc,hGd,hDG,hfield⟩ := hs i
    obtain ⟨g0,gcl,gφ,gtrans,gpos,gmass,gGc,gGd,gDG,gfield⟩ := hs j
    let K' : NNReal := ⟨K*L,by positivity⟩
    have hLipG : ∀ t,LipschitzWith K' (selfField 1 (f i) t) := by
      intro t
      exact lipschitzWith_of_nnNorm_fderiv_le (hGd t) (fun x=>by
        rw [←NNReal.coe_le_coe,coe_nnNorm]
        have hh := (hfield t x).2.2
        rw [w1_riesz_coulomb_field] at hh
        exact hh)
    have hLip := lipschitzWith_vlasovField hLipG
    have hLip0 (z w : Phase) :
        |Real.log (w1PerturbDatum L B h η z)-Real.log (w1PerturbDatum L B h η w)|≤
          B₀*L*‖z-w‖ := by
      rw [←Real.norm_eq_abs]
      refine convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _=>((w1_perturb_contDiff H η L).differentiable (by simp) z).log
          ((w1_perturb_initial_mass H η hη L).2.1 z).ne') (fun z _=>?_ ) (mem_univ w) (mem_univ z)
      have hh := w1_perturb_log_deriv H η hη L z
      rw [abs_of_pos hL0] at hh
      have hp := mul_nonneg (abs_nonneg (C 1)) (sub_nonneg.mpr hL)
      exact hh.trans (by unfold B₀; nlinarith [le_abs_self (C 1),hp])
    have hKT : (max 1 K':NNReal)*T≤(1+K)*τ₀ := by
      have hk : ((max 1 K':NNReal):ℝ)≤(1+K)*L := by
        rw [NNReal.coe_max,NNReal.coe_one]
        apply max_le
        · nlinarith [mul_nonneg hK.le hL0.le]
        · change K*L≤(1+K)*L; linarith
      calc
        _ ≤ ((1+K)*L)*T₀ := mul_le_mul hk hTT hT.le (by positivity)
        _ = _ := by unfold T₀; field_simp
    have hExp : Real.exp ((max 1 K':NNReal)*T)≤U := Real.exp_le_exp.mpr hKT
    have hτb : τ≤1/(2*J*B₀*U) := min_le_right _ _
    have hsmall : J*(B₀*L)*Real.exp ((max 1 K':NNReal)*T)*T≤1/2 := by
      calc
        _ ≤ J*(B₀*L)*U*T := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp (by positivity)) hT.le
        _ = J*B₀*U*τ := by unfold T; field_simp
        _ ≤ _ := by
          have hb := (le_div_iff₀ (show 0<2*J*B₀*U by positivity)).mp hτb
          nlinarith only [hb]
    let P := D₀*(m:ℝ)^3*‖η-ξ‖
    have hP : 0≤P := by unfold P; positivity
    obtain ⟨hE,hflow,hlog⟩ := w1_nonlinear_log_stability hT.le hK.le (by positivity : 0≤B₀*L) hP
      (w1_fixedClassical_restrict hT hTT hcl) (w1_fixedClassical_restrict hT hTT gcl)
      hφ gφ hLip (fun t _=>hpos t) (fun t _=>gpos t)
      (fun t _=>hmass t) (fun t _=>gmass t)
      (fun t ht=>htrans t (hsub ht)) (fun t ht=>gtrans t (hsub ht))
      (fun t _ x=>(hfield t x).1) (fun t _ x=>(gfield t x).1)
      (fun t _ x=>(hfield t x).2.1) (fun t _ x=>(gfield t x).2.1)
      hLip0 (hinitLip L m ell a B h H η hη ξ hξ) hsmall
    have hTτ : T≤τ₀ := (div_le_self hτ.le hL).trans (min_le_left _ _)
    intro t ht
    change t∈fixedTimeInterval T at ht
    refine ⟨fun z=>(hlog t ht z).trans ?_,fun z=>(hflow t ht z).trans ?_,
      fun x=>(hE t ht x).trans ?_⟩
    · have hDD : 2*D₀≤D := by unfold D; exact le_mul_of_one_le_right (by positivity) (by linarith [mul_nonneg (mul_nonneg hU.le hτ₀.le) hJ.le])
      unfold P
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDD (by positivity : 0≤(m:ℝ)^3)) (norm_nonneg (η-ξ))
      linarith only [hh]
    · have h := mul_le_mul hExp hTτ hT.le hU.le
      calc
        _ ≤ U*τ₀*(2*J*P) := mul_le_mul_of_nonneg_right h (by positivity)
        _ ≤ _ := by
          have hDD : 2*D₀*(U*τ₀*J)≤D := mul_le_mul_of_nonneg_left (by linarith [hJ.le]) (by positivity)
          unfold P
          have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDD (by positivity : 0≤(m:ℝ)^3)) (norm_nonneg (η-ξ))
          linarith only [hh]
    · have hDD : 2*D₀*J≤D := mul_le_mul_of_nonneg_left (by linarith [mul_nonneg (mul_nonneg hU.le hτ₀.le) hJ.le]) (by positivity)
      unfold P
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDD (by positivity : 0≤(m:ℝ)^3)) (norm_nonneg (η-ξ))
      linarith only [hh]

end RieszChaos.ProofsB
