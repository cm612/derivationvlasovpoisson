module

public import RieszChaos.ProofsB.VarSup.PicardFixedPoint
public import RieszChaos.ProofsB.VarSup.PicardWeights

/-! # The nonlinear family on the reserve box

Adapted from the InfoData estimates for VariantParamPicardFamily.
-/

@[expose] public section
namespace RieszChaos.ProofsB.VarSupPicard

section
open Set MeasureTheory Filter CoulombCutoff
open scoped ContDiff NNReal Topology

set_option maxHeartbeats 720000 in
theorem uncut_param_picard_family {α : ℝ} (hα : 2 < α ∧ α < 3) (M : ℕ) (C : ℕ→ℝ) :
    ∃ τ R K : ℝ,0<τ ∧ 0≤R ∧ 0≤K ∧
    ∀ L : ℝ,1≤L→
    ∀ (m ell : ℕ) (a : ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ),PerturbInput M m ell a C B h→
    ∃ (f : ParameterSpace ell→ℝ→Phase→ℝ) (φ : ParameterSpace ell→ℝ→ℝ→Phase→Phase)
      (F : ParameterSpace ell→ℕ→ℝ→Phase→ℝ) (φn : ParameterSpace ell→ℕ→ℝ→ℝ→Phase→Phase),
      (∀ η∈ReserveBox a ell 0,
        (∀ t z,f η t z=PerturbDatum L B h η (φ η 0 (clampLE (τ/L) t) z)) ∧
        IsTimeDepFlow (CoulombCutoff.vlasovField (rieszField α (f η))) (φ η) ∧
        (∀ s t,MeasurePreserving (φ η s t) volume volume) ∧
        Continuous (fun p : ℝ×ℝ×Phase=>φ η p.1 p.2.1 p.2.2) ∧
        Continuous (fun p : ℝ×Phase=>f η p.1 p.2) ∧
        (∀ t z,0<f η t z) ∧ (∀ t,∫ z,f η t z=1) ∧
        (∀ t x,‖rieszField α (f η) t x‖≤R) ∧
        (∀ t,LipschitzWith (K*L).toNNReal (rieszField α (f η) t)) ∧
        F η 0=(fun _=>PerturbDatum L B h η) ∧
        (∀ n,F η (n+1)=fun t z=>PerturbDatum L B h η (φn η n 0 (clampLE (τ/L) t) z)) ∧
        (∀ n,IsTimeDepFlow (CoulombCutoff.vlasovField (rieszField α (F η n))) (φn η n)) ∧
        (∀ n t x,‖rieszField α (F η n) t x‖≤R) ∧
        (∀ n t,Differentiable ℝ (rieszField α (F η n) t)) ∧
        ∀ n t x,‖fderiv ℝ (rieszField α (F η n) t) x‖≤K*L) ∧
      TendstoUniformly (fun n (p : (ReserveBox a ell 0)×ℝ×Phase)=>φn p.1 n 0 (clampLE (τ/L) p.2.1) p.2.2)
        (fun p=>φ p.1 0 (clampLE (τ/L) p.2.1) p.2.2) atTop := by
  let C' := fun j=>3*C j
  obtain ⟨A,B₀,hA,hB₀,hinit⟩ := uncut_initial_weight_constants M C'
  obtain ⟨τ,R,K,Λ,hτ,hR,hK,hΛ,H⟩ := uncut_first_picard_scaled hα A B₀ hA hB₀
  obtain ⟨C₁,hC₁,Hfield⟩ := uncut_first_class_field hα
  refine ⟨τ,R,K,hτ,hR,hK,?_⟩
  intro L hL m ell a B h Hinput
  let T := τ/L
  let B₁ := B₀*L
  let K₁ := K*L
  let Λ₁ := Λ*L
  obtain ⟨hT,hK₁,hΛ₁,hRT,hKT,hTΛ,H'⟩ := H L hL
  let h' := fun i z=>3*h i z
  have Hinput' : PerturbInput M m ell a C' B h' := perturb_input_scaled Hinput 3 (by norm_num)
  have hmemb (η : ReserveBox a ell 0) : ((3:ℝ)⁻¹ • (η:ParameterSpace ell))∈doubledParameterBox a ell := by
    intro i
    have hη := η.property i
    change |(3:ℝ)⁻¹*(η:ParameterSpace ell) i|≤2*a
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤3⁻¹)]
    norm_num at hη
    linarith
  have heq (η : ReserveBox a ell 0) :
      PerturbDatum L B h' ((3:ℝ)⁻¹ • (η:ParameterSpace ell))=
        PerturbDatum L B h (η:ParameterSpace ell) :=
    perturb_datum_scaled L B h 3 (by norm_num) η
  have hex (η : ReserveBox a ell 0) :
      ContDiff ℝ 1 (PerturbDatum L B h (η:ParameterSpace ell)) ∧
      (∀ z,‖PerturbDatum L B h (η:ParameterSpace ell) z‖≤A*PhaseWeight z) ∧
      ∀ z,‖fderiv ℝ (PerturbDatum L B h (η:ParameterSpace ell)) z‖≤B₁*PhaseWeight z := by
    rw [←heq η]
    refine ⟨(perturb_contDiff Hinput' _ L).of_le (by exact_mod_cast (show 1≤M+10 by omega)),?_⟩
    exact ⟨fun z=>(hinit L hL m ell a B h' Hinput' _ (hmemb η) z).1,
      fun z=>(hinit L hL m ell a B h' Hinput' _ (hmemb η) z).2⟩
  classical
  have hex2 (η : ReserveBox a ell 0) := H' (PerturbDatum L B h η)
    (hex η).1 (hex η).2.1 (hex η).2.2
  choose F φn hF0 hFs hFcl hφn hmp hφnc hEbd hDK hweight hrec using hex2
  have hfin (η : ReserveBox a ell 0) := uncut_fixed_point_of_data hα hT hR hK₁ hΛ₁ hA
    (mul_nonneg hB₀ (zero_le_one.trans hL)) hRT hKT hTΛ (PerturbDatum L B h η)
    (hex η).1 (hex η).2.1 (hex η).2.2 (F η) (φn η)
    (hF0 η) (hFs η) (hFcl η) (hφn η) (hEbd η) (hDK η) (hweight η) (hrec η)
  choose f φ hfix hφ hmp' hφc hfc hfb hEf hLf hinc hconv using hfin
  let f' (η : ParameterSpace ell) := if he : η∈ReserveBox a ell 0 then f ⟨η,he⟩ else fun _ _=>0
  let φ' (η : ParameterSpace ell) := if he : η∈ReserveBox a ell 0 then φ ⟨η,he⟩ else fun _ _ z=>z
  let F' (η : ParameterSpace ell) := if he : η∈ReserveBox a ell 0 then F ⟨η,he⟩ else fun _ _ _=>0
  let φn' (η : ParameterSpace ell) := if he : η∈ReserveBox a ell 0 then φn ⟨η,he⟩ else fun _ _ _ z=>z
  refine ⟨f',φ',F',φn',?_,?_⟩
  · intro η hη
    simp only [f',φ',F',φn',dite_eq_left hη]
    obtain ⟨hi,hpos,hmass⟩ := perturb_initial_mass Hinput' _ (hmemb ⟨η,hη⟩) L
    rw [heq ⟨η,hη⟩] at hi hpos hmass
    refine ⟨hfix _,hφ _,hmp' _,hφc _,hfc _,?_,?_,hEf _,hLf _,hF0 _,hFs _,hφn _,hEbd _,?_,hDK _⟩
    · intro t z
      rw [hfix]; exact hpos _
    · intro t
      simp_rw [hfix]
      have hm := hmp' ⟨η,hη⟩ 0 (clampLE T t)
      rw [←integral_map hm.measurable.aemeasurable (by rw [hm.map_eq]; exact hi.aestronglyMeasurable),hm.map_eq]
      exact hmass
    · intro n t
      exact (Hfield T (2*A) (4*B₁) (by positivity) (by positivity)
        (F ⟨η,hη⟩ n) (hFcl ⟨η,hη⟩ n)).2.1 t
  · let u := fun n : ℕ=>2*T*(2*R*(1/2:ℝ)^n)
    have hu : Summable u := by
      have H := (summable_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)).mul_left (2*T*(2*R))
      exact H.congr (fun n=>by unfold u; ring)
    have hlim (p : (ReserveBox a ell 0)×ℝ×Phase) :
        Tendsto (fun n=>φn' p.1 n 0 (clampLE T p.2.1) p.2.2) atTop
          (𝓝 (φ' p.1 0 (clampLE T p.2.1) p.2.2)) := by
      simp only [φn',φ',dite_eq_left p.1.property,Subtype.coe_eta]
      exact (hconv p.1).tendsto_at (p.2.1,p.2.2)
    refine uniform_from_summable_increments _ _ u hu ?_ hlim
    intro n p
    simp only [φn',dite_eq_left p.1.property,Subtype.coe_eta]
    exact hinc p.1 n p.2.1 p.2.2

end

end RieszChaos.ProofsB.VarSupPicard
