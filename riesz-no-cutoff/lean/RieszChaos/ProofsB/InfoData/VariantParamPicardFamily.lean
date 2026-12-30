module
public import RieszChaos.ProofsB.InfoData.VariantScaledPicardData
public import RieszChaos.ProofsB.InfoData.VariantFixedPointOfData
public import RieszChaos.ProofsB.InfoData.VariantInitialWeights
public import RieszChaos.ProofsB.InfoData.PerturbReserveBox

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter CoulombCutoff
open scoped ContDiff NNReal Topology

set_option maxHeartbeats 2000000 in
/-- The actual K_N parametric Picard family on the enlarged reserve
box, on common tau/L with all first-order field constants uniform
over the variant population. Actual inverse iterates converge
uniformly jointly over the entire active parameter box. -/
theorem w1_variant_param_picard_family (M : ℕ) (C : ℕ→ℝ) :
    ∃ τ R K : ℝ,0<τ ∧ 0≤R ∧ 0≤K ∧
    ∀ L : ℝ,1≤L→∀ α ρ : ℝ,∀ χ : ℝ→ℝ,VariantTailCutoff χ→(1<α ∧ α≤2)→0≤ρ→
    ∀ (m ell : ℕ) (a : ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ),W1PerturbInput M m ell a C B h→
    ∃ (f : ParameterSpace ell→ℝ→Phase→ℝ) (φ : ParameterSpace ell→ℝ→ℝ→Phase→Phase)
      (F : ParameterSpace ell→ℕ→ℝ→Phase→ℝ) (φn : ParameterSpace ell→ℕ→ℝ→ℝ→Phase→Phase),
      (∀ η∈w1ReserveBox a ell 0,
        (∀ t z,f η t z=w1PerturbDatum L B h η (φ η 0 (clampLE (τ/L) t) z)) ∧
        IsTimeDepFlow (vlasovField (variantRieszField α ρ χ (f η))) (φ η) ∧
        (∀ s t,MeasurePreserving (φ η s t) volume volume) ∧
        Continuous (fun p : ℝ×ℝ×Phase=>φ η p.1 p.2.1 p.2.2) ∧
        Continuous (fun p : ℝ×Phase=>f η p.1 p.2) ∧
        (∀ t z,0<f η t z) ∧ (∀ t,∫ z,f η t z=1) ∧
        (∀ t x,‖variantRieszField α ρ χ (f η) t x‖≤R) ∧
        (∀ t,LipschitzWith (K*L).toNNReal (variantRieszField α ρ χ (f η) t)) ∧
        F η 0=(fun _=>w1PerturbDatum L B h η) ∧
        (∀ n,F η (n+1)=fun t z=>w1PerturbDatum L B h η (φn η n 0 (clampLE (τ/L) t) z)) ∧
        (∀ n,IsTimeDepFlow (vlasovField (variantRieszField α ρ χ (F η n))) (φn η n)) ∧
        (∀ n t x,‖variantRieszField α ρ χ (F η n) t x‖≤R) ∧
        (∀ n t,Differentiable ℝ (variantRieszField α ρ χ (F η n) t)) ∧
        ∀ n t x,‖fderiv ℝ (variantRieszField α ρ χ (F η n) t) x‖≤K*L) ∧
      TendstoUniformly (fun n (p : (w1ReserveBox a ell 0)×ℝ×Phase)=>φn p.1 n 0 (clampLE (τ/L) p.2.1) p.2.2)
        (fun p=>φ p.1 0 (clampLE (τ/L) p.2.1) p.2.2) atTop := by
  let C' := fun j=>3*C j
  obtain ⟨A,B₀,hA,hB₀,hinit⟩ := w1_variant_initial_weight_constants M C'
  obtain ⟨τ,R,K,Λ,hτ,hR,hK,hΛ,H⟩ := w1_variant_first_picard_scaled A B₀ hA hB₀
  obtain ⟨C₁,hC₁,Hfield⟩ := w1_variant_first_class_field
  refine ⟨τ,R,K,hτ,hR,hK,?_⟩
  intro L hL α ρ χ hχ hα hρ m ell a B h Hinput
  let T := τ/L
  let B₁ := B₀*L
  let K₁ := K*L
  let Λ₁ := Λ*L
  obtain ⟨hT,hK₁,hΛ₁,hRT,hKT,hTΛ,H'⟩ := H L hL
  let h' := fun i z=>3*h i z
  have Hinput' : W1PerturbInput M m ell a C' B h' := w1_perturb_input_scaled Hinput 3 (by norm_num)
  have hmemb (η : w1ReserveBox a ell 0) : ((3:ℝ)⁻¹ • (η:ParameterSpace ell))∈doubledParameterBox a ell := by
    intro i
    have hη := η.property i
    change |(3:ℝ)⁻¹*(η:ParameterSpace ell) i|≤2*a
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤3⁻¹)]
    norm_num at hη
    linarith
  have heq (η : w1ReserveBox a ell 0) :
      w1PerturbDatum L B h' ((3:ℝ)⁻¹ • (η:ParameterSpace ell))=
        w1PerturbDatum L B h (η:ParameterSpace ell) :=
    w1_perturb_datum_scaled L B h 3 (by norm_num) η
  have hex (η : w1ReserveBox a ell 0) :
      ContDiff ℝ 1 (w1PerturbDatum L B h (η:ParameterSpace ell)) ∧
      (∀ z,‖w1PerturbDatum L B h (η:ParameterSpace ell) z‖≤A*w1PhaseWeight z) ∧
      ∀ z,‖fderiv ℝ (w1PerturbDatum L B h (η:ParameterSpace ell)) z‖≤B₁*w1PhaseWeight z := by
    rw [←heq η]
    refine ⟨(w1_perturb_contDiff Hinput' _ L).of_le (by exact_mod_cast (show 1≤M+10 by omega)),?_⟩
    exact ⟨fun z=>(hinit L hL m ell a B h' Hinput' _ (hmemb η) z).1,
      fun z=>(hinit L hL m ell a B h' Hinput' _ (hmemb η) z).2⟩
  classical
  have hex2 (η : w1ReserveBox a ell 0) := H' α ρ χ hχ hα hρ (w1PerturbDatum L B h η)
    (hex η).1 (hex η).2.1 (hex η).2.2
  choose F φn hF0 hFs hFcl hφn hmp hφnc hEbd hDK hweight hrec using hex2
  have hfin (η : w1ReserveBox a ell 0) := w1_variant_fixed_point_of_data hT hR hK₁ hΛ₁ hA
    (mul_nonneg hB₀ (zero_le_one.trans hL)) hRT hKT hTΛ α ρ χ hχ hα hρ (w1PerturbDatum L B h η)
    (hex η).1 (hex η).2.1 (hex η).2.2 (F η) (φn η)
    (hF0 η) (hFs η) (hFcl η) (hφn η) (hEbd η) (hDK η) (hweight η) (hrec η)
  choose f φ hfix hφ hmp' hφc hfc hfb hEf hLf hinc hconv using hfin
  let f' (η : ParameterSpace ell) := if he : η∈w1ReserveBox a ell 0 then f ⟨η,he⟩ else fun _ _=>0
  let φ' (η : ParameterSpace ell) := if he : η∈w1ReserveBox a ell 0 then φ ⟨η,he⟩ else fun _ _ z=>z
  let F' (η : ParameterSpace ell) := if he : η∈w1ReserveBox a ell 0 then F ⟨η,he⟩ else fun _ _ _=>0
  let φn' (η : ParameterSpace ell) := if he : η∈w1ReserveBox a ell 0 then φn ⟨η,he⟩ else fun _ _ _ z=>z
  refine ⟨f',φ',F',φn',?_,?_⟩
  · intro η hη
    simp only [f',φ',F',φn',dif_pos hη]
    obtain ⟨hi,hpos,hmass⟩ := w1_perturb_initial_mass Hinput' _ (hmemb ⟨η,hη⟩) L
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
      exact (Hfield α ρ χ hχ hα hρ T (2*A) (4*B₁) (by positivity) (by positivity)
        (F ⟨η,hη⟩ n) (hFcl ⟨η,hη⟩ n)).2.1 t
  · let u := fun n : ℕ=>2*T*(2*R*(1/2:ℝ)^n)
    have hu : Summable u := by
      have H := (summable_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)).mul_left (2*T*(2*R))
      exact H.congr (fun n=>by unfold u; ring)
    have hlim (p : (w1ReserveBox a ell 0)×ℝ×Phase) :
        Tendsto (fun n=>φn' p.1 n 0 (clampLE T p.2.1) p.2.2) atTop
          (𝓝 (φ' p.1 0 (clampLE T p.2.1) p.2.2)) := by
      simp only [φn',φ',dif_pos p.1.property,Subtype.coe_eta]
      exact (hconv p.1).tendsto_at (p.2.1,p.2.2)
    refine w1_uniform_from_summable_increments _ _ u hu ?_ hlim
    intro n p
    simp only [φn',dif_pos p.1.property,Subtype.coe_eta]
    exact hinc p.1 n p.2.1 p.2.2

end RieszChaos.ProofsB
