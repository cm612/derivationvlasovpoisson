module
public import RieszChaos.ProofsB.InfoData.PerturbParamPicard

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter CoulombCutoff
open scoped Topology

/-- Same constructive actual Picard family as the convergence theorem,
with the local datum hypothesis and linear-in-L logarithmic constant
exposed for the subsequent classical-solution assembly. -/
theorem w1_perturb_parameter_picard_precise (M : ℕ) (C : ℕ→ℝ) :
    ∃ δ α Cφ A : ℝ,0<δ ∧ 0<α ∧ α<1 ∧ 1≤Cφ ∧ 0<A ∧
    ∀ L : ℝ,1≤L→∃ B₁ : ℝ,B₁=2+L+9*C 1 ∧ ∀ (m ell : ℕ) (a : ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ),
      W1PerturbInput M m ell a C B h →
      ∃ (f : ParameterSpace ell→ℝ→Phase→ℝ) (φ : ParameterSpace ell→ℝ→ℝ→Phase→Phase)
        (F : ParameterSpace ell→ℕ→ℝ→Phase→ℝ) (φn : ParameterSpace ell→ℕ→ℝ→ℝ→Phase→Phase),
        (∀ η∈w1ReserveBox a ell 0,
          IsLocalDatum A 1 (w1PerturbDatum L B h η) ∧
          IsLEClass δ A 1 (B₁*Cφ) α (f η) ∧ IsVlasovCharacteristic 1 (f η) (φ η) ∧
          (∀ t z,f η t z=w1PerturbDatum L B h η (φ η 0 (clampLE δ t) z)) ∧
          F η 0=(fun _=>w1PerturbDatum L B h η) ∧
          (∀ n,F η (n+1)=fun t z=>w1PerturbDatum L B h η (φn η n 0 (clampLE δ t) z)) ∧
          (∀ n,IsLEClass δ A 1 (B₁*Cφ) α (F η n)) ∧
          (∀ n,IsVlasovCharacteristic 1 (F η n) (φn η n))) ∧
        TendstoUniformly (fun n (p : (w1ReserveBox a ell 0)×ℝ×Phase)=>
          φn p.1 n 0 (clampLE δ p.2.1) p.2.2)
          (fun p=>φ p.1 0 (clampLE δ p.2.1) p.2.2) atTop := by
  let C' := fun r=>3*C r
  obtain ⟨A,hA,hinit⟩ := w1_perturb_initial_local M C'
  obtain ⟨δ,α,Cφ,hδ,hα,hα1,hCφ,hdata⟩ :=
    w1_exists_leFixedPoint_picard_data (ω:=1) (Or.inl rfl) (A:=A) (c:=1) (by norm_num)
  refine ⟨δ,α,Cφ,A,hδ,hα,hα1,hCφ,hA,?_⟩
  intro L hL
  let B₁ := 2+L+3*C' 1
  refine ⟨B₁,by unfold B₁ C'; ring,?_⟩
  obtain ⟨u,hu,hu0,hU⟩ := hdata B₁
  intro m ell a B h H
  let h' := fun i z=>3*h i z
  have H' : W1PerturbInput M m ell a C' B h' := w1_perturb_input_scaled H 3 (by norm_num)
  have hmemb (η : w1ReserveBox a ell 0) : ((3:ℝ)⁻¹ • (η:ParameterSpace ell))∈doubledParameterBox a ell := by
    intro i
    have hη := η.property i
    change |(3:ℝ)⁻¹*(η:ParameterSpace ell) i|≤2*a
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤3⁻¹)]
    norm_num at hη
    linarith
  have heq (η : w1ReserveBox a ell 0) :
      w1PerturbDatum L B h' ((3:ℝ)⁻¹ • (η:ParameterSpace ell))=
        w1PerturbDatum L B h (η:ParameterSpace ell) := w1_perturb_datum_scaled L B h 3 (by norm_num) η
  have hex (η : w1ReserveBox a ell 0) :=
    hU (w1PerturbDatum L B h (η:ParameterSpace ell))
      (heq η ▸ hinit m ell a B h' H' ((3:ℝ)⁻¹ • (η:ParameterSpace ell)) (hmemb η) L)
      (fun z=>by
        rw [←heq η]
        simpa [B₁,abs_of_nonneg (zero_le_one.trans hL)] using
          w1_perturb_log_deriv H' ((3:ℝ)⁻¹ • (η:ParameterSpace ell)) (hmemb η) L z)
  classical
  choose f φ F φn Ψ hf hφ hfΨ hΨφ hF0 hFs hFcl hφn hinc hconv using hex
  let f' (η : ParameterSpace ell) := if he : η∈w1ReserveBox a ell 0 then f ⟨η,he⟩ else fun _ _=>0
  let φ' (η : ParameterSpace ell) := if he : η∈w1ReserveBox a ell 0 then φ ⟨η,he⟩ else fun _ _ z=>z
  let F' (η : ParameterSpace ell) := if he : η∈w1ReserveBox a ell 0 then F ⟨η,he⟩ else fun _ _ _=>0
  let φn' (η : ParameterSpace ell) := if he : η∈w1ReserveBox a ell 0 then φn ⟨η,he⟩ else fun _ _ _ z=>z
  refine ⟨f',φ',F',φn',?_,?_⟩
  · intro η hη
    simp only [f',φ',F',φn',dif_pos hη]
    refine ⟨heq ⟨η,hη⟩ ▸ hinit m ell a B h' H' ((3:ℝ)⁻¹ • η) (hmemb ⟨η,hη⟩) L,hf _,hφ _,?_,hF0 _,hFs _,hFcl _,hφn _⟩
    intro t z
    rw [hfΨ,hΨφ]
  · have Hlim (p : (w1ReserveBox a ell 0)×ℝ×Phase) :
        Tendsto (fun n=>φn' p.1 n 0 (clampLE δ p.2.1) p.2.2) atTop
          (𝓝 (φ' p.1 0 (clampLE δ p.2.1) p.2.2)) := by
      simp only [φn',φ',dif_pos p.1.property,Subtype.coe_eta]
      rw [←hΨφ p.1 p.2.1 p.2.2]
      have H := (hconv p.1).tendsto_at (p.2.1,p.2.2)
      simpa only [clampLE_clampLE] using
        ((hconv p.1).tendsto_at (clampLE δ p.2.1,p.2.2))
    refine w1_uniform_from_summable_increments _ _ u hu ?_ Hlim
    intro n p
    simp only [φn',dif_pos p.1.property,Subtype.coe_eta]
    exact hinc p.1 n p.2

end RieszChaos.ProofsB
