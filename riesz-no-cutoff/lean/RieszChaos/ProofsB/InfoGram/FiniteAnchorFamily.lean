module

public import RieszChaos.ProofsB.InfoGram.FiniteActiveChartTransfer
public import RieszChaos.ProofsB.InfoGram.FiniteUniformBackgroundInput
public import RieszChaos.ProofsB.InfoGram.FiniteChartLogStability

/-! # One finite-order anchor family with a common characteristic clock -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter
open scoped ContDiff

theorem fixed_finite_anchor_family {M : ℕ} (hM : 6≤M)
    {K A : ℝ} (hK : 0≤K) (hA : 0≤A) {χ : ℝ→ℝ} (hχ : VariantTailCutoff χ) (L : ℝ)
    (C : ℕ→ℝ) :
    ∃ F : VariantCommonFrame A K χ,∃ D C₀ : ℝ,1≤D ∧ 0<C₀ ∧
    ∃ anchor : ∀ (v : Phase→ℝ), W1PerturbInput M 2 0 ((2:ℝ)^(-(M+25:ℝ))) C v (fun _ _=>0) →
      VariantPhysicalProfile F.T F.R 2 0 χ (w1PerturbDatum L v (fun _ _=>0) (0:ParameterSpace 0)),
    (∀ (v : Phase→ℝ) (hI : W1PerturbInput M 2 0 ((2:ℝ)^(-(M+25:ℝ))) C v (fun _ _=>0)),
      let g := w1PerturbDatum L v (fun _ _=>0) (0:ParameterSpace 0)
      ContDiff ℝ 1 g ∧ (∀ z,0<g z) ∧
      (∀ z,‖g z‖ ≤ F.B*w1PhaseWeight z ∧ ‖fderiv ℝ g z‖ ≤ F.B*w1PhaseWeight z ∧
        ‖fderiv ℝ (fun z=>Real.log (g z)) z‖≤F.B) ∧
      ∀ S : (N : ℕ)→ℝ → Config N → Config N,
        (∀ N,IsRieszParticleFlow 2 (S N)) →
        IsFiniteFixedDatum M F.T (g,(anchor v hI).density,S)) ∧
    (∀ (m ell : ℕ) (a : ℝ) (v : Phase→ℝ) (h : Fin ell→Phase→ℝ)
        (hI : W1PerturbInput M m ell a C v h)
        (g : ParameterSpace ell→Phase→ℝ)
        (P : ∀ η : ParameterSpace ell,VariantPhysicalProfile F.T F.R 2 0 χ (g η)),
      EqOn g (w1PerturbDatum L v h) (doubledParameterBox a ell) →
      paramLogDerivativeBound g a m C₀ ∧
      ∀ t,W1ParameterLogJets (fun η=>(P η).density t) a (D*(m:ℝ)^9)) := by
  obtain ⟨B,H,hB,hH,hInitial⟩ := fixed_finite_initial_bounds M C L
  obtain ⟨B',hB',hActive⟩ := variant_active_initial_caps (M:=M) C L
  obtain ⟨F,hBF⟩ := variant_common_frame (max B B') hA hK hχ
  have hB₁ : B≤F.B := (le_max_left _ _).trans hBF
  have hB₂ : B'≤F.B := (le_max_right _ _).trans hBF
  let a : ℝ := (2:ℝ)^(-(M+25:ℝ))
  have h0 : (0:ParameterSpace 0)∈doubledParameterBox a 0 := fun i=>Fin.elim0 i
  have hEx (v : Phase→ℝ) (hI : W1PerturbInput M 2 0 a C v (fun _ _=>0)) :
      Nonempty (VariantPhysicalProfile F.T F.R 2 0 χ (w1PerturbDatum L v (fun _ _=>0) (0:ParameterSpace 0))) := by
    let g := w1PerturbDatum L v (fun _ _=>0) (0:ParameterSpace 0)
    obtain ⟨hg,_,_,_,hBnd,_,_⟩ := hInitial 2 0 a v _ hI 0 h0
    have hg' : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast (show 1≤M+1 by omega))
    have hVal z := (hBnd z).1.trans (mul_le_mul_of_nonneg_right hB₁ (w1_phase_weight_slow.1 z))
    have hDer z := (hBnd z).2.1.trans (mul_le_mul_of_nonneg_right hB₁ (w1_phase_weight_slow.1 z))
    obtain ⟨Q⟩ := F.allFamilies (by norm_num : (1:ℝ)<2) le_rfl le_rfl (ell:=0) univ (fun _=>g)
      (fun _ _=>hg') (fun _ _=>hVal) (fun _ _=>hDer)
    obtain ⟨P,_⟩ := variant_physical_profile_chart F.T_pos F.T_le_one F.R_nonneg F.short F.B_nonneg
      hχ (by norm_num : (1:ℝ)<2) le_rfl le_rfl (hg'.differentiable one_ne_zero) hVal hDer Q
    exact ⟨P⟩
  let anchor (v : Phase→ℝ) (hI : W1PerturbInput M 2 0 a C v (fun _ _=>0)) := Classical.choice (hEx v hI)
  obtain ⟨D,C₀,hD,hC₀,HJ⟩ := fixed_finite_active_chart_transfer hχ F C L (by
    intro m ell a v h hI η hη
    obtain ⟨hg,hBnd⟩ := hActive m ell a v h hI η hη
    exact ⟨hg,fun z=>⟨(hBnd z).1.trans (mul_le_mul_of_nonneg_right hB₂ (w1_phase_weight_slow.1 z)),
      (hBnd z).2.trans (mul_le_mul_of_nonneg_right hB₂ (w1_phase_weight_slow.1 z))⟩⟩)
  refine ⟨F,D,C₀,hD,hC₀,anchor,?_,HJ⟩
  intro v hI g
  obtain ⟨hg,hi,hp,hm,hBnd,hLog,hRapid⟩ := hInitial 2 0 a v _ hI 0 h0
  have hBnd' (z : Phase) : ‖g z‖≤F.B*w1PhaseWeight z ∧ ‖fderiv ℝ g z‖≤F.B*w1PhaseWeight z ∧
      ‖fderiv ℝ (fun z=>Real.log (g z)) z‖≤F.B :=
    ⟨(hBnd z).1.trans (mul_le_mul_of_nonneg_right hB₁ (w1_phase_weight_slow.1 z)),
      (hBnd z).2.1.trans (mul_le_mul_of_nonneg_right hB₁ (w1_phase_weight_slow.1 z)),
      (hBnd z).2.2.trans hB₁⟩
  exact ⟨hg.of_le (by exact_mod_cast (show 1≤M+1 by omega)),hp,hBnd',fun S hS=>
    fixed_finite_datum_of_physical_chart (by omega : 2≤M) F.T_pos F.T_le_one F.R_nonneg F.short F.B_nonneg hH
      hχ hg hi hp hm hBnd' hLog hRapid (anchor v hI) S hS⟩

end RieszChaos.ProofsB
