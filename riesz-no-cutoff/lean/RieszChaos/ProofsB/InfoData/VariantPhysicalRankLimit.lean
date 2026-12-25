module
public import RieszChaos.ProofsB.InfoData.VariantJointHigherRank
public import RieszChaos.ProofsB.InfoData.VariantTimedJetLimit
public import RieszChaos.ProofsB.InfoData.PerturbTimedLinearJets

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter CoulombCutoff
open scoped ContDiff Topology

set_option maxHeartbeats 2000000 in
/-- Physical phase jets of the actual variant Picard limit through
any finite order J-1. The inactive parameter space has dimension zero,
so no high-order parameter rescaling is charged for phase regularity.
The estimates and time continuity are uniform in all variant kernels. -/
theorem w1_variant_physical_rank_limit {T R K A : ℝ}
    (hT : 0≤T) (hR : 0≤R) (hK : 0≤K) (hA : 0≤A) (J : ℕ) (hJ : 1≤J) :
    ∃ D : ℝ,1≤D ∧ ∀ α ρ : ℝ,∀ χ : ℝ→ℝ,VariantTailCutoff χ→(1<α ∧ α≤2)→0≤ρ→
      ∀ (fin : Phase→ℝ),ContDiff ℝ J fin→
      (∀ j≤J,∀ z,japaneseBracket z^10*‖iteratedFDeriv ℝ j fin z‖≤A) →
      ∀ (F : ℕ→ℝ→Phase→ℝ) (φn : ℕ→ℝ→ℝ→Phase→Phase) (ψ : ℝ→Phase→Phase),
      F 0=(fun _=>fin) →
      (∀ n,F (n+1)=fun t z=>fin (φn n 0 (clampLE T t) z)) →
      (∀ n,IsTimeDepFlow (vlasovField (variantRieszField α ρ χ (F n))) (φn n)) →
      (∀ n t x,‖variantRieszField α ρ χ (F n) t x‖≤R) →
      (∀ n t,Differentiable ℝ (variantRieszField α ρ χ (F n) t)) →
      (∀ n t x,‖fderiv ℝ (variantRieszField α ρ χ (F n) t) x‖≤K) →
      TendstoUniformly (fun n (p : ℝ×Phase)=>φn n 0 (clampLE T p.1) p.2) (fun p=>ψ p.1 p.2) atTop →
      (∀ t,ContDiff ℝ (J-1:ℕ) (ψ t)) ∧
      (∀ j≤J-1,Continuous (fun q : ℝ×Phase=>iteratedFDeriv ℝ j (ψ q.1) q.2)) ∧
      ∀ j : ℕ,1≤j→j≤J-1→∀ t z,‖iteratedFDeriv ℝ j (ψ t) z‖≤D^j := by
  obtain ⟨D,hD,H⟩ := W1VariantJointPicard.uniform_order_rank hJ hT hR hK hA J hJ le_rfl
  refine ⟨D,hD,?_⟩
  intro α ρ χ hχ hα hρ fin hfin hfinB F φn ψ hF0 hFs hφn hE hEd hEK hconv
  let P₀ := ParameterSpace 0
  let V := P₀×Phase
  let s := (univ : Set P₀)
  let L := ContinuousLinearMap.snd ℝ P₀ Phase
  let datum := fin ∘ L
  have hL : ‖L‖≤1 := ContinuousLinearMap.norm_snd_le _ _ _
  have hdatumReg : ContDiffOn ℝ J datum (s×ˢ univ) :=
    (hfin.comp L.contDiff).contDiffOn
  have hdatumBound (j : ℕ) (hj : j≤J) (q : V) (_ : q∈s×ˢ univ) :
      japaneseBracket q.2^10*‖iteratedFDeriv ℝ j datum q‖≤A := by
    have H' : ‖iteratedFDeriv ℝ j datum q‖≤‖iteratedFDeriv ℝ j fin q.2‖ := by
      unfold datum
      rw [L.iteratedFDeriv_comp_right hfin q (by exact_mod_cast hj)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)
    exact (mul_le_mul_of_nonneg_left H' (by positivity)).trans (hfinB j hj q.2)
  let P : W1VariantJointPicard J 0 T R K A α ρ χ s :=
    { cutoff := hχ, exponent := hα, rho_nonneg := hρ
      datum := datum
      f := fun n _=>F n
      φ := fun n _=>φn n
      T_nonneg := hT, R_nonneg := hR, K_nonneg := hK, A_nonneg := hA
      s_open := isOpen_univ, s_convex := convex_univ
      datum_reg := hdatumReg, datum_bound := hdatumBound
      initial := fun p hp t z=>congrFun (congrFun hF0 t) z
      next := fun n p hp t z=>congrFun (congrFun (hFs n) t) z
      flow := fun n _ _=>hφn n
      amplitude := fun n _ _=>hE n
      physical_deriv := fun n _ _=>hEd n
      physical_bound := fun n _ _=>hEK n }
  let L' := ContinuousLinearMap.inr ℝ P₀ Phase
  let M' := ContinuousLinearMap.snd ℝ P₀ Phase
  have hL' : ‖L'‖≤1 := ContinuousLinearMap.norm_inr_le_one _ _ _
  have hM' : ‖M'‖≤1 := ContinuousLinearMap.norm_snd_le _ _ _
  have H' (n : ℕ) := w1_timed_linear_jets J (s×ˢ (univ : Set Phase)) (isOpen_univ.prod isOpen_univ)
      (fun t=>P.path n 0 (clampLE T t)) (H P n).2.1.2.2.1 (H P n).2.1.2.2.2 L' M' hL' hM'
  have he (n : ℕ) (t : ℝ) : (fun z : Phase=>M' (P.path n 0 (clampLE T t) (L' z)))=φn n 0 (clampLE T t) := rfl
  have hpre : L' ⁻¹' (s×ˢ (univ : Set Phase))=univ := by unfold s; simp
  have hreg (n : ℕ) (t : ℝ) : ContDiff ℝ J (φn n 0 (clampLE T t)) := by
    have HH := H' n
    dsimp only at HH
    rw [hpre] at HH
    exact contDiffOn_univ.mp (he n t ▸ HH.1 t)
  have hc (n j : ℕ) (hj : j≤J) : Continuous
      (fun q : ℝ×Phase=>iteratedFDeriv ℝ j (φn n 0 (clampLE T q.1)) q.2) := by
    have HH := H' n
    dsimp only at HH
    rw [hpre] at HH
    apply continuousOn_univ.mp
    simpa only [he,univ_prod_univ] using HH.2.1 j hj
  have hb (j : ℕ) (hj : 1≤j) (hjJ : j≤J) (n : ℕ) (t : ℝ) (z : Phase) :
      ‖iteratedFDeriv ℝ j (φn n 0 (clampLE T t)) z‖≤D^j := by
    have HH := H' n
    dsimp only at HH
    rw [hpre] at HH
    have H'' := he n t ▸ HH.2.2 j hjJ t z (mem_univ _)
    exact H''.trans ((P.path_bound_clamp n j (fun _=>D) ((H P n).2.2.2 j hj hjJ) t (L' z) (mem_univ _)).trans
      (le_self_pow₀ hD (by omega)))
  have hJ' : J-1+1=J := by omega
  obtain ⟨h1,h2,h3,_⟩ := w1_timed_finite_jet_limit (J-1) (fun n t=>φn n 0 (clampLE T t))
    ψ D hD (fun n t=>hJ'.symm ▸ hreg n t)
    (fun n j hj=>hc n j (by omega)) (fun j hj hjJ n t z=>hb j hj (by omega) n t z) hconv
  exact ⟨h1,h2,h3⟩

end RieszChaos.ProofsB
