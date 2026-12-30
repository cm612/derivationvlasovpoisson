module

public import RieszChaos.ProofsB.InfoGram.JointFiniteProfiles
public import RieszChaos.ProofsB.InfoGram.FiniteInitialBounds
public import RieszChaos.ProofsB.VariantSub.PhysicalProfileChart
public import RieszChaos.ProofsB.VariantSub.RestrictSmoothDatum

/-! # A real canonical Coulomb chart for every finite-order initial profile -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ContDiff

private theorem fixed_const_parameter_finite_jets {ell M : ℕ} {g : Phase→ℝ}
    (hg : ContDiff ℝ (M:ℕ∞) g)
    (hRapid : ∀ j : ℕ,j≤M→∃ A≥0,∀ z,japaneseBracket z^10*‖iteratedFDeriv ℝ j g z‖ ≤ A) :
    ContDiffOn ℝ (M:ℕ∞) (fun q : ParameterSpace ell×Phase=>g q.2) ((univ : Set (ParameterSpace ell))×ˢ univ) ∧
      ∀ j≤M,∃ A≥0,∀ q : ParameterSpace ell×Phase,
        japaneseBracket q.2^10*‖iteratedFDeriv ℝ j (fun p : ParameterSpace ell×Phase=>g p.2) q‖ ≤ A := by
  let P := ContinuousLinearMap.snd ℝ (ParameterSpace ell) Phase
  refine ⟨(hg.comp P.contDiff).contDiffOn,?_⟩
  intro j hj
  obtain ⟨A,hA,HA⟩ := hRapid j hj
  refine ⟨A,hA,?_⟩
  intro q
  change japaneseBracket q.2^10*‖iteratedFDeriv ℝ j (g ∘ P) q‖ ≤ A
  rw [P.iteratedFDeriv_comp_right hg q (by exact_mod_cast hj)]
  have hP : ‖P‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ _ _
  refine (mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
    (by positivity [japaneseBracket_pos q.2])).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hProd : ‖P‖^j ≤ 1 := pow_le_one₀ (norm_nonneg _) hP
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) hProd)
    (by positivity [japaneseBracket_pos q.2])).trans (HA q.2)

theorem fixed_finite_datum_of_physical_chart {M : ℕ} (hM : 2≤M)
    {T R B H : ℝ} {χ : ℝ→ℝ} {g : Phase→ℝ}
    (hT : 0<T) (hT₁ : T≤1) (hR : 0≤R) (hTR : T*R≤1) (hB : 0≤B) (hH : 0≤H)
    (hχ : VariantTailCutoff χ)
    (hg : ContDiff ℝ ((M+1:ℕ):ℕ∞) g) (hi : Integrable g) (hp : ∀ z,0<g z) (hm : (∫ z,g z)=1)
    (hBounds : ∀ z,‖g z‖ ≤ B*w1PhaseWeight z ∧ ‖fderiv ℝ g z‖ ≤ B*w1PhaseWeight z ∧
      ‖fderiv ℝ (fun z=>Real.log (g z)) z‖ ≤ B)
    (hLogLip : ∀ z w,‖fderiv ℝ (fun z=>Real.log (g z)) z-
      fderiv ℝ (fun z=>Real.log (g z)) w‖ ≤ H*‖z-w‖)
    (hRapid : ∀ j : ℕ,j≤M+1→∀ k : ℕ,∃ V≥0,∀ z,japaneseBracket z^k*‖iteratedFDeriv ℝ j g z‖ ≤ V)
    (P : VariantPhysicalProfile T R 2 0 χ g)
    (S : ∀ N : ℕ,ℝ → Config N → Config N)
    (hS : ∀ N,IsRieszParticleFlow 2 (S N)) :
    IsFiniteFixedDatum M T (g,P.density,S) := by
  obtain ⟨hJ,hW⟩ := fixed_const_parameter_finite_jets (ell:=0) hg (fun j hj=>hRapid j hj 10)
  have hgM : ContDiff ℝ (M:ℕ∞) g := hg.of_le (by exact_mod_cast (Nat.le_succ M))
  obtain ⟨hProp,hDecay⟩ := variant_joint_finite_profiles (ell:=0) (s:=univ) (g:=fun _=>g)
    hM hT hT₁ hR hTR hB hB hH isOpen_univ convex_univ
    hJ (by
      intro j hj
      obtain ⟨A,hA,HA⟩ := hW j hj
      exact ⟨A,hA,fun q _=>HA q⟩)
    (fun j hj k=>by
      obtain ⟨A,hA,HA⟩ := hRapid j (by omega) k
      exact ⟨A,hA,fun _ _=>HA⟩)
    (fun _ _=>hgM) (fun _ _=>hp) (fun _ _=>hi) (fun _ _=>hm)
    (fun _ _ z=>(hBounds z).1) (fun _ _ z=>(hBounds z).2.1)
    (fun _ _ z=>(hBounds z).2.2) (fun _ _=>hLogLip)
  obtain ⟨h0,hC,hF,hP,hMass,hScore,hForce⟩ := hProp hχ (by norm_num : (1:ℝ)<2) le_rfl le_rfl
    P.picard 0 (mem_univ _)
  refine ⟨⟨hT,h0,hP,isVariantClassicalVlasovOn_zero_iff.mp hC,hMass,?_,hScore,hS⟩,hgM,
    fun t _=>hF t,?_⟩
  · simpa only [variantRieszField_zero_cutoff,fixedDatumProfile,position] using hForce
  · intro j hj k
    obtain ⟨V,hV,HV⟩ := hDecay j hj k
    exact ⟨V,hV,HV hχ (by norm_num : (1:ℝ)<2) le_rfl le_rfl P.picard 0 (mem_univ _)⟩

end RieszChaos.ProofsB
