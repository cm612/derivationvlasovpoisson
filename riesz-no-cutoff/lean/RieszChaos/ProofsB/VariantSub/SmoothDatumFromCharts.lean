module

public import RieszChaos.ProofsB.VariantSub.PhysicalProfileChart

/-! # All particle indices use the same smooth initial profile -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ContDiff

theorem variant_smooth_datum_from_charts {T R B H : ℝ} {α ρ : ℕ → ℝ}
    {χ : ℝ → ℝ} {g : Phase → ℝ} (hT : 0<T) (hT₁ : T≤1)
    (hR : 0≤R) (hTR : T*R≤1) (hB : 0≤B) (hH : 0≤H)
    (hχ : VariantTailCutoff χ) (hα : ∀ N,2≤N→1<α N ∧ α N≤2) (hρ : ∀ N,2≤N→0≤ρ N)
    (hg : ContDiff ℝ ∞ g) (hi : Integrable g) (hp : ∀ z,0<g z) (hm : (∫ z,g z)=1)
    (hBounds : ∀ z,‖g z‖ ≤ B*w1PhaseWeight z ∧ ‖fderiv ℝ g z‖ ≤ B*w1PhaseWeight z ∧
      ‖fderiv ℝ (fun z=>Real.log (g z)) z‖ ≤ B)
    (hLogLip : ∀ z w,‖fderiv ℝ (fun z=>Real.log (g z)) z-
      fderiv ℝ (fun z=>Real.log (g z)) w‖ ≤ H*‖z-w‖)
    (hRapid : ∀ j k : ℕ,∃ V≥0,∀ z,japaneseBracket z^k*‖iteratedFDeriv ℝ j g z‖ ≤ V)
    (P : ∀ N, 2≤N → VariantPhysicalProfile T R (α N) (ρ N) χ g)
    (S : ∀ N : ℕ,ℝ → Config N → Config N)
    (hS : ∀ N,2≤N→IsVariantRieszParticleFlow (α N) (ρ N) χ (S N)) :
    IsSmoothVariantDatum T α ρ χ
      (g,fun N=>if hN : 2≤N then (P N hN).density else fun _=>g,S) := by
  obtain ⟨hJ,hW⟩ := variant_const_parameter_jets (ell:=0) hg hRapid
  obtain ⟨hProp,hDecay⟩ := variant_joint_smooth_profiles
    (ell:=0) (s:=univ) (g:=fun _=>g) hT hT₁ hR hTR hB hB hH isOpen_univ convex_univ
    hJ (by
      intro j
      obtain ⟨A,hA,HA⟩ := hW j
      exact ⟨A,hA,fun q _=> HA q⟩)
    (fun j k=>by
      obtain ⟨A,hA,HA⟩ := hRapid j k
      exact ⟨A,hA,fun _ _=>HA⟩)
    (fun _ _=>hg) (fun _ _=>hp) (fun _ _=>hi) (fun _ _=>hm)
    (fun _ _ z=>(hBounds z).1) (fun _ _ z=>(hBounds z).2.1)
    (fun _ _ z=>(hBounds z).2.2) (fun _ _=>hLogLip)
  have hAt (N : ℕ) (hN : 2≤N) :=
    hProp hχ (hα N hN).1 (hα N hN).2 (hρ N hN) (P N hN).picard 0 (mem_univ _)
  refine ⟨⟨hT,?_,?_,?_,?_,?_,?_,hS⟩,hg,?_,?_⟩
  · intro N hN
    simpa only [variantDatumProfile,variantDatumInitial,dif_pos hN,VariantPhysicalProfile.density] using (hAt N hN).1
  · intro N hN
    simpa only [variantDatumProfile,dif_pos hN,VariantPhysicalProfile.density] using (hAt N hN).2.2.2.1
  · intro N hN
    simpa only [variantDatumProfile,dif_pos hN,VariantPhysicalProfile.density] using (hAt N hN).2.1
  · intro N hN
    simpa only [variantDatumProfile,dif_pos hN,VariantPhysicalProfile.density] using (hAt N hN).2.2.2.2.1
  · intro N hN
    simpa only [variantDatumProfile,dif_pos hN,VariantPhysicalProfile.density,position] using (hAt N hN).2.2.2.2.2.2
  · intro N hN
    simpa only [variantDatumProfile,dif_pos hN,VariantPhysicalProfile.density] using (hAt N hN).2.2.2.2.2.1
  · intro N hN t _
    simpa only [variantDatumProfile,dif_pos hN,VariantPhysicalProfile.density] using (hAt N hN).2.2.1 t
  · intro j k
    obtain ⟨V,hV,HV⟩ := hDecay j k
    refine ⟨V,hV,fun N hN t ht z=>?_⟩
    simpa only [variantDatumProfile,dif_pos hN,VariantPhysicalProfile.density] using
      HV hχ (hα N hN).1 (hα N hN).2 (hρ N hN) (P N hN).picard 0 (mem_univ _) t ht z

end RieszChaos.ProofsB
