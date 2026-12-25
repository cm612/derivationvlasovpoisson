module

public import RieszChaos.ProofsB.VariantSub.ConstantParameterJets
public import RieszChaos.ProofsB.VariantSub.ShortJointFamily

/-! # Canonical zero-dimensional chart for each smooth initial law -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter CoulombCutoff
open scoped ContDiff NNReal

structure VariantPhysicalProfile (T R a r : ℝ) (χ : ℝ → ℝ) (g : Phase → ℝ) where
  picard : VariantPicardFamily 0 T R a r χ univ (fun _=>g)
  characteristic : ℝ → ℝ → Phase → Phase
  flow : IsTimeDepFlow (CoulombCutoff.vlasovField
    (variantRieszField a r χ (fun t z=>g (picard.inverse 0 t z)))) characteristic
  inverse_eq : ∀ t z,picard.inverse 0 t z=characteristic 0 (clampLE T t) z
  force_cont : Continuous (fun p : ℝ×Pos=>
    variantRieszField a r χ (fun t z=>g (picard.inverse 0 t z)) p.1 p.2)
  force_bound : ∀ t x,‖variantRieszField a r χ (fun t z=>g (picard.inverse 0 t z)) t x‖ ≤ R
  force_lip : ∀ t,LipschitzWith (Real.toNNReal R)
    (variantRieszField a r χ (fun t z=>g (picard.inverse 0 t z)) t)
  weight_bound : ∀ t z,w1PhaseWeight (picard.inverse 0 t z) ≤ (21:ℝ)^10*w1PhaseWeight z

abbrev VariantPhysicalProfile.density {T R a r : ℝ} {χ : ℝ → ℝ} {g : Phase → ℝ}
    (F : VariantPhysicalProfile T R a r χ g) (t : ℝ) (z : Phase) : ℝ :=
  g (F.picard.inverse 0 t z)

theorem variant_physical_profile_chart {T R B a r : ℝ} {χ : ℝ → ℝ} {g : Phase → ℝ}
    (hT : 0<T) (hT₁ : T≤1) (hR : 0≤R) (hTR : T*R≤1) (hB : 0≤B)
    (hχ : VariantTailCutoff χ) (ha : 1<a) (ha₂ : a≤2) (hr : 0≤r)
    (hg : Differentiable ℝ g) (hVal : ∀ z,‖g z‖ ≤ B*w1PhaseWeight z)
    (hDer : ∀ z,‖fderiv ℝ g z‖ ≤ B*w1PhaseWeight z)
    (F : VariantPicardFamily 0 T R a r χ univ (fun _=>g)) :
    ∃ P : VariantPhysicalProfile T R a r χ g, P.picard=F := by
  have hp : (0:ParameterSpace 0) ∈ (univ : Set (ParameterSpace 0)) := mem_univ _
  obtain ⟨hEc,hEL,hAmp,φ,hφ,hΨ⟩ := variant_physical_picard_limit hT hT₁ hR hTR hB hB
    hχ ha ha₂ hr hg hVal hDer (fun n=>F.f n 0) (fun n=>F.φ n 0) (F.inverse 0)
    (fun n=>funext fun t=>funext (F.next n 0 hp t))
    (fun n=>F.flow n 0 hp) (fun n t=>(F.force_reg n 0 hp t).differentiable one_ne_zero)
    (fun n=>F.force_cap n 0 hp) (fun n=>F.force_cont n 0 hp)
    (by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      filter_upwards [Metric.tendstoUniformly_iff.mp F.uniform_inverse ε hε] with n hn q
      exact hn (⟨0,hp⟩,q.1,q.2))
  refine ⟨⟨F,φ,hφ,hΨ,hEc,hAmp,?_,?_⟩,rfl⟩
  · have hE : Real.toNNReal R = (⟨R,hR⟩ : NNReal) := Real.toNNReal_of_nonneg hR
    rw [hE]
    exact hEL
  · intro t z
    rw [hΨ]
    exact variant_short_flow_weights hT.le hT₁ hR hTR (fun t _ x=>hAmp t x) hφ (clampLE T t)
      ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩ z

end RieszChaos.ProofsB
