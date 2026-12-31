module

public import RieszChaos.ProofsB.Cut.MixEnvelope
public import RieszChaos.ProofsB.Zero.ZlgDeriv

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory

/-- The generating profile of a trial mixture has exactly the flat
profile hypotheses used for transport of the reference envelope. -/
theorem cut_mix_flat (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    FlatProfile D.α D.T D.g :=
  ⟨D.hT,hm.nonnegative,hm.classical,hm.schwartz,hm.mass,hm.flat⟩

/-- The trial and canonical flat characteristics agree by uniqueness of
the flow for the clamped field. -/
theorem cut_mix_canonical_flow (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    D.flow.Φ = zlgPhi D.hα (cut_mix_flat D hm) := by
  let hf := cut_mix_flat D hm
  let F₀ := CoulombCutoff.vlasovField (RieszChaos.FlatM4.pr_G D.α D.T D.g)
  obtain ⟨_,hDiff,_,K,hK⟩ := RieszChaos.FlatM4.pr_F_facts D.hα hf
  have hLip : ∀ t, LipschitzWith K (F₀ t) :=
    fun t => CoulombCutoff.lipschitzWith_of_fderiv_bound_of_differentiable hDiff hK t
  exact CoulombCutoff.timedepFlow_unique hLip D.clamped (zlgPhi_spec D.hα hf).2

theorem cut_mix_canonical (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    ∃ G₀ : Phase → ℝ, ZlgEnvelope D.g G₀ ∧
      ∀ N t, t ∈ profileTimeInterval D.T →
        D.F N t = zlgF D.hα (cut_mix_flat D hm) G₀ (cut_mix_rate N) t := by
  obtain ⟨G₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,hF⟩ := hm.mixture
  refine ⟨G₀,⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩,?_⟩
  intro N t ht
  funext z
  rw [hF N t z ht]
  unfold zlgF zlgG cut_mix_rate
  rw [cut_mix_canonical_flow D hm]

end RieszChaos.ProofsB
