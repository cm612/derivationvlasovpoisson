module

public import RieszChaos.Proofs.RegKernelFlow

/-! Causality of the two-time frame. Only the reference field needs a Lipschitz bound. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter Topology RieszChaos.Proofs

theorem mthree_frame_local {α T s t : ℝ} {f g : ℝ → Phase → ℝ}
    {Φ Ψ : ℝ → ℝ → Phase → Phase} (hf : BaseProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    (hΨ : IsVlasovCharacteristicFamily α T g Ψ)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T + 1)
    (he : EqOn f g (Icc s t)) : Φ t s = Ψ t s := by
  funext z
  have hi : Icc s t ⊆ profileTimeInterval T := Icc_subset_Icc hs ht
  have hs' := hi (left_mem_Icc.mpr hst)
  obtain ⟨L, hL, hlip⟩ := hf.field_boundedLipschitz.lipschitz
  let w := fun r => Φ r s z - Ψ r s z
  let D := fun r => vlasovField α f r (Φ r s z) - vlasovField α f r (Ψ r s z)
  have hw : ContinuousOn w (Icc s t) := by
    intro r hr
    exact ((hΦ.deriv r (hi hr) s hs' z).continuousWithinAt.sub
      (hΨ.deriv r (hi hr) s hs' z).continuousWithinAt).mono hi
  have hd : ∀ r ∈ Ico s t, HasDerivWithinAt w (D r) (Ici r) r := by
    intro r hr
    have hr' := Ico_subset_Icc_self hr
    have hn : profileTimeInterval T ∈ 𝓝[Ici r] r :=
      mem_of_superset (Icc_mem_nhdsGE hr.2)
        (fun _ h => hi ⟨hr.1.trans h.1, h.2⟩)
    have heq : vlasovField α g r = vlasovField α f r := by
      unfold vlasovField rieszField spatialDensity
      rw [he hr']
    have h₂ := hΨ.deriv r (hi hr') s hs' z
    rw [heq] at h₂
    exact ((hΦ.deriv r (hi hr') s hs' z).sub h₂).mono_of_mem_nhdsWithin hn
  have h0 : w s = 0 := by simp [w, hΦ.identity s hs' z, hΨ.identity s hs' z]
  have hb : ∀ r ∈ Ico s t, ‖D r‖ ≤ max 1 (2 * L) * ‖w r‖ := by
    intro r hr
    exact rk_vlasovField_lipschitz hL (hlip r (hi (Ico_subset_Icc_self hr))) _ _
  exact sub_eq_zero.mp (eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    hw hd h0 hb t (right_mem_Icc.mpr hst))

end RieszChaos.ProofsB
