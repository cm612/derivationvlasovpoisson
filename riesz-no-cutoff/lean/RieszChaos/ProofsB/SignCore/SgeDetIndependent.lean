module

public import RieszChaos.ProofsB.SignCore.SgeWeightFlow
public import RieszChaos.ProofsB.S5.S5DerivAux

/-! # The initial variational bound from the generating profile -/

@[expose] public section

open Set
open scoped ContDiff

namespace RieszChaos.ProofsB

theorem sge_det_independent_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SgcPath α T f) (flow : IndependentVlasovFlow α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc 0 T, ∀ b h : ℝ, 0 < b → 0 < h → h ≤ 1 →
      ∀ q ∈ Icc 0 h, ∀ z : Phase,
        ‖fderiv ℝ (scaledPath b h (fun r w => independentPath flow.Φ s r w) q) z‖ ≤ C := by
  obtain ⟨C, hC, hflow⟩ := sge_scaledFlow_lipschitz hf flow
  refine ⟨C, hC.le, fun s hs b h hb hh hh1 q hq z => ?_⟩
  let F := scaledPath b h (fun r w => independentPath flow.Φ s r w) q
  have hLip : LipschitzWith ⟨C, hC.le⟩ F := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    rw [dist_eq_norm, dist_eq_norm]
    have h := hflow s hs b h hb hh hh1 q hq (unscalePhase b h v) (unscalePhase b h w)
    rwa [independentRel, scalePhase_sub, scalePhase_sub,
      scalePhase_unscalePhase hb.ne' hh.ne', scalePhase_unscalePhase hb.ne' hh.ne'] at h
  exact norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := z) hLip

theorem sge_det_independent_input {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SgcPath α T f) (flow : IndependentVlasovFlow α T f)
    {s b h l : ℝ} (hs : s ∈ Icc 0 T) (hb : 0 < b) (hh : 0 < h) (hh1 : h ≤ 1) :
    Nonempty (ScaledPathDerivInput b h l (fun r w => independentPath flow.Φ s r w) 1) := by
  obtain ⟨C, hC, hind⟩ := sge_det_independent_bound hf flow
  refine ⟨⟨fun _ => C, fun _ => hC, ?_, ?_⟩⟩
  · intro q hq
    have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
    have hqP : s + q ∈ profileTimeInterval T :=
      ⟨add_nonneg hs.1 hq.1, by linarith [hs.2, hq.2]⟩
    have hcd := characteristic_shifted_contDiff flow.characteristic hqP hsP
    exact (scalePhaseCLM b h).contDiff.comp (hcd.comp (unscalePhaseCLM b h).contDiff)
  · intro q hq m hm hm1 z
    have heq : m = 1 := le_antisymm hm1 hm
    subst m
    simpa only [norm_iteratedFDeriv_one, Nat.sub_self, pow_zero, mul_one] using
      hind s hs b h hb hh hh1 q hq z

#print axioms sge_det_independent_bound
#print axioms sge_det_independent_input

end RieszChaos.ProofsB
