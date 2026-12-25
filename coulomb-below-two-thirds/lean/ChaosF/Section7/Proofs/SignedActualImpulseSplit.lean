module

public import ChaosF.Section7.Proofs.SignedImpulseSplit
public import ChaosF.Section7.Proofs.SignedNearFar
public import ChaosF.Section2.Proofs.ImpBias
public import ChaosF.Section6.Proofs.PiAdd

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs

/-- Split the true coarse impulse at the near/far radius, with the
reference field kept as a separate term and the original source
list unchanged. -/
theorem signed_actual_impulse_split {F : Pred} {N : ℕ} (L : Restart N)
    (χ : ℝ → ℝ) (hχ : RepulsiveChaos.RadialCutoff χ)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    (ha : L.I.a∈paddedWindow F.E.T pad) (hb : L.I.b∈paddedWindow F.E.T pad)
    (he : 0 < F.E.ε N) (y : ℝ) (Z : Config N) (i : Fin N) :
    let K := outForce χ F.E.ζ (F.E.ε N) (rr L)
    let B := outForce χ F.E.ζ (F.E.ε N) y
    jimp F L χ L.I.a Z i =
      (∑ j∈Finset.univ.erase i, signedKernelImpulse F L (fun x => K x-B x) (Z i) (Z j)) +
      (∑ j∈Finset.univ.erase i, signedKernelImpulse F L B (Z i) (Z j)) -
        signedFieldImpulse F L (Z i) := by
  let K := outForce χ F.E.ζ (F.E.ε N) (rr L)
  let B := outForce χ F.E.ζ (F.E.ε N) y
  have hCore := pi_core_continuous h.env.cut he
  have hOut (d : ℝ) : Continuous (outForce χ F.E.ζ (F.E.ε N) d) := by
    unfold outForce RepulsiveChaos.radialForce
    exact hCore.sub ((hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul hCore)
  have hW := ib_uIcc_sub ha hb
  have hφ (z : Phase) : ContinuousOn (fun t => (F.E.φ t L.I.a z).1) (uIcc L.I.a L.I.b) :=
    (show ContinuousOn (fun t => F.E.φ t L.I.a z) (uIcc L.I.a L.I.b) from fun u hu =>
      (h.env.flow.deriv L.I.a ha u (hW hu) z).continuousAt.continuousWithinAt).fst
  have hrel (j) : ContinuousOn (fun t => (F.rel L.I.a Z i j t).1) (uIcc L.I.a L.I.b) :=
    (hφ (Z i)).sub (hφ (Z j))
  have hecont : ContinuousOn (fun u => ChaosF.E F.E.f u (F.path L.I.a Z i u).1) (uIcc L.I.a L.I.b) := by
    refine (ib_E_cont h.env.data h.env.flow ha ha hb (Z i)).continuousOn.congr ?_
    intro u hu
    simp [Pred.path,ib_clamp_id hu]
  rw [signed_impulse_split F L χ Z i
    (fun j => (hOut _).comp_continuousOn (hrel j)) hecont]
  have hs (j) : signedPairImpulse F L χ (Z i) (Z j) =
      signedKernelImpulse F L (fun x => K x-B x) (Z i) (Z j) +
        signedKernelImpulse F L B (Z i) (Z j) := by
    rw [signed_pair_impulse_kernel]
    have hDiff := signed_kernel_impulse_diff (F:=F) L K B (Z i) (Z j)
    have hI (d : ℝ) :
        let U := fun u => charge N • outForce χ F.E.ζ (F.E.ε N) d ((F.rel L.I.a Z i j u).1)
        IntervalIntegrable U volume L.I.a L.I.b ∧
          IntervalIntegrable (fun t => ((L.I.b-t)/L.I.h) • U t) volume L.I.a L.I.b := by
      let U := fun u => charge N • outForce χ F.E.ζ (F.E.ε N) d ((F.rel L.I.a Z i j u).1)
      have hm : ContinuousOn U (uIcc L.I.a L.I.b) :=
        (continuous_const_smul _).comp_continuousOn ((hOut _).comp_continuousOn (hrel j))
      have hw : Continuous (fun t : ℝ => (L.I.b-t)/L.I.h) :=
        (continuous_const.sub continuous_id).div_const _
      exact ⟨hm.intervalIntegrable,(hw.continuousOn.smul hm).intervalIntegrable⟩
    rw [hDiff (hI (rr L)) (hI y),sub_add_cancel]
  simp_rw [hs,Finset.sum_add_distrib]
  rfl

end ChaosF.S7
