module

public import ChaosF.Section7.Proofs.SignedNearFar
public import ChaosF.Section7.Proofs.TwoVisitSide

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6

/-- Joint measurability for both components of the forward impulse,
with no assumption of continuity on the chosen source kernel. -/
theorem signed_kernel_impulse_meas {F : Pred} {N : ℕ} (L : Restart N)
    {pad : ℝ} (hφ : RepulsiveChaos.ReferenceFlow F.E.T pad F.E.f F.E.φ)
    (ha : L.I.a ∈ paddedWindow F.E.T pad)
    (hab : Icc L.I.a L.I.b ⊆ paddedWindow F.E.T pad)
    (hle : L.I.a ≤ L.I.b) (K : Pos → Pos) (hK : Measurable K) :
    Measurable (Function.uncurry (signedKernelImpulse F L K)) := by
  let a := L.I.a
  let b := L.I.b
  let c := fun t : ℝ => max a (min t b)
  have hci (t) : c t∈Icc a b := ⟨le_max_left _ _,max_le hle (min_le_right _ _)⟩
  have hc (t) (ht : t∈Ioc a b) : c t=t := by
    unfold c
    rw [min_eq_left ht.2,max_eq_right ht.1.le]
  have hcc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hflow := visit_flow_continuous_on_clock hφ ha c hcc (fun t => hab (hci t))
  let U := fun p : (Phase × Phase) × ℝ => charge N • K
    ((F.E.φ (c p.2) a p.1.1).1-(F.E.φ (c p.2) a p.1.2).1)
  let W := fun p : (Phase × Phase) × ℝ => ((b-p.2)/L.I.h) • U p
  have hleft : Measurable (fun p : (Phase × Phase) × ℝ => (F.E.φ (c p.2) a p.1.1).1) :=
    (hflow.measurable.comp (measurable_fst.fst.prodMk measurable_snd)).fst
  have hright : Measurable (fun p : (Phase × Phase) × ℝ => (F.E.φ (c p.2) a p.1.2).1) :=
    (hflow.measurable.comp (measurable_fst.snd.prodMk measurable_snd)).fst
  have hU : Measurable U := by
    unfold U
    exact (continuous_const_smul (charge N)).measurable.comp (hK.comp (hleft.sub hright))
  have hW : Measurable W := ((measurable_const.sub measurable_snd).div_const _).smul hU
  let f := fun p : Phase × Phase => ∫ t in Ioc a b, W (p,t)
  let g := fun p : Phase × Phase => ∫ t in Ioc a b, U (p,t)
  have hf : Measurable f := (hW.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc a b))).measurable
  have hg : Measurable g := (hU.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc a b))).measurable
  have he : Function.uncurry (signedKernelImpulse F L K) = fun p => (f p,g p) := by
    funext p
    apply Prod.ext
    · change (∫ t in a..b, ((b-t)/L.I.h) • (charge N •
        K ((F.E.φ t a p.1).1-(F.E.φ t a p.2).1))) = f p
      unfold f
      rw [intervalIntegral.integral_of_le hle]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      simp [W,U,hc t ht]
    · change (∫ t in a..b, charge N • K ((F.E.φ t a p.1).1-(F.E.φ t a p.2).1)) = g p
      unfold g
      rw [intervalIntegral.integral_of_le hle]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      simp [U,hc t ht]
  rw [he]
  exact hf.prodMk hg

end ChaosF.S7
