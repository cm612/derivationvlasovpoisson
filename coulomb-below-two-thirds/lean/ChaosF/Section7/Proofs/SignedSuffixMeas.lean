module

public import ChaosF.Section7.Proofs.SignedSuffixKernel
public import ChaosF.Section7.Proofs.SignedSuffixEncounter

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs

theorem signed_suffixH_meas {F : Pred} {N : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    (hpad : scTau N ≤ pad/2) (hwin : Icc L.I.b L.T' ⊆ Icc F.α F.θ) :
    Measurable (Function.uncurry (signedSuffixH F L)) := by
  obtain ⟨k,_,_,hk,hc⟩ := coarse_kernel_path_meas L.I.a P Bs T pad Cf cf h hpad
  let x := fun p : (Phase × Phase) × ℝ =>
    (F.E.φ (k p.2) L.I.a p.1.1).1 - (F.E.φ (k p.2) L.I.a p.1.2).1
  let w := fun p : (Phase × Phase) × ℝ => ((scRf N + ‖x p‖)^3)⁻¹
  have hx : Measurable x :=
    (hc.measurable.comp (measurable_fst.fst.prodMk measurable_snd)).fst.sub
      (hc.measurable.comp (measurable_fst.snd.prodMk measurable_snd)).fst
  have hw : Measurable w := ((measurable_const.add hx.norm).pow_const _).inv
  have hi : Measurable (fun p : Phase × Phase => ∫ t in Icc L.I.b L.T', w (p,t)) :=
    (hw.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Icc L.I.b L.T'))).measurable
  have hsub : Icc L.I.b L.T' ⊆ F.hor N :=
    hwin.trans (Icc_subset_Icc le_rfl (by linarith [h.ok.length]))
  have he : Function.uncurry (signedSuffixH F L) =
      fun p => min 1 (charge N * scTau N * ∫ t in Icc L.I.b L.T', w (p,t)) := by
    funext p
    unfold Function.uncurry signedSuffixH
    congr 2
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    dsimp only [w,x]
    rw [hk t (hsub ht)]
  rw [he]
  exact measurable_const.min (measurable_const.mul hi)

end ChaosF.S7
