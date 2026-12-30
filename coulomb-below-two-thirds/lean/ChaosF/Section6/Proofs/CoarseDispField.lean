module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section6.Proofs.CoarseDispKernel
public import ChaosF.Gen.EnvVel
public import ChaosF.Section6.Proofs.VelBridge

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set ChaosF.S6 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

noncomputable def coarseFieldPrimitive (F : Pred) (N : ℕ) (s t : ℝ) (z : Phase) : Pos :=
  scTau N • ∫ u in Icc F.α t, ChaosF.E F.E.f u (F.E.φ u s z).1

theorem coarseField_continuousOn {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2) (z : Phase) :
    ContinuousOn (fun u => ChaosF.E F.E.f u (F.E.φ u s z).1) (F.hor N) := by
  obtain ⟨k,hkc,hki,hke,hc⟩ := coarse_kernel_path_meas s P Bs T pad Cf cf h hpad
  have hwin (u : ℝ) : k u ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [h.env.data.pad_pos,h.ok.start,(hki u).1],by linarith [h.env.data.pad_pos,h.ok.stop,h.ok.order,(hki u).2]⟩
  have hfield := dns_reference_clamped_field h.env.data k hkc hwin
  have hp : Continuous (fun u => F.E.φ (k u) s z) := hc.comp (continuous_const.prodMk continuous_id)
  have hmain := hfield.comp (continuous_id.prodMk hp.fst)
  refine hmain.continuousOn.congr ?_
  intro u hu
  change ChaosF.E F.E.f u (F.E.φ u s z).1 = ChaosF.E F.E.f (k u) (F.E.φ (k u) s z).1
  rw [hke u hu]

theorem coarseField_bound {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2) (z : Phase) :
    ∀ u ∈ F.hor N, ‖ChaosF.E F.E.f u (F.E.φ u s z).1‖ ≤ Cf := by
  intro u hu
  have hwin : u ∈ paddedWindow F.E.T pad := ⟨by linarith [h.env.data.pad_pos,h.ok.start,hu.1],by linarith [h.env.data.pad_pos,h.ok.stop,h.ok.order,hu.2]⟩
  have hh := h.env.base.field_derivatives u hwin (F.E.φ u s z) 0 (by decide)
  simpa only [norm_iteratedFDeriv_zero] using hh

end ChaosF.Proofs
