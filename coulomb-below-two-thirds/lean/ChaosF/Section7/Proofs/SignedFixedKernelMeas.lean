module

public import ChaosF.Section7.Proofs.SignedKernelImpulseMeas

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6

/-- Specialize the joint kernel measurability to a fixed receiver before
using it for a conditional product of source marks. -/
theorem signed_fixed_kernel_meas {F : Pred} {N : ℕ} (L : Restart N)
    {pad : ℝ} (hφ : RepulsiveChaos.ReferenceFlow F.E.T pad F.E.f F.E.φ)
    (ha : L.I.a ∈ paddedWindow F.E.T pad)
    (hab : Icc L.I.a L.I.b ⊆ paddedWindow F.E.T pad)
    (hle : L.I.a ≤ L.I.b) (K : Pos → Pos) (hK : Measurable K) (x : Phase) :
    Measurable (signedKernelImpulse F L K x) := by
  have hm := signed_kernel_impulse_meas (F:=F) L hφ ha hab hle K hK
  let f := fun w : Phase => (x,w)
  have hf : Measurable f := measurable_const.prodMk measurable_id
  have he : Function.uncurry (signedKernelImpulse F L K) ∘ f =
      signedKernelImpulse F L K x := rfl
  rw [← he]
  exact hm.comp hf

end ChaosF.S7
