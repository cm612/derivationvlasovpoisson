module

public import RieszChaos.Setting.LinearisedNodes
public import RieszChaos.Setting.C2Profile

/-!
# Two-derivative physical and fixed-frame centring

The physical centring identity for the linearised kernel, and its fixed-frame
pull-back, under `C2Profile` (phase derivatives of order at most two), as used
by the Schatten chain and by `lemma_tubes` (TeX 2274–2276 and 2325).  The proofs
are the `C2Profile` proofs of `Proofs/Centring.lean`; the frozen statements in
`Setting/LinearisedNodes.lean` are their `BaseProfile` specialisations.
-/

@[expose] public section

open MeasureTheory

namespace RieszChaos

/-- **Physical centring under two derivatives.** Under `C2Profile`, the physical
linearised kernel `T_t` is separately centred with respect to `f_t dz`
(TeX 176–180, 380–382). -/
theorem C2Profile.linearisedKernel_separatelyCentred {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : C2Profile α T f) (hα : IsRieszExponent α) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    IsSeparatelyCentredKernel (vlasovMeasure f t) (linearisedKernel α f t) :=
  Proofs.linearisedKernel_separatelyCentred_proof h hα ht

/-- **Fixed-frame centring under two derivatives.** Under `C2Profile` and a Vlasov
frame, the pulled-back kernel is separately centred with respect to `f_0 dz`
(TeX 168–180, 380–382). -/
theorem C2Profile.pulledBackKernel_separatelyCentred {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : C2Profile α T f) (hα : IsRieszExponent α) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    IsSeparatelyCentredKernel (vlasovMeasure f 0) (pulledBackKernel α f Φ t) :=
  RieszChaos.pulledBackKernel_separatelyCentred hframe
    (fun s hs => C2Profile.linearisedKernel_separatelyCentred h hα hs) ht

end RieszChaos
