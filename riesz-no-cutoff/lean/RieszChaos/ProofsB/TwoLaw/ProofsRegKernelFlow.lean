module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.Proofs.RegKernelFlow

/-! Version for two laws of
`RieszChaos.Proofs.RegKernelFlow`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace
open RieszChaos

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.Proofs

theorem rk_flow_contDiff_gen {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ContDiff ℝ 1 (fun w : Phase => Φ t 0 w) := by
  have hw : ContDiffOn ℝ 1 (fun w : Phase => (t, w)) (univ : Set Phase) :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  have h := hframe.characteristics.contDiffOn.comp hw (fun w _ => ⟨ht, mem_univ _⟩)
  exact contDiffOn_univ.mp h

end RieszChaos.Proofs

end
