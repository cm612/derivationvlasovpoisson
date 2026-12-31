module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.Proofs.BackwardErrorQ

/-! Version for two laws of
`RieszChaos.Proofs.BackwardErrorQ`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace
open RieszChaos

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.Proofs

theorem bf_phys_contDiff_gen {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    ContDiff ℝ 1 (fun w : Phase => Φ 0 s w) := by
  have h := hframe.characteristics.contDiffOn_backward
  have hm : MapsTo (fun y : Phase => ((s, y) : ℝ × Phase)) univ
      (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    fun y _ => ⟨hs, mem_univ y⟩
  exact contDiffOn_univ.mp (h.comp (contDiffOn_const.prodMk contDiffOn_id) hm)

end RieszChaos.Proofs
