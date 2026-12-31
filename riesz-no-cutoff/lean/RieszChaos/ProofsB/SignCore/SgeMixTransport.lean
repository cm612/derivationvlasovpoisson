module

public import RieszChaos.ProofsB.Cut.CutMicroRows
public import Mathlib.Analysis.Calculus.MeanValue

/-! # The trial mixture along the generating characteristics -/
@[expose] public section
namespace RieszChaos.ProofsB
open Set

theorem sge_mix_transport (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (N : ℕ) (t : ℝ) (ht : t ∈ profileTimeInterval D.T) :
    D.F N t = D.F N 0 ∘ D.flow.Φ 0 t := by
  have h0 : (0:ℝ) ∈ profileTimeInterval D.T := ⟨le_rfl, by linarith [D.hT]⟩
  obtain ⟨G,_,_,_,_,_,_,_,hF⟩ := hm.mixture
  funext z
  rw [Function.comp_apply, hF N t z ht, hF N 0 _ h0, D.flow.characteristic.identity 0 h0]
  have hd (r) (hr : r ∈ profileTimeInterval D.T) :
      HasDerivWithinAt (fun u => D.g u (D.flow.Φ u t z)) 0 (profileTimeInterval D.T) r := by
    have hc := D.flow.characteristic.deriv r hr t ht z
    have hp : HasDerivWithinAt (fun u => (u, D.flow.Φ u t z))
        ((1:ℝ), vlasovField D.α D.g r (D.flow.Φ r t z)) (profileTimeInterval D.T) r :=
      ((hasDerivAt_id r).hasDerivWithinAt (s := profileTimeInterval D.T)).prodMk hc
    have hg := ((hm.classical.contDiffOn.differentiableOn (by norm_num))
      (r, D.flow.Φ r t z) ⟨hr,mem_univ _⟩).hasFDerivWithinAt
    have hmap (u) (hu : u ∈ profileTimeInterval D.T) :
        (u,D.flow.Φ u t z) ∈ profileTimeInterval D.T ×ˢ (univ : Set Phase) := ⟨hu,mem_univ _⟩
    have hv := hg.comp_hasDerivWithinAt r hp (fun u hu => hmap u hu)
    rw [show ((1:ℝ), vlasovField D.α D.g r (D.flow.Φ r t z)) =
      (1, (velocity (D.flow.Φ r t z), rieszField D.α D.g r (position (D.flow.Φ r t z))))
      from rfl, hm.classical.equation r hr _] at hv
    exact hv
  have he := constant_of_has_deriv_right_zero (fun r hr => (hd r hr).continuousWithinAt)
    (fun x hx => (hd x ⟨hx.1,hx.2.le⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE hx.2) (fun _ hy => ⟨hx.1.trans hy.1,hy.2⟩))) t ht
  rw [D.flow.characteristic.identity t ht] at he
  rw [he]

#print axioms sge_mix_transport
end RieszChaos.ProofsB
