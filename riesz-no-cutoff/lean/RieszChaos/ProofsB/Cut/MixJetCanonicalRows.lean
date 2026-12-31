module

public import RieszChaos.ProofsB.Cut.MixJetCanonical
public import RieszChaos.ProofsB.Cut.MixJetMarkedRows

@[expose] public section
namespace RieszChaos.ProofsB

open Set

theorem cut_mix_canonical_marked_rows (D : CutTrial) {K : Set ℝ} {sc : ℝ → MidScales}
    (hsc : ShellMidScaleData K sc)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N))
    (hα2 : D.α ≤ 2) (hd : ∀ z ∈ K, (sc z).d ≤ 2-D.α) :
    cut_mix_M3_base_rows (K := K) sc D ∧
    (∀ sourceJ, cut_mix_M3_marked_rows (K := K) sc D sourceJ) ∧
    (∀ sourceJ, cut_mix_M3_inner_rows (K := K) sc D sourceJ) := by
  have hpush := cut_mix_canonical_measure_preserving D hm
  have hp := fun ε (hε : 0 < ε) => cut_mix_canonical_primitive_jets D hm ha hε
  exact ⟨cut_mix_M3_base_of_moments hsc D hm hα2 hd hpush hp,
    cut_mix_M3_marked_of_moments hsc D hm hα2 hd hpush hp,
    cut_mix_M3_inner_of_moments hsc D hm hα2 hd hpush hp⟩

end RieszChaos.ProofsB
