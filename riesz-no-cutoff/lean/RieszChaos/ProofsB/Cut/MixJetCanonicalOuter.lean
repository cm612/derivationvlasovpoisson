module

public import RieszChaos.ProofsB.Cut.MixJetCanonicalCenter
public import RieszChaos.ProofsB.Cut.MixJetOuterRows

@[expose] public section
namespace RieszChaos.ProofsB

open Set

theorem cut_mix_canonical_outer_rows (D : CutTrial) {K : Set ℝ} {sc : ℝ → MidScales}
    (hsc : ShellMidScaleData K sc)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N))
    (hα2 : D.α ≤ 2) (hd : ∀ z ∈ K, (sc z).d ≤ 2-D.α) :
    ∀ sourceJ, cut_mix_M3_outer_rows (K := K) sc D sourceJ :=
  cut_mix_M3_outer_of_moments hsc D hm hα2 hd
    (cut_mix_canonical_measure_preserving D hm)
    (fun ε hε => cut_mix_canonical_primitive_jets D hm ha hε)
    (fun N hN r h s hr hh hh1 hs =>
      (cut_mix_canonical_primitive_center D hm ha hN hr hh hh1 hs).1)

end RieszChaos.ProofsB
