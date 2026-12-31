module

public import RieszChaos.ProofsB.CutTransport.GfinS3

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.GfsSplit

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11
open RieszChaos.ProofsB.CutAssembly

/-- The good part of `D.a` at one scale `N` is bounded by the good part of the cut
symbol `a` at the same scale plus the off-ball part. -/
lemma gfs_good_le_sum (D : CutTrial) {R : ℝ} (hR : 0 < R) (n : ℕ) (s : ℝ) {N : ℕ}
    (hN : 1 ≤ N) (a : ℕ → ℝ → Phase → Pos)
    (hAa : ∀ t : ℝ, ∀ w : Phase, ‖w‖ < R → D.a N t w = a N t w)
    (hgate : ∀ u ∈ Icc (0 : ℝ) (signH D.row N), ∀ (i j : Fin N) (Z : Config N),
      0 ≤ goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z *
        (1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z))
    (hI : ∀ i j : Fin N, i < j →
      IntervalIntegrable (fun u : ℝ => ∫ Z : Config N,
          gfsGoodIntegrand D (D.a N) n s i j u Z ∂(productLaw (D.F N) s N)) volume 0 (signH D.row N) ∧
      (∀ u ∈ Icc (0 : ℝ) (signH D.row N), Integrable (fun Z : Config N =>
          gfsGoodIntegrand D (a N) n s i j u Z) (productLaw (D.F N) s N)) ∧
      (∀ u ∈ Icc (0 : ℝ) (signH D.row N), Integrable (fun Z : Config N =>
          gfsOffIntegrand D R (D.a N) n s i j u Z) (productLaw (D.F N) s N)) ∧
      IntervalIntegrable (fun u : ℝ => ∫ Z : Config N,
          gfsGoodIntegrand D (a N) n s i j u Z ∂(productLaw (D.F N) s N)) volume 0 (signH D.row N) ∧
      IntervalIntegrable (fun u : ℝ => ∫ Z : Config N,
          gfsOffIntegrand D R (D.a N) n s i j u Z ∂(productLaw (D.F N) s N)) volume 0 (signH D.row N)) :
    cutGoodPart D n s N ≤ gfsGoodWith D a n s N + gfsOffPart D R D.a n s N := by
  have hH : 0 ≤ signH D.row N := (signH_pos'' D.row hN).le
  have key : ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
      ∫ u in (0 : ℝ)..(signH D.row N), ∫ Z : Config N,
        gfsGoodIntegrand D (D.a N) n s i j u Z ∂(productLaw (D.F N) s N)
      ≤ ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
        ((∫ u in (0 : ℝ)..(signH D.row N), ∫ Z : Config N,
          gfsGoodIntegrand D (a N) n s i j u Z ∂(productLaw (D.F N) s N)) +
        ∫ u in (0 : ℝ)..(signH D.row N), ∫ Z : Config N,
          gfsOffIntegrand D R (D.a N) n s i j u Z ∂(productLaw (D.F N) s N)) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
    obtain ⟨h1, h2, h3, h4, h5⟩ := hI i j (Finset.mem_filter.mp hj).2
    exact gfs_split_inner D (fun t w hw => hAa t w hw) n s i j hH
      (fun u hu Z => hgate u hu i j Z) h1 h2 h3 h4 h5
  show gfsGoodWith D D.a n s N ≤ gfsGoodWith D a n s N + gfsOffPart D R D.a n s N
  unfold gfsGoodWith gfsOffPart
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans key (le_of_eq ?_)
  simp only [Finset.sum_add_distrib]

end RieszChaos.ProofsB.GfsSplit
