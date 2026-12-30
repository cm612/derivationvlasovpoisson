module

public import RieszChaos.ProofsB.Cut.TriSupport
public import RieszChaos.ProofsB.Cut.TriPredictedSpeed
public import RieszChaos.ProofsB.Cut.TriMarked
public import RieszChaos.ProofsB.Cut.TrialTransfer

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory Filter
open scoped ENNReal Topology

/-- The chart restriction for an ordinary score gives both the symbol
envelope and the speed bounds required by the E2 chart estimates. -/
theorem cut_tri_ordinary_amplitude (D : CutTrial) (hD : cut_is_score D) (δ : ℝ) :
    ∃ C ≥ 0, ∃ B ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
      let μ := (productLaw (D.F N) s N).restrict (cut_tri_good_marks D s N δ)
      let M := 1 + B * (1 + (N : ℝ)^δ)
      2 * signRstar D.row N ≤ 1 ∧ 2 * signRstar D.row N ≤ M ∧
      (∀ t z z', ‖D.a N (flowClamp D.T t) z - D.a N (flowClamp D.T t) z'‖ ≤ C * phaseDist z z') ∧
      ∀ (i j : Fin N), i ≠ j → ∀ u ∈ Icc 0 (signH D.row N), ∀ᵐ Z ∂μ,
        ‖velocity (predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u Z) -
          velocity (predictedPath D.α D.χ D.row D.flow.Φ n s N i j j u Z)‖ ≤ M := by
  have hg := hD.1.toBaseProfile
  obtain ⟨C,hC,hLip⟩ := hg.score_boundedLipschitz.lipschitz
  obtain ⟨B,hB,hv⟩ := cut_tri_predicted_speed D.flow D.hα hg D.hχ D.hrow D.hd
  have hrp : 0 < (D.row.Rstar : ℝ) := by
    rcases D.hrow with hr | hr <;> norm_num [hr, scalesRowSubcritical, scalesRowCoulomb]
  have hlim : Tendsto (fun N : ℕ => signRstar D.row N) atTop (𝓝 0) := by
    simpa [signRstar, lengthScale, Function.comp_def] using
      (tendsto_rpow_neg_atTop hrp).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hsmall := hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨C,hC,B,hB,?_⟩
  filter_upwards [hv, hsmall, eventually_ge_atTop (1 : ℕ)] with N hv hsmall hN
  intro s hs n hn μ M
  have hR : 2 * signRstar D.row N ≤ 1 := by
    linarith [show signRstar D.row N ≤ 1 / 2 from hsmall]
  have hM : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  refine ⟨hR,hR.trans hM,?_,?_⟩
  · intro t z z'
    rw [hD.2.2 N]
    exact hLip (flowClamp D.T t) (flowClamp_mem D.hT t) z z'
  intro i j hij u hu
  refine (ae_restrict_iff' (cut_tri_good_marks_measurable D hg s hs N δ)).2 (ae_of_all _ ?_)
  intro Z hZ
  have hnorm := (cut_tri_good_mark_bounds D s N δ Z hZ).1
  exact (hv s hs n hn i j Z hij hZ.1 u hu _ (hnorm i) (hnorm j)).trans (le_add_of_nonneg_left zero_le_one)

end RieszChaos.ProofsB
