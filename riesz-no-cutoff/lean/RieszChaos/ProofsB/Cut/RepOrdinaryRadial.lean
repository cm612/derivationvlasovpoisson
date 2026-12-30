module

public import RieszChaos.ProofsB.Cut.RepVelocity
public import RieszChaos.ProofsB.Cut.TreePair
public import RieszChaos.ProofsB.Cut.TrialTransfer

@[expose] public section

namespace RieszChaos.ProofsB

open Set Filter
open scoped ENNReal Topology

/-- On the good event with a positive-power cutoff on initial marks, the
ordinary score has the truncated radial majorant at the same power loss. -/
theorem cut_repeat_ordinary_radial (D : CutTrial) (hD : cut_is_score D)
    {η : ℝ} (hη : 0 < η) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
      ∀ (i j : Fin N) (Z : Config N), i ≠ j →
      PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N Z →
      (∀ k : Fin N, japaneseBracket (Z k) ≤ (N : ℝ) ^ η) →
      ∀ u ∈ Icc 0 (signH D.row N),
        ENNReal.ofReal |cut_raw D n N s i j u Z| ≤
          ENNReal.ofReal (C * (N : ℝ) ^ η) *
            cut_tree_radial (signRstar D.row N) D.row.d (cut_tree_position D n N s i j u Z) := by
  have hf := hD.1.toBaseProfile
  obtain ⟨B, hB, hvel⟩ := cut_repeat_velocity_bound D.hα hf D.frame D.hχ D.hrow D.hd
  obtain ⟨L, hL, hLip⟩ := hf.score_boundedLipschitz.lipschitz
  have hrp : 0 < (D.row.Rstar : ℝ) := by
    rcases D.hrow with hr | hr <;> norm_num [hr, scalesRowSubcritical, scalesRowCoulomb]
  have hrLim : Tendsto (fun N : ℕ => signRstar D.row N) atTop (𝓝 0) := by
    simpa [signRstar, lengthScale, Function.comp_def] using
      (tendsto_rpow_neg_atTop hrp).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hrSmall := hrLim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨2 * L * (2 + B), by positivity, ?_⟩
  filter_upwards [hvel, hrSmall, eventually_ge_atTop (1 : ℕ)] with N hvel hR hN
  intro s hs n hn i j Z hij hg hmarks u hu
  let P := (N : ℝ) ^ η
  let V := (2 + B) * P
  have hP : 1 ≤ P := Real.one_le_rpow (by exact_mod_cast hN) hη.le
  have hR' : 2 * signRstar D.row N ≤ 1 := by
    linarith [show signRstar D.row N ≤ 1 / 2 from hR]
  have hVV : 2 * signRstar D.row N ≤ V := by
    dsimp [V]
    nlinarith only [hR', hP, hB, mul_nonneg hB (sub_nonneg.mpr hP)]
  have hnorm (z : Phase) : ‖velocity z‖ ≤ japaneseBracket z := by
    rw [← sq_le_sq₀ (norm_nonneg _) (japaneseBracket_pos z).le, japaneseBracket_sq]
    change ‖z.2‖ ^ 2 ≤ 1 + (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
    nlinarith [sq_nonneg ‖z.1‖]
  have hv := hvel s hs n hn i j Z hij hg u hu
  have hv' : ‖velocity (predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u Z) -
      velocity (predictedPath D.α D.χ D.row D.flow.Φ n s N i j j u Z)‖ ≤ V := by
    have hi := (hnorm (Z i)).trans (hmarks i)
    have hj := (hnorm (Z j)).trans (hmarks j)
    dsimp only [V]
    nlinarith only [hv, hi, hj, mul_nonneg hB (sub_nonneg.mpr hP)]
  have htime : s + u ∈ profileTimeInterval D.T :=
    ⟨add_nonneg hs.1 hu.1, by linarith [hs.2, hu.2, signH_le_one D.hrow hN]⟩
  have hraw := cut_tree_raw_radial D n N s i j u Z hN hR' hVV hL hv'
    (fun z z' => by
      rw [hD.2.2 N, flowClamp_eq_of_mem htime]
      exact hLip (s + u) htime z z')
  simpa only [V, P, ← mul_assoc] using hraw

end RieszChaos.ProofsB
