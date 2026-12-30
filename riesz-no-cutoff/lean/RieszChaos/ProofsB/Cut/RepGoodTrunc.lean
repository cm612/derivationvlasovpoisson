module

public import RieszChaos.ProofsB.Cut.RepShellMoment
public import RieszChaos.ProofsB.Cut.RepVelocity
public import RieszChaos.ProofsB.Cut.RepMomentCombine
public import RieszChaos.ProofsB.Cut.RepUniform

@[expose] public section

namespace RieszChaos.ProofsB

open Set Filter MeasureTheory Function RieszChaos.Proofs
open scoped ENNReal

/-- A polynomial cutoff on the initial marks gives the repeated-pair
estimate under the good law, at an arbitrary subpolynomial loss. -/
theorem cut_repeat_good_trunc {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {row : ScalesRow} {flow : IndependentVlasovFlow α T f}
    (hα : IsRieszExponent α) (hf : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f flow.Φ) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) ≤ 2 - α) {n : ℕ} (hn : 0 < n)
    {Q : ℝ} (hQ : 0 ≤ Q)
    (hchart : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ i j : Fin N, i ≠ j →
      ∀ u ∈ Ioc 0 (signH row N),
        ((productLaw f s N).restrict
          {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z}).map
            (fun Z => position (predictedPath α χ row flow.Φ n s N i j i u Z) -
              position (predictedPath α χ row flow.Φ n s N i j j u Z)) ≤
          ENNReal.ofReal Q • (volume : Measure Pos))
    {η : ℝ} (hη : 0 < η) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ i j : Fin N, i ≠ j →
      let G := {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z}
      let E := {Z : Config N | ∀ k : Fin N, japaneseBracket (Z k) < (N : ℝ) ^ (η / 3)}
      let P := fun Z => ∫ u in (0 : ℝ)..signH row N,
        |cutPredictedSymbol (velocityScore f) χ row flow n s i j u Z|
      (∫ Z in E, P Z ^ 2 ∂(productLaw f s N).restrict G) ≤
        C * (N : ℝ) ^ η * (signH row N * signRstar row N ^ (2 * (row.d : ℝ))) := by
  obtain ⟨K, hK, hcount⟩ := cut_repeat_shell_loss hη
  obtain ⟨B, hB, hvel⟩ := cut_repeat_velocity_bound hα hf hframe hχ hrow hd
  obtain ⟨L, hL, hLip⟩ := hf.score_boundedLipschitz.lipschitz
  obtain ⟨S, hS, hscore⟩ := hf.score_boundedLipschitz.bounded
  let a : ℝ → Phase → Pos := fun t => velocityScore f (max 0 (min t (T + 1)))
  have ha : Measurable (uncurry a) := by
    let g : ℝ × Phase → ℝ × Phase := fun p => (max 0 (min p.1 (T + 1)), p.2)
    have hg : Continuous g := by dsimp [g]; fun_prop
    have hm : MapsTo g univ (profileTimeInterval T ×ˢ (univ : Set Phase)) := by
      intro p _
      exact ⟨⟨le_max_left _ _, max_le (by linarith [hf.hT]) (min_le_right _ _)⟩, mem_univ _⟩
    exact (continuousOn_univ.mp ((pr_score_continuousOn hf.toC2).comp hg.continuousOn hm)).measurable
  let D := (24 * L) * (16 * L * (2 + B) * Q * varSupW)
  refine ⟨K * D, by positivity [varSupW_pos], ?_⟩
  filter_upwards [hcount, hvel, hchart, cut_repeat_shell_moment hα hf hframe hχ hrow hd,
    eventually_ge_atTop (1 : ℕ)] with N hcount hvel hchart hmom hN
  intro s hs i j hij G E P
  let μ := (productLaw f s N).restrict G
  let ν := μ.restrict E
  let Y := fun u Z => position (predictedPath α χ row flow.Φ n s N i j i u Z) -
    position (predictedPath α χ row flow.Φ n s N i j j u Z)
  let V := (2 + B) * (N : ℝ) ^ (η / 3)
  have hs' := profileTimeInterval_subset hs
  let _ := hf.isProbabilityMeasure_vlasovMeasure hframe hs'
  let _ : IsFiniteMeasure (productLaw f s N) := by rw [productLaw_eq_pi]; infer_instance
  have hG : MeasurableSet G := cut_repeat_good_meas hα hf.toC2 hχ hrow flow hs N
  have hE : MeasurableSet E := by
    have hj : Continuous fun z : Phase => japaneseBracket z := by
      unfold japaneseBracket phaseNormSq
      fun_prop
    have heq : E = ⋂ k : Fin N, {Z : Config N | japaneseBracket (Z k) < (N : ℝ) ^ (η / 3)} := by
      ext Z
      simp [E]
    rw [heq]
    exact MeasurableSet.iInter fun k : Fin N => measurableSet_lt (hj.measurable.comp
      (measurable_pi_apply k)) measurable_const
  have hg : ∀ᵐ Z ∂ν, Z ∈ G := ae_restrict_of_ae (ae_restrict_mem hG)
  have he : ∀ᵐ Z ∂ν, Z ∈ E := ae_restrict_mem hE
  have hpow : 1 ≤ (N : ℝ) ^ (η / 3) :=
    Real.one_le_rpow (by exact_mod_cast hN) (by positivity)
  have hV : 2 * signRstar row N ≤ V := calc
    2 * signRstar row N ≤ (2 : ℝ) := by linarith [S11.signRstar_le_one hrow hN]
    _ ≤ V := by
      dsimp [V]
      nlinarith [mul_nonneg hB (sub_nonneg.mpr hpow)]
  have htime (u : ℝ) (hu : u ∈ Ioc 0 (signH row N)) : s + u ∈ profileTimeInterval T :=
    ⟨add_nonneg hs.1 hu.1.le, by linarith [hs.2, hu.2, signH_le_one hrow hN]⟩
  have hrewrite (u : ℝ) (hu : u ∈ Ioc 0 (signH row N)) (Z : Config N) :
      cutPredictedSymbol a χ row flow n s i j u Z =
        cutPredictedSymbol (velocityScore f) χ row flow n s i j u Z := by
    have ht := htime u hu
    simp only [cutPredictedSymbol, a, min_eq_left ht.2, max_eq_right ht.1]
  have hChart (u : ℝ) (hu : u ∈ Ioc 0 (signH row N)) :
      ν.map (Y u) ≤ ENNReal.ofReal Q • (volume : Measure Pos) := by
    have hmap : Measurable (fun Z : Config N => (u, (s, Z))) :=
      measurable_const.prodMk (measurable_const.prodMk measurable_id)
    have hz (k : Fin N) := (cut_meas_predictedPath (α := α) hχ row flow.measurable n N i j k).comp hmap
    exact (Measure.map_mono Measure.restrict_le_self
      ((measurable_fst.comp (hz i)).sub (measurable_fst.comp (hz j)))).trans (hchart s hs i j hij u hu)
  have hVel (u : ℝ) (hu : u ∈ Ioc 0 (signH row N)) : ∀ᵐ Z ∂ν,
      ‖velocity (predictedPath α χ row flow.Φ n s N i j i u Z) -
        velocity (predictedPath α χ row flow.Φ n s N i j j u Z)‖ ≤ V := by
    filter_upwards [hg, he] with Z hgood hE'
    have hnorm (z : Phase) : ‖velocity z‖ ≤ japaneseBracket z := by
      rw [← sq_le_sq₀ (norm_nonneg _) (japaneseBracket_pos z).le, japaneseBracket_sq]
      change ‖z.2‖ ^ 2 ≤ 1 + (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
      nlinarith [sq_nonneg ‖z.1‖]
    have hfvel := hvel s hs n hn i j Z hij hgood u (Ioc_subset_Icc_self hu)
    dsimp [V]
    have hi := (hnorm (Z i)).trans (hE' i).le
    have hj := (hnorm (Z j)).trans (hE' j).le
    nlinarith only [hfvel, hi, hj, mul_nonneg hB (sub_nonneg.mpr hpow)]
  have hbound := hmom s hs n hn i j hij ν hg a ha L Q V
    (2 * S * signA row N ^ (-α)) hL hQ hV
    (fun u hu Z => by
      dsimp only
      rw [hrewrite u hu Z, cut_predictedSymbol_score]
      exact abs_predictionL_le hα row hrow hχ flow n s hN i j u hS (hscore _ (htime u hu)) Z)
    (fun u hu z z' => by
      have ht := htime u hu
      simpa only [a, min_eq_left ht.2, max_eq_right ht.1] using hLip _ ht z z')
    hVel hChart
  have hp (Z : Config N) : (∫ u in (0 : ℝ)..signH row N,
      |cutPredictedSymbol a χ row flow n s i j u Z|) = P Z := by
    simp only [P, intervalIntegral.integral_of_le (signH_pos row hN).le]
    exact setIntegral_congr_fun measurableSet_Ioc fun u hu => by rw [hrewrite u hu Z]
  simp only [hp] at hbound
  refine hbound.trans ?_
  have hfac : 0 ≤ D * (signH row N * signRstar row N ^ (2 * (row.d : ℝ))) := by
    dsimp [D]
    positivity [varSupW_pos, (signH_pos row hN).le, (signRstar_pos row hN).le]
  convert mul_le_mul_of_nonneg_right hcount hfac using 1 <;> dsimp [D, V] <;> ring

end RieszChaos.ProofsB
