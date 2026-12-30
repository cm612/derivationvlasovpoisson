module

public import RieszChaos.ProofsB.Cut.RepShellMoment
public import RieszChaos.ProofsB.Cut.RepVelocity
public import RieszChaos.ProofsB.Cut.RepMomentCombine
public import RieszChaos.ProofsB.Cut.RepSymTrunc
public import RieszChaos.ProofsB.Cut.RepSymPath
public import RieszChaos.ProofsB.Cut.RepUniform

@[expose] public section

namespace RieszChaos.ProofsB

open Set Filter MeasureTheory Function RieszChaos.Proofs
open scoped ENNReal Topology

/-- The good prediction shell estimate for polynomial symbols on a
positive-power initial mark cutoff. -/
theorem cut_repeat_sym_good {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {row : ScalesRow} {flow : IndependentVlasovFlow α T f}
    (hα : IsRieszExponent α) (hf : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f flow.Φ) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) ≤ 2 - α) {n : ℕ} (hn : 0 < n)
    {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds T a)
    {Q : ℝ} (hQ : 0 ≤ Q)
    (hchart : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ i j : Fin N, i ≠ j →
      ∀ u ∈ Ioc 0 (signH row N),
        ((productLaw f s N).restrict
          {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z}).map
            (fun Z => position (predictedPath α χ row flow.Φ n s N i j i u Z) -
              position (predictedPath α χ row flow.Φ n s N i j j u Z)) ≤
          ENNReal.ofReal Q • (volume : Measure Pos))
    {η : ℝ} (hη : 0 < η) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ i j : Fin N, i ≠ j →
      let G := {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z}
      let E := {Z : Config N | ∀ k : Fin N, japaneseBracket (Z k) < (N : ℝ) ^ σ}
      let P := fun Z => ∫ u in (0 : ℝ)..signH row N,
        |cutPredictedSymbol (fun t => a (flowClamp T t)) χ row flow n s i j u Z|
      (∫ Z in E, P Z ^ 2 ∂(productLaw f s N).restrict G) ≤
        C * (N : ℝ) ^ η * (signH row N * signRstar row N ^ (2 * (row.d : ℝ))) := by
  obtain ⟨K, hK, hcount⟩ := cut_repeat_shell_loss (show 0 < η / 2 by positivity)
  obtain ⟨B, hB, hvel⟩ := cut_repeat_velocity_bound hα hf hframe hχ hrow hd
  obtain ⟨B₀, hB₀, hphase⟩ := cut_repeat_sym_good_phase hα hf hχ hrow hd
  obtain ⟨τ,hτ,L,hL,htr⟩ := cut_repeat_sym_truncated_bounds hf.hT ha hχ
    (show 0 < η / 4 by positivity)
  let σ := min (τ / 2) ((η / 2) / 3)
  have hσ : 0 < σ := lt_min (by positivity) (by positivity)
  have hστ : σ < τ := (min_le_left _ _).trans_lt (by linarith)
  have hlimit : Tendsto (fun N : ℕ => B₀ * (N : ℝ) ^ (σ - τ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hστ)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul B₀
  have hBsmall := hlimit.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
  let D := (24 * L) * (16 * L * (2 + B) * Q * varSupW)
  refine ⟨σ, hσ, K * D, by positivity [varSupW_pos], ?_⟩
  filter_upwards [hcount, hvel, hphase, hBsmall, hchart,
    cut_repeat_shell_moment hα hf hframe hχ hrow hd,
    eventually_ge_atTop (1 : ℕ)] with N hcount hvel hphase hBsmall hchart hmom hN
  intro s hs i j hij G E P
  let a₁ := fun t => mthree_truncated_symbol χ ((N : ℝ) ^ τ) a (flowClamp T t)
  let L₁ := L * (N : ℝ) ^ (η / 4)
  obtain ⟨hameas, hsize, hLip⟩ := htr N hN
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : 0 < (N : ℝ) := zero_lt_one.trans_le hN₁
  have htrR : B₀ * (N : ℝ) ^ σ ≤ (N : ℝ) ^ τ := by
    have hm := mul_le_mul_of_nonneg_right
      (show B₀ * (N : ℝ) ^ (σ - τ) ≤ 1 from hBsmall) (Real.rpow_nonneg hNp.le τ)
    rwa [one_mul, mul_assoc, ← Real.rpow_add hNp, sub_add_cancel] at hm
  let μ := (productLaw f s N).restrict G
  let ν := μ.restrict E
  let Y := fun u Z => position (predictedPath α χ row flow.Φ n s N i j i u Z) -
    position (predictedPath α χ row flow.Φ n s N i j j u Z)
  let V := (2 + B) * (N : ℝ) ^ σ
  have hs' := profileTimeInterval_subset hs
  let _ := hf.isProbabilityMeasure_vlasovMeasure hframe hs'
  let _ : IsFiniteMeasure (productLaw f s N) := by rw [productLaw_eq_pi]; infer_instance
  have hG : MeasurableSet G := cut_repeat_good_meas hα hf.toC2 hχ hrow flow hs N
  have hE : MeasurableSet E := by
    have hj : Continuous fun z : Phase => japaneseBracket z := by
      unfold japaneseBracket phaseNormSq
      fun_prop
    have heq : E = ⋂ k : Fin N, {Z : Config N | japaneseBracket (Z k) < (N : ℝ) ^ σ} := by
      ext Z
      simp [E]
    rw [heq]
    exact MeasurableSet.iInter fun k : Fin N => measurableSet_lt (hj.measurable.comp
      (measurable_pi_apply k)) measurable_const
  have hg : ∀ᵐ Z ∂ν, Z ∈ G := ae_restrict_of_ae (ae_restrict_mem hG)
  have he : ∀ᵐ Z ∂ν, Z ∈ E := ae_restrict_mem hE
  have hpow : 1 ≤ (N : ℝ) ^ σ :=
    Real.one_le_rpow (by exact_mod_cast hN) (by positivity)
  have hV : 2 * signRstar row N ≤ V := calc
    2 * signRstar row N ≤ (2 : ℝ) := by linarith [S11.signRstar_le_one hrow hN]
    _ ≤ V := by
      dsimp [V]
      nlinarith [mul_nonneg hB (sub_nonneg.mpr hpow)]
  have htime (u : ℝ) (hu : u ∈ Ioc 0 (signH row N)) : s + u ∈ profileTimeInterval T :=
    ⟨add_nonneg hs.1 hu.1.le, by linarith [hs.2, hu.2, signH_le_one hrow hN]⟩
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
  have hbound := hmom s hs n hn i j hij ν hg a₁ hameas L₁ Q V
    (2 * L₁ * signA row N ^ (-α)) (by positivity) hQ hV
    (fun u hu Z => cut_repeat_sym_amplitude hα row hrow hχ flow n s hN i j u
      (show 0 ≤ L₁ by positivity) Z (fun z _ => hsize _ z))
    (fun u _ z z' => hLip (s + u) z z') hVel hChart
  have hp (Z : Config N) (hgood : Z ∈ G) (hZE : Z ∈ E) :
      (∫ u in (0 : ℝ)..signH row N, |cutPredictedSymbol a₁ χ row flow n s i j u Z|) = P Z := by
    simp only [P, intervalIntegral.integral_of_le (signH_pos row hN).le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    have hphase' (l : Fin N) (hl : l = i ∨ l = j) :
        phaseNorm (predictedPath α χ row flow.Φ n s N i j l u Z) ≤ (N : ℝ) ^ τ :=
      (hphase s hs n hn i j l Z hij hl hgood u (Ioc_subset_Icc_self hu)).trans
        ((mul_le_mul_of_nonneg_left (hZE l).le hB₀).trans htrR)
    simp only [cutPredictedSymbol, a₁,
      mthree_truncated_symbol_one hχ (Real.rpow_pos_of_pos hNp τ) _ (hphase' i (Or.inl rfl)),
      mthree_truncated_symbol_one hχ (Real.rpow_pos_of_pos hNp τ) _ (hphase' j (Or.inr rfl))]
  have hEq : (∫ Z, (∫ u in (0 : ℝ)..signH row N,
      |cutPredictedSymbol a₁ χ row flow n s i j u Z|)^2 ∂ν) = ∫ Z, P Z^2 ∂ν := by
    apply integral_congr_ae
    filter_upwards [hg,he] with Z hGZ hEZ
    rw [hp Z hGZ hEZ]
  rw [hEq] at hbound
  refine hbound.trans ?_
  have hpow' : (N : ℝ) ^ σ ≤ (N : ℝ) ^ ((η / 2) / 3) :=
    Real.rpow_le_rpow_of_exponent_le hN₁ (min_le_right _ _)
  have hcoef : ((Finset.range (Nat.log 2 N + 2)).card : ℝ)^2 * (N : ℝ)^σ ≤
      K * (N : ℝ)^(η / 2) :=
    (mul_le_mul_of_nonneg_left hpow' (sq_nonneg _)).trans hcount
  have hfac : 0 ≤ D * ((N : ℝ) ^ (η / 4)) ^ 2 *
      (signH row N * signRstar row N ^ (2 * (row.d : ℝ))) := by
    dsimp [D]
    positivity [varSupW_pos, (signH_pos row hN).le, (signRstar_pos row hN).le]
  refine (show _ ≤ (K * (N : ℝ)^(η / 2)) *
      (D * ((N : ℝ) ^ (η / 4)) ^ 2 *
        (signH row N * signRstar row N ^ (2 * (row.d : ℝ)))) from ?_).trans_eq ?_
  · convert mul_le_mul_of_nonneg_right hcoef hfac using 1 <;> dsimp [D,V,L₁] <;> ring
  · rw [pow_two ((N : ℝ) ^ (η / 4)), ← Real.rpow_add hNp]
    have he : (η / 4 + η / 4 : ℝ) = η / 2 := by ring
    rw [he]
    rw [show (K * (N : ℝ) ^ (η / 2)) *
        (D * (N : ℝ) ^ (η / 2) * (signH row N * signRstar row N ^ (2 * (row.d : ℝ)))) =
        (K * D) * ((N : ℝ) ^ (η / 2) * (N : ℝ) ^ (η / 2)) *
          (signH row N * signRstar row N ^ (2 * (row.d : ℝ))) by ring,
      ← Real.rpow_add hNp, show (η/2+η/2 : ℝ) = η by ring]

end RieszChaos.ProofsB
