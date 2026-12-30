module

public import RieszChaos.ProofsB.Cut.RepShellCover
public import RieszChaos.ProofsB.Cut.CutRepeatPredictedMean
public import RieszChaos.ProofsB.Cut.CutRepeatShell
public import RieszChaos.ProofsB.Cut.CutSymbolMeas

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory Function Filter
open scoped BigOperators ENNReal

/-- On a measure supported by the one-row good event, the spatial chart
and the velocity and symbol bounds supply the full shell estimate. -/
theorem cut_repeat_shell_moment {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {row : ScalesRow} {flow : IndependentVlasovFlow α T f}
    (hα : IsRieszExponent α) (hf : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f flow.Φ) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) ≤ 2 - α) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ n : ℕ, 0 < n →
      ∀ (i j : Fin N), i ≠ j →
      ∀ (μ : Measure (Config N)) [IsFiniteMeasure μ],
      (∀ᵐ Z ∂μ, PredictionGoodRow 1 α T f χ row flow s N Z) →
      ∀ (a : ℝ → Phase → Pos), Measurable (uncurry a) →
      ∀ (C Q V M : ℝ), 0 ≤ C → 0 ≤ Q → 2 * signRstar row N ≤ V →
      let h := signH row N
      let zi := fun u Z => predictedPath α χ row flow.Φ n s N i j i u Z
      let zj := fun u Z => predictedPath α χ row flow.Φ n s N i j j u Z
      let Y := fun u Z => position (zi u Z) - position (zj u Z)
      let W := fun u Z => velocity (zi u Z) - velocity (zj u Z)
      let L := fun u Z => |cutPredictedSymbol a χ row flow n s i j u Z|
      (∀ u ∈ Ioc 0 h, ∀ Z, L u Z ≤ M) →
      (∀ u ∈ Ioc 0 h, ∀ z z', ‖a (s + u) z - a (s + u) z'‖ ≤ C * phaseDist z z') →
      (∀ u ∈ Ioc 0 h, ∀ᵐ Z ∂μ, ‖W u Z‖ ≤ V) →
      (∀ u ∈ Ioc 0 h, μ.map (Y u) ≤ ENNReal.ofReal Q • (volume : Measure Pos)) →
      (∫ Z, (∫ u in (0 : ℝ)..h, L u Z) ^ 2 ∂μ) ≤
        ((Finset.range (Nat.log 2 N + 2)).card : ℝ) ^ 2 *
          ((24 * C) * (16 * C * V * Q * varSupW) * h *
            signRstar row N ^ (2 * (row.d : ℝ))) := by
  filter_upwards [cut_repeat_active_shell_cap hα hf hframe hχ hrow hd,
    eventually_ge_atTop (1 : ℕ)] with N H hN
  intro s hs n hn i j hij μ hμ hgood a hameas C Q V M hC hQ hV h zi zj Y W L hL ha hvel hchart
  let I := Finset.range (Nat.log 2 N + 2)
  let R := signRstar row N
  let r := fun k : ℕ => R / (2 : ℝ) ^ k
  let J := fun k u Z => if r k ≤ ‖Y u Z‖ ∧ ‖Y u Z‖ ≤ 2 * r k then L u Z else 0
  let F := fun k Z => ∫ u in (0 : ℝ)..h, J k u Z
  have hh := signH_pos row hN
  have hR := signRstar_pos row hN
  have hV0 : 0 ≤ V := by linarith
  have hM : 0 ≤ M := (abs_nonneg _).trans (hL h ⟨hh, le_rfl⟩ 0)
  have hr (k : ℕ) : 0 < r k ∧ r k ≤ R := by
    refine ⟨by dsimp [r]; positivity, ?_⟩
    exact div_le_self hR.le (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ k)
  have hLmeas : Measurable (uncurry L) := by
    change Measurable (fun p : ℝ × Config N => |cutPredictedSymbol a χ row flow n s i j p.1 p.2|)
    have hm : Measurable (fun p : ℝ × Config N => ((s, p.2), p.1)) :=
      (measurable_const.prodMk measurable_snd).prodMk measurable_fst
    simpa only [Real.norm_eq_abs, Function.comp_apply] using
      ((cut_meas_predictedSymbol hameas hχ row flow n hN i j).comp hm).norm
  have hYmeas : Measurable (uncurry Y) := by
    have hm : Measurable (fun p : ℝ × Config N => (p.1, (s, p.2))) :=
      measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
    have hz (k : Fin N) := (cut_meas_predictedPath (α := α) hχ row flow.measurable n N i j k).comp hm
    exact (measurable_fst.comp (hz i)).sub (measurable_fst.comp (hz j))
  have hJmeas (k : ℕ) : Measurable (uncurry (J k)) :=
    hLmeas.ite ((measurableSet_le measurable_const hYmeas.norm).inter
      (measurableSet_le hYmeas.norm measurable_const)) measurable_const
  have hJbound (k : ℕ) (u : ℝ) (hu : u ∈ Ioc 0 h) (Z : Config N) :
      ‖J k u Z‖ ≤ M := by
    dsimp only [J]
    split
    · rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact hL u hu Z
    · simpa using hM
  have hJint (k : ℕ) : Integrable (uncurry (J k)) ((volume.restrict (Ioc 0 h)).prod μ) := by
    refine (integrable_const M).mono' (hJmeas k).aestronglyMeasurable ?_
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le (hJmeas k).norm measurable_const)).2
    apply (ae_restrict_iff' measurableSet_Ioc).2
    exact ae_of_all _ fun u hu => ae_of_all _ fun Z => hJbound k u hu Z
  have hJtime (Z : Config N) (k : ℕ) : IntervalIntegrable (fun u => J k u Z) volume 0 h := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le]
    refine (integrable_const M).mono' ((hJmeas k).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
    exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun u hu => hJbound k u hu Z)
  have hLtime (Z : Config N) : IntervalIntegrable (fun u => L u Z) volume 0 h := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le]
    refine (integrable_const M).mono' ((hLmeas.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable) ?_
    exact (ae_restrict_iff' measurableSet_Ioc).2
      (ae_of_all _ fun u hu => by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hL u hu Z)
  have hFint (k : ℕ) : Integrable (F k) μ := by
    have heq : F k = fun Z => ∫ u in Ioc 0 h, J k u Z := by
      funext Z
      exact intervalIntegral.integral_of_le hh.le
    rw [heq]
    exact (hJint k).integral_prod_right
  have hdn : 0 ≤ (row.d : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  refine cut_repeat_shell_conditional I hdn hh.le (by positivity)
    (by positivity [varSupW_pos]) (fun k _ => hr k) (fun k _ => hFint k) ?_ ?_ ?_
  · refine ae_of_all _ fun Z => cut_repeat_shell_cover (signA_pos row hN) hh.le
      (cut_repeat_shell_scale row hrow hN) (fun u => ‖Y u Z‖) (fun u => L u Z)
      (fun u => abs_nonneg _) ?_ (hLtime Z) (fun k _ => hJtime Z k)
    intro u hu hne
    have hnz : cutPredictedSymbol a χ row flow n s i j u Z ≠ 0 := by simpa [L] using hne
    have hsupp := cut_repeat_active_support (a := a) hχ hrow flow n s hN i j u Z hnz
    exact ⟨hsupp.1, hsupp.2.1⟩
  · intro k hk
    filter_upwards [hgood] with Z hZ
    refine ⟨intervalIntegral.integral_nonneg hh.le (fun u _ => ?_), ?_⟩
    · dsimp only [J]
      split <;> positivity
    exact H s hs n hn i j Z hij hZ a C (r k) hC (hr k).1 (hr k).2 ha
  · intro k hk
    exact cut_repeat_predicted_mean_conditional (a := a) hα.pos hχ row hN hd flow n s i j
      (hr k).1 ((hr k).2.trans (S11.signRstar_le_one hrow hN)) hC hQ
      ((mul_le_mul_of_nonneg_left (hr k).2 (by norm_num)).trans hV)
      (hJint k) hchart hvel ha

end RieszChaos.ProofsB
