module

public import RieszChaos.ProofsB.Cut.ChartDecay
public import RieszChaos.ProofsB.Cut.TreePairTime
public import RieszChaos.ProofsB.Cut.PairTime
public import RieszChaos.ProofsB.Cut.TrpSymm

@[expose] public section

namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped ENNReal

/-- Integrated joint integrability with a common time weight and arbitrary
orientations. The repeated estimate supplies both square integrals. -/
theorem cut_tree_incident_joint (D : CutTrial) (n N : ℕ) (s : ℝ) (hN : 1 ≤ N)
    (hs : s ∈ Icc 0 D.T) (w : ℝ → ℝ) (hw : Measurable w) (hw' : ∀ t, |w t| ≤ 1)
    (i j k l : Fin N) (hij : i ≠ j) (hkl : k ≠ l)
    (he : ∀ a b, a < b → Integrable
      (fun Z => (∫ t in (0:ℝ)..signH D.row N, |cut_raw D n N s a b t Z|)^2)
      (productLaw (D.F N) s N)) :
    Integrable (fun p : Config N × (Fin 2 → ℝ) =>
      (w (p.2 0) * cut_raw D n N s i j (p.2 0) p.1) *
      (w (p.2 1) * cut_raw D n N s k l (p.2 1) p.1))
      ((productLaw (D.F N) s N).prod (cut_timeLaw (signH D.row N) 2)) := by
  rcases lt_or_gt_of_ne hij with hij' | hji'
  · rcases lt_or_gt_of_ne hkl with hkl' | hlk'
    · simpa [Fin.prod_univ_two] using cut_pair_joint D n N s hN hs w hw hw' i j k l hij' hkl' he
    · simp_rw [cut_triple_raw_symm D n N s k l]
      simpa [Fin.prod_univ_two] using cut_pair_joint D n N s hN hs w hw hw' i j l k hij' hlk' he
  · simp_rw [cut_triple_raw_symm D n N s i j]
    rcases lt_or_gt_of_ne hkl with hkl' | hlk'
    · simpa [Fin.prod_univ_two] using cut_pair_joint D n N s hN hs w hw hw' j i k l hji' hkl' he
    · simp_rw [cut_triple_raw_symm D n N s k l]
      simpa [Fin.prod_univ_two] using cut_pair_joint D n N s hN hs w hw hw' j i l k hji' hlk' he

/-- Project the retained-law comparison onto the two chart coordinates,
then restrict the law further to any velocity or phase truncation. -/
theorem cut_tree_incident_chart {N : ℕ} {μ : Measure (Config N)} {G : Set (Config N)}
    {Y : Config N → Pos × Pos} (hY : Measurable Y)
    {A : Config N → Phase × Pos × Pos} (hA : Measurable A)
    {ν : Measure (Phase × Pos × Pos)} [IsFiniteMeasure ν] {C : ℝ≥0∞}
    (hchart : (μ.restrict G).map (fun Z => (A Z, Y Z)) ≤ C • ν.prod ((volume : Measure Pos).prod volume))
    {H : Set (Config N)} (hHG : H ⊆ G) :
    (μ.restrict H).map Y ≤ (C * ν univ) • (volume : Measure Pos).prod volume := by
  have hh := Measure.map_mono (Measure.restrict_mono hHG (show μ ≤ μ from le_rfl)) hY
  have h := Measure.map_mono hchart measurable_snd
  rw [Measure.map_map measurable_snd (hA.prodMk hY), Measure.map_smul _ measurable_snd.aemeasurable,
    Measure.map_snd_prod, smul_smul] at h
  exact hh.trans h

/-- The repeated-pair input specialized to one trial. -/
def cut_tree_E1_at (D : CutTrial) : Prop :=
  cut_uniform D (fun N => signH D.row N * signRstar D.row N ^ (2 * (D.row.d : ℝ)))
    fun n N s B => ∀ i j : Fin N, i ≠ j →
      let X := fun Z => (∫ u in (0 : ℝ)..signH D.row N, |cut_raw D n N s i j u Z|)^2
      Integrable X (productLaw (D.F N) s N) ∧ (∫ Z, X Z ∂productLaw (D.F N) s N) ≤ B

/-- On a restricted good law, the incident-pair estimate requires only
the two squared integrated amplitudes from E1 for joint integrability.
The chart and the phase truncation provide the two small radial costs. -/
theorem cut_tree_incident_restrict (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
    (hF : ∀ N, D.F N = D.g) (H1 : cut_tree_E1_at D) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
    ∀ G : Set (Config N), MeasurableSet G → G ⊆ cut_chart_good D s N →
    ∀ (C V : ℝ), 0 ≤ C → 2 * signRstar D.row N ≤ V → 2 * signRstar D.row N ≤ 1 →
    (∀ a b (t : ℝ), t ∈ Icc 0 (signH D.row N) → ∀ᵐ Z ∂(productLaw (D.F N) s N).restrict G,
      ‖velocity (predictedPath D.α D.χ D.row D.flow.Φ n s N a b a t Z) -
        velocity (predictedPath D.α D.χ D.row D.flow.Φ n s N a b b t Z)‖ ≤ V) →
    (∀ t ∈ Icc 0 (signH D.row N), ∀ z z',
      ‖D.a N (flowClamp D.T (s + t)) z - D.a N (flowClamp D.T (s + t)) z'‖ ≤ C * phaseDist z z') →
    ∀ w : ℝ → ℝ, Measurable w → (∀ t, |w t| ≤ 1) → ∀ i j k : Fin N,
    i ≠ j → k ∈ predictionIndexSet i j →
    let p := cut_pair_term D n N s w
    let d : ℝ := D.row.d
    let μ := (productLaw (D.F N) s N).restrict G
    Integrable (fun Z => p i j Z * p i k Z) μ ∧
      |∫ Z, p i j Z * p i k Z ∂μ| ≤
        Q * (2 * C * V * (4 * Real.pi * (2 : ℝ) ^ (1+d) / (1+d)))^2 *
          (signH D.row N * signRstar D.row N ^ (1+d))^2 := by
  obtain ⟨C₀, _, hC₀⟩ := cut_chart_ordinary_weight D hf hF
  let W := cut_chart_weight C₀
  let ν := (volume : Measure Pos).withDensity W
  letI : IsFiniteMeasure ν := cut_chart_weight_finite C₀
  let q := (4096 : ℝ≥0∞) * (ν univ * ν univ)
  have hq : q ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.mul_ne_top (measure_ne_top ν _) (measure_ne_top ν _))
  refine ⟨q.toReal, ENNReal.toReal_nonneg, ?_⟩
  filter_upwards [H1, eventually_ge_atTop (1 : ℕ)] with n he hn
  obtain ⟨_,_,hE⟩ := he 1 (by norm_num)
  filter_upwards [hE,cut_chart_trial D hf,eventually_ge_atTop (1 : ℕ)] with N hE hchart hN
  intro s hs G hG hsub C V hC hV hR hvel hsym w hw hw' i j k hij hk p d μ
  have hs' : s ∈ profileTimeInterval D.T := ⟨hs.1, by linarith [hs.2]⟩
  letI : IsProbabilityMeasure (vlasovMeasure (D.F N) s) := D.prob N hN s hs'
  let root := (vlasovMeasure (D.F N) s).prod (ν.prod ν)
  have hchart' (u t : ℝ) (hu : u ∈ Icc 0 (signH D.row N)) (ht : t ∈ Icc 0 (signH D.row N)) :
      μ.map (fun Z => (cut_tree_position D n N s i j u Z, cut_tree_position D n N s i k t Z)) ≤
        ENNReal.ofReal q.toReal • (volume : Measure Pos).prod volume := by
    have h := ((hchart s hs n hn W (cut_chart_weight_meas C₀) (hC₀ N s hs) i j hij u hu).2 k hk).2 t ht
    have hA : Measurable (fun Z : Config N => (Z i,velocity (Z j),velocity (Z k))) :=
      (measurable_pi_apply _).prodMk ((measurable_snd.comp (measurable_pi_apply _)).prodMk
        (measurable_snd.comp (measurable_pi_apply _)))
    have hY := (cut_chart_Y_meas D n N s i j u).prodMk (cut_chart_Y_meas D n N s i k t)
    have H := cut_tree_incident_chart (ν := root) hY hA h hsub
    have hroot : root univ = ν univ * ν univ := by
      calc
        _ = (vlasovMeasure (D.F N) s) univ * (ν.prod ν) univ := by
          dsimp [root]
          simpa only [univ_prod_univ] using Measure.prod_prod (μ := vlasovMeasure (D.F N) s)
            (ν := ν.prod ν) (univ : Set Phase) (univ : Set (Pos × Pos))
        _ = _ := by
          rw [measure_univ,one_mul]
          simpa only [univ_prod_univ] using Measure.prod_prod (μ := ν) (ν := ν)
            (univ : Set Pos) (univ : Set Pos)
    simpa only [μ, ENNReal.ofReal_toReal hq, q, hroot] using H
  have hi := cut_tree_incident_joint D n N s hN hs w hw hw' i j i k hij
    (mem_predictionIndexSet.mp hk).1.symm (fun a b hab => (hE s hs a b hab.ne).1)
  letI : SFinite μ := by unfold μ productLaw productMeasure; infer_instance
  letI : SFinite (cut_timeLaw (signH D.row N) 2) := by unfold cut_timeLaw; infer_instance
  have hμ : μ.prod (cut_timeLaw (signH D.row N) 2) ≤
      (productLaw (D.F N) s N).prod (cut_timeLaw (signH D.row N) 2) :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  have H := cut_tree_pair_time D n N s i j i k μ hN hR hC ENNReal.toReal_nonneg hV hvel
    hsym (fun u hu t ht => hchart' u t hu ht) w w (fun t _ => hw' t) (fun t _ => hw' t)
    (hi.mono_measure hμ)
  simpa [p,cut_pair_term,intervalIntegral.integral_of_le (signH_pos D.row hN).le] using H

end RieszChaos.ProofsB
