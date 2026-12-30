module

public import RieszChaos.ProofsB.Cut.TreeIncidentRadial

@[expose] public section

namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped ENNReal

/-- A pointwise radial envelope on any measurable part of the good law
controls two incident predicted impulses. -/
theorem cut_tree_incident_truncated (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
    (hF : ∀ N, D.F N = D.g) (H1 : cut_tree_E1_at D) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
    ∀ G : Set (Config N), MeasurableSet G → G ⊆ cut_chart_good D s N →
    ∀ (A : ℝ), 0 ≤ A →
    (∀ a b, a ≠ b → ∀ t ∈ Icc 0 (signH D.row N), ∀ᵐ Z ∂(productLaw (D.F N) s N).restrict G,
      ENNReal.ofReal |cut_raw D n N s a b t Z| ≤ ENNReal.ofReal A *
        cut_tree_radial (signRstar D.row N) D.row.d (cut_tree_position D n N s a b t Z)) →
    ∀ w : ℝ → ℝ, Measurable w → (∀ t, |w t| ≤ 1) → ∀ i j k : Fin N,
    i ≠ j → k ∈ predictionIndexSet i j →
    let p := cut_pair_term D n N s w
    let d : ℝ := D.row.d
    let μ := (productLaw (D.F N) s N).restrict G
    Integrable (fun Z => p i j Z * p i k Z) μ ∧
      |∫ Z, p i j Z * p i k Z ∂μ| ≤
        Q * (A * (4 * Real.pi * (2 : ℝ) ^ (1+d) / (1+d)))^2 *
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
  intro s hs G hG hsub A hA hrad w hw hw' i j k hij hk p d μ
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
  have hrad' (a b : Fin N) (hab : (a = i ∧ b = j) ∨ (a = i ∧ b = k)) :
      ∀ t ∈ Icc 0 (signH D.row N), ∀ᵐ Z ∂μ,
        ENNReal.ofReal |cut_raw D n N s a b t Z| ≤ ENNReal.ofReal A *
          cut_tree_radial (signRstar D.row N) D.row.d (cut_tree_position D n N s a b t Z) := by
    rcases hab with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · rw [ha,hb]; exact hrad i j hij
    · rw [ha,hb]; exact hrad i k (mem_predictionIndexSet.mp hk).1.symm
  have H := cut_tree_radial_pair_time D n N s i j i k μ hN hA ENNReal.toReal_nonneg hrad'
    (fun u hu t ht => hchart' u t hu ht) w w (fun t _ => hw' t) (fun t _ => hw' t)
    (hi.mono_measure hμ)
  simpa [p,cut_pair_term,intervalIntegral.integral_of_le (signH_pos D.row hN).le] using H

end RieszChaos.ProofsB
