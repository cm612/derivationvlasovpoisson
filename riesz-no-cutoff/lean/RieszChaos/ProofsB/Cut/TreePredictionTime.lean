module

public import RieszChaos.ProofsB.Cut.TreePredictionForest
public import RieszChaos.ProofsB.Cut.TreeTimeMoment

@[expose] public section

namespace RieszChaos.ProofsB

open Filter Set MeasureTheory
open scoped ENNReal

/-- A product of actual retained impulse factors pays (h R_*^{1+d})
per predicted edge on the ordinary good/truncated law. -/
theorem cut_tree_prediction_time (D : CutTrial) (hD : cut_is_score D)
    (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
      ∀ (ι : Type) [Fintype ι] (T : CutForest (N := N) ι m),
      ∀ G : Set (Config N), MeasurableSet G → G ⊆ cut_chart_good D s N →
        (∀ Z ∈ G, ∀ i, japaneseBracket (Z i) ≤ (N:ℝ)^η) →
      ∀ ν : Measure Pos, ∀ [IsFiniteMeasure ν], vlasovMeasure (D.F N) s ≤ volume.prod ν →
      let q := fun Z a => ∫ u in (0:ℝ)..signH D.row N,
        |cut_raw D n N s (T.child a) (T.parent (T.child a)) u Z|
      let B := ENNReal.ofReal (A * (N:ℝ)^η * signRstar D.row N ^ (1+(D.row.d:ℝ)) * signH D.row N)
      (∫⁻ Z in G, ∏ a, ENNReal.ofReal (q Z a) ∂productLaw (D.F N) s N) ≤
        ((2*4^m : ℝ≥0∞)^Module.finrank ℝ (ι → Pos)) * B^Fintype.card ι * ν univ^Fintype.card ι := by
  obtain ⟨A,hA,H⟩ := cut_tree_prediction_forest D hD m hη
  refine ⟨A,hA,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with N H hN
  intro s hs n hn ι _ T G hG hsG htrunc ν _ hν q B
  let h := signH D.row N
  let F := fun a u Z => ENNReal.ofReal |cut_raw D n N s (T.child a) (T.parent (T.child a)) u Z|
  let C := ENNReal.ofReal (A * (N:ℝ)^η * signRstar D.row N ^ (1+(D.row.d:ℝ)))
  have hh : 0 ≤ h := (signH_pos D.row hN).le
  have hm (a : ι) : Measurable (Function.uncurry (F a)) := by
    have Hma := cut_triple_raw_measurable D n N s hN (cut_triple_symbol_continuous D N hN).measurable
      (T.child a) (T.parent (T.child a))
    exact (Hma.comp measurable_swap).abs.ennreal_ofReal
  have hq (Z : Config N) (a : ι) : ENNReal.ofReal (q Z a) = ∫⁻ u in Ioc 0 h, F a u Z := by
    let i := T.child a
    let j := T.parent i
    have hij : i ≠ j := fun he => by
      change i = T.parent i at he
      have H := T.lower i (T.active a)
      rw [← he] at H
      exact lt_irrefl _ H
    have hc := (cut_triple_raw_continuousOn D n N hN s hs i j hij Z
      (cut_triple_symbol_continuous D N hN)).abs
    have hI : IntervalIntegrable (fun t => |cut_raw D n N s i j t Z|) volume 0 h :=
      ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hh])
    dsimp only [q,F]
    rw [intervalIntegral.integral_of_le hh,ofReal_integral_eq_lintegral_ofReal hI.1
      (ae_of_all _ fun _ => abs_nonneg _)]
  simp_rw [hq]
  let μ := (productLaw (D.F N) s N).restrict G
  let : IsProbabilityMeasure (oneParticleMeasure (D.F N s)) :=
    D.prob N hN s (profileTimeInterval_subset hs)
  let : SFinite μ := by unfold μ productLaw productMeasure; infer_instance
  have H' := cut_tree_time_moment μ hh F hm (fun u hu =>
    H s hs n hn ι T G hG hsG htrunc u (fun i => Ioc_subset_Icc_self (hu i)) ν hν)
  refine H'.trans_eq ?_
  have hv : B = C * ENNReal.ofReal h := by
    dsimp [B,C]
    exact ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hA (Real.rpow_nonneg (Nat.cast_nonneg N) _))
      (Real.rpow_nonneg (signRstar_pos D.row hN).le _))
  change ((2*4^m : ℝ≥0∞)^Module.finrank ℝ (ι → Pos)) * C^Fintype.card ι *
    ν univ^Fintype.card ι * ENNReal.ofReal h^Fintype.card ι =
    ((2*4^m : ℝ≥0∞)^Module.finrank ℝ (ι → Pos)) * B^Fintype.card ι * ν univ^Fintype.card ι
  rw [hv, mul_pow C]
  simp only [mul_assoc]
  rw [mul_comm (ν univ^Fintype.card ι) (ENNReal.ofReal h^Fintype.card ι)]

end RieszChaos.ProofsB
