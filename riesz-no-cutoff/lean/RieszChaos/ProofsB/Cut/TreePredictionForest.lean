module

public import RieszChaos.ProofsB.Cut.ForestMoment
public import RieszChaos.ProofsB.Cut.ForestDensity
public import RieszChaos.ProofsB.Cut.RepOrdinaryRadial
public import RieszChaos.ProofsB.Cut.TrpMixture

@[expose] public section

namespace RieszChaos.ProofsB

open Filter Set MeasureTheory
open scoped ENNReal

/-- Each retained prediction in a forest pays its radial mass, uniformly
in the offset of every edge. Velocity truncation is at a free power. -/
theorem cut_tree_prediction_forest (D : CutTrial) (hD : cut_is_score D)
    (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
      ∀ (ι : Type) [Fintype ι] (T : CutForest (N := N) ι m),
      ∀ G : Set (Config N), MeasurableSet G → G ⊆ cut_chart_good D s N →
        (∀ Z ∈ G, ∀ i, japaneseBracket (Z i) ≤ (N:ℝ)^η) →
      ∀ U : ι → ℝ, (∀ a, U a ∈ Icc 0 (signH D.row N)) →
      ∀ ν : Measure Pos, ∀ [IsFiniteMeasure ν], vlasovMeasure (D.F N) s ≤ volume.prod ν →
      let Y := fun Z a => cut_raw D n N s (T.child a) (T.parent (T.child a)) (U a) Z
      let B := ENNReal.ofReal (A * (N:ℝ)^η * signRstar D.row N ^ (1+(D.row.d:ℝ)))
      (∫⁻ Z in G, ∏ a, ENNReal.ofReal |Y Z a| ∂productLaw (D.F N) s N) ≤
        ((2*4^m : ℝ≥0∞)^Module.finrank ℝ (ι → Pos)) * B^Fintype.card ι * ν univ^Fintype.card ι := by
  set hf := hD.1.toBaseProfile
  obtain ⟨C,hC,hR⟩ := cut_repeat_ordinary_radial D hD hη
  let d : ℝ := D.row.d
  let K := 4 * Real.pi * (2:ℝ)^(1+d) / (1+d)
  have hd : 0 ≤ d := row_d_nonneg_of_isSignScaleRow D.hrow
  have hK : 0 ≤ K := by dsimp [K]; positivity [Real.pi_pos]
  refine ⟨C*K,mul_nonneg hC hK,?_⟩
  filter_upwards [hR,cut_forest_density D hf m,eventually_ge_atTop (1:ℕ)] with N hR hforest hN
  intro s hs n hn ι _ T G hG hsub htrunc U hU ν _ hν Y B
  haveI : IsProbabilityMeasure (vlasovMeasure (D.F N) s) := D.prob N hN s (profileTimeInterval_subset hs)
  let X := fun Z : Config N => fun a : ι => cut_tree_position D n N s (T.child a) (T.parent (T.child a)) (U a) Z
  have hX : Measurable X := Measurable.of_eval fun a => cut_chart_Y_meas D n N s _ _ _
  let L := fun Z : Config N => ∏ a, ENNReal.ofReal |Y Z a|
  have hL : Measurable L := Finset.measurable_fun_prod _ fun a _ => by
    have H := cut_triple_raw_measurable D n N s hN (cut_triple_symbol_continuous D N hN).measurable
      (T.child a) (T.parent (T.child a))
    exact (H.comp (measurable_id.prodMk measurable_const)).abs.ennreal_ofReal
  let R := signRstar D.row N
  let F := fun y => ENNReal.ofReal (C*(N:ℝ)^η) * cut_tree_radial R d y
  have hF : Measurable F := measurable_const.mul
    ((measurable_norm.pow_const _).ennreal_ofReal.indicator Metric.isOpen_ball.measurableSet)
  have hmass : (∫⁻ y, F y) ≤ B := by
    rw [lintegral_const_mul _ (show Measurable (cut_tree_radial R d) from
      (measurable_norm.pow_const _).ennreal_ofReal.indicator Metric.isOpen_ball.measurableSet),
      cut_tree_radial_integral (signRstar_pos D.row hN) hd,
      ← ENNReal.ofReal_mul (by positivity)]
    apply le_of_eq
    congr 1
    dsimp [B,K,R,d]
    ring
  have hchart (Z : Config N) (v : ι → Pos) :
      let S := cut_forest_section T Z v
      Measure.map (X ∘ S) (volume.restrict (S ⁻¹' G)) ≤
        ((2*4^m : ℝ≥0∞)^Module.finrank ℝ (ι → Pos)) • (volume : Measure (ι → Pos)) := by
    intro S
    have H := hforest s hs n hn ι T Z v (fun a => some (U a))
      (fun a t ht => by cases ht; exact hU a) volume (fun _ => 1) 1 (fun _ _ => le_rfl)
    have hm := Measure.map_mono (Measure.restrict_mono (Set.preimage_mono (f := S) hsub) (le_refl (volume : Measure (ι → Pos)))) (hX.comp
      (cut_forest_section_meas T Z v))
    refine hm.trans ?_
    change Measure.map (X ∘ S)
      (((volume : Measure (ι → Pos)).withDensity 1).restrict (S ⁻¹' cut_chart_good D s N)) ≤ _ at H
    simpa only [withDensity_one, one_mul, S] using H
  have hdom (Z : Config N) (v y : ι → Pos) (hz : cut_forest_section T Z v y ∈ G) :
      L (cut_forest_section T Z v y) ≤ ∏ a, F (X (cut_forest_section T Z v y) a) := by
    apply Finset.prod_le_prod
    intro a _
    have hne : T.parent (T.child a) ≠ T.child a := fun h => by
      have H := T.lower (T.child a) (T.active a)
      rw [h] at H
      exact (lt_irrefl _ H)
    exact hR s hs n hn _ _ _ hne.symm (hsub hz) (htrunc _ hz) (U a) (hU a)
  have H := cut_forest_moment T hν hL hG hX hchart (fun _ _ _ => F) (fun _ _ _ => hF)
    hdom (fun _ => B) (fun _ _ _ => hmass)
  simpa only [productLaw, oneParticleMeasure, vlasovMeasure, L, Finset.prod_const, Finset.card_univ] using H

end RieszChaos.ProofsB
