module

public import CoulombCutoff.Long.S4Pair.ShortAverageFar

/-! Bounds on the conditional mean of a visit row under the transported
reference law. Only a spatial-density bound is used. -/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set
open scoped ENNReal

theorem shortAvg_spatial_ball_mass {n K : ℝ} (hn : 3 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : ℝ → Phase → ℝ) (τ : ℝ),
      (∀ w, g τ w ≤ K * angleBr w.2 ^ (-n)) →
      ∀ (x : Pos) (r : ℝ), 0 ≤ r →
      vlasovMeasure g τ {w : Phase | w.1 ∈ Metric.closedBall x r} ≤
        ENNReal.ofReal (C * r ^ 3) := by
  let J : ℝ≥0∞ := ∫⁻ v : Pos, ENNReal.ofReal (K * angleBr v ^ (-n))
  have hJ : J ≠ ⊤ := ((vpLong_integrable_angleBr_rpow_neg hn).const_mul K).lintegral_lt_top.ne
  let V : ℝ≥0∞ := volume (Metric.ball (0 : Pos) 1)
  have hV : V ≠ ⊤ := measure_ball_lt_top.ne
  refine ⟨V.toReal * J.toReal, by positivity, ?_⟩
  intro g τ hdist x r hr
  refine (vlasovMeasure_fst_le hn hdist (Metric.closedBall x r) measurableSet_closedBall).trans ?_
  rw [Measure.addHaar_closedBall _ x hr, finrank_euclideanSpace_fin]
  change ENNReal.ofReal (r ^ 3) * V * J ≤ ENNReal.ofReal (V.toReal * J.toReal * r ^ 3)
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ V.toReal * J.toReal),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hV,
    ENNReal.ofReal_toReal hJ]
  exact le_of_eq (by ac_rfl)

theorem shortAvg_visitTime_mean_transport (c : AvgCtx) {n K : ℝ}
    (hn : 3 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : ℝ → Phase → ℝ) (t l : ℝ),
      IsProbabilityMeasure (vlasovMeasure g t) →
      Continuous (fun p : ℝ × ℝ × Phase => c.φ p.1 p.2.1 p.2.2) →
      (∀ s ∈ Ioc 0 l, (vlasovMeasure g t).map (c.φ (t+s) t) = vlasovMeasure g (t+s)) →
      (∀ s ∈ Ioc 0 l, ∀ w, g (t+s) w ≤ K * angleBr w.2 ^ (-n)) →
      ∀ (z : Phase) (r : ℝ), 0 ≤ r →
      ∫⁻ w, ENNReal.ofReal (visitTimeR c r l t z w) ∂(vlasovMeasure g t) ≤
        ENNReal.ofReal (C * r ^ 3 * l) := by
  obtain ⟨C, hC, hmass⟩ := shortAvg_spatial_ball_mass (K := K) hn
  refine ⟨C, hC, ?_⟩
  intro g t l hprob hφ hmap hdist z r hr
  letI := hprob
  refine shortAvg_visitTime_mean c (vlasovMeasure g t) hφ (by positivity) z ?_
  intro s hs
  let A : Set Phase := {w | w.1 ∈ Metric.closedBall (c.φ (t+s) t z).1 r}
  have hA : MeasurableSet A := measurableSet_closedBall.preimage measurable_fst
  have hp : Continuous (c.φ (t+s) t) :=
    hφ.comp (by fun_prop : Continuous (fun w : Phase => ((t+s,t,w) : ℝ × ℝ × Phase)))
  have he : {w : Phase | ‖c.relPos t s z w‖ ≤ r} = c.φ (t+s) t ⁻¹' A := by
    ext w
    simp only [A, mem_setOf_eq, mem_preimage, Metric.mem_closedBall, dist_eq_norm, AvgCtx.relPos,
      AvgCtx.pathAt]
    rw [norm_sub_rev]
  rw [he, ← Measure.map_apply hp.measurable hA, hmap s hs]
  exact hmass g (t+s) (hdist s hs) _ r hr

/-- The reference law in the long manuscript supplies the uniform visit mean
up to windows begun at the final macroscopic time. -/
theorem shortAvg_reference_visit_mean {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ}
    {W : Phase → ℝ} {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ}
    (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase,
      ∀ N : ℕ, ∀ Kε : Pos → Pos, ∀ ob : PairObs, PairSolObs ω T β c C₀ fin f φ N Kε ob →
      let g := referenceDensity ϕ Cg W fin φ N
      let e : PairEnv := ⟨ω, β, κ, χ, f, g, φ, Kε, ob⟩
      ∀ t ∈ Icc (0 : ℝ) T, ∀ l : ℝ, l ≤ 1 → ∀ z : Phase, ∀ r : ℝ, 0 ≤ r →
      ∫⁻ w, ENNReal.ofReal (visitTimeR e.sctx r l t z w) ∂(vlasovMeasure g t) ≤
        ENNReal.ofReal (C * r ^ 3 * l) := by
  obtain ⟨L, K, -, -, Cs, H⟩ := capEnv_facts hD
  obtain ⟨C, hC, Hmass⟩ := shortAvg_spatial_ball_mass (K := K) hD.datum.n_gt
  refine ⟨C, hC, ?_⟩
  intro f φ N Kε ob hS g e t ht l hl z r hr
  obtain ⟨hshift, hupper, -, -, -, hprob, -⟩ := H f φ N Kε ob hS
  have ht' : t ∈ Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hw (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) l) : t+s ∈ Icc (-1 : ℝ) (T + 1) :=
    ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  letI := hprob t ht'
  have hω : ω = 1 ∨ ω = -1 := by simpa using hD.ω_mem
  have hφc := IsVlasovCharacteristic.continuous hω hS.sol hS.char
  refine shortAvg_visitTime_mean e.sctx (vlasovMeasure g t) hφc (by positivity) z ?_
  intro s hs
  let A : Set Phase := {w | w.1 ∈ Metric.closedBall (φ (t+s) t z).1 r}
  have hA : MeasurableSet A := measurableSet_closedBall.preimage measurable_fst
  have hp : Continuous (φ (t+s) t) :=
    hφc.comp (by fun_prop : Continuous (fun w : Phase => ((t+s,t,w) : ℝ × ℝ × Phase)))
  have he : {w : Phase | ‖e.sctx.relPos t s z w‖ ≤ r} = φ (t+s) t ⁻¹' A := by
    ext w
    simp only [A, mem_setOf_eq, mem_preimage, Metric.mem_closedBall, dist_eq_norm, AvgCtx.relPos,
      AvgCtx.pathAt, PairEnv.sctx, shiftCtx]
    rw [norm_sub_rev]
  have hmap : (vlasovMeasure g t).map (φ (t+s) t) = vlasovMeasure g (t+s) :=
    AvgCtx.map_pathAt_ref hshift g (initialReference ϕ Cg W fin N) (fun _ _ => rfl) ht' (hw s hs)
  rw [he, ← Measure.map_apply hp.measurable hA, hmap]
  exact Hmass g (t+s) (hupper _ (hw s hs)) _ r hr

end CoulombCutoff

