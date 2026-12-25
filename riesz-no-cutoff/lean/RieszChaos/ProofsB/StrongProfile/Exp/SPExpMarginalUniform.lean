module

public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpMarginal

/-!
# Uniform marginal jets for a time-dependent phase density

If `f : ι → Phase → ℝ` is a jointly continuous family of `C^m` functions with a
uniform exponential bound on all iterated derivatives up to order `m`, then the
marginals `ρ i y = ∫ v, f i (y, v)` have `C^m` spatial jets given by the
velocity integral of the restricted phase jets, with uniform exponential
bounds and joint continuity in `(i, y)`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace ContDiff
open RepulsiveChaos.ExampleSplit

namespace RieszChaos.I1

open RieszChaos

/-- Explicit exponential decay of a marginal jet from the decay of the phase jet. -/
lemma marginal_jet_decay {m j : ℕ} {f : Phase → ℝ} {C c : ℝ}
    (hf : ContDiff ℝ m f) (hj : j ≤ m) (hC0 : 0 ≤ C) (hc : 0 < c)
    (hb : ∀ z : Phase, ‖iteratedFDeriv ℝ j f z‖ ≤ C * Real.exp (-(c * ‖z‖)))
    (hform : iteratedFDeriv ℝ j (fun y : Pos => ∫ v : Pos, f (y, v)) =
      fun y : Pos => ∫ v : Pos, yJet j f y v) (y : Pos) :
    ‖iteratedFDeriv ℝ j (fun y : Pos => ∫ v : Pos, f (y, v)) y‖ ≤
      (C * ∫ v : Pos, Real.exp (-(c / 2 * ‖v‖))) * Real.exp (-(c / 2 * ‖y‖)) := by
  rw [hform]
  have hint_y : Integrable (fun v : Pos => yJet j f y v) volume :=
    yJet_integrable hf hj hC0 hc hb y
  have hmajor : Integrable (fun v : Pos =>
      (C * Real.exp (-(c / 2 * ‖y‖))) * Real.exp (-(c / 2 * ‖v‖))) volume :=
    (spExp_integrable_exp_neg_norm (a := c / 2) (by positivity)).const_mul _
  have hnorm : ‖∫ v : Pos, yJet j f y v‖ ≤ ∫ v : Pos, ‖yJet j f y v‖ :=
    norm_integral_le_integral_norm _
  have hmono : (∫ v : Pos, ‖yJet j f y v‖) ≤
      ∫ v : Pos, (C * Real.exp (-(c / 2 * ‖y‖))) * Real.exp (-(c / 2 * ‖v‖)) :=
    integral_mono hint_y.norm hmajor (fun v => yJet_decay hC0 hc hb y v)
  have hint_eq : (∫ v : Pos, (C * Real.exp (-(c / 2 * ‖y‖))) *
        Real.exp (-(c / 2 * ‖v‖))) =
      C * Real.exp (-(c / 2 * ‖y‖)) * (∫ v : Pos, Real.exp (-(c / 2 * ‖v‖))) := by
    rw [integral_const_mul]
  calc ‖∫ v : Pos, yJet j f y v‖
      ≤ ∫ v : Pos, ‖yJet j f y v‖ := hnorm
    _ ≤ ∫ v : Pos, (C * Real.exp (-(c / 2 * ‖y‖))) * Real.exp (-(c / 2 * ‖v‖)) := hmono
    _ = C * Real.exp (-(c / 2 * ‖y‖)) * (∫ v : Pos, Real.exp (-(c / 2 * ‖v‖))) := hint_eq
    _ = (C * ∫ v : Pos, Real.exp (-(c / 2 * ‖v‖))) * Real.exp (-(c / 2 * ‖y‖)) := by ring

set_option maxHeartbeats 600000 in
/-- **Uniform marginal jets.** -/
theorem marginal_jets_uniform {ι : Type} [TopologicalSpace ι] [FirstCountableTopology ι]
    {m : ℕ} {f : ι → Phase → ℝ}
    (hcd : ∀ i : ι, ContDiff ℝ m (f i))
    (hdec : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ j ≤ m, ∀ (i : ι) (z : Phase),
      ‖iteratedFDeriv ℝ j (f i) z‖ ≤ C * Real.exp (-(c * ‖z‖)))
    (hjoint : ∀ j ≤ m, Continuous (fun p : ι × Phase =>
      iteratedFDeriv ℝ j (f p.1) p.2)) :
    (∀ i : ι, ContDiff ℝ m (fun y : Pos => ∫ v : Pos, f i (y, v))) ∧
    (∀ j ≤ m, ∀ (i : ι) (y : Pos),
      iteratedFDeriv ℝ j (fun y' : Pos => ∫ v : Pos, f i (y', v)) y =
        ∫ v : Pos, yJet j (f i) y v) ∧
    (∃ C' c' : ℝ, 0 ≤ C' ∧ 0 < c' ∧ ∀ j ≤ m, ∀ (i : ι) (y : Pos),
      ‖iteratedFDeriv ℝ j (fun y' : Pos => ∫ v : Pos, f i (y', v)) y‖ ≤
        C' * Real.exp (-(c' * ‖y‖))) ∧
    (∀ j ≤ m, Continuous (fun p : ι × Pos =>
      iteratedFDeriv ℝ j (fun y' : Pos => ∫ v : Pos, f p.1 (y', v)) p.2)) := by
  let ρ : ι → Pos → ℝ := fun i y => ∫ v : Pos, f i (y, v)
  obtain ⟨C, c, hC0, hc, hd⟩ := hdec
  -- pointwise marginal jets
  have hmj : ∀ i : ι,
      (∀ j ≤ m, iteratedFDeriv ℝ j (ρ i) = fun y => ∫ v : Pos, yJet j (f i) y v) ∧
      (∀ j ≤ m, ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ y : Pos,
        ‖iteratedFDeriv ℝ j (ρ i) y‖ ≤ C * Real.exp (-(c * ‖y‖))) ∧
      (∀ j < m, ∀ y : Pos, HasFDerivAt (fun y' => ∫ v : Pos, yJet j (f i) y' v)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
          (∫ v : Pos, yJet (j + 1) (f i) y v)) y) := by
    intro i
    exact marginal_jets (hcd i) (fun j hj =>
      ⟨C, c, hC0, hc, fun z => hd j hj i z⟩)
  have hformula : ∀ j ≤ m, ∀ (i : ι) (y : Pos),
      iteratedFDeriv ℝ j (ρ i) y = ∫ v : Pos, yJet j (f i) y v := by
    intro j hj i y
    have h := congrFun ((hmj i).1 j hj) y
    simpa [ρ] using h
  -- joint continuity of the marginal jets
  have hjets_cont : ∀ j ≤ m, Continuous (fun q : ι × Pos × Pos =>
      yJet j (f q.1) q.2.1 q.2.2) := by
    intro j hj
    have h1 : Continuous (fun q : ι × Pos × Pos =>
        iteratedFDeriv ℝ j (f q.1) (q.2.1, q.2.2)) :=
      (hjoint j hj).comp
        (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
          (continuous_snd.comp continuous_snd)))
    have h2 : Continuous (fun q : ι × Pos × Pos =>
        phaseRestrL j (iteratedFDeriv ℝ j (f q.1) (q.2.1, q.2.2))) :=
      (phaseRestrL j).continuous.comp h1
    simpa [yJet, phaseRestr] using h2
  have hρjoint : ∀ j ≤ m, Continuous (fun p : ι × Pos =>
      iteratedFDeriv ℝ j (ρ p.1) p.2) := by
    intro j hj
    rw [continuous_iff_continuousAt]
    intro p0
    let bound : Pos → ℝ := fun v =>
      (C * Real.exp ((c / 2) * (‖p0.2‖ + 1))) * Real.exp (-((c / 2) * ‖v‖))
    have hb_int : Integrable bound volume :=
      (spExp_integrable_exp_neg_norm (a := c / 2) (by positivity)).const_mul _
    let s : Set (ι × Pos) := Set.univ ×ˢ Metric.ball p0.2 1
    have hcont_on : ContinuousOn (fun p : ι × Pos => ∫ v : Pos,
        yJet j (f p.1) p.2 v) s := by
      refine continuousOn_of_dominated (μ := (volume : Measure Pos)) (X := ι × Pos)
        (G := Pos [×j]→L[ℝ] ℝ)
        (F := fun p v => yJet j (f p.1) p.2 v)
        (bound := bound) (s := s) ?_ ?_ hb_int ?_
      · intro p _
        have hcont_v : Continuous (fun v : Pos => yJet j (f p.1) p.2 v) :=
          yJet_continuous (hcd p.1) hj p.2
        exact hcont_v.aestronglyMeasurable
      · intro p hp
        filter_upwards with v
        have hylow : ‖p0.2‖ - 1 ≤ ‖p.2‖ := by
          have hb := hp.2
          simp only [Metric.mem_ball, dist_eq_norm] at hb
          have htri := norm_add_le p.2 (p0.2 - p.2)
          have hEq : p.2 + (p0.2 - p.2) = p0.2 := by abel
          rw [hEq, norm_sub_rev] at htri
          linarith
        have hdecay : ‖iteratedFDeriv ℝ j (f p.1) (p.2, v)‖ ≤
            C * Real.exp (-(c * ‖((p.2, v) : Phase)‖)) := hd j hj p.1 (p.2, v)
        have hnorm := norm_yJet_le j (f p.1) p.2 v
        have hphase := phase_norm_le_max_sum p.2 v
        have hmax : (‖p.2‖ + ‖v‖) / 2 ≤ ‖((p.2, v) : Phase)‖ := hphase
        have hexp : Real.exp (-(c * ‖((p.2, v) : Phase)‖)) ≤
            Real.exp ((c / 2) * (‖p0.2‖ + 1)) * Real.exp (-((c / 2) * ‖v‖)) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have h1 : c * ((‖p.2‖ + ‖v‖) / 2) ≤ c * ‖((p.2, v) : Phase)‖ :=
            mul_le_mul_of_nonneg_left hmax hc.le
          have h2 : c * ((‖p.2‖ + ‖v‖) / 2) = c / 2 * ‖p.2‖ + c / 2 * ‖v‖ := by ring
          nlinarith [hc.le, norm_nonneg p0.2, norm_nonneg v]
        calc ‖yJet j (f p.1) p.2 v‖
            ≤ ‖iteratedFDeriv ℝ j (f p.1) (p.2, v)‖ := hnorm
          _ ≤ C * Real.exp (-(c * ‖((p.2, v) : Phase)‖)) := hdecay
          _ ≤ C * (Real.exp ((c / 2) * (‖p0.2‖ + 1)) *
                Real.exp (-((c / 2) * ‖v‖))) :=
              mul_le_mul_of_nonneg_left hexp hC0
          _ = bound v := by simp only [bound]; ring
      · refine Filter.Eventually.of_forall fun v => ?_
        have h1 : Continuous (fun p : ι × Pos => yJet j (f p.1) p.2 v) := by
          have h := (hjets_cont j hj).comp
            (f := fun p : ι × Pos => (p.1, p.2, v))
            (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
          simpa [Function.comp_def] using h
        exact h1.continuousOn
    have hmem : s ∈ 𝓝 p0 := by
      change s ∈ 𝓝 (p0.1, p0.2)
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod Filter.univ_mem (Metric.ball_mem_nhds p0.2 one_pos)
    have hcont_at : ContinuousAt (fun p : ι × Pos => ∫ v : Pos,
        yJet j (f p.1) p.2 v) p0 := hcont_on.continuousAt hmem
    have hfun : (fun p : ι × Pos => iteratedFDeriv ℝ j (ρ p.1) p.2) =
        fun p : ι × Pos => ∫ v : Pos, yJet j (f p.1) p.2 v := by
      funext p
      exact hformula j hj p.1 p.2
    rw [hfun]
    exact hcont_at
  -- uniform decay of the marginal jets
  have hρdec : ∃ C' c' : ℝ, 0 ≤ C' ∧ 0 < c' ∧ ∀ j ≤ m, ∀ (i : ι) (y : Pos),
      ‖iteratedFDeriv ℝ j (ρ i) y‖ ≤ C' * Real.exp (-(c' * ‖y‖)) := by
    refine ⟨C * ∫ v : Pos, Real.exp (-(c / 2 * ‖v‖)), c / 2, ?_, by positivity, ?_⟩
    · exact mul_nonneg hC0 (integral_nonneg fun v => (Real.exp_pos _).le)
    · intro j hj i y
      exact marginal_jet_decay (hcd i) hj hC0 hc (fun z => hd j hj i z)
        ((hmj i).1 j hj) y
  -- `C^m` regularity of each marginal
  have hρcd : ∀ i : ι, ContDiff ℝ m (ρ i) := by
    intro i
    refine contDiff_nat_iff_continuous_differentiable.mpr ⟨?_, ?_⟩
    · intro j hj
      have h1 := (hρjoint j hj).comp (f := fun y : Pos => (i, y))
        (continuous_const.prodMk continuous_id)
      simpa [Function.comp_def] using h1
    · intro j hjlt
      have hfun : (fun y' : Pos => iteratedFDeriv ℝ j (ρ i) y') =
          fun y' => ∫ v : Pos, yJet j (f i) y' v := by
        funext y'
        exact hformula j (le_of_lt hjlt) i y'
      rw [hfun]
      exact fun y => ((hmj i).2.2 j hjlt y).differentiableAt
  refine ⟨hρcd, hformula, hρdec, hρjoint⟩

end RieszChaos.I1
