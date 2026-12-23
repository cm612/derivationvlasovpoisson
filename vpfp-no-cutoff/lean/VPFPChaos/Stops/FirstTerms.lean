module

public import VPFPChaos.Stops.FirstGen
public import VPFPChaos.Stops.FirstDual
public import VPFPChaos.Stops.FirstHit
public import VPFPChaos.Stops.FirstFlux

/-! # The three terms of the first approach (`Stops/FirstTerms.lean`)

Section E of `scratch/audit/FirstApproachPlan.lean`: `init_term`, `gen_term` (proved here, using the almost-everywhere
support of `D.mu`); `flux_term` is in `Stops/FirstFlux.lean`. Statements are verbatim from the plan. -/

@[expose] public section

open VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

open Classical

namespace VPFPChaos.Stops

variable {I : Interaction}

/-- A periodic sum of a measurable function is measurable (copy of `measurable_perSum` in `Endgame/OccMaj.lean`). -/
theorem measurable_perSum_fa (G : Geometry) (hG : G.periods.Countable) {H : Phase → ℝ≥0∞} (hH : Measurable H) :
    Measurable (perSum G H) := by
  have : Countable G.periods := hG.to_subtype
  unfold perSum
  exact Measurable.tsum fun n => hH.comp (by fun_prop)

/-- Termwise bound for `ofReal` of a periodic sum of nonnegative terms. -/
theorem ofReal_perSum_le_fa (G : Geometry) (f : Phase → ℝ) (g : Phase → ℝ≥0∞) (x : Phase)
    (hf : ∀ q, 0 ≤ f q) (hfg : ∀ n : G.periods, ENNReal.ofReal (f (x.1 - n, x.2)) ≤ g (x.1 - n, x.2)) :
    ENNReal.ofReal (perSum G f x) ≤ perSum G g x := by
  unfold perSum
  by_cases hs : Summable (fun n : G.periods => f (x.1 - n, x.2))
  · rw [ENNReal.ofReal_tsum_of_nonneg (fun n => hf _) hs]
    exact tsum_le_tsum hfg
  · rw [tsum_eq_zero_of_not_summable hs]
    simp

/-- `ofReal` of a Bochner integral is at most the lower Lebesgue integral of `ofReal`, for every real function
(for a non-integrable function the Bochner integral is `0`). -/
theorem ofReal_integral_le_lintegral_fa {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → ℝ) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hf : Integrable f μ
  · have hp : Integrable (fun x => max (f x) 0) μ := hf.pos_part
    calc ENNReal.ofReal (∫ x, f x ∂μ) ≤ ENNReal.ofReal (∫ x, max (f x) 0 ∂μ) :=
          ENNReal.ofReal_le_ofReal (integral_mono hf hp fun x => le_max_left _ _)
      _ = ∫⁻ x, ENNReal.ofReal (max (f x) 0) ∂μ :=
          ofReal_integral_eq_lintegral_ofReal hp (Filter.Eventually.of_forall fun x => le_max_right _ _)
      _ = ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
          refine lintegral_congr fun x => ?_
          simp [ENNReal.ofReal, Real.toNNReal]
  · rw [integral_undef hf]
    simp

/-- Initial term: the `ofReal` of the initial integral of `psiPair` is at most the integral of the majorant `valMaj`.
Proof: `psiPair` is a periodic sum of `phiCut ≥ 0`; for `μ`-a.e. `w`, every shifted point `(relOf w).1 - n` lies in
`relS` (`rStarE N (-1) = rStar N` and `rd` bounds the distance to every period), where `valMaj = ofReal phiCut`. -/
theorem init_term (D : ExitData I) (hε : I.ε = -1) (h2 : 2 ≤ D.N) (h3 : 3 ≤ D.N) {C : ℝ} {Φ : Pos → Pos → ℝ} (h : IsAngular I D.N D.M D.l0 C Φ) :
    ENNReal.ofReal (∫ w, psiPair I D.N D.M Φ w ∂(D.mu h2 0)) ≤ ∫⁻ w, perSum I.geom (valMaj D.N D.M Φ) (relOf w) ∂(D.mu h2 0) := by
  have hgood : ∀ᵐ w ∂(D.mu h2 0), w ∈ Aset I.ε I.geom D.N D.A 2 := by
    rw [ae_iff]
    exact mu_supported D h2 zero_le
  have hspeed := mu_speed D h2 zero_le 0 1
  have hae : ∀ᵐ w ∂(D.mu h2 0), ENNReal.ofReal (psiPair I D.N D.M Φ w) ≤ perSum I.geom (valMaj D.N D.M Φ) (relOf w) := by
    filter_upwards [hgood, hspeed] with w hw hs
    have hr : rStar D.N < rd I.geom (w 0).1 (w 1).1 := by
      have := hw.1 0 1 (by decide)
      rwa [hε, rStarE_neg] at this
    have hu : ‖(relOf w).2‖ < velU D.N D.M := by
      show ‖(w 0).2 - (w 1).2‖ < velU D.N D.M
      unfold velU
      linarith
    unfold psiPair
    refine ofReal_perSum_le_fa I.geom _ _ (relOf w) (fun q => phiCut_nonneg h _ _) (fun n => ?_)
    have hmem : ((relOf w).1 - n, (relOf w).2) ∈ relS D.N D.M := by
      have h1 : rd I.geom (w 0).1 (w 1).1 ≤ ‖(relOf w).1 - (n : Pos)‖ := by
        unfold rd
        rw [← dist_eq_norm]
        exact Metric.infDist_le_dist_of_mem n.2
      exact ⟨lt_of_lt_of_le hr h1, hu⟩
    rw [valMaj, Set.indicator_of_mem hmem]
  exact (ofReal_integral_le_lintegral_fa _).trans (lintegral_mono_ae hae)

/-- Generator term. NOT PROVED. `gen_pointwise` (in `FirstGen`) needs `rStar N < rd` and `‖(w 0).2 - (w 1).2‖ < velU N M`,
which do not hold for all `w`; the integral is over all `w`, so an almost-everywhere support argument for `D.mu`
(and a bound of the `Wk` term) is still needed. -/
theorem gen_term (D : ExitData I) (hε : I.ε = -1) {CK : ℝ} (hCK : ∀ x : Pos, 0 < ‖x‖ → ‖x‖ ≤ 1 / 8 → ‖I.K x - (I.ε * I.c / ‖x‖ ^ 3) • x‖ ≤ CK)
    (hCK0 : 0 ≤ CK) (h2 : 2 ≤ D.N) (h3 : 3 ≤ D.N) {C : ℝ} {Φ : Pos → Pos → ℝ} (h : IsAngular I D.N D.M D.l0 C Φ) {t : ℝ≥0} (ht : t ≤ D.T) :
    ENNReal.ofReal (∫ w, (genK I.σ (psiPair I D.N D.M Φ) w (intForce I D.N w) - Wk I.geom D.N 2 D.Cs w * psiPair I D.N D.M Φ w) ∂(D.mu h2 t)) ≤
      ∫⁻ w, perSum I.geom (opMaj I D.N D.M Φ) (relOf w) ∂(D.mu h2 t) +
        ENNReal.ofReal (2 * CK) * ∫⁻ w, perSum I.geom (gradMaj D.N D.M Φ) (relOf w) ∂(D.mu h2 t) := by
  have hgood : ∀ᵐ w ∂(D.mu h2 t), w ∈ Aset I.ε I.geom D.N D.A 2 := by
    rw [ae_iff]
    exact mu_supported D h2 ht
  have hspeed := mu_speed D h2 ht 0 1
  have hae : ∀ᵐ w ∂(D.mu h2 t), ENNReal.ofReal (genK I.σ (psiPair I D.N D.M Φ) w (intForce I D.N w) -
      Wk I.geom D.N 2 D.Cs w * psiPair I D.N D.M Φ w) ≤
      perSum I.geom (opMaj I D.N D.M Φ) (relOf w) + ENNReal.ofReal (2 * CK) * perSum I.geom (gradMaj D.N D.M Φ) (relOf w) := by
    filter_upwards [hgood, hspeed] with w hw hs
    have hr : rStar D.N < rd I.geom (w 0).1 (w 1).1 := by
      have := hw.1 0 1 (by decide)
      rwa [hε, rStarE_neg] at this
    have hu : ‖(w 0).2 - (w 1).2‖ < velU D.N D.M := by
      unfold velU
      linarith
    have hk := gen_pointwise hε hCK hCK0 h3 D.hM h w hr hu
    have hWk : 0 ≤ Wk I.geom D.N 2 D.Cs w := by
      unfold Wk
      refine mul_nonneg D.hCs (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
      split_ifs
      · exact Uij_nonneg _ _ _ _
      · exact le_rfl
    exact (ENNReal.ofReal_le_ofReal (sub_le_self _ (mul_nonneg hWk (psiPair_nonneg h w)))).trans hk
  have hrel : Measurable (relOf : (Fin 2 → Phase) → Phase) := by
    unfold relOf
    fun_prop
  have hA : Measurable (fun w : Fin 2 → Phase => perSum I.geom (opMaj I D.N D.M Φ) (relOf w)) :=
    (measurable_perSum_fa I.geom (countable_periods I) (measurable_opMaj h3 D.hM h)).comp hrel
  have hB : Measurable (fun w : Fin 2 → Phase => perSum I.geom (gradMaj D.N D.M Φ) (relOf w)) :=
    (measurable_perSum_fa I.geom (countable_periods I) (measurable_gradMaj h3 D.hM h)).comp hrel
  calc ENNReal.ofReal (∫ w, (genK I.σ (psiPair I D.N D.M Φ) w (intForce I D.N w) - Wk I.geom D.N 2 D.Cs w * psiPair I D.N D.M Φ w) ∂(D.mu h2 t))
      ≤ ∫⁻ w, ENNReal.ofReal (genK I.σ (psiPair I D.N D.M Φ) w (intForce I D.N w) - Wk I.geom D.N 2 D.Cs w * psiPair I D.N D.M Φ w) ∂(D.mu h2 t) :=
        ofReal_integral_le_lintegral_fa _
    _ ≤ ∫⁻ w, (perSum I.geom (opMaj I D.N D.M Φ) (relOf w) + ENNReal.ofReal (2 * CK) * perSum I.geom (gradMaj D.N D.M Φ) (relOf w)) ∂(D.mu h2 t) :=
        lintegral_mono_ae hae
    _ = ∫⁻ w, perSum I.geom (opMaj I D.N D.M Φ) (relOf w) ∂(D.mu h2 t) +
          ∫⁻ w, ENNReal.ofReal (2 * CK) * perSum I.geom (gradMaj D.N D.M Φ) (relOf w) ∂(D.mu h2 t) :=
        lintegral_add_left hA _
    _ = _ := by rw [lintegral_const_mul _ hB]

end VPFPChaos.Stops
