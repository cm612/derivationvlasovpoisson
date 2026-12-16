module

public import CoulombCutoff.Short.S2Log.Transfer
public import CoulombCutoff.Short.S2Log.FixedTime
public import CoulombCutoff.Infra.Flow.Density

/-!
# The stopped argument (Theorem 1, step 2)

Realises step 2 of the proof of rev4 Theorem 1 (node A.S2.9): start at a deterministic time `s`
with `λ(s) ≤ Bp`, stop when `λ` reaches `2Bp`, use `eq:fixed` with `A = 3B`; by `eq:transfer`
the probability of a failure at time `t` before stopping is at most `e^{-Bp}`.

Differs from the paper (Q5, Q6): no stopping time machinery is needed, the statement is the
event `{λ(s) ≤ Bp, λ(u) < 2Bp for u ∈ [s,t], Z(t) ∈ FixedTimeBad}` (the stop has not occurred
by time `t`), whose `initialLaw`-measure is bounded by `e^{2Bp} · e^{-3Bp}`; `eq:transfer`
is applied at level `2B`.  The fixed-time bound `hG` (the measurable set `G` of `FixedTimeEstimate`, F31; the event is
stated for `(t, Φ_t Z₀) ∈ G`, which contains `FixedTimeBad`) and the law of `Z(u)` (`hlaw`,
Liouville) are hypotheses.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- rev4 Theorem 1, step 2 (A.S2.9): for `β ≥ 1`, `A = 3β`, the failure of `eq:fixed` at time
`t ≥ s` before the stop (`(t, Φ_t Z₀)` in the measurable set `G` of `FixedTimeEstimate`, with
slices of mass `≤ e^{-3βp}`) has probability `≤ e^{-β p}`. The measurability of the flow
maps `Φ u` and of `f t` is implicit in the paper (the particle flow and the classical solution are continuous);
without it the push-forward in `hlaw` may vanish and the statement fails. -/
theorem stopped_failure_prob_le {c M B : ℝ} {fin : Phase → ℝ} (hfin : IsShortDatum c M B fin)
    {f : ℝ → Phase → ℝ} {N : ℕ} {Φ : ℝ → Config N → Config N}
    {G : Set (ℝ × Config N)} {s t β : ℝ} (hG : MeasurableSet G) (hβ : 1 ≤ β) (hst : s ≤ t)
    (hΦm : ∀ u, Measurable (Φ u)) (hfm : Measurable (f t))
    (hpos : ∀ u ∈ Set.Icc s t, ∀ z, 0 < f u z)
    (hlaw : ∀ u ∈ Set.Icc s t, (initialLaw fin N).map (Φ u) =
      volume.withDensity (fun Z => ENNReal.ofReal (jointDensity Φ fin u Z)))
    (hP : ∀ u ∈ Set.Icc s t,
      Measure.pi (fun _ : Fin N => vlasovMeasure f u) (Prod.mk u ⁻¹' G) ≤
        ENNReal.ofReal (Real.exp (-(3 * β * pScale N)))) :
    initialLaw fin N {Z₀ | logRatio Φ f fin s Z₀ ≤ β * pScale N ∧
        (∀ u ∈ Set.Icc s t, logRatio Φ f fin u Z₀ < 2 * β * pScale N) ∧
        (t, Φ t Z₀) ∈ G} ≤
      ENNReal.ofReal (Real.exp (-(β * pScale N))) := by
  classical
  have hfinm : Measurable fin := hfin.contDiff.continuous.measurable
  have hFm : Measurable (jointDensity Φ fin t) :=
    Finset.measurable_prod _ fun i _ => hfinm.comp ((measurable_pi_apply i).comp (hΦm (-t)))
  have hfpm : Measurable (fun Z : Config N => ∏ i, f t (Z i)) :=
    Finset.measurable_prod _ fun i _ => hfm.comp (measurable_pi_apply i)
  have hGt : MeasurableSet (Prod.mk t ⁻¹' G) := measurable_prodMk_left hG
  set p := pScale N
  set S : Set (Config N) := {Z | Real.log (jointDensity Φ fin t Z) - Real.log (∏ i, f t (Z i)) < 2 * β * p ∧
    (t, Z) ∈ G} with hS
  have htI : t ∈ Set.Icc s t := ⟨hst, le_rfl⟩
  have hsub : {Z₀ | logRatio Φ f fin s Z₀ ≤ β * pScale N ∧
        (∀ u ∈ Set.Icc s t, logRatio Φ f fin u Z₀ < 2 * β * pScale N) ∧
        (t, Φ t Z₀) ∈ G} ⊆ Φ t ⁻¹' S := fun Z₀ h => ⟨h.2.1 t htI, h.2.2⟩
  have hpoint : ∀ Z ∈ S, ENNReal.ofReal (jointDensity Φ fin t Z) ≤
      ENNReal.ofReal (Real.exp (2 * β * p)) * ∏ i, ENNReal.ofReal (f t (Z i)) := by
    intro Z hZ
    have hfp : 0 < ∏ i, f t (Z i) := Finset.prod_pos fun i _ => hpos t htI _
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (hpos t htI _).le),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hF : jointDensity Φ fin t Z ≤ 0
    · exact hF.trans (by positivity)
    · push Not at hF
      have := hZ.1
      have h2 : Real.log (jointDensity Φ fin t Z) <
          Real.log (Real.exp (2 * β * p) * ∏ i, f t (Z i)) := by
        rw [Real.log_mul (Real.exp_pos _).ne' hfp.ne', Real.log_exp]; linarith
      rw [Real.log_lt_log_iff hF (by positivity)] at h2
      have := h2
      exact this.le
  have hSm : MeasurableSet S :=
    (measurableSet_lt ((Real.measurable_log.comp hFm).sub (Real.measurable_log.comp hfpm))
      measurable_const).inter (hG.preimage measurable_prodMk_left)
  have hprod : Measure.pi (fun _ : Fin N => vlasovMeasure f t) =
      (volume : Measure (Config N)).withDensity (fun Z => ∏ i, ENNReal.ofReal (f t (Z i))) :=
    initialLaw_eq_withDensity hfm
  calc _ ≤ initialLaw fin N (Φ t ⁻¹' S) := measure_mono hsub
    _ ≤ ((initialLaw fin N).map (Φ t)) S := Measure.le_map_apply (hΦm t).aemeasurable S
    _ = ∫⁻ Z in S, ENNReal.ofReal (jointDensity Φ fin t Z) := by
        rw [hlaw t htI, withDensity_apply _ hSm]
    _ ≤ ∫⁻ Z in Prod.mk t ⁻¹' G, ENNReal.ofReal (Real.exp (2 * β * p)) *
          ∏ i, ENNReal.ofReal (f t (Z i)) := by
        refine (setLIntegral_mono ?_ hpoint).trans (lintegral_mono_set ?_)
        · exact measurable_const.mul (Finset.measurable_prod _ fun i _ =>
            ENNReal.measurable_ofReal.comp (hfm.comp (measurable_pi_apply i)))
        · exact fun Z hZ => hZ.2
    _ = ENNReal.ofReal (Real.exp (2 * β * p)) *
          Measure.pi (fun _ : Fin N => vlasovMeasure f t) (Prod.mk t ⁻¹' G) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hprod,
          withDensity_apply _ hGt]
    _ ≤ ENNReal.ofReal (Real.exp (2 * β * p)) * ENNReal.ofReal (Real.exp (-(3 * β * p))) :=
        by gcongr; exact hP t htI
    _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring

end CoulombCutoff
