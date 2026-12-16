module

public import CoulombCutoff.Short.S2Log.Defs
public import CoulombCutoff.Infra.Flow.Density

/-!
# Transfer from independent points to the particles (`eq:transfer`)

Realises `eq:transfer` (rev4 (2.5), R4.2.7, R4.1.8), node A.S2.7: for a deterministic time `t`
and a set `S`, `P(Z(t) ∈ S, λ(t) ≤ Bp) ≤ e^{Bp} μ_t^{⊗N}(S)`.

Differs from the paper (D10, Q5): stated for every real `B` (the paper applies it with `2B`).
The law of `Z(t)` having density `F_N(t, ·)` (Liouville, A.I2.5) is a hypothesis `hlaw`, to be
discharged from `law_eq_withDensity_jointDensity`; the proof is then the one-line argument
`F_N ≤ e^{Bp} f_t^{⊗N}` on the event.  The probability is the `initialLaw`-measure (outer
measure, D3) of the event in the initial variable `Z₀`; `S` need not be measurable (the proof
uses `Measure.le_map_apply` and `withDensity_apply'`), which is what the stopping argument needs.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Transfer bound for measurable `S`, with the measurability of `Φ t` and `f t` made explicit
(A.S2.7).  This is
`transfer_bound` with the two extra hypotheses `hΦm`, `hfm`, which the paper uses tacitly
(continuity of the flow and of the solution); `hΦm'` is measurability of the inverse
flow map `Φ (-t)`, which makes `F_N(t)` measurable. -/
theorem transfer_bound_of_measurableSet {c M B : ℝ} {fin : Phase → ℝ}
    (hfin : IsShortDatum c M B fin)
    {f : ℝ → Phase → ℝ} {N : ℕ} {Φ : ℝ → Config N → Config N} {t : ℝ}
    (hΦm : Measurable (Φ t)) (hΦm' : Measurable (Φ (-t))) (hfm : Measurable (f t))
    (hpos : ∀ z, 0 < f t z)
    (hlaw : (initialLaw fin N).map (Φ t) =
      volume.withDensity (fun Z => ENNReal.ofReal (jointDensity Φ fin t Z)))
    (S : Set (Config N)) (hS : MeasurableSet S) (b : ℝ) :
    initialLaw fin N {Z₀ | Φ t Z₀ ∈ S ∧ logRatio Φ f fin t Z₀ ≤ b * pScale N} ≤
      ENNReal.ofReal (Real.exp (b * pScale N)) *
        Measure.pi (fun _ : Fin N => vlasovMeasure f t) S := by
  classical
  set p := pScale N
  set S' : Set (Config N) := S ∩ {Z | ENNReal.ofReal (jointDensity Φ fin t Z) ≤
      ENNReal.ofReal (Real.exp (b * p)) * ∏ i, ENNReal.ofReal (f t (Z i))} with hS'
  have hsub : {Z₀ | Φ t Z₀ ∈ S ∧ logRatio Φ f fin t Z₀ ≤ b * pScale N} ⊆ Φ t ⁻¹' S' := by
    rintro Z₀ ⟨hZS, hl⟩
    refine ⟨hZS, ?_⟩
    set Z := Φ t Z₀
    have hfp : 0 < ∏ i, f t (Z i) := Finset.prod_pos fun i _ => hpos _
    show ENNReal.ofReal (jointDensity Φ fin t Z) ≤
      ENNReal.ofReal (Real.exp (b * p)) * ∏ i, ENNReal.ofReal (f t (Z i))
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (hpos _).le),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hF : jointDensity Φ fin t Z ≤ 0
    · exact hF.trans (by positivity)
    · push Not at hF
      have h1 : Real.log (jointDensity Φ fin t Z) ≤
          Real.log (Real.exp (b * p) * ∏ i, f t (Z i)) := by
        rw [Real.log_mul (Real.exp_pos _).ne' hfp.ne', Real.log_exp]
        unfold logRatio at hl
        linarith
      exact (Real.log_le_log_iff hF (by positivity)).1 h1
  have hfinm : Measurable fin := hfin.contDiff.continuous.measurable
  have hFm : Measurable (jointDensity Φ fin t) :=
    Finset.measurable_prod _ fun i _ => hfinm.comp ((measurable_pi_apply i).comp hΦm')
  have hSm : MeasurableSet S' := by
    refine hS.inter (measurableSet_le (ENNReal.measurable_ofReal.comp hFm) ?_)
    exact measurable_const.mul (Finset.measurable_prod _ fun i _ =>
      ENNReal.measurable_ofReal.comp (hfm.comp (measurable_pi_apply i)))
  have hprod : Measure.pi (fun _ : Fin N => vlasovMeasure f t) =
      (volume : Measure (Config N)).withDensity (fun Z => ∏ i, ENNReal.ofReal (f t (Z i))) :=
    initialLaw_eq_withDensity hfm
  calc _ ≤ initialLaw fin N (Φ t ⁻¹' S') := measure_mono hsub
    _ ≤ ((initialLaw fin N).map (Φ t)) S' := Measure.le_map_apply hΦm.aemeasurable S'
    _ = ∫⁻ Z in S', ENNReal.ofReal (jointDensity Φ fin t Z) := by
        rw [hlaw, withDensity_apply _ hSm]
    _ ≤ ∫⁻ Z in S, ENNReal.ofReal (Real.exp (b * p)) * ∏ i, ENNReal.ofReal (f t (Z i)) := by
        refine (setLIntegral_mono ?_ (fun Z (hZ : Z ∈ S') => hZ.2)).trans (lintegral_mono_set Set.inter_subset_left)
        exact measurable_const.mul (Finset.measurable_prod _ fun i _ =>
          ENNReal.measurable_ofReal.comp (hfm.comp (measurable_pi_apply i)))
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hprod, withDensity_apply _ hS]

/-- Transfer bound with the measurability of `Φ t`, `Φ (-t)` and `f t` made explicit (A.S2.7),
for arbitrary (possibly non-measurable) `S`: reduce to the measurable hull of `S`. -/
theorem transfer_bound_of_measurable {c M B : ℝ} {fin : Phase → ℝ}
    (hfin : IsShortDatum c M B fin)
    {f : ℝ → Phase → ℝ} {N : ℕ} {Φ : ℝ → Config N → Config N} {t : ℝ}
    (hΦm : Measurable (Φ t)) (hΦm' : Measurable (Φ (-t))) (hfm : Measurable (f t))
    (hpos : ∀ z, 0 < f t z)
    (hlaw : (initialLaw fin N).map (Φ t) =
      volume.withDensity (fun Z => ENNReal.ofReal (jointDensity Φ fin t Z)))
    (S : Set (Config N)) (b : ℝ) :
    initialLaw fin N {Z₀ | Φ t Z₀ ∈ S ∧ logRatio Φ f fin t Z₀ ≤ b * pScale N} ≤
      ENNReal.ofReal (Real.exp (b * pScale N)) *
        Measure.pi (fun _ : Fin N => vlasovMeasure f t) S := by
  set ν := Measure.pi (fun _ : Fin N => vlasovMeasure f t)
  have h := transfer_bound_of_measurableSet hfin hΦm hΦm' hfm hpos hlaw (toMeasurable ν S)
    (measurableSet_toMeasurable _ _) b
  rw [measure_toMeasurable] at h
  refine le_trans (measure_mono ?_) h
  exact fun Z₀ ⟨h1, h2⟩ => ⟨subset_toMeasurable _ _ h1, h2⟩

/-- rev4 `eq:transfer` (R4.2.7; A.S2.7):
`P(Z(t) ∈ S, λ(t) ≤ B p) ≤ e^{B p} μ_t^{⊗N}(S)`, `p = N^{7/50}`.  The measurability of `Φ t`,
`Φ (-t)` and `f t` is explicit (DEVLOG, Phase 3 session 2): without it the statement fails
(non-measurable `f t` makes `μ_t` a lower integral); the paper has it from continuity. -/
theorem transfer_bound {c M B : ℝ} {fin : Phase → ℝ} (hfin : IsShortDatum c M B fin)
    {f : ℝ → Phase → ℝ} {N : ℕ} {Φ : ℝ → Config N → Config N} {t : ℝ}
    (hΦm : Measurable (Φ t)) (hΦm' : Measurable (Φ (-t))) (hfm : Measurable (f t))
    (hpos : ∀ z, 0 < f t z)
    (hlaw : (initialLaw fin N).map (Φ t) =
      volume.withDensity (fun Z => ENNReal.ofReal (jointDensity Φ fin t Z)))
    (S : Set (Config N)) (b : ℝ) :
    initialLaw fin N {Z₀ | Φ t Z₀ ∈ S ∧ logRatio Φ f fin t Z₀ ≤ b * pScale N} ≤
      ENNReal.ofReal (Real.exp (b * pScale N)) *
        Measure.pi (fun _ : Fin N => vlasovMeasure f t) S :=
  transfer_bound_of_measurable hfin hΦm hΦm' hfm hpos hlaw S b

end CoulombCutoff
