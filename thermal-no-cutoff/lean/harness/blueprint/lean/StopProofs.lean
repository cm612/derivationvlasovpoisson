import Mathlib
import ThermalChaos.Stop.Loss
import ThermalChaos.Infra.Flow
import ThermalChaos.Partition.Split

/-! # Gate E2b, Part E main part: proof plan of the Stop block (blueprint, NOT part of the library).

Plain file, namespace `ThermalChaos.StopProofs`.  Split lemmas of the frozen `ThermalChaos/Stop/*` statements
as Lean statements with `sorry` (docstring = route, size, `[R]` risks), and the assemblies of the frozen
statements that are short, PROVED:
* `exit_markov`            (Markov + Tonelli for all exits, time dependent integrand)   PROVED
* `chernoff_abs`           PROVED
* `tw_mono`, `tw_scale`, `tw_ge`, `N2q3`, `N4q5` (time-weight arithmetic)   PROVED
* `lowEnergy_exit_of_plan` PROVED from `exit_markov`, `lowEnergy_work_unif`, frozen `work_estimate`
* `closeReach_exit_of_plan` PROVED from the frozen `crossing_estimate`
* `stop_le_subset`, `loss_explicit_of_plan` PROVED from the frozen `L_exit`, `R_exit`, `twoPairs_exit`,
  `lowEnergy_exit`, `closeReach_exit`, `initial_failure`, `stopTime_facts`
* `row_estimate_of_plan`   PROVED from `row1_small_a`, `row2_small_a`, `row3_all_a`
Truth defect found: frozen `lowEnergy_work` has `N₀` depending on `ρ` (see `lowEnergy_work_unif`). -/

namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

/-- Markov + Tonelli for exits (used by A7e, A8a, A9, A10f, A11b): if on `E` there is `t ≤ T` with
`t ≤ τ_M` and `∫_0^t ψ_u(Z(u)) du ≥ c`, then `c · Q(E) ≤ ∫_0^T E_{M,u} ψ_u du`.  `ψ` may depend on time
(needed for `A K(u) < |L̇|`).  Needs measurability of `(u,Z) ↦ liveFlow u Z` (`flow_measurable`) and of
`stopTime` (`stopTime_facts` 4); the single point `u = t` is a null set (`Ico_ae_eq_Icc`).
Route: `mul_meas_ge_le_lintegral₀`, `lintegral_lintegral_swap`.  PROVED. -/
theorem exit_markov (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ) (hCρ : 0 < Cρ)
    (hβ : 0 < β) (ha : 0 < a) (ha' : a < 1/16) (ρ : Position g → ℝ) (heq : Equilibrium g s β Cρ ρ)
    (N : ℕ) (hN : 2 ≤ N) (M A T : ℝ) (hA : 0 ≤ A) (ψ : ℝ → Config g N → ℝ≥0∞)
    (hψ : Measurable (fun p : ℝ × Config g N => ψ p.1 p.2))
    (E : Set (Config g N)) (c : ℝ≥0∞)
    (hE : ∀ Z ∈ E, ∃ t : ℝ, 0 ≤ t ∧ t ≤ T ∧ ENNReal.ofReal t ≤ stopTime g s a ρ M A Z ∧
      c ≤ ∫⁻ u in Icc 0 t, ψ u (liveFlow g s u Z)) :
    c * initialLaw g β ρ N E ≤
      ∫⁻ t in Icc 0 T, stoppedExpect g s β a ρ M A N t (ψ t) := by
  obtain ⟨hf1, hf2, -, -⟩ := flow_measurable g hg s N hN
  have hτ := (stopTime_facts g hg s Cρ a hCρ ha ha' ρ heq.density N hN A hA).2.2.2.1 M
  set F : Config g N → ℝ≥0∞ := fun Z => ∫⁻ u in Icc 0 T,
    Set.indicator {u : ℝ | ENNReal.ofReal u < stopTime g s a ρ M A Z} (fun u => ψ u (liveFlow g s u Z)) u
    with hF
  have hmeas : Measurable (fun p : ℝ × Config g N =>
      Set.indicator {u : ℝ | ENNReal.ofReal u < stopTime g s a ρ M A p.2}
        (fun u => ψ u (liveFlow g s u p.2)) p.1) := by
    have hset : MeasurableSet {p : ℝ × Config g N | ENNReal.ofReal p.1 < stopTime g s a ρ M A p.2} :=
      measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_fst) (hτ.comp measurable_snd)
    have : (fun p : ℝ × Config g N =>
      Set.indicator {u : ℝ | ENNReal.ofReal u < stopTime g s a ρ M A p.2}
        (fun u => ψ u (liveFlow g s u p.2)) p.1) =
        Set.indicator {p : ℝ × Config g N | ENNReal.ofReal p.1 < stopTime g s a ρ M A p.2}
          (fun p => ψ p.1 (liveFlow g s p.1 p.2)) := by
      ext p; simp [Set.indicator]
    rw [this]
    exact (hψ.comp (measurable_fst.prodMk hf2)).indicator hset
  have hFm : Measurable F := Measurable.lintegral_prod_left' (μ := volume.restrict (Icc 0 T)) hmeas
  have hsub : E ⊆ {Z | c ≤ F Z} := by
    intro Z hZ
    obtain ⟨t, ht0, htT, hτt, hc⟩ := hE Z hZ
    refine le_trans hc ?_
    rw [setLIntegral_congr (Ico_ae_eq_Icc (μ := volume) (a := 0) (b := t)).symm]
    have h1 : ∫⁻ u in Ico 0 t, ψ u (liveFlow g s u Z) =
        ∫⁻ u in Ico 0 t, Set.indicator {u : ℝ | ENNReal.ofReal u < stopTime g s a ρ M A Z}
          (fun u => ψ u (liveFlow g s u Z)) u := by
      refine setLIntegral_congr_fun measurableSet_Ico (fun u hu => ?_)
      rw [Set.indicator_of_mem]
      show ENNReal.ofReal u < stopTime g s a ρ M A Z
      exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith [hu.1, hu.2])).2 hu.2) hτt
    rw [h1]
    refine lintegral_mono_set ?_
    exact Ico_subset_Icc_self.trans (Icc_subset_Icc_right htT)
  calc c * initialLaw g β ρ N E ≤ c * initialLaw g β ρ N {Z | c ≤ F Z} := by gcongr
    _ ≤ ∫⁻ Z, F Z ∂initialLaw g β ρ N := mul_meas_ge_le_lintegral₀ hFm.aemeasurable c
    _ = ∫⁻ t in Icc 0 T, stoppedExpect g s β a ρ M A N t (ψ t) := by
      haveI : IsProbabilityMeasure (initialLaw g β ρ N) :=
        (laws_probability g hg s β Cρ hβ hCρ ρ heq N hN).1
      rw [hF]
      refine (lintegral_lintegral_swap (μ := initialLaw g β ρ N) (ν := volume.restrict (Icc 0 T))
        (f := fun Z u => Set.indicator {u : ℝ | ENNReal.ofReal u < stopTime g s a ρ M A Z}
          (fun u => ψ u (liveFlow g s u Z)) u) ?_).trans ?_
      · exact (hmeas.comp (measurable_swap)).aemeasurable
      · refine lintegral_congr (fun u => ?_)
        unfold stoppedExpect
        refine lintegral_congr (fun Z => ?_)
        by_cases h : ENNReal.ofReal u < stopTime g s a ρ M A Z <;> simp [Set.indicator, h]

/-! ## TW. arithmetic of the time weight -/

theorem tw_mono {C C' M A T : ℝ} (hC : 0 ≤ C) (h : C ≤ C') (hM : 0 ≤ M) (hT : 0 ≤ T) :
    timeWeight C M A T ≤ timeWeight C' M A T := by
  unfold timeWeight
  have h1 : 0 ≤ 1 + T := by linarith
  have h2 : Real.exp (C * M * Real.exp (A * T)) ≤ Real.exp (C' * M * Real.exp (A * T)) :=
    Real.exp_le_exp.2 (by
      have := Real.exp_pos (A * T)
      nlinarith [mul_nonneg hM this.le])
  calc C * (1 + T) * Real.exp (C * M * Real.exp (A * T))
      ≤ C' * (1 + T) * Real.exp (C * M * Real.exp (A * T)) := by
        gcongr
    _ ≤ C' * (1 + T) * Real.exp (C' * M * Real.exp (A * T)) := by
        have : 0 ≤ C' * (1 + T) := mul_nonneg (le_trans hC h) h1
        gcongr

theorem tw_scale {k C M A T : ℝ} (hk : 1 ≤ k) (hC : 0 ≤ C) (hM : 0 ≤ M) (hT : 0 ≤ T) :
    k * timeWeight C M A T ≤ timeWeight (k * C) M A T := by
  unfold timeWeight
  have h1 : 0 ≤ 1 + T := by linarith
  have h2 : Real.exp (C * M * Real.exp (A * T)) ≤ Real.exp (k * C * M * Real.exp (A * T)) :=
    Real.exp_le_exp.2 (by
      have := Real.exp_pos (A * T)
      nlinarith [mul_nonneg (mul_nonneg hC hM) this.le])
  calc k * (C * (1 + T) * Real.exp (C * M * Real.exp (A * T)))
      = k * C * (1 + T) * Real.exp (C * M * Real.exp (A * T)) := by ring
    _ ≤ k * C * (1 + T) * Real.exp (k * C * M * Real.exp (A * T)) := by
        gcongr

theorem tw_ge {C M A T : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (hT : 0 ≤ T) :
    C ≤ timeWeight C M A T := by
  unfold timeWeight
  have h1 : 1 ≤ 1 + T := by linarith
  have h2 : 1 ≤ Real.exp (C * M * Real.exp (A * T)) :=
    Real.one_le_exp (by have := Real.exp_pos (A * T); positivity)
  calc C = C * 1 * 1 := by ring
    _ ≤ C * (1 + T) * Real.exp (C * M * Real.exp (A * T)) := by gcongr

theorem q_eq (N : ℕ) : q N = (N : ℝ)⁻¹ := rfl

theorem N2q3 (N : ℕ) (hN : 2 ≤ N) : (N : ℝ)^2 * (q N)^3 = (N : ℝ)⁻¹ := by
  have : (N : ℝ) ≠ 0 := by positivity
  rw [q_eq]; field_simp

theorem N4q5 (N : ℕ) (hN : 2 ≤ N) : (N : ℝ)^4 * (q N)^5 = (N : ℝ)⁻¹ := by
  have : (N : ℝ) ≠ 0 := by positivity
  rw [q_eq]; field_simp



/-! ## WK. exit through (iii) -/

/-- Measurability of the work density (needed by `exit_markov`): `particleAcceleration` is Borel
(`green g` measurable, `gradient` measurable by `measurable_fderiv`-type lemmas on the open set
`(singularSet g)ᶜ`, junk value `0` elsewhere), `relVec` Borel (`nearRepresentative` Borel), finite sums,
`Measurable.ite` on the measurable sets `pairDist ≤ 2q`.  40 lines [R: gradient of `green` off the
singular set; if `green g` is only `ContDiffOn`, use `measurable_deriv_with_param`-style lemma or
`Continuous.measurable` on the continuous extension]. -/
theorem workDensity_measurable (g : Geometry) (hg : ValidGeometry g) (s : Sign) (N : ℕ) :
    Measurable (workDensity g s (N := N)) := by
  sorry

/-- **STATEMENT DEFECT (quantifier order) of the frozen `lowEnergy_work`**: there `N₀` is chosen AFTER `ρ`
(`(ρ : Position g → ℝ) : ∃ N₀ ...`), so it may depend on `ρ`, whereas `lowEnergy_exit` needs `N₀` uniform in `ρ`.
The proof (below) gives `N₀` independent of `ρ` (it comes only from `relEnergy_deriv`, which has no `ρ`).
This is the uniform form; the frozen statement should be changed to `∃ N₀, ∀ ρ, ...` or the assembly
`lowEnergy_exit_of_plan` cannot be proved from it.
Split: `lw_entry` (deterministic lemma: from `InitGood`-distance `> 4q`, `r_ij(0) > 2q`; the last time `u₀ ≤ t`
with `r_ij(u₀) = 2q` and `r_ij ≤ 2q` on `[u₀,t]`, by continuity of `pairDist ∘ liveFlow`: `geometry_facts` 9,
`local_particle_flow`), `lw_energy` (`e ≥ -1/2` at `r = 2q`: `‖w‖²/4 - σ q/(2q) ≥ -1/2`; so `LowEnergy` at
`t` gives `e(t) - e(u₀) ≤ -1/2`), `lw_ftc` (`intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le` with
`relEnergy_deriv`; continuity of `e` on `[u₀,t]` from `liveLift`; `|½ w·F| ≤ ½ |w||F|`; `ofReal` and
`lintegral` vs the real integral: `ofReal_integral_le_lintegral`-type step, integrand continuous so integrable).
80 lines [R: right-derivative FTC and lintegral bookkeeping]. -/
theorem lowEnergy_work_unif (g : Geometry) (hg : ValidGeometry g) (s : Sign) (a : ℝ) :
    ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (M A T : ℝ) (Z : Config g N),
      Z ∈ exitEvent g s a ρ M A T N (fun _ Y => LowEnergy g s Y) →
        ∃ t : ℝ, 0 ≤ t ∧ t ≤ T ∧ stopTime g s a ρ M A Z = ENNReal.ofReal t ∧
          1 ≤ ∫⁻ u in Icc 0 t, workDensity g s (liveFlow g s u Z) := by
  sorry

theorem lowEnergy_exit_of_plan (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ T : ℝ, 0 ≤ T → ∀ ρ : Position g → ℝ,
      Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M : ℝ, 1 ≤ M →
        initialLaw g β ρ N (exitEvent g s a ρ M A T N (fun _ Y => LowEnergy g s Y)) ≤
          ENNReal.ofReal (timeWeight C M A T / N) := by
  obtain ⟨C₁, hC₁, N₁, hw⟩ := work_estimate g hg s β Cρ a hβ hCρ hrow A hA
  obtain ⟨N₂, hlw⟩ := lowEnergy_work_unif g hg s a
  refine ⟨C₁, hC₁, max N₁ N₂, fun T hT ρ heq N hN hN2 M hM => ?_⟩
  have h1 := exit_markov g hg s β Cρ a hCρ hβ hrow.1 hrow.2.1 ρ heq N hN2 M A T hA
    (fun _ => workDensity g s)
    ((workDensity_measurable g hg s N).comp measurable_snd)
    (exitEvent g s a ρ M A T N (fun _ Y => LowEnergy g s Y)) 1
    (fun Z hZ => by
      obtain ⟨t, h0, hT', hτ, hI⟩ := hlw ρ N (le_trans (le_max_right _ _) hN) hN2 M A T Z hZ
      exact ⟨t, h0, hT', hτ.ge, hI⟩)
  have h2 := hw T hT ρ heq N (le_trans (le_max_left _ _) hN) hN2 M hM
  rw [one_mul] at h1
  refine h1.trans (h2.trans (le_of_eq ?_))
  congr 1
  rw [mul_assoc, N2q3 N hN2, div_eq_mul_inv]

theorem closeReach_exit_of_plan (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ T : ℝ, 0 ≤ T → ∀ ρ : Position g → ℝ,
      Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M : ℝ, 1 ≤ M →
        initialLaw g β ρ N (exitEvent g s a ρ M A T N (fun _ Y => CloseReach g (configPos Y))) ≤
          ENNReal.ofReal (timeWeight C M A T / N) := by
  obtain ⟨C₁, hC₁, N₁, hb⟩ := crossing_estimate g hg s β Cρ a hβ hCρ hrow A hA
  refine ⟨2 * C₁, by positivity, max N₁ 2, fun T hT ρ heq N hN hN2 M hM => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hq0 : 0 < q N := by rw [q_eq]; positivity
  have hq1 : q N ≤ 1 := by
    rw [q_eq]; exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N))
  have hqq : (q N)^2 ≤ q N := by nlinarith
  have hsub : exitEvent g s a ρ M A T N (fun _ Y => CloseReach g (configPos Y)) ⊆
      closeEncounter g s a ρ M A T N ((q N)^2) := by
    intro Z ⟨hI, t, ht0, htT, hτ, hsv, i, j, hij, hd⟩
    have hpos := (stopTime_facts g hg s Cρ a hCρ hrow.1 hrow.2.1 ρ heq.density N hN2 A hA).2.1 M
      (by linarith) Z hI
    refine ⟨hpos, t, ht0, htT, hτ.symm.le, hsv, ?_⟩
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j, h, hd⟩
    · refine ⟨j, i, h, ?_⟩
      have := hd
      unfold pairDist at this ⊢
      have hs := (geometry_facts.2.2.2.2.2.2.2.2.2.2.1 g (configPos (liveFlow g s t Z) i).val
        (configPos (liveFlow g s t Z) j).val)
      rw [hs] at this
      exact this
  have h1 := hb T hT ρ heq N hN1 hN2 M hM ((q N)^2) (by positivity) hqq
  refine (measure_mono hsub).trans (h1.trans (ENNReal.ofReal_le_ofReal ?_))
  have hI : (N:ℝ)^2 * ((q N)^2)^2 + N * (q N)^2 ≤ 2 * (N:ℝ)⁻¹ := by
    have e1 : (N:ℝ)^2 * ((q N)^2)^2 = (N:ℝ)⁻¹ * (N:ℝ)⁻¹ := by
      rw [q_eq]; field_simp
    have e2 : (N:ℝ) * (q N)^2 = (N:ℝ)⁻¹ := by rw [q_eq]; field_simp
    have h3 : (N:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N))
    rw [e1, e2]; nlinarith [inv_pos.2 hNpos]
  have htw := tw_scale (k := 2) (C := C₁) (M := M) (A := A) (T := T) (by norm_num) hC₁.le (by linarith) hT
  have h0 : 0 ≤ timeWeight C₁ M A T := le_trans hC₁.le (tw_ge hC₁.le (by linarith) hT)
  calc timeWeight C₁ M A T * ((N:ℝ)^2 * ((q N)^2)^2 + N * (q N)^2)
      ≤ timeWeight C₁ M A T * (2 * (N:ℝ)⁻¹) := by gcongr
    _ = (2 * timeWeight C₁ M A T) / N := by rw [div_eq_mul_inv]; ring
    _ ≤ timeWeight (2 * C₁) M A T / N := by gcongr



/-! ## LS. assembly of the loss estimate -/

theorem measure_union6_le {α : Type*} [MeasurableSpace α] (μ : Measure α) (A B C D E F : Set α)
    {a b c d e f : ℝ≥0∞} (ha : μ A ≤ a) (hb : μ B ≤ b) (hc : μ C ≤ c) (hd : μ D ≤ d) (he : μ E ≤ e)
    (hf : μ F ≤ f) : μ (A ∪ B ∪ C ∪ D ∪ E ∪ F) ≤ a + b + c + d + e + f :=
  (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add ha hb)) hc)) hd)) he)) hf)


/-- `{τ_M ≤ T} ⊆ {¬InitGood} ∪ (five exits)` (stopTime_facts 5; the stop event is a 5-fold disjunction). -/
theorem stop_le_subset (g : Geometry) (hg : ValidGeometry g) (s : Sign) (Cρ a : ℝ) (hCρ : 0 < Cρ)
    (ha : 0 < a) (ha' : a < 1/16) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ)
    (N : ℕ) (hN : 2 ≤ N) (M A T : ℝ) (hA : 0 ≤ A) (hT : 0 ≤ T) :
    {Z | stopTime g s a ρ M A Z ≤ ENNReal.ofReal T} ⊆
      {Z | ¬ InitGood g a ρ M Z} ∪
      exitEvent g s a ρ M A T N (fun t Y => Kfun M A t ≤ |Lval g a ρ (configPos Y)|) ∪
      exitEvent g s a ρ M A T N (fun _ Y => 100 ≤ Rval g a (configPos Y)) ∪
      exitEvent g s a ρ M A T N (fun _ Y => TwoClosePairs g (configPos Y)) ∪
      exitEvent g s a ρ M A T N (fun _ Y => LowEnergy g s Y) ∪
      exitEvent g s a ρ M A T N (fun _ Y => CloseReach g (configPos Y)) := by
  intro Z hZ
  by_cases hI : InitGood g a ρ M Z
  · have hfin : stopTime g s a ρ M A Z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hZ
    obtain ⟨t, ht0, hτ, hsv, hse⟩ :=
      (stopTime_facts g hg s Cρ a hCρ ha ha' ρ hρ N hN A hA).2.2.2.2.2 M Z hI hfin
    have htT : t ≤ T := by
      have hZ' : stopTime g s a ρ M A Z ≤ ENNReal.ofReal T := hZ
      rw [hτ] at hZ'; exact (ENNReal.ofReal_le_ofReal_iff hT).1 hZ'
    have hex : ∀ c : ℝ → Config g N → Prop, c t (liveFlow g s t Z) →
        Z ∈ exitEvent g s a ρ M A T N c := fun c hc => ⟨hI, t, ht0, htT, hτ, hsv, hc⟩
    rcases hse with h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hex _ h)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (hex (fun _ Y => 100 ≤ Rval g a (configPos Y)) h))))
    · exact Or.inl (Or.inl (Or.inr (hex (fun _ Y => TwoClosePairs g (configPos Y)) h)))
    · exact Or.inl (Or.inr (hex (fun _ Y => LowEnergy g s Y) h))
    · exact Or.inr (hex (fun _ Y => CloseReach g (configPos Y)) h)
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hI))))

theorem loss_explicit_of_plan (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) :
    ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ A : ℝ, A₀ ≤ A → LongLossEstimate g s β Cρ a A := by
  obtain ⟨A₁, c₁, hA₁, hc₁, hL⟩ := L_exit g hg s β Cρ a hβ hCρ hrow
  refine ⟨max A₁ 1, le_max_of_le_right (by norm_num), fun A hA => ?_⟩
  have hA1 : A₁ ≤ A := le_trans (le_max_left _ _) hA
  have hA0 : 0 ≤ A := le_trans (by norm_num) (le_trans (le_max_right _ _) hA)
  obtain ⟨C₁, hC₁, N₁, hL1⟩ := hL A hA1
  obtain ⟨C₂, hC₂, N₂, hR⟩ := R_exit g hg s β Cρ a hβ hCρ hrow A hA0
  obtain ⟨C₃, hC₃, N₃, hP⟩ := twoPairs_exit g hg s β Cρ a hβ hCρ hrow A hA0
  obtain ⟨C₄, hC₄, N₄, hLo⟩ := lowEnergy_exit g hg s β Cρ a hβ hCρ hrow A hA0
  obtain ⟨C₅, hC₅, N₅, hCl⟩ := closeReach_exit g hg s β Cρ a hβ hCρ hrow A hA0
  obtain ⟨c₆, C₆, hc₆, hC₆, N₆, hI⟩ := initial_failure g hg β Cρ a hβ hCρ hrow
  set Cs := C₁ + C₂ + C₃ + C₄ + C₅ + C₆ with hCs
  have hCs0 : 0 < Cs := by positivity
  refine ⟨min c₁ c₆, 6 * Cs, lt_min hc₁ hc₆, by positivity,
    max (max (max N₁ N₂) (max N₃ N₄)) (max N₅ N₆), fun T hT ρ heq N hN hN2 M hM => ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hn1 : N₁ ≤ N := by omega
  have hn2 : N₂ ≤ N := by omega
  have hn3 : N₃ ≤ N := by omega
  have hn4 : N₄ ≤ N := by omega
  have hn5 : N₅ ≤ N := by omega
  have hn6 : N₆ ≤ N := by omega
  have hsub := stop_le_subset g hg s Cρ a hCρ hrow.1 hrow.2.1 ρ heq.density N hN2 M A T hA0 hT
  have b1 := hL1 T hT ρ heq N hn1 hN2 M hM
  have b2 := hR T hT ρ heq N hn2 hN2 M hM
  have b3 := hP T hT ρ heq N hn3 hN2 M hM
  have b4 := hLo T hT ρ heq N hn4 hN2 M hM
  have b5 := hCl T hT ρ heq N hn5 hN2 M hM
  have b6 := hI ρ heq.density N hn6 hN2 M hM
  rw [mul_assoc, N4q5 N hN2, ← div_eq_mul_inv] at b3
  have hM0 : 0 ≤ M := by linarith
  have w1 : 0 ≤ timeWeight C₁ M A T := le_trans hC₁.le (tw_ge hC₁.le hM0 hT)
  have w2 : 0 ≤ timeWeight C₂ M A T := le_trans hC₂.le (tw_ge hC₂.le hM0 hT)
  have w3 : 0 ≤ timeWeight C₃ M A T := le_trans hC₃.le (tw_ge hC₃.le hM0 hT)
  have w4 : 0 ≤ timeWeight C₄ M A T := le_trans hC₄.le (tw_ge hC₄.le hM0 hT)
  have w5 : 0 ≤ timeWeight C₅ M A T := le_trans hC₅.le (tw_ge hC₅.le hM0 hT)
  have w6 : 0 ≤ timeWeight C₆ M A T := le_trans hC₆.le (tw_ge hC₆.le hM0 hT)
  have hNinv : 0 ≤ (N:ℝ)⁻¹ := by positivity
  have x0 : 0 ≤ C₆ * Real.exp (-c₆ * M) + C₆ / N := by positivity
  have x1 : 0 ≤ C₁ * Real.exp (-c₁ * M) + timeWeight C₁ M A T / N := by positivity
  have x2 : 0 ≤ timeWeight C₂ M A T / N := by positivity
  have x3 : 0 ≤ timeWeight C₃ M A T / N := by positivity
  have x4 : 0 ≤ timeWeight C₄ M A T / N := by positivity
  have x5 : 0 ≤ timeWeight C₅ M A T / N := by positivity
  have hU : initialLaw g β ρ N ({Z | ¬ InitGood g a ρ M Z} ∪
      exitEvent g s a ρ M A T N (fun t Y => Kfun M A t ≤ |Lval g a ρ (configPos Y)|) ∪
      exitEvent g s a ρ M A T N (fun _ Y => 100 ≤ Rval g a (configPos Y)) ∪
      exitEvent g s a ρ M A T N (fun _ Y => TwoClosePairs g (configPos Y)) ∪
      exitEvent g s a ρ M A T N (fun _ Y => LowEnergy g s Y) ∪
      exitEvent g s a ρ M A T N (fun _ Y => CloseReach g (configPos Y))) ≤
      ENNReal.ofReal (C₆ * Real.exp (-c₆ * M) + C₆ / N) +
      ENNReal.ofReal (C₁ * Real.exp (-c₁ * M) + timeWeight C₁ M A T / N) +
      ENNReal.ofReal (timeWeight C₂ M A T / N) + ENNReal.ofReal (timeWeight C₃ M A T / N) +
      ENNReal.ofReal (timeWeight C₄ M A T / N) + ENNReal.ofReal (timeWeight C₅ M A T / N) := by
    exact measure_union6_le _ _ _ _ _ _ _ b6 b1 b2 b3 b4 b5
  refine (measure_mono hsub).trans (hU.trans ?_)
  rw [← ENNReal.ofReal_add x0 x1, ← ENNReal.ofReal_add (add_nonneg x0 x1) x2,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg x0 x1) x2) x3,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg x0 x1) x2) x3) x4,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg (add_nonneg x0 x1) x2) x3) x4) x5]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc1 : Real.exp (-c₁ * M) ≤ Real.exp (-(min c₁ c₆) * M) :=
    Real.exp_le_exp.2 (by nlinarith [min_le_left c₁ c₆])
  have hc6 : Real.exp (-c₆ * M) ≤ Real.exp (-(min c₁ c₆) * M) :=
    Real.exp_le_exp.2 (by nlinarith [min_le_right c₁ c₆])
  have hE := Real.exp_pos (-(min c₁ c₆) * M)
  have t1 : timeWeight C₁ M A T ≤ timeWeight Cs M A T := tw_mono hC₁.le (by linarith) hM0 hT
  have t2 : timeWeight C₂ M A T ≤ timeWeight Cs M A T := tw_mono hC₂.le (by linarith) hM0 hT
  have t3 : timeWeight C₃ M A T ≤ timeWeight Cs M A T := tw_mono hC₃.le (by linarith) hM0 hT
  have t4 : timeWeight C₄ M A T ≤ timeWeight Cs M A T := tw_mono hC₄.le (by linarith) hM0 hT
  have t5 : timeWeight C₅ M A T ≤ timeWeight Cs M A T := tw_mono hC₅.le (by linarith) hM0 hT
  have t6 : timeWeight C₆ M A T ≤ timeWeight Cs M A T := tw_mono hC₆.le (by linarith) hM0 hT
  have hsc := tw_scale (k := 6) (C := Cs) (M := M) (A := A) (T := T) (by norm_num) hCs0.le hM0 hT
  have c6 : C₆ ≤ timeWeight C₆ M A T := tw_ge hC₆.le hM0 hT
  have e1 : (C₆ * Real.exp (-c₆ * M) + C₆ / N) + (C₁ * Real.exp (-c₁ * M) + timeWeight C₁ M A T / N) +
      timeWeight C₂ M A T / N + timeWeight C₃ M A T / N + timeWeight C₄ M A T / N +
      timeWeight C₅ M A T / N =
      (C₆ * Real.exp (-c₆ * M) + C₁ * Real.exp (-c₁ * M)) +
      (timeWeight C₁ M A T + timeWeight C₂ M A T + timeWeight C₃ M A T + timeWeight C₄ M A T +
        timeWeight C₅ M A T + C₆) / N := by ring
  rw [e1]
  have f1 : C₆ * Real.exp (-c₆ * M) + C₁ * Real.exp (-c₁ * M) ≤ 6 * Cs * Real.exp (-(min c₁ c₆) * M) := by
    have : C₆ * Real.exp (-c₆ * M) ≤ C₆ * Real.exp (-(min c₁ c₆) * M) := by gcongr
    have : C₁ * Real.exp (-c₁ * M) ≤ C₁ * Real.exp (-(min c₁ c₆) * M) := by gcongr
    nlinarith
  have f2 : (timeWeight C₁ M A T + timeWeight C₂ M A T + timeWeight C₃ M A T + timeWeight C₄ M A T +
        timeWeight C₅ M A T + C₆) / N ≤ timeWeight (6 * Cs) M A T / N := by
    gcongr
    linarith
  linarith



/-! ## CH. a Chernoff lemma (PROVED) -/

/-- Chernoff/Markov for `exp(c|f|)`, used by `initial_failure` (L, D parts), `L_exit`. -/
theorem chernoff_abs {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ)
    (hf : AEMeasurable f μ) (c m : ℝ) (hc : 0 < c) :
    μ {x | m ≤ |f x|} ≤
      (∫⁻ x, ENNReal.ofReal (Real.exp (c * |f x|)) ∂μ) * ENNReal.ofReal (Real.exp (-(c * m))) := by
  have hF : AEMeasurable (fun x => ENNReal.ofReal (Real.exp (c * |f x|))) μ := by
    have h1 : AEMeasurable (fun x => c * |f x|) μ := (hf.norm).const_mul c |>.congr (by simp)
    exact (ENNReal.measurable_ofReal.comp Real.measurable_exp).comp_aemeasurable h1
  have hε := mul_meas_ge_le_lintegral₀ hF (ENNReal.ofReal (Real.exp (c * m)))
  have hsub : {x | m ≤ |f x|} ⊆ {x | ENNReal.ofReal (Real.exp (c * m)) ≤
      ENNReal.ofReal (Real.exp (c * |f x|))} := by
    intro x hx
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith [hx.out]))
  have h1 : ENNReal.ofReal (Real.exp (-(c * m))) * ENNReal.ofReal (Real.exp (c * m)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
  calc μ {x | m ≤ |f x|} ≤ μ {x | ENNReal.ofReal (Real.exp (c * m)) ≤
      ENNReal.ofReal (Real.exp (c * |f x|))} := measure_mono hsub
    _ = ENNReal.ofReal (Real.exp (-(c * m))) * (ENNReal.ofReal (Real.exp (c * m)) * μ {x | ENNReal.ofReal (Real.exp (c * m)) ≤
      ENNReal.ofReal (Real.exp (c * |f x|))}) := by rw [← mul_assoc, h1, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-(c * m))) * ∫⁻ x, ENNReal.ofReal (Real.exp (c * |f x|)) ∂μ := by gcongr
    _ = _ := mul_comm _ _

/-! ## SP. shared position-space lemmas -/

/-- Radial integral on a ball against `μ` (`ρ ≤ Cρ`): `∫_{d(x,y) ≤ b} d^{-p} dμ(y) ≤ C b^{3-p}`,
`0 ≤ p < 3`, `b ≤ 1/2`, any centre `x`, both geometries.  Trap: `ρ ≤ Cρ`, `Part A integral_rpow_norm_ball`
(`CoulombCutoff.integral_rpow_norm_ball`, Infra/Potential/LocalIntegrability.lean, copy: statement is on
`CoulombCutoff.Pos`, so transport by `Pos` equality) and `lintegral_withDensity_eq_lintegral_mul`;
torus: `ρ ≤ Cρ` on the cell, translation `y ↦ y - x` (`wrapVec`), the ball of radius `b ≤ 1/2` lies in the
cell after translation (`geometry_facts` 7, 8).  Used by `marked_bound`, `l2_bound`, `work_estimate`,
`crossing_estimate`, `twoPairs_exit`, `Ldot_jump`, `initial_failure`.  70 lines [R: torus unfolding]. -/
theorem ball_integral (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) (p : ℝ)
    (hp0 : 0 ≤ p) (hp3 : p < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ b : ℝ, 0 < b → b ≤ 1/2 →
      ∀ x : Position g,
        ∫⁻ y, Set.indicator {y : Position g | distance g x.val y.val ≤ b}
          (fun y => ENNReal.ofReal (distance g x.val y.val ^ (-p))) y ∂mu g ρ ≤
          ENNReal.ofReal (C * b ^ (3 - p)) := by
  sorry

/-- `S^p ≤ 1 + Σ_{i<j} 1_{r_ij<q} (q/r_ij)^p` for `p > 0` (deterministic; `Sfun` is the max of `1` and the
`q/r_ij`; at most the maximum is `> 1`).  15 lines. -/
theorem sfun_pow_le (g : Geometry) {N : ℕ} (X : Fin N → Position g) (hX : PosDistinct g X) (p : ℝ)
    (hp : 0 < p) :
    (Sfun g X)^p ≤ 1 + ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
      if pairDist g X i j < q N then (q N / pairDist g X i j)^p else 0 := by
  sorry

/-- A pair with a free endpoint (`k ≤ i` or `k ≤ j`): with both endpoints prescribed in addition to the `k`
marks, `RowEstimate (1)` with `k+2` marks bounds `∫ P` by `C_k`, then the free endpoint integrates the pair
singularity by `ball_integral` (`p ∈ [0, 3/2]` after `(q/r)^p = q^p r^{-p}`).  Result `≤ C_k q³` for
`p ≤ 1`.  Marks need not be distinct here (junk `q/0 = 0` is harmless since `h` is bounded).  60 lines. -/
theorem marked_pair (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 3/2) (k : ℕ) :
    ∃ Ck : ℝ, 0 < Ck ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → k ≤ N → ∀ x : Fin N → Position g, ∀ i j : Fin N, i < j →
        (k ≤ (i : ℕ) ∨ k ≤ (j : ℕ)) →
        ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X *
            (if pairDist g X i j < q N then (q N / pairDist g X i j)^p else 0)) ∂markedLaw g ρ k x ≤
          ENNReal.ofReal (Ck * (q N)^3) := by
  sorry

/-! ## TF. transfer (A4) -/

/-- Pointwise bound of the likelihood factor on `{t < τ_M}` (the heart of A4): with `Y = Z(t)`:
`InstRestr Y` (conditions (ii), (iii) not yet violated, `t < τ` and `stopTime` is an `sInf` over closed
conditions), `R(Y) ≤ 100`, `|L(Y)| < K(t)` (conditions (i)); `split_decomposition` at the positions of `Y`
(distinct since alive) and at the positions of `Z` (`InitGood`: `|B(Z)| ≤ M`), `s·β·(B(Y) - B(Z)) ≤
β K(t) + sβ(D + J)(Y) + βC + βM`.  30 lines. -/
theorem tf_pointwise (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 → ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ →
      ∀ N : ℕ, 2 ≤ N → ∀ M A : ℝ, 1 ≤ M → 0 ≤ A → ∀ t : ℝ, 0 ≤ t → ∀ Z : Config g N,
        ENNReal.ofReal t < stopTime g s a ρ M A Z →
          InstRestr g s (liveFlow g s t Z) ∧
          likelihoodFactor g s β ρ Z t ≤ C * Real.exp (β * (M + Kfun M A t)) *
            (Pfun g s β a ρ (configPos (liveFlow g s t Z)) *
              Real.exp (s.val * β * Jlive g (liveFlow g s t Z))) := by
  sorry

/-- A4 assembly: `stoppedExpect` is `∫_{G} Φ∘Z(t)` for the measurable `G = {t < τ}` (`stopTime_facts` 1, 4,
`lifetime_facts`), `G ⊆ survivalDomain`; `sublaw_density` turns it into
`∫_{Z(t)(G)} Φ · likelihoodFactor(inverseLive Y) d initialLaw` (`lintegral_map`, `lintegral_withDensity_eq_
lintegral_mul`), `inverseLive (liveFlow Z) = Z` (`flow_volume`), then `tf_pointwise` and
`setLIntegral_mono`; `Y` ranges over `InstRestr` states.  45 lines [R: image measurable set bookkeeping]. -/
theorem transfer_estimate_of_plan (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ)
    (htf : ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 → ∀ ρ : Position g → ℝ,
      Equilibrium g s β Cρ ρ → ∀ N : ℕ, 2 ≤ N → ∀ M A : ℝ, 1 ≤ M → 0 ≤ A → ∀ t : ℝ, 0 ≤ t →
      ∀ Z : Config g N, ENNReal.ofReal t < stopTime g s a ρ M A Z →
        InstRestr g s (liveFlow g s t Z) ∧
          likelihoodFactor g s β ρ Z t ≤ C * Real.exp (β * (M + Kfun M A t)) *
            (Pfun g s β a ρ (configPos (liveFlow g s t Z)) *
              Real.exp (s.val * β * Jlive g (liveFlow g s t Z)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 → ∀ ρ : Position g → ℝ,
      Equilibrium g s β Cρ ρ → ∀ N : ℕ, 2 ≤ N → ∀ M A : ℝ, 1 ≤ M → 0 ≤ A →
      ∀ t : ℝ, 0 ≤ t → ∀ Φ : Config g N → ℝ≥0∞, Measurable Φ →
        stoppedExpect g s β a ρ M A N t Φ ≤
          ENNReal.ofReal (C * Real.exp (β * (M + Kfun M A t))) *
            ∫⁻ Y, Set.indicator {Y | InstRestr g s Y}
              (fun Y => ENNReal.ofReal (Pfun g s β a ρ (configPos Y) *
                Real.exp (s.val * β * Jlive g Y)) * Φ Y) Y ∂initialLaw g β ρ N := by
  sorry

/-! ## VI. velocity integration (A5) -/

/-- On `¬TwoClosePairs` with distinct positions, `J = S - 1` (at most one pair is `< q`, since two pairs
`< q` would be two pairs `≤ 2q`).  15 lines. -/
theorem jval_eq_sfun_sub_one (g : Geometry) {N : ℕ} (X : Fin N → Position g) (hX : PosDistinct g X)
    (h2 : ¬ TwoClosePairs g X) : Jval g X = Sfun g X - 1 := by
  sorry

/-- The initial law is the product of the position law `μ^{⊗N}` and `N` iid Maxwellians: Fubini
(`measurePreserving_arrowProdEquivProdArrow`, `lintegral_prod`), `phaseLaw = mu.prod (volume.withDensity
maxwell)` (`withDensity_prod`-type lemma: `prod_withDensity`), equilibrium density factorises.
Maxwellian normalised by `integral_gaussian`-type formula.  40 lines. -/
theorem initialLaw_split (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (ρ : Position g → ℝ) (heq : Equilibrium g s β Cρ ρ) (N : ℕ) (hN : 2 ≤ N)
    (f : Config g N → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ Z, f Z ∂initialLaw g β ρ N =
      ∫⁻ X, ∫⁻ V, f (fun i => (X i, V i))
        ∂(Measure.pi fun _ : Fin N => volume.withDensity
          (fun v : Pos => ENNReal.ofReal (maxwell β v))) ∂(Measure.pi fun _ : Fin N => mu g ρ) := by
  sorry

/-- The Gaussian velocity integral on a state with at most one close pair (the `[R]` core of A5b).
For `X` with `PosDistinct`, `¬TwoClosePairs`, a field `d`, and `p ∈ {0,1}`:
`e^{sβ(S-1)} ∫ 1{all e_ij > -1} |d·V|^p dMaxwell^{⊗N}(V) ≤ C S^{(1+p)/2} |d|^p`.
Proof: if `S = 1`, drop the restriction and `E|d·V|^p = c_p |d|^p/β^{p/2}` (`d·V` Gaussian); if `S > 1`
there is a unique pair `(i₀,j₀)` with `q/r > 1`, rotate `(V_{i₀}, V_{j₀}) ↦ ((V_i+V_j)/√2, w = (V_i - V_j)/√2)`
(orthogonal change of two blocks, `measurePreserving` for the Gaussian product), the restriction is
`|w|²/2·... > sS - 1` in terms of `w`, and `E[|d·V| | w] ≤ C|d|(1+|w|)` because `w` is coupled to a single
direction; then `maxwell_integral` with `p`.  100 lines [R: Gaussian change of variables with explicit
index bookkeeping; split further into `vi_rotation` (measure-preserving map on `Pos × Pos`) and
`vi_conditional_bound`]. -/
theorem vi_velocity_integral (g : Geometry) (s : Sign) (β : ℝ) (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (X : Fin N → Position g), PosDistinct g X → ¬ TwoClosePairs g X →
      ∀ (d : Fin N → Pos) (p : ℕ), p ≤ 1 →
        ENNReal.ofReal (Real.exp (s.val * β * (Sfun g X - 1))) *
          ∫⁻ V, Set.indicator {V : Fin N → Pos | ∀ i j : Fin N, i ≠ j →
              -1 < relEnergy g s (fun k => (X k, V k)) i j}
            (fun V => ENNReal.ofReal (|∑ i, inner ℝ (d i) (V i)|^p)) V
          ∂(Measure.pi fun _ : Fin N => volume.withDensity
            (fun v : Pos => ENNReal.ofReal (maxwell β v))) ≤
        ENNReal.ofReal (C * (Sfun g X)^(((1:ℝ) + p) / 2) * (Real.sqrt (∑ i, ‖d i‖^2))^p) := by
  sorry

/-! ## WK. work of the other particles (A7) -/

/-- Green gradient bounds near and far (`green_bounds`): `|∇ green g x| ≤ C(1 + r^{-2})` away from the
singular set and `‖∇(green g + ... - 1/r)‖ ≤ C` for `r ≤ 2q < R` (torus: `green = 1/r + smooth` near `0`,
`TorusGreenSpec`; trap: `green = 1/r` exactly).  Exported from `green_bounds` and the infrastructure
`Infra/Torus/{Green,Bounds}`.  30 lines. -/
theorem rf_gradient_green (g : Geometry) (hg : ValidGeometry g) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ x : Pos, x ∉ singularSet g →
      ‖gradient (green g) x‖ ≤ C * (1 + distance g x 0 ^ (-2 : ℝ)) ∧
      (distance g x 0 ≤ R →
        ‖gradient (green g) x + (distance g x 0 ^ (-3 : ℝ)) • (match g with
            | .torus => nearRepresentative x | .trap _ => x)‖ ≤ C) := by
  sorry

/-- Pointwise bound of `A7c`: `stoppedExpect t (workDensity)` for each `t`: `≤ C e^{β(M+K(t))} N² q³`.
Sum over `i<j`; `workDensity ≤ Σ 1_{r_ij ≤ 2q} (|V_i-V_j|) C (1 + q Σ_l (r_il^{-2} + r_jl^{-2}))`
(`relForce_bound`, `|w| ≤ Σ_{k ≤ 3} |e_k·(V_i - V_j)|`); `velocity_integration` (2) with `d = ±e_k` at `i,j`,
`Y = 1_{r_ij ≤ 2q} (1 + q Σ_l r_il^{-2}...)`; the retained factor `S ≤ max(1, q/r_ij)` (only the pair `ij`
can be `< q`); then `Pfun` against the marks `X_i, X_j, X_l`: `RowEstimate (1)` `k=3`, `ball_integral`
(`p=2`, `∫ r_il^{-2} dμ ≤ C`) for `l`, and `marked_pair`-type radial integral
`∫_{r ≤ 2q} (1 + q/r) dx = O(q³)`.  Sum: `N²` pairs times `N` free `l` times `q`.  120 lines [R: the
cut into `we_pair` (one pair, one `l`) and `we_sum`]. -/
theorem work_pointwise (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M A : ℝ, 1 ≤ M → 0 ≤ A → ∀ t : ℝ, 0 ≤ t →
        stoppedExpect g s β a ρ M A N t (workDensity g s) ≤
          ENNReal.ofReal (C * Real.exp (β * (M + Kfun M A t)) * (N:ℝ)^2 * (q N)^3) := by
  sorry

/-- `work_estimate` from `work_pointwise`: integrate over `[0,T]`; `K(t) ≤ K(T)` (`A ≥ 0`);
`β(M + 2 M e^{AT}) ≤ 3β M e^{AT}`; `C' = max(C, 3β)`.  25 lines. -/
theorem work_estimate_of_plan (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ T : ℝ, 0 ≤ T → ∀ ρ : Position g → ℝ,
      Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M : ℝ, 1 ≤ M →
        ∫⁻ t in Icc 0 T, stoppedExpect g s β a ρ M A N t (workDensity g s) ≤
          ENNReal.ofReal (timeWeight C M A T * (N:ℝ)^2 * (q N)^3) := by
  sorry

/-! ## FX. crossings and two pairs (A8, A9) -/

/-- Speed of the pairs inside the annulus `b ≤ r ≤ 2b`. -/
noncomputable def annulusSpeed (g : Geometry) {N : ℕ} (b : ℝ) (Y : Config g N) : ℝ≥0∞ :=
  ∑ i, ∑ j ∈ Finset.Ioi i,
    if b ≤ pairDist g (configPos Y) i j ∧ pairDist g (configPos Y) i j ≤ 2 * b then
      ENNReal.ofReal ‖(Y i).2 - (Y j).2‖ else 0

/-- Speed sum over the two close pairs (both within `3q`) of `A9`. -/
noncomputable def twoPairSpeed (g : Geometry) {N : ℕ} (Y : Config g N) : ℝ≥0∞ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, ∑ k, ∑ l ∈ Finset.Ioi k,
    if (i ≠ k ∨ j ≠ l) ∧ pairDist g (configPos Y) i j ≤ 3 * q N ∧
        pairDist g (configPos Y) k l ≤ 3 * q N then
      ENNReal.ofReal (‖(Y i).2 - (Y j).2‖ + ‖(Y k).2 - (Y l).2‖) else 0

/-- `∑ ‖V_i‖` on `{R > 50}` (for `R_exit`). -/
noncomputable def speedOnBigR (g : Geometry) (a : ℝ) (ρ : Position g → ℝ) {N : ℕ}
    (Y : Config g N) : ℝ≥0∞ :=
  if 50 < Rval g a (configPos Y) then ∑ i, ENNReal.ofReal ‖(Y i).2‖ else 0

/-- Deterministic crossing (A8a): a pair starting at distance `> 4q ≥ 4b` and reaching `b` at a time
`t ≤ T ∧ τ` spends relative path length `≥ b` in `{b ≤ r ≤ 2b}` (`|ṙ| ≤ |w|`, continuity of `u ↦ pairDist`,
last exit time of `r = 2b` before the first hit of `b`).  `geometry_facts` 9, 10; `liveLift` is `C¹`
(`lifetime_facts`).  60 lines [R: absolutely continuous distance along the path]. -/
theorem crossing_det (g : Geometry) (hg : ValidGeometry g) (s : Sign) (a : ℝ) (ρ : Position g → ℝ)
    (N : ℕ) (hN : 2 ≤ N) (M A T b : ℝ) (hb : 0 < b) (hbq : b ≤ q N) :
    ∀ Z ∈ closeEncounter g s a ρ M A T N b, ∃ t : ℝ, 0 ≤ t ∧ t ≤ T ∧
      ENNReal.ofReal t ≤ stopTime g s a ρ M A Z ∧
      ENNReal.ofReal b ≤ ∫⁻ u in Icc 0 t, annulusSpeed g b (liveFlow g s u Z) := by
  sorry

/-- Spatial part of A8a: `E_{M,t}` of the annulus speed `≤ C e^{β(M+K)} (N² b³ + N b²)`.
`|w_ij| ≤ Σ_{k≤3} |d_k·V|`, `d_k = e_k` at `i`, `-e_k` at `j`, `|d|=√2` (`velocity_integration` (2)),
`S ≤ max(1,q/r_ij)` on the annulus (`b ≤ q`), `marked_pair` with `k = 0` after retaining the pair
indicator and `Pfun` for the other `N-2` particles (`RowEstimate (1)`, marks `X_i, X_j`):
`∫ 1_{b ≤ r ≤ 2b}(1 + q/r) ≤ C (b³ + q b²)`, `N² q = N`.  70 lines. -/
theorem annulus_pointwise (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M A : ℝ, 1 ≤ M → 0 ≤ A → ∀ t : ℝ, 0 ≤ t →
      ∀ b : ℝ, 0 < b → b ≤ q N →
        stoppedExpect g s β a ρ M A N t (annulusSpeed g b) ≤
          ENNReal.ofReal (C * Real.exp (β * (M + Kfun M A t)) * ((N:ℝ)^2 * b^3 + N * b^2)) := by
  sorry

/-- `crossing_estimate` from `crossing_det`, `annulus_pointwise`, `exit_markov` (`c = b`, `ψ_u = annulusSpeed`,
`E = closeEncounter`): `b · Q(E) ≤ T C e^{...} (N² b³ + N b²)`, divide by `b`.  40 lines. -/
theorem crossing_estimate_of_plan (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ T : ℝ, 0 ≤ T → ∀ ρ : Position g → ℝ,
      Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M : ℝ, 1 ≤ M →
      ∀ b : ℝ, 0 < b → b ≤ q N →
        initialLaw g β ρ N (closeEncounter g s a ρ M A T N b) ≤
          ENNReal.ofReal (timeWeight C M A T * ((N:ℝ)^2 * b^2 + N * b)) := by
  sorry

/-- Deterministic part of A9: at the exit through `TwoClosePairs`, for two distinct pairs the larger of the two
distances goes from `3q` (last time it equals `3q` before `τ`; it is `> 4q` at `0`) to `≤ 2q`, hence
`∫ (|w_ij| + |w_kl|) 1_{both ≤ 3q} ≥ q` (`|ṙ| ≤ |w|`).  50 lines [R]. -/
theorem twoPairs_det (g : Geometry) (hg : ValidGeometry g) (s : Sign) (a : ℝ) (ρ : Position g → ℝ)
    (N : ℕ) (hN : 2 ≤ N) (M A T : ℝ) :
    ∀ Z ∈ exitEvent g s a ρ M A T N (fun _ Y => TwoClosePairs g (configPos Y)), ∃ t : ℝ, 0 ≤ t ∧ t ≤ T ∧
      ENNReal.ofReal t ≤ stopTime g s a ρ M A Z ∧
      ENNReal.ofReal (q N) ≤ ∫⁻ u in Icc 0 t, twoPairSpeed g (liveFlow g s u Z) := by
  sorry

/-- Spatial part of A9: `E_{M,t}` of `twoPairSpeed` is `≤ C e^{β(M+K)} N⁴ q⁶`: `velocity_integration` (2)
for each of `≤ N⁴` pairs of pairs, `S ≤ max(q/r_ij, q/r_kl, 1)`, then (1+q/r_ij)(1+q/r_kl) against four (or
three, if the pairs share an endpoint) endpoints with `RowEstimate (1)` `k = 4` and `ball_integral`
twice: `O(q⁶)`.  100 lines [R]. -/
theorem twoPairs_pointwise (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M A : ℝ, 1 ≤ M → 0 ≤ A → ∀ t : ℝ, 0 ≤ t →
        stoppedExpect g s β a ρ M A N t (twoPairSpeed g) ≤
          ENNReal.ofReal (C * Real.exp (β * (M + Kfun M A t)) * (N:ℝ)^4 * (q N)^6) := by
  sorry

/-! ## LE. the smooth energy `L` (A10) -/

/-- `∇ smoothRowPotential = ∫ ∇ smoothGreen(x - y) dμ(y)`: differentiation under the integral
(`hasFDerivAt_integral_of_dominated_of_fderiv_le`, bounded `C^∞` kernel from `green_split`, `μ` finite).
30 lines. -/
theorem smoothRowPotential_gradient (g : Geometry) (hg : ValidGeometry g) (Cρ a : ℝ) (hCρ : 0 < Cρ)
    (ha : 0 < a) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) (x : Pos) :
    HasGradientAt (smoothRowPotential g a ρ)
      (∫ y, gradient (smoothGreen g a) (x - y.val) ∂mu g ρ) x := by
  sorry

/-- `Lval` of the live lift: `LvalLift g a ρ (liveLift g s t Z) = Lval g a ρ (configPos (liveFlow g s t Z))`
(`wrap`/`project`; periodicity of `smoothGreen`).  10 lines. -/
theorem lvalLift_liveFlow (g : Geometry) (s : Sign) (a : ℝ) (ρ : Position g → ℝ) {N : ℕ}
    (Z : Config g N) (t : ℝ) :
    LvalLift g a ρ (liveLift g s t Z) = Lval g a ρ (configPos (liveFlow g s t Z)) := by
  sorry

/-- The `L_derivative` assembly: `Lval` is a finite sum of `C¹` functions of the lifted positions
(`centered` expanded; evenness of `smoothGreen` for the pair `(j,i)`, `j<i`), chain rule with
`local_particle_flow`/`lifetime_facts` (`TrajectoryOn` gives `HasDerivWithinAt` of the positions with
derivative the velocities).  60 lines (frozen statement `L_derivative`). -/
theorem Ldot_formula (g : Geometry) (hg : ValidGeometry g) (Cρ a : ℝ) (hCρ : 0 < Cρ) (ha : 0 < a)
    (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) {N : ℕ} (X : LiftConfig N) (V : Fin N → Pos) :
    HasFDerivAt (fun Y : Fin N → Pos => LvalLift g a ρ (fun i => (Y i, (0:Pos))))
      (∑ i, (innerSL ℝ (dLvec g a ρ (fun k => wrap g (X k).1) i)).comp
        (ContinuousLinearMap.proj i)) (fun i => (X i).1) := by
  sorry

/-- Row Hoeffding/Bernstein (L_gradient_moments (1)): for fixed `x`, the vectors
`Y_j = q(∇ smoothGreen(x - X_j) - ∇U_s(x))` are iid centred (by `smoothRowPotential_gradient`) and bounded by
`2 C_a q`; `CoulombCutoff.bernstein_signed_vector` gives `P(‖d‖ ≥ √3(√(2σ² t) + (2/3) b t)) ≤ 6 e^{-t}` with
`σ² ≤ C/N`, `b = 2C_a/N`; integrate the tail: `E exp(c N ‖d‖²) ≤ C` for `c` small (layer-cake
`lintegral_comp_eq_lintegral_meas_lt_mul`, using `‖d‖ ≤ 2C_a` for `t ≥ N`).  80 lines [R]. -/
theorem lg_row (g : Geometry) (hg : ValidGeometry g) (Cρ a : ℝ) (hCρ : 0 < Cρ) (ha : 0 < a) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ i : Fin N,
        ∫⁻ X, ENNReal.ofReal (Real.exp (c * N * ‖dLvec g a ρ X i‖^2))
          ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤ ENNReal.ofReal C := by
  sorry

/-- Jensen over rows: `exp(c Σ_i ‖d_i‖²) = exp(avg_i (c N ‖d_i‖²)) ≤ avg_i exp(c N ‖d_i‖²)`
(`convexOn_exp.map_sum_le` with weights `1/N`), then `lg_row`.  15 lines. -/
theorem lg_jensen (g : Geometry) (a : ℝ) (ρ : Position g → ℝ) (N : ℕ) (hN : 2 ≤ N) (c : ℝ)
    (hc : 0 ≤ c) :
    ∫⁻ X, ENNReal.ofReal (Real.exp (c * ∑ i, ‖dLvec g a ρ X i‖^2)) ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤
      (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, ∫⁻ X, ENNReal.ofReal (Real.exp (c * N * ‖dLvec g a ρ X i‖^2))
          ∂(Measure.pi fun _ : Fin N => mu g ρ) := by
  sorry

/-- Gaussian mgf of the velocity linear form: for fixed `d`, `∫ exp(θ Σ d_i·V_i) dMaxwell^{⊗N} =
exp(θ² Σ‖d_i‖² /(2β))` (`integral_exp_mul_gaussian`-type: Mathlib `ProbabilityTheory.mgf_gaussianReal`
after identifying `maxwell β` with `gaussianReal 0 (1/β)` coordinatewise, `iIndepFun` mgf product
`iIndepFun.mgf_sum`).  Then `exp(c|x|) ≤ exp(cx) + exp(-cx)` gives `lg_moments` (3).  50 lines [R]. -/
theorem gauss_mgf_vel (β : ℝ) (hβ : 0 < β) {N : ℕ} (d : Fin N → Pos) (θ : ℝ) :
    ∫⁻ V, ENNReal.ofReal (Real.exp (θ * ∑ i, inner ℝ (d i) (V i)))
      ∂(Measure.pi fun _ : Fin N => volume.withDensity (fun v : Pos => ENNReal.ofReal (maxwell β v))) =
      ENNReal.ofReal (Real.exp (θ^2 * (∑ i, ‖d i‖^2) / (2 * β))) := by
  sorry

/-- (4) of `L_gradient_moments`: with two prescribed marks, `E‖d_i‖² ≤ C/N` for free `i` (centred sum of
`N-2` iid terms of size `C q` plus two prescribed terms of size `C q`; variance via independence
`lintegral_pi`/`integral_finset_sum` and orthogonality of centred independent summands), and for the two marked
`i` the same; sum `≤ N · C/N`.  60 lines. -/
theorem lg_marked (g : Geometry) (hg : ValidGeometry g) (Cρ a : ℝ) (hCρ : 0 < Cρ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ x : Fin N → Position g,
        ∫⁻ X, ENNReal.ofReal (∑ i, ‖dLvec g a ρ X i‖^2) ∂markedLaw g ρ 2 x ≤ ENNReal.ofReal C := by
  sorry

/-- Real-variable core of `L_exit_variation`: if `ℓ : ℝ → ℝ` has continuous right derivative `ℓ'` on `[0,t]`,
`|ℓ 0| ≤ M`, `|ℓ t| ≥ 2 M e^{A t}`, `A ≥ 0`, `M ≥ 0`, then
`M ≤ ∫_0^t |ℓ'| 1_{|ℓ'| > A 2 M e^{Au}} du` (as `ofReal`/`lintegral`).  Proof:
`|ℓ t| - |ℓ 0| ≤ ∫|ℓ'|` (`intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le`), `|x| ≤ A K + 1_{AK<|x|}|x|`,
`∫_0^t A·2Me^{Au} du = 2M(e^{At}-1)`.  45 lines [R: right-derivative FTC, ENNReal bookkeeping]. -/
theorem lev_real (ℓ ℓ' : ℝ → ℝ) (t M A : ℝ) (ht : 0 ≤ t) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hc : ContinuousOn ℓ (Icc 0 t))
    (hd : ∀ u ∈ Ico 0 t, HasDerivWithinAt ℓ (ℓ' u) (Ici u) u) (hc' : ContinuousOn ℓ' (Icc 0 t))
    (h0 : |ℓ 0| ≤ M) (ht' : 2 * M * Real.exp (A * t) ≤ |ℓ t|) :
    ENNReal.ofReal M ≤ ∫⁻ u in Icc 0 t, Set.indicator {u | A * (2 * M * Real.exp (A * u)) < |ℓ' u|}
      (fun u => ENNReal.ofReal |ℓ' u|) u := by
  sorry

/- `L_exit_variation` from `lev_real` with `ℓ u = Lval(configPos(liveFlow u Z))`
(`lvalLift_liveFlow`, `L_derivative`; continuity of `u ↦ Ldot(liveFlow u Z)`: positions `C¹`, velocities
`C¹`, `gradient smoothGreen` continuous).  Continuity of `ℓ'` is the only extra fact.  25 lines. -/

/-- `Ldot_tail_noJump` core: Cauchy-Schwarz `E_Q[P |L̇| 1_{|L̇|>x}] ≤ ‖P‖_{L²(positions)}`-type bound through the
Gaussian tail of `lg_moments` (3):
`∫ P |L̇| 1_{|L̇|>x} dQ ≤ (∫ P²)^{1/2} (∫ |L̇|² 1_{|L̇|>x})^{1/2} ≤ C e^{-c x/2}`
(`ENNReal.lintegral_mul_le_Lp_mul_Lq` with `p = q = 2`, `|y|² 1_{|y|>x} ≤ (2/c)² e^{c|y|}... `).
`RowEstimate (1)` with `k = 0`, `λ = 2 s β` for `∫ P²`.  35 lines. -/
theorem ltn_cauchy_schwarz (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ x : ℝ, 0 ≤ x →
        ∫⁻ Y, Set.indicator {Y : Config g N | x < |Ldot g a ρ Y|}
          (fun Y => ENNReal.ofReal (Pfun g s β a ρ (configPos Y) * |Ldot g a ρ Y|)) Y
          ∂initialLaw g β ρ N ≤ ENNReal.ofReal (C * Real.exp (-c * x)) := by
  sorry

/-- `Ldot_jump` core: after `velocity_integration` (2) with `d = dLvec`, `Y = 1_{r_ij<q} q/r_ij`-weight:
`Σ_{i<j} E_Q[P |d| 1_{r_ij<q} (q/r_ij)]`; Cauchy-Schwarz with marks `X_i, X_j` (`markedLaw` `k=2`):
`E[P² ...]^{1/2} E[|d|²|X_i,X_j]^{1/2}` via `lg_marked`, `RowEstimate (1)` `k = 2`; pair integral by
`ball_integral` (`p=1`): `N² q³ = 1/N`.  60 lines [R]. -/
theorem ldot_jump_core (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
          ∫⁻ X, Set.indicator {X : Fin N → Position g | pairDist g X i j < q N}
            (fun X => ENNReal.ofReal (Pfun g s β a ρ X * (q N / pairDist g X i j) *
              Real.sqrt (∑ l, ‖dLvec g a ρ X l‖^2)))
            X ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤ ENNReal.ofReal (C / N) := by
  sorry

/-! ## LS. `R` and the initial failure -/

/-- Lipschitz bound of the row maximum in positions: `|R(X) - R(Y)| ≤ C N² Σ_i d(X_i, Y_i)` for `N ≥ N₀(a)`:
`split_kernel` (Lipschitz constant `C N²` of `hKernel`, independent of `a`), `|rowSum_i X - rowSum_i Y| ≤
C N² (d(X_i,Y_i) + q Σ_j d(X_j,Y_j))`, `max` is 1-Lipschitz in `sup` norm (`abs_iSup_sub_iSup_le`-type
lemma), `distance` is 1-Lipschitz by `geometry_facts` 10, 11.  40 lines. -/
theorem R_lipschitz_positions (g : Geometry) (hg : ValidGeometry g) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ X Y : Fin N → Position g,
        |Rval g a X - Rval g a Y| ≤ C * (N:ℝ)^2 * ∑ i, distance g (X i).val (Y i).val := by
  sorry

/-- Path length: `d((liveFlow t₂ Z)_i, (liveFlow t₁ Z)_i) ≤ ∫_{t₁}^{t₂} ‖V_i(u)‖ du` (positions of the live
lift are `C¹` with derivative the velocity; `dist_le_of_solutions_Icc`-type bound or
`norm_image_sub_le_of_norm_deriv_right_le_segment`; `distance g (wrap x) (wrap y) = distance g x y`,
`geometry_facts` 12).  35 lines. -/
theorem path_length (g : Geometry) (hg : ValidGeometry g) (s : Sign) {N : ℕ} (hN : 2 ≤ N) (Z : Config g N)
    (t₁ t₂ : ℝ) (h1 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (hs : survives g s t₂ Z) (i : Fin N) :
    distance g ((liveFlow g s t₂ Z i).1).val ((liveFlow g s t₁ Z i).1).val ≤
      ∫ u in Icc t₁ t₂, ‖(liveFlow g s u Z i).2‖ := by
  sorry

/-- Deterministic part of `R_exit`: `R(0) ≤ 50`, `R(τ) ≥ 100`: with `t₀` the last time `R = 50` before `τ`
(continuity of `u ↦ R(Z(u))`, `Rval` continuous by `stopTime_facts` argument), `R > 50` on `(t₀, τ]` and
`50 ≤ C N² ∫_{t₀}^{τ} Σ‖V_i‖` (`R_lipschitz_flow`), so `50/(C N²) ≤ ∫_0^τ 1_{R>50} Σ‖V_i‖`.  40 lines. -/
theorem R_exit_det (g : Geometry) (hg : ValidGeometry g) (s : Sign) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (ρ : Position g → ℝ) (M A T : ℝ), ∀ Z ∈ exitEvent g s a ρ M A T N
          (fun _ Y => 100 ≤ Rval g a (configPos Y)),
        ∃ t : ℝ, 0 ≤ t ∧ t ≤ T ∧ ENNReal.ofReal t ≤ stopTime g s a ρ M A Z ∧
          ENNReal.ofReal (50 / (C * (N:ℝ)^2)) ≤ ∫⁻ u in Icc 0 t, speedOnBigR g a ρ (liveFlow g s u Z) := by
  sorry

/-- Spatial part of `R_exit`: `E_{M,t}(1_{R>50} Σ‖V_i‖) ≤ C e^{β(M+K)} N^{-14}`:
`‖V_i‖ ≤ Σ_k |e_k·V_i|`, `velocity_integration` (2) with `d = e_k` at `i` (`3N` terms, `|d| = 1`),
Cauchy-Schwarz `∫ P S 1_{R>50} ≤ (∫ (PS)²)^{1/2} μ^{⊗N}(R>50)^{1/2}` with `l2_bound` and `RowEstimate (2)`:
`N · C · N^{-15}`.  35 lines. -/
theorem R_exit_pointwise (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M A : ℝ, 1 ≤ M → 0 ≤ A → ∀ t : ℝ, 0 ≤ t →
        stoppedExpect g s β a ρ M A N t (speedOnBigR g a ρ) ≤
          ENNReal.ofReal (C * Real.exp (β * (M + Kfun M A t)) * (N:ℝ)^(-14 : ℝ)) := by
  sorry

/-- Deterministic cover of the initial failure: `¬InitGood ⊆ E_dist ∪ E_L ∪ E_R ∪ E_B` where
`E_dist = {∃ i≠j, d_ij ≤ 4q}`, `E_L = {|L| > M}`, `E_R = {R > 50}`, and on the complement
`J = 0` (all `d > 4q ≥ q`), so `split_decomposition` gives `|B| ≤ |L| + |D| + C₁` and
`|B| > M` forces `|L| > (M-C₁)/2` or `|D| > (M-C₁)/2` (for `M ≤ 2 C₁` the bound `C e^{-cM} ≥ 1` is trivial
after `chernoff_abs`; `RowEstimate (1)` `k = 0` has the restriction `R ≤ 100`, implied by `R ≤ 50`).  25 lines. -/
theorem if_cover (g : Geometry) (hg : ValidGeometry g) (Cρ a : ℝ) (hCρ : 0 < Cρ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (ρ : Position g → ℝ), probabilityDensity g Cρ ρ → ∀ N : ℕ, 2 ≤ N →
      ∀ M : ℝ, 0 < a → a < 1/16 →
        {Z : Config g N | ¬ InitGood g a ρ M Z} ⊆
          {Z | ∃ i j : Fin N, i ≠ j ∧ pairDist g (configPos Z) i j ≤ 4 * q N} ∪
          {Z | M < |Lval g a ρ (configPos Z)|} ∪ {Z | 50 < Rval g a (configPos Z)} ∪
          {Z | (M - C₁) / 2 < |Lval g a ρ (configPos Z)|} ∪
          {Z | Rval g a (configPos Z) ≤ 50 ∧ (M - C₁) / 2 < |Dval g a ρ (configPos Z)|} := by
  sorry

/-- Probability of a close pair at start: `Σ_{i<j} P(d_ij ≤ 4q) ≤ N² C (4q)³ = C/N` (`ball_integral`,
`p = 0`, `Measure.pi` marginal of two coordinates: `measurePreserving_eval`-type lemma, or
`lintegral_pi`-style Fubini on `Fin N`).  25 lines. -/
theorem if_close_pair (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ N : ℕ, 2 ≤ N →
      (Measure.pi fun _ : Fin N => mu g ρ)
        {X | ∃ i j : Fin N, i ≠ j ∧ pairDist g X i j ≤ 4 * q N} ≤ ENNReal.ofReal (C / N) := by
  sorry



/-! ## RW. `row_estimate` (A2) -/

/-- Part (1) of `RowEstimate`, verbatim. -/
def Row1 (g : Geometry) (β Cρ a : ℝ) : Prop :=
  ∀ k : ℕ, ∃ Ck : ℝ, 0 < Ck ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ,
      probabilityDensity g Cρ ρ → ∀ N : ℕ, N₀ ≤ N → k ≤ N →
      ∀ x : Fin N → Position g, ∀ lam : ℝ, |lam| ≤ 8 * β →
        ∫⁻ X, (if Rval g a X ≤ 100 then ENNReal.ofReal (Real.exp (lam * Dval g a ρ X)) else 0)
          ∂markedLaw g ρ k x ≤ ENNReal.ofReal Ck

/-- Part (2). -/
def Row2 (g : Geometry) (Cρ a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        (Measure.pi fun _ : Fin N => mu g ρ) {X | 50 < Rval g a X} ≤
          ENNReal.ofReal (C * (N:ℝ)^(-30 : ℝ))

/-- Part (3). -/
def Row3 (g : Geometry) (Cρ a : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        ∫⁻ X, ENNReal.ofReal (Real.exp (c * |Lval g a ρ X|)) ∂(Measure.pi fun _ : Fin N => mu g ρ)
          ≤ ENNReal.ofReal C

theorem rowEstimate_iff (g : Geometry) (β Cρ a : ℝ) :
    RowEstimate g β Cρ a ↔ 0 < a ∧ a < 1/16 ∧ Row1 g β Cρ a ∧ Row2 g Cρ a ∧ Row3 g Cρ a := Iff.rfl

/-- RW1.  Deleting the first `k` positions changes `D` by at most `C₀ k` on `{R ≤ 100}`: the marks part
`q Σ_{i<k} Σ_{j>i} h°(X_i, X_j)` has, for each mark `i`, `q Σ_j h(X_i, X_j) ≤ R ≤ 100`, `q N h_μ ≤ b`,
`h ≥ 0`, so `|row_i| ≤ 100 + 2b + b`; `b ≤ C a² ≤ 1`.  Uses `fm_bkernel_tail` (Partition) and `hKernel_data`.
For `N ≥ N₀(a)`.  50 lines. 
Correction (chief, 2026-12-24, found by haikuC68): `b ≤ C a²` with `C` depending on `Cρ`, so `b ≤ 1` only for `a ≤ a₁(g, Cρ)`; false for every fixed `a < 1/16` and `Cρ` large. -/
theorem row1_marks_bound (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ)
    :
    ∃ a₁ : ℝ, 0 < a₁ ∧ a₁ < 1/16 ∧ ∀ a : ℝ, 0 < a → a ≤ a₁ → ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (k : ℕ) (X : Fin N → Position g), Rval g a X ≤ 100 →
        |q N * ∑ i : Fin N, if (i : ℕ) < k then ∑ j ∈ Finset.Ioi i,
            centered (mu g ρ) (fun x y : Position g => hKernel g a N (x.val - y.val)) (X i) (X j)
          else 0| ≤ 110 * k := by
  sorry

/-- RW2.  On `{R ≤ 100}` and for `|λ| ≤ 8β` the restriction `z_m(X_m) ≤ Λ := 1 + 1616 β` of the tail array holds:
`z_m(X_m) = 2λ q Σ_{i<m} h°(X_i, X_m) ≤ 2|λ| (q Σ_i h(X_i, X_m) + b) ≤ 16 β (100 + b)`.  (`restrictedEvent`.)
30 lines. 
Correction (chief, 2026-12-24, found by haikuC68): `b ≤ C a²` with `C` depending on `Cρ`, so `b ≤ 1` only for `a ≤ a₁(g, Cρ)`; false for every fixed `a < 1/16` and `Cρ` large. -/
theorem row1_restriction_void (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ)
    (β : ℝ) (hβ : 0 < β) :
    ∃ a₁ : ℝ, 0 < a₁ ∧ a₁ < 1/16 ∧ ∀ a : ℝ, 0 < a → a ≤ a₁ → ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (k : ℕ) (hk : k ≤ N) (X : Fin N → Position g), Rval g a X ≤ 100 → ∀ lam : ℝ, |lam| ≤ 8 * β →
        (fun i : Fin (N - k) => X ⟨k + i.1, by have := i.2; omega⟩) ∈
          restrictedEvent (mu g ρ) (fun x y : Position g => hKernel g a N (x.val - y.val)) N lam
            (1 + 1616 * β) (N - k) := by
  sorry

/-- RW3.  Part (1) for all small `a`: `a ≤ a₁` with `8β C a² ≤ c_Λ` (`one_sided_exponential`, `Λ = 1 + 1616β`,
`hKernel_data` for `b ≤ C a²`, `v ≤ C a`), `lintegral` split into the marks factor `exp(8β·110k)` and the tail
(`fm_tail_law`, `row1_marks_bound`, `row1_restriction_void`).  The measure of `{R ≤ 100}` is only used through
the integrand.  `Ck = exp(880 β k + C₃ 64 β² C a)`.  80 lines. -/
theorem row1_small_a (g : Geometry) (hg : ValidGeometry g) (β Cρ : ℝ) (hβ : 0 < β) (hCρ : 0 < Cρ) :
    ∃ a₁ : ℝ, 0 < a₁ ∧ a₁ < 1/16 ∧ ∀ a : ℝ, 0 < a → a ≤ a₁ → Row1 g β Cρ a := by
  sorry

/-- RW4.  The moment of the row sum: for `X_i` fixed, `Y_j = q h(X_i - X_j)` are independent in `[0,1]`,
`Σ E Y_j ≤ b ≤ C a²`, `Σ E Y_j² ≤ C a / N` (`hKernel_data`, `q N h ≤ 1`), and `N^Y ≤ 1 + Y log N + N Y²` on `[0,1]`
(convexity of `u ↦ (e^u - 1 - u)/u²`), whence `E N^{Σ_j Y_j} ≤ exp(C a² log N + C a) ≤ C N` for `a ≤ 1/16`.
(`Measure.pi` product of independent factors: `lintegral_prod` / `Measure.pi` over `Fin (N-1)` after fixing coordinate `i`;
`markedLaw g ρ 1 x` is the right measure.)  80 lines [R]. 
Correction (chief, 2026-12-24, found by haikuC68): `b ≤ C a²` with `C` depending on `Cρ`, so `b ≤ 1` only for `a ≤ a₁(g, Cρ)`; false for every fixed `a < 1/16` and `Cρ` large.  Same reason here: `N^{C a²} ≤ N` needs `C a² ≤ 1`. -/
theorem row2_power_moment (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ)
    :
    ∃ a₂ : ℝ, 0 < a₂ ∧ a₂ < 1/16 ∧ ∀ a : ℝ, 0 < a → a ≤ a₂ → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (x : Fin N → Position g) (i : Fin N),
        ∫⁻ X, ENNReal.ofReal (Real.exp (Real.log N * rowSum g a (Function.update X i (x i)) i))
          ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤ ENNReal.ofReal (C * N) := by
  sorry

/-- RW5.  Part (2) for small `a`: Markov at level `N^{50}` and the union bound over `i`; `C N · N^{-50} · N = C N^{-48}
≤ C N^{-30}`.  40 lines. -/
theorem row2_small_a (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ a₂ : ℝ, 0 < a₂ ∧ ∀ a : ℝ, 0 < a → a ≤ a₂ → Row2 g Cρ a := by
  sorry

/-- RW6.  Part (3) for every `a ∈ (0, 1/16)`: `one_sided_exponential` for `smoothGreen + C/a ≥ 0`
(`KernelData` with `b ≤ 2C/a`), `lam = ±c`, `c a ≤ c_Λ`, and the restriction is void because
`z_m(X_m) ≤ 8 |lam| (C/a) ≤ 1 = Λ` (`centered ≤ 4 sup`); `exp(c|L|) ≤ exp(cL) + exp(-cL)`.  60 lines. -/
theorem row3_all_a (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∀ a : ℝ, 0 < a → a < 1/16 → Row3 g Cρ a := by
  sorry

theorem row_estimate_of_plan (g : Geometry) (hg : ValidGeometry g) (β Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ < 1/16 ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → RowEstimate g β Cρ a := by
  obtain ⟨a₁, h1, h1', hr1⟩ := row1_small_a g hg β Cρ hβ hCρ
  obtain ⟨a₂, h2, hr2⟩ := row2_small_a g hg Cρ hCρ
  refine ⟨min a₁ a₂, lt_min h1 h2, lt_of_le_of_lt (min_le_left _ _) h1', fun a ha ha₀ => ?_⟩
  rw [rowEstimate_iff]
  exact ⟨ha, lt_of_le_of_lt (ha₀.trans (min_le_left _ _)) h1', hr1 a ha (ha₀.trans (min_le_left _ _)),
    hr2 a ha (ha₀.trans (min_le_right _ _)),
    row3_all_a g hg Cρ hCρ a ha (lt_of_le_of_lt (ha₀.trans (min_le_left _ _)) h1')⟩


end ThermalChaos.StopProofs
