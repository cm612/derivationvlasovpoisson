module

public import CoulombCutoff.Long.S2Law.Conventions
public import CoulombCutoff.Short.S2Log.Transfer
public import CoulombCutoff.Infra.Flow.Dependence
public import CoulombCutoff.Infra.Flow.Density

/-!
# Auxiliary lemmas for the transfer bound `transfer_g` (rev3 `eq:transfer`)

The proof of `transfer_bound` (rev4 A.S2.7) with the short-datum hypothesis replaced by
measurability of `f_in` and with an arbitrary threshold `q` in place of `B p`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Measurability of the flow maps of a cutoff kernel with `0 < ε`, `0 ≤ C₀`. -/
theorem measurable_particleFlow_of_cutoff {N : ℕ} {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hε : 0 < ε)
    (hC₀ : 0 ≤ C₀) (hK : IsCutoffKernel ω ε C₀ Kε) {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ) (u : ℝ) : Measurable (Φ u) := by
  have hF := (isParticleFlow_iff_isFlow _ Φ).1 hΦ
  have hL : LipschitzWith (Real.toNNReal (1 + 2 * C₀ * (ε ^ 3)⁻¹))
      (particleField Kε : Config N → Config N) := by
    apply LipschitzWith.of_dist_le_mul
    intro Z Z'
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    exact particleField_sub_le hε hC₀ hK Z Z'
  have hc := continuous_flow hL hF
  exact (hc.comp (Continuous.prodMk_right u)).measurable

/-- Core of the transfer bound: for measurable `S`, general threshold `q`. -/
theorem transfer_core_of_measurableSet {fin : Phase → ℝ} (hfinm : Measurable fin)
    {f : ℝ → Phase → ℝ} {N : ℕ} {Φ : ℝ → Config N → Config N} {t : ℝ}
    (hΦm : Measurable (Φ t)) (hΦm' : Measurable (Φ (-t))) (hfm : Measurable (f t))
    (hpos : ∀ z, 0 < f t z)
    (hlaw : (initialLaw fin N).map (Φ t) =
      volume.withDensity (fun Z => ENNReal.ofReal (jointDensity Φ fin t Z)))
    (S : Set (Config N)) (hS : MeasurableSet S) (q : ℝ) :
    initialLaw fin N {Z₀ | Φ t Z₀ ∈ S ∧ logRatio Φ f fin t Z₀ ≤ q} ≤
      ENNReal.ofReal (Real.exp q) *
        Measure.pi (fun _ : Fin N => vlasovMeasure f t) S := by
  classical
  set S' : Set (Config N) := S ∩ {Z | ENNReal.ofReal (jointDensity Φ fin t Z) ≤
      ENNReal.ofReal (Real.exp q) * ∏ i, ENNReal.ofReal (f t (Z i))} with hS'
  have hsub : {Z₀ | Φ t Z₀ ∈ S ∧ logRatio Φ f fin t Z₀ ≤ q} ⊆ Φ t ⁻¹' S' := by
    rintro Z₀ ⟨hZS, hl⟩
    refine ⟨hZS, ?_⟩
    set Z := Φ t Z₀
    have hfp : 0 < ∏ i, f t (Z i) := Finset.prod_pos fun i _ => hpos _
    show ENNReal.ofReal (jointDensity Φ fin t Z) ≤
      ENNReal.ofReal (Real.exp q) * ∏ i, ENNReal.ofReal (f t (Z i))
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (hpos _).le),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hF : jointDensity Φ fin t Z ≤ 0
    · exact hF.trans (by positivity)
    · push Not at hF
      have h1 : Real.log (jointDensity Φ fin t Z) ≤
          Real.log (Real.exp q * ∏ i, f t (Z i)) := by
        rw [Real.log_mul (Real.exp_pos _).ne' hfp.ne', Real.log_exp]
        unfold logRatio at hl
        linarith
      exact (Real.log_le_log_iff hF (by positivity)).1 h1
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
    _ ≤ ∫⁻ Z in S, ENNReal.ofReal (Real.exp q) * ∏ i, ENNReal.ofReal (f t (Z i)) := by
        refine (setLIntegral_mono ?_ (fun Z (hZ : Z ∈ S') => hZ.2)).trans
          (lintegral_mono_set Set.inter_subset_left)
        exact measurable_const.mul (Finset.measurable_prod _ fun i _ =>
          ENNReal.measurable_ofReal.comp (hfm.comp (measurable_pi_apply i)))
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hprod, withDensity_apply _ hS]

/-- Core of the transfer bound for arbitrary `S` (outer measure). -/
theorem transfer_core {fin : Phase → ℝ} (hfinm : Measurable fin)
    {f : ℝ → Phase → ℝ} {N : ℕ} {Φ : ℝ → Config N → Config N} {t : ℝ}
    (hΦm : Measurable (Φ t)) (hΦm' : Measurable (Φ (-t))) (hfm : Measurable (f t))
    (hpos : ∀ z, 0 < f t z)
    (hlaw : (initialLaw fin N).map (Φ t) =
      volume.withDensity (fun Z => ENNReal.ofReal (jointDensity Φ fin t Z)))
    (S : Set (Config N)) (q : ℝ) :
    initialLaw fin N {Z₀ | Φ t Z₀ ∈ S ∧ logRatio Φ f fin t Z₀ ≤ q} ≤
      ENNReal.ofReal (Real.exp q) *
        Measure.pi (fun _ : Fin N => vlasovMeasure f t) S := by
  set ν := Measure.pi (fun _ : Fin N => vlasovMeasure f t)
  have h := transfer_core_of_measurableSet hfinm hΦm hΦm' hfm hpos hlaw (toMeasurable ν S)
    (measurableSet_toMeasurable _ _) q
  rw [measure_toMeasurable] at h
  refine le_trans (measure_mono ?_) h
  exact fun Z₀ ⟨h1, h2⟩ => ⟨subset_toMeasurable _ _ h1, h2⟩

/-- A long datum is a measurable function. -/
theorem IsLongDatum.measurable_fin {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ}
    (h : IsLongDatum W n fin) : Measurable fin := by
  have h1 := (h.holder (1 / 2) (by norm_num) (by norm_num) (1 / 2 : NNReal)
    (by norm_num) (by simp; norm_num)).1.continuous.measurable
  have hW : Measurable W := h.W_contDiff.continuous.measurable
  have h2 : Measurable (fun z => ((fin z / W z) ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) := h1.pow_const _
  have h3 : Measurable (fun z => fin z / W z) := by
    have e : (fun z => fin z / W z) = fun z => ((fin z / W z) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
      funext z
      rw [← Real.rpow_mul (div_nonneg (h.nonneg z) (h.W_pos z).le)]
      norm_num
    rw [e]; exact h2
  have : fin = fun z => (fin z / W z) * W z := by
    funext z; field_simp [(h.W_pos z).ne']
  rw [this]
  exact h3.mul hW

end CoulombCutoff
