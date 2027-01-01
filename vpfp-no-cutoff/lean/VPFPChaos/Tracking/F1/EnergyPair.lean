module

public import VPFPChaos.Tracking.F1.InitFacts
public import VPFPChaos.Tracking.F1.InitPair
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Block F1: initial inverse-distance pair expectations

This file bounds the truncated inverse-distance pair expectation and its excess above the
cutoff `N`, yielding a uniform bound on the full initial pair inverse-distance expectation
under the spatial marginal.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F1

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- The excess of the inverse distance above the cutoff `N` has a uniformly bounded pair
expectation under the spatial marginal. -/
lemma trkF1_pair_excess_le {fIn : Phase → ℝ} (hfm : Measurable fIn)
    [IsProbabilityMeasure (marginalX (initialMeasure fIn))]
    {Cρ m : ℝ} (hCρ : 0 ≤ Cρ) (hm : 3 < m)
    (hρ : ∀ x : Pos, trkF1_rho fIn x ≤
      ENNReal.ofReal (Cρ * (1 + ‖x‖ ^ 2) ^ (-(m / 2))))
    (N : ℕ) (hN : 0 < N) :
    (∫⁻ p : Pos × Pos, ENNReal.ofReal (max (‖p.1 - p.2‖⁻¹ - (N : ℝ)) 0)
      ∂((marginalX (initialMeasure fIn)).prod (marginalX (initialMeasure fIn))))
      ≤ ENNReal.ofReal (Cρ * volume.real (Metric.ball (0 : Pos) 1) * (3 / 2)) := by
  classical
  set ν : Measure Pos := marginalX (initialMeasure fIn) with hν
  let μp : Measure (Pos × Pos) := ν.prod ν
  let g : Pos × Pos → ℝ := fun p => max (‖p.1 - p.2‖⁻¹ - (N : ℝ)) 0
  have hgnn : ∀ p, 0 ≤ g p := fun p => le_max_right _ _
  have hdiff_meas : Measurable (fun p : Pos × Pos => ‖p.1 - p.2‖) :=
    (measurable_fst.sub measurable_snd).norm
  have hgmeas : Measurable g :=
    (hdiff_meas.inv.sub measurable_const).max measurable_const
  have hVnonneg : 0 ≤ volume.real (Metric.ball (0 : Pos) 1) := measureReal_nonneg
  have hCVnonneg : 0 ≤ Cρ * volume.real (Metric.ball (0 : Pos) 1) := mul_nonneg hCρ hVnonneg
  have hNrpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  -- Layer cake for the positive part `g`.
  have hlayer := lintegral_eq_lintegral_meas_lt μp
    (Filter.Eventually.of_forall hgnn) hgmeas.aemeasurable
  let F : ℝ → ℝ≥0∞ := fun t =>
    ENNReal.ofReal (Cρ * volume.real (Metric.ball (0 : Pos) 1)
      * (1 / ((N : ℝ) + t)) ^ 3)
  have hFmeas : Measurable F := by
    dsimp [F]
    refine ENNReal.measurable_ofReal.comp (measurable_const.mul ?_)
    have hbase : Measurable (fun t : ℝ => 1 / ((N : ℝ) + t)) := by fun_prop
    exact hbase.pow_const 3
  have hmeas_bound : ∀ t : ℝ, 0 < t →
      μp {p : Pos × Pos | t < g p} ≤ F t := by
    intro t ht
    have hsub : {p : Pos × Pos | t < g p}
        ⊆ {p : Pos × Pos | ‖p.1 - p.2‖ ≤ ((N : ℝ) + t)⁻¹} := by
      intro p hp
      have hgt : t < max (‖p.1 - p.2‖⁻¹ - (N : ℝ)) 0 := hp
      have hdiffpos : 0 < ‖p.1 - p.2‖⁻¹ - (N : ℝ) := by
        by_contra hle
        have hzero : max (‖p.1 - p.2‖⁻¹ - (N : ℝ)) 0 = 0 := max_eq_right (le_of_not_gt hle)
        linarith
      have hr_ne : ‖p.1 - p.2‖ ≠ 0 := by
        intro h0
        rw [h0, inv_zero] at hdiffpos
        linarith
      have hrpos : 0 < ‖p.1 - p.2‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr_ne)
      have hmaxeq : max (‖p.1 - p.2‖⁻¹ - (N : ℝ)) 0 = ‖p.1 - p.2‖⁻¹ - (N : ℝ) :=
        max_eq_left hdiffpos.le
      have hltinv : (N : ℝ) + t < ‖p.1 - p.2‖⁻¹ := by linarith
      have hNtpos : 0 < (N : ℝ) + t := by linarith
      have hinvpos : 0 < ‖p.1 - p.2‖⁻¹ := inv_pos.mpr hrpos
      have hr_lt : ‖p.1 - p.2‖ < ((N : ℝ) + t)⁻¹ := by
        rw [← inv_inv (‖p.1 - p.2‖)]
        exact (inv_lt_inv₀ hinvpos hNtpos).mpr hltinv
      exact le_of_lt hr_lt
    have hmono : μp {p : Pos × Pos | t < g p} ≤ μp {p : Pos × Pos | ‖p.1 - p.2‖ ≤ ((N : ℝ) + t)⁻¹} := measure_mono hsub
    have hpb := trkF1_pair_smallBall_le (fIn := fIn) hfm (Cρ := Cρ) (m := m)
      hCρ hm hρ (ε := ((N : ℝ) + t)⁻¹) (by positivity)
    have hpb' : μp {p : Pos × Pos | ‖p.1 - p.2‖ ≤ ((N : ℝ) + t)⁻¹} ≤ F t := by
      simpa [μp, ν, F, one_div] using hpb
    exact hmono.trans hpb'
  have hIoi_split : (∫⁻ t in Ioi (0 : ℝ), F t)
      = (∫⁻ t in Ioc (0 : ℝ) 1, F t) + (∫⁻ t in Ioi (1 : ℝ), F t) := by
    have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := by
      ext t
      simp only [mem_Ioi, mem_Ioc, mem_union]
      constructor
      · intro ht
        by_cases h1 : t ≤ 1
        · exact Or.inl ⟨ht, h1⟩
        · exact Or.inr (lt_of_not_ge h1)
      · rintro (h | h)
        · exact h.1
        · linarith
    have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi (1 : ℝ)) := by
      rw [Set.disjoint_left]
      intro t h1 h2
      exact (not_lt_of_ge h1.2) h2
    rw [hunion, Measure.restrict_union hdisj measurableSet_Ioi, lintegral_add_measure]
  have hleft : (∫⁻ t in Ioc (0 : ℝ) 1, F t)
      ≤ ENNReal.ofReal (Cρ * volume.real (Metric.ball (0 : Pos) 1)) := by
    have hbound : ∀ t ∈ Ioc (0 : ℝ) 1,
        F t ≤ ENNReal.ofReal (Cρ * volume.real (Metric.ball (0 : Pos) 1)) := by
      intro t ht
      dsimp [F]
      apply ENNReal.ofReal_le_ofReal
      have hNr1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hbase : 1 < (N : ℝ) + t := by linarith [ht.1]
      have hinv : 1 / ((N : ℝ) + t) < 1 := by
        rw [div_lt_one (by linarith)]
        linarith
      have hinvpos : 0 < 1 / ((N : ℝ) + t) := by positivity
      have hpow : (1 / ((N : ℝ) + t)) ^ 3 ≤ 1 := pow_le_one₀ hinvpos.le hinv.le
      calc Cρ * volume.real (Metric.ball (0 : Pos) 1) * (1 / ((N : ℝ) + t)) ^ 3
          ≤ Cρ * volume.real (Metric.ball (0 : Pos) 1) * 1 :=
            mul_le_mul_of_nonneg_left hpow hCVnonneg
        _ = Cρ * volume.real (Metric.ball (0 : Pos) 1) := mul_one _
    have hstep : (∫⁻ t in Ioc (0 : ℝ) 1, F t)
        ≤ ∫⁻ t in Ioc (0 : ℝ) 1,
            ENNReal.ofReal (Cρ * volume.real (Metric.ball (0 : Pos) 1)) :=
      setLIntegral_mono (μ := volume) (f := F)
        (g := fun _ : ℝ => ENNReal.ofReal (Cρ * volume.real (Metric.ball (0 : Pos) 1)))
        (measurable_const (β := ℝ) (a := ENNReal.ofReal
          (Cρ * volume.real (Metric.ball (0 : Pos) 1)))) hbound
    refine hstep.trans (le_of_eq ?_)
    rw [setLIntegral_const, Real.volume_Ioc]
    norm_num
  have hright : (∫⁻ t in Ioi (1 : ℝ), F t)
      ≤ ENNReal.ofReal (Cρ * volume.real (Metric.ball (0 : Pos) 1) * (1 / 2)) := by
    let G : ℝ → ℝ≥0∞ := fun t =>
      ENNReal.ofReal (Cρ * volume.real (Metric.ball (0 : Pos) 1) * t ^ (-3 : ℝ))
    have hGmeas : Measurable G := by
      dsimp [G]
      refine ENNReal.measurable_ofReal.comp (measurable_const.mul ?_)
      exact measurable_id.pow_const (-3 : ℝ)
    have hbound : ∀ t ∈ Ioi (1 : ℝ), F t ≤ G t := by
      intro t ht
      dsimp [F, G]
      apply ENNReal.ofReal_le_ofReal
      have htgt : (1 : ℝ) < t := ht
      have ht1 : 0 < t := by linarith
      have hNtpos : 0 < (N : ℝ) + t := by linarith
      have hinvle : 1 / ((N : ℝ) + t) ≤ t⁻¹ := by
        rw [one_div]
        exact (inv_le_inv₀ hNtpos ht1).mpr (by linarith)
      have hpow : (1 / ((N : ℝ) + t)) ^ 3 ≤ (t⁻¹) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hinvle 3
      have heq : (t⁻¹) ^ 3 = t ^ (-3 : ℝ) := by
        calc (t⁻¹) ^ 3 = (t ^ 3)⁻¹ := by rw [inv_pow]
          _ = (t ^ ((3 : ℕ) : ℝ))⁻¹ := by rw [Real.rpow_natCast]
          _ = t ^ (-((3 : ℕ) : ℝ)) := (Real.rpow_neg (by linarith : 0 ≤ t) ((3 : ℕ) : ℝ)).symm
          _ = t ^ (-3 : ℝ) := by norm_num
      calc Cρ * volume.real (Metric.ball (0 : Pos) 1) * (1 / ((N : ℝ) + t)) ^ 3
          ≤ Cρ * volume.real (Metric.ball (0 : Pos) 1) * (t⁻¹) ^ 3 :=
            mul_le_mul_of_nonneg_left hpow hCVnonneg
        _ = Cρ * volume.real (Metric.ball (0 : Pos) 1) * t ^ (-3 : ℝ) := by rw [heq]
    have hstep : (∫⁻ t in Ioi (1 : ℝ), F t) ≤ ∫⁻ t in Ioi (1 : ℝ), G t :=
      setLIntegral_mono (μ := volume) (f := F) (g := G) hGmeas hbound
    have hint_rpow : IntegrableOn (fun t : ℝ => t ^ (-3 : ℝ)) (Ioi (1 : ℝ)) volume :=
      integrableOn_Ioi_rpow_of_lt (a := (-3 : ℝ)) (by norm_num) one_pos
    have hint : IntegrableOn (fun t : ℝ =>
        Cρ * volume.real (Metric.ball (0 : Pos) 1) * t ^ (-3 : ℝ)) (Ioi (1 : ℝ)) volume := by
      simpa only [IntegrableOn] using
        hint_rpow.const_mul (Cρ * volume.real (Metric.ball (0 : Pos) 1))
    have hnn_ae : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] fun t : ℝ =>
        Cρ * volume.real (Metric.ball (0 : Pos) 1) * t ^ (-3 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have htgt : (1 : ℝ) < t := ht
      exact mul_nonneg hCVnonneg (Real.rpow_nonneg (by linarith) _)
    have hof := ofReal_integral_eq_lintegral_ofReal hint hnn_ae
    refine hstep.trans ?_
    rw [← hof]
    rw [integral_const_mul]
    have hval := integral_Ioi_rpow_of_lt (a := (-3 : ℝ)) (by norm_num) (c := 1) one_pos
    rw [hval]
    norm_num
  have hFint : (∫⁻ t in Ioi (0 : ℝ), F t)
      ≤ ENNReal.ofReal (Cρ * volume.real (Metric.ball (0 : Pos) 1) * (3 / 2)) := by
    rw [hIoi_split]
    refine (add_le_add hleft hright).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add hCVnonneg (mul_nonneg hCVnonneg (by norm_num))]
    congr 1
    ring
  rw [hlayer]
  have hstep : (∫⁻ t in Ioi (0 : ℝ), μp {p : Pos × Pos | t < g p})
      ≤ ∫⁻ t in Ioi (0 : ℝ), F t :=
    setLIntegral_mono (μ := volume) (f := fun t => μp {p : Pos × Pos | t < g p})
      (g := F) hFmeas (fun t ht => hmeas_bound t ht)
  exact hstep.trans hFint

/-- The truncated inverse-distance pair expectation is bounded by the first spatial-marginal
moment constant. -/
lemma trkF1_pair_cut_le {fIn : Phase → ℝ} (hfm : Measurable fIn)
    [IsProbabilityMeasure (marginalX (initialMeasure fIn))]
    {Cρ m : ℝ} (hCρ : 0 ≤ Cρ) (hm : 3 < m)
    (hρ : ∀ x : Pos, trkF1_rho fIn x ≤
      ENNReal.ofReal (Cρ * (1 + ‖x‖ ^ 2) ^ (-(m / 2))))
    (N : ℕ) (hN : 0 < N) :
    (∫⁻ p : Pos × Pos, ENNReal.ofReal (trkF1_cut N (p.1 - p.2))
      ∂((marginalX (initialMeasure fIn)).prod (marginalX (initialMeasure fIn))))
      ≤ ENNReal.ofReal (trkF1_cutK1 Cρ m) := by
  classical
  set ν : Measure Pos := marginalX (initialMeasure fIn) with hν
  let μp : Measure (Pos × Pos) := ν.prod ν
  have hcutm : Measurable (trkF1_cut N) := (trkF1_cut_spec N hN).2.2.2.2
  have hcut_ofReal_meas : Measurable (fun p : Pos × Pos =>
      ENNReal.ofReal (trkF1_cut N (p.1 - p.2))) :=
    ENNReal.measurable_ofReal.comp (hcutm.comp (measurable_fst.sub measurable_snd))
  obtain ⟨hK1, hK4, hmom⟩ := trkF1_cut_real_moment_bounds_fixed hfm hCρ hm hρ
  have hinner : ∀ x : Pos,
      (∫⁻ y : Pos, ENNReal.ofReal (trkF1_cut N (x - y)) ∂ν)
        ≤ ENNReal.ofReal (trkF1_cutK1 Cρ m) := by
    intro x
    have hint := trkF1_cut_pow_integrable (fIn := fIn) (N := N) hN 1 x
    have hnn : 0 ≤ᵐ[ν] fun y : Pos => (trkF1_cut N (x - y)) ^ 1 :=
      Filter.Eventually.of_forall fun y => pow_nonneg ((trkF1_cut_spec N hN).1 (x - y)) 1
    have hof := ofReal_integral_eq_lintegral_ofReal hint hnn
    have hofν : ENNReal.ofReal (∫ y : Pos, trkF1_cut N (x - y) ∂ν)
        = ∫⁻ y : Pos, ENNReal.ofReal (trkF1_cut N (x - y)) ∂ν := by
      simpa only [pow_one, ν] using hof
    rw [← hofν]
    apply ENNReal.ofReal_le_ofReal
    simpa only [pow_one] using (hmom N hN x).1
  have hprod : (∫⁻ p : Pos × Pos, ENNReal.ofReal (trkF1_cut N (p.1 - p.2)) ∂μp)
      = ∫⁻ x : Pos, ∫⁻ y : Pos, ENNReal.ofReal (trkF1_cut N (x - y)) ∂ν ∂ν := by
    have h := lintegral_prod (μ := ν) (ν := ν) (fun p : Pos × Pos =>
      ENNReal.ofReal (trkF1_cut N (p.1 - p.2))) hcut_ofReal_meas.aemeasurable
    simpa [μp] using h
  rw [hprod]
  calc (∫⁻ x : Pos, ∫⁻ y : Pos, ENNReal.ofReal (trkF1_cut N (x - y)) ∂ν ∂ν)
      ≤ ∫⁻ _x : Pos, ENNReal.ofReal (trkF1_cutK1 Cρ m) ∂ν :=
        lintegral_mono fun x => hinner x
    _ = ENNReal.ofReal (trkF1_cutK1 Cρ m) * ν univ := by rw [lintegral_const]
    _ = ENNReal.ofReal (trkF1_cutK1 Cρ m) := by rw [measure_univ, mul_one]

/-- The full initial inverse-distance pair expectation is bounded uniformly in `N`. -/
lemma trkF1_pair_invLen_le {fIn : Phase → ℝ} (hfm : Measurable fIn)
    [IsProbabilityMeasure (marginalX (initialMeasure fIn))]
    {Cρ m : ℝ} (hCρ : 0 ≤ Cρ) (hm : 3 < m)
    (hρ : ∀ x : Pos, trkF1_rho fIn x ≤
      ENNReal.ofReal (Cρ * (1 + ‖x‖ ^ 2) ^ (-(m / 2))))
    (N : ℕ) (hN : 0 < N) :
    (∫⁻ p : Pos × Pos, trkF1_invLen (p.1 - p.2)
      ∂((marginalX (initialMeasure fIn)).prod (marginalX (initialMeasure fIn))))
      ≤ ENNReal.ofReal (trkF1_cutK1 Cρ m
          + Cρ * volume.real (Metric.ball (0 : Pos) 1) * (3 / 2)) := by
  classical
  set ν : Measure Pos := marginalX (initialMeasure fIn) with hν
  let μp : Measure (Pos × Pos) := ν.prod ν
  have hVnonneg : 0 ≤ volume.real (Metric.ball (0 : Pos) 1) := measureReal_nonneg
  have hCVnonneg : 0 ≤ Cρ * volume.real (Metric.ball (0 : Pos) 1) := mul_nonneg hCρ hVnonneg
  have hK1nonneg : 0 ≤ trkF1_cutK1 Cρ m := trkF1_cutK1_nonneg hCρ hm
  -- The diagonal has zero product measure.
  have hdiag_null : μp {p : Pos × Pos | p.1 = p.2} = 0 := by
    have hset : {p : Pos × Pos | p.1 = p.2} = {p : Pos × Pos | ‖p.1 - p.2‖ ≤ 0} := by
      ext p
      simp [sub_eq_zero]
    have h := trkF1_pair_smallBall_le (fIn := fIn) hfm (Cρ := Cρ) (m := m)
      hCρ hm hρ (ε := 0) le_rfl
    have h' : μp {p : Pos × Pos | ‖p.1 - p.2‖ ≤ 0} ≤ 0 := by
      have hsim : ENNReal.ofReal (Cρ * volume.real (Metric.ball (0 : Pos) 1) * 0 ^ 3) = 0 := by
        simp
      simpa [μp, ν, hsim] using h
    exact le_antisymm (hset ▸ h') bot_le
  have hne_ae : ∀ᵐ p ∂μp, p.1 ≠ p.2 := by
    rw [MeasureTheory.ae_iff]
    simpa [not_not, μp, ν] using hdiag_null
  have hinv_eq : (∫⁻ p : Pos × Pos, trkF1_invLen (p.1 - p.2) ∂μp)
      = ∫⁻ p : Pos × Pos, ENNReal.ofReal (‖p.1 - p.2‖⁻¹) ∂μp := by
    refine lintegral_congr_ae ?_
    filter_upwards [hne_ae] with p hp
    unfold trkF1_invLen
    rw [ite_eq_right (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp))]
  -- Pointwise split into the cutoff and its excess.
  have hsplit_pt : ∀ p : Pos × Pos, ‖p.1 - p.2‖⁻¹ ≤
      trkF1_cut N (p.1 - p.2) + max (‖p.1 - p.2‖⁻¹ - (N : ℝ)) 0 := by
    intro p
    unfold trkF1_cut
    rcases le_total (‖p.1 - p.2‖⁻¹) (N : ℝ) with hle | hge
    · rw [min_eq_left hle, max_eq_right (by linarith : ‖p.1 - p.2‖⁻¹ - (N : ℝ) ≤ 0)]
      ring_nf
      exact le_rfl
    · rw [min_eq_right hge, max_eq_left (by linarith : (0 : ℝ) ≤ ‖p.1 - p.2‖⁻¹ - (N : ℝ))]
      ring_nf
      exact le_rfl
  have hcutmeas : Measurable (fun p : Pos × Pos =>
      ENNReal.ofReal (trkF1_cut N (p.1 - p.2))) := by
    exact ENNReal.measurable_ofReal.comp ((trkF1_cut_spec N hN).2.2.2.2.comp
      (measurable_fst.sub measurable_snd))
  have hexmeas : Measurable (fun p : Pos × Pos =>
      ENNReal.ofReal (max (‖p.1 - p.2‖⁻¹ - (N : ℝ)) 0)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    have hdiff : Measurable (fun p : Pos × Pos => ‖p.1 - p.2‖) :=
      (measurable_fst.sub measurable_snd).norm
    exact (hdiff.inv.sub measurable_const).max measurable_const
  have hpt : ∀ p : Pos × Pos, ENNReal.ofReal (‖p.1 - p.2‖⁻¹)
      ≤ ENNReal.ofReal (trkF1_cut N (p.1 - p.2))
        + ENNReal.ofReal (max (‖p.1 - p.2‖⁻¹ - (N : ℝ)) 0) := by
    intro p
    have hcutnn : 0 ≤ trkF1_cut N (p.1 - p.2) := (trkF1_cut_spec N hN).1 _
    have hexnn : 0 ≤ max (‖p.1 - p.2‖⁻¹ - (N : ℝ)) 0 := le_max_right _ _
    rw [← ENNReal.ofReal_add hcutnn hexnn]
    exact ENNReal.ofReal_le_ofReal (hsplit_pt p)
  have hcut_le := trkF1_pair_cut_le (fIn := fIn) hfm hCρ hm hρ N hN
  have hex_le := trkF1_pair_excess_le (fIn := fIn) hfm hCρ hm hρ N hN
  calc (∫⁻ p : Pos × Pos, trkF1_invLen (p.1 - p.2) ∂μp)
      = ∫⁻ p : Pos × Pos, ENNReal.ofReal (‖p.1 - p.2‖⁻¹) ∂μp := hinv_eq
    _ ≤ ∫⁻ p : Pos × Pos, (ENNReal.ofReal (trkF1_cut N (p.1 - p.2))
          + ENNReal.ofReal (max (‖p.1 - p.2‖⁻¹ - (N : ℝ)) 0)) ∂μp :=
        lintegral_mono hpt
    _ = (∫⁻ p : Pos × Pos, ENNReal.ofReal (trkF1_cut N (p.1 - p.2)) ∂μp)
          + ∫⁻ p : Pos × Pos, ENNReal.ofReal (max (‖p.1 - p.2‖⁻¹ - (N : ℝ)) 0) ∂μp :=
        lintegral_add_left hcutmeas _
    _ ≤ ENNReal.ofReal (trkF1_cutK1 Cρ m)
          + ENNReal.ofReal (Cρ * volume.real (Metric.ball (0 : Pos) 1) * (3 / 2)) :=
        add_le_add hcut_le hex_le
    _ = ENNReal.ofReal (trkF1_cutK1 Cρ m
          + Cρ * volume.real (Metric.ball (0 : Pos) 1) * (3 / 2)) := by
        rw [← ENNReal.ofReal_add hK1nonneg (mul_nonneg hCVnonneg (by norm_num))]

end VPFPChaos.Tracking.F1
