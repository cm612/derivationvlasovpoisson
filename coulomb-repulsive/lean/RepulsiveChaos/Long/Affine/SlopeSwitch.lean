module
public import RepulsiveChaos.Long.Affine.Width

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Classical

/-- The label of a tent point `(i,t)` of a group is one of the group labels. -/
theorem tent_label_mem {n : ℕ} (p : StressParams) (a : StressPaths n) (H s : ℝ) (fam : CentreFamily n)
    (K : GroupKey) (z : Fin n × ℝ) (hz : z ∈ groupTentPoints p a H s fam K) :
    z.1 ∈ groupLabels p a H s fam K := by
  unfold groupTentPoints at hz
  obtain ⟨q, hq, hz'⟩ := Finset.mem_biUnion.1 hz
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hz'
  unfold groupLabels
  exact Finset.mem_biUnion.2 ⟨q, hq, by simp⟩

/-- Joint continuity of the support gap in the point and the slope. -/
theorem supportGap_joint_continuous {d : ℕ} (φ : Space d → ℝ) (hφ : ConvexLip φ) (c : Space d) (R : ℝ)
    (hR : 0 ≤ R) : Continuous (fun q : Space d × Space d => supportGap φ c q.2 q.1 R) := by
  have hsc : Continuous (fun ξ : Space d => supportingCost φ c ξ R) :=
    (supportingCost_convex_lipschitz hφ c hR).2.continuous
  have hφc : Continuous φ := hφ.2.continuous
  unfold supportGap
  exact ((hφc.comp continuous_fst).add (hsc.comp continuous_snd)).sub
    (continuous_snd.inner continuous_fst)

/-- The supremum of the support gaps over a compact set of slopes is continuous in the point. -/
theorem supportGap_sup_continuous {d : ℕ} (φ : Space d → ℝ) (hφ : ConvexLip φ) (c : Space d) (R : ℝ)
    (hR : 0 ≤ R) (S : Set (Space d)) (hS : IsCompact S) :
    Continuous (fun z : Space d => sSup ((fun ξ => supportGap φ c ξ z R) '' S)) :=
  hS.continuous_sSup (f := fun z ξ => supportGap φ c ξ z R) (supportGap_joint_continuous φ hφ c R hR)

/-- The support gaps over a compact set of slopes are bounded above. -/
theorem supportGap_sup_bdd {d : ℕ} (φ : Space d → ℝ) (hφ : ConvexLip φ) (c : Space d) (R : ℝ)
    (hR : 0 ≤ R) (S : Set (Space d)) (hS : IsCompact S) (z : Space d) :
    BddAbove ((fun ξ => supportGap φ c ξ z R) '' S) := by
  have hc : Continuous (fun ξ : Space d => (z, ξ)) := Continuous.prodMk continuous_const continuous_id
  exact (hS.image ((supportGap_joint_continuous φ hφ c R hR).comp hc)).bddAbove

/-- Pure chord estimate: a vector `w` with `Zi - Zl = r • w`, `r⁻¹ ≤ κ` and a bound on the
difference of the inner products gives a bound `κ B` on `|⟨ξ - ξ', w⟩|`. -/
theorem chord_inner_le {d : ℕ} (ξ ξ' Zi Zl w : Space d) (r κ B : ℝ) (hr : 0 < r) (hκ : r⁻¹ ≤ κ)
    (hZ : Zi - Zl = r • w) (hB : |inner ℝ (ξ - ξ') (Zi - Zl)| ≤ B) :
    |inner ℝ (ξ - ξ') w| ≤ κ * B := by
  have hr' : inner ℝ (ξ - ξ') (Zi - Zl) = r * inner ℝ (ξ - ξ') w := by
    rw [hZ, real_inner_smul_right]
  have h1 : |r * inner ℝ (ξ - ξ') w| ≤ B := by rw [← hr']; exact hB
  have h2 : |inner ℝ (ξ - ξ') w| = r⁻¹ * |r * inner ℝ (ξ - ξ') w| := by
    rw [abs_mul, abs_of_pos hr, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  rw [h2]
  exact mul_le_mul hκ h1 (abs_nonneg _) (le_trans (inv_nonneg.2 hr.le) hκ)

/-- Pure ENNReal bound: a real bound `x ≤ κ (G + S + G' + S')` splits into a constant part and the two
partner parts, as needed for the lintegral over the observation. -/
theorem slope_ennreal_bound (x κ G S G' S' : ℝ) (hκ : 0 ≤ κ) (hx : x ≤ κ * (G + S + (G' + S'))) :
    ENNReal.ofReal x ≤ ENNReal.ofReal (κ * (G + G')) +
      (ENNReal.ofReal κ * ENNReal.ofReal S + ENNReal.ofReal κ * ENNReal.ofReal S') := by
  have e : κ * (G + S + (G' + S')) = κ * (G + G') + (κ * S + κ * S') := by ring
  calc ENNReal.ofReal x ≤ ENNReal.ofReal (κ * (G + G') + (κ * S + κ * S')) := by
        rw [← e]; exact ENNReal.ofReal_le_ofReal hx
    _ ≤ ENNReal.ofReal (κ * (G + G')) + ENNReal.ofReal (κ * S + κ * S') := ENNReal.ofReal_add_le
    _ ≤ ENNReal.ofReal (κ * (G + G')) + (ENNReal.ofReal (κ * S) + ENNReal.ofReal (κ * S')) :=
        add_le_add le_rfl ENNReal.ofReal_add_le
    _ = _ := by
        have h1 : ENNReal.ofReal (κ * S) = ENNReal.ofReal κ * ENNReal.ofReal S := ENNReal.ofReal_mul hκ
        have h2 : ENNReal.ofReal (κ * S') = ENNReal.ofReal κ * ENNReal.ofReal S' := ENNReal.ofReal_mul hκ
        rw [h1, h2]

/-- The partner supremum is a.e. measurable along the observation of a tent point. -/
theorem partner_sup_aemeasurable {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s : ℝ) (hH0 : 0 < H) (hs : s ∈ Icc 0 p.T) (P : CoordinateProj d) (b : Frame)
    (φ : Space (d+1) → ℝ) (hφ : ConvexLip φ) (S : Set (Space (d+1))) (hS : IsCompact S)
    (ν : Measure (ℝ × Fin n)) (hae : ∀ᵐ y ∂ν, y.1 ∈ Icc 0 (H * s)) :
    AEMeasurable (fun y : ℝ × Fin n => sSup ((fun ξ => supportGap φ (frameCenter a P H b) ξ
      (frameZ a P H y.1 b y.2) (metricRadius p)) '' S)) ν := by
  have h0 : 0 ≤ H * s := mul_nonneg hH0.le hs.1
  have hR : 0 ≤ metricRadius p := by unfold metricRadius; positivity
  have hZm : Measurable (fun y : ℝ × Fin n => frameZ a P H (pressureClamp H s y.1) b y.2) := by
    apply measurable_from_prod_countable_left
    intro l
    exact ((frame_contOn p a ha P H s hH0 hs b l).1.comp_continuous (pressureClamp_cont H s)
      (fun τ => pressureClamp_mem h0 τ)).measurable
  have hM : Measurable (fun y : ℝ × Fin n => sSup ((fun ξ => supportGap φ (frameCenter a P H b) ξ
      (frameZ a P H (pressureClamp H s y.1) b y.2) (metricRadius p)) '' S)) :=
    (supportGap_sup_continuous φ hφ (frameCenter a P H b) (metricRadius p) hR S hS).measurable.comp hZm
  refine hM.aemeasurable.congr ?_
  filter_upwards [hae] with y hy
  simp only [pressureClamp_eq hy]

/-- (PB2) Slope switch at a fixed link direction: `|⟨(0,Pv), ξ-ξ'⟩| = |⟨Z_i(s) - Z_l(s), ξ-ξ'⟩|/r` and `WP1` give
`∫ |⟨(0,Pv), ξ-ξ'⟩| dν_z ≤ (1/ρ_*)·(gaps of ξ, ξ' at the observed marks)`; for two groups `K, K'` having `z` among their tent points,
`ξ ∈ groupSlopes K`, `ξ' ∈ groupSlopes K'`: integral `≤ C L^A (U_K cost_K + U_{K'} cost_{K'})` (`gap_sup_integral` for both groups). -/
theorem slope_switch_cost (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ (P : CoordinateProj d) H s rho, (d = 1 ∨ d = 2) → LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ObservationLower p a H s c fam →
    ∀ b : Frame, ‖frameVec b‖ ≤ (p.N:ℝ)^(p.D+2) → ∀ φ : Space (d+1) → ℝ, ConvexLip φ →
    ∀ K ∈ groupKeys p a H s fam, ∀ K' ∈ groupKeys p a H s fam,
    ∀ z ∈ groupTentPoints p a H s fam K, z ∈ groupTentPoints p a H s fam K' →
    ∀ ξ ∈ groupSlopes p a P H s c fam K b φ, ∀ ξ' ∈ groupSlopes p a P H s c fam K' b φ,
      (∫ v, |inner ℝ (spaceTimeVector 0 (projection P v)) (ξ - ξ')| ∂directionLaw p a H s z.2 c z.1) ≤
        C * (logScale p.N) ^ A *
          (heightUnit K.scale * groupLabelCost p a P H s fam K b φ z.1 +
            heightUnit K'.scale * groupLabelCost p a P H s fam K' b φ z.1) := by
  obtain ⟨C7, A7, hC7, hA7, N7, hG7⟩ := gap_group_slopes D Delta sigma B c hD hDelta hσ hσ' hB hc
  obtain ⟨C8, A8, hC8, hA8, N8, hG8⟩ := gap_sup_integral D Delta sigma B c hD hDelta hσ hσ' hB hc
  obtain ⟨Nm, hmark⟩ := marked_ball_membership D hD
  obtain ⟨Ns, hsupp⟩ := observer_support_interior D Delta sigma B c hD hDelta hσ hσ' hB
  refine ⟨c⁻¹ * (C7 + C8), 8 / sigma + max A7 A8, mul_pos (inv_pos.2 hc) (by linarith),
    add_nonneg (div_nonneg (by norm_num) hσ.le) (le_trans hA7 (le_max_left _ _)),
    max (max (max N7 N8) (max Ns Nm)) 2, ?_⟩
  intro n d p a hfix hN full P H s rho hd12 hL fam hfam hobs b hb φ hφ K hK K' hK' z hzK hzK' ξ hξ ξ' hξ'
  have hN7 : N7 ≤ p.N := le_trans (le_trans (le_trans (le_max_left N7 N8)
    (le_max_left _ (max Ns Nm))) (le_max_left _ 2)) hN
  have hN8 : N8 ≤ p.N := le_trans (le_trans (le_trans (le_max_right N7 N8)
    (le_max_left _ (max Ns Nm))) (le_max_left _ 2)) hN
  have hNs : Ns ≤ p.N := le_trans (le_trans (le_trans (le_max_left Ns Nm)
    (le_max_right _ _)) (le_max_left _ 2)) hN
  have hNm : Nm ≤ p.N := le_trans (le_trans (le_trans (le_max_right Ns Nm)
    (le_max_right _ _)) (le_max_left _ 2)) hN
  have hN2 : 2 ≤ p.N := le_trans (le_max_right _ 2) hN
  unfold LongData at hL
  have ha : StressData p a := hL.1
  have hH : speedScale p H := hL.2.2.1
  have hs : s ∈ Icc 0 p.T := hL.2.2.2.1
  have hH0 : 0 < H := speedScale_pos hH
  have hLpos : 1 ≤ logScale p.N := one_le_logScale_of hN2
  have hLp : 0 < logScale p.N := lt_of_lt_of_le one_pos hLpos
  have hL0 : 0 ≤ logScale p.N := hLp.le
  have hσp : p.sigma = sigma := hfix.2.2.1
  have hκ0' : 0 ≤ metricKappa p := (frameKappa_le_radius p ha.valid).1.le
  have hball := hmark p a hfix.1 hNm ha P H s hH hs b hb
  have hR : 0 ≤ metricRadius p := by unfold metricRadius; positivity
  have hrad_pos : 0 < observationRadius p c := by
    unfold observationRadius tentEta
    rw [hσp]
    exact mul_pos hc (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hLp _) _)
  have hrad_inv : (observationRadius p c)⁻¹ = c⁻¹ * (logScale p.N) ^ (8 / sigma) := by
    unfold observationRadius tentEta
    rw [hσp, ← Real.rpow_mul hL0, show (-8:ℝ) * sigma⁻¹ = -(8 / sigma) by ring,
      Real.rpow_neg hL0, mul_inv, inv_inv]
  have hIm : ∀ G : GroupKey, MeasurableSet (groupInterior p a H s fam G) := fun G => by
    unfold groupInterior; exact measurableSet_Icc
  have hUp : ∀ G : GroupKey, 0 < heightUnit G.scale := fun G => by
    unfold heightUnit; positivity
  have hcK : IsCompact (groupSlopes p a P H s c fam K b φ) :=
    (ConvexProof.supportSlopes_compact hφ (groupBary p a P H s c fam K b)).2.1
  have hcK' : IsCompact (groupSlopes p a P H s c fam K' b φ) :=
    (ConvexProof.supportSlopes_compact hφ (groupBary p a P H s c fam K' b)).2.1
  have hlK : z.1 ∈ groupLabels p a H s fam K := tent_label_mem p a H s fam K z hzK
  have hlK' : z.1 ∈ groupLabels p a H s fam K' := tent_label_mem p a H s fam K' z hzK'
  have hcostK : 0 ≤ groupLabelCost p a P H s fam K b φ z.1 :=
    groupLabelCost_nonneg p a P H s fam K b φ hφ z.1 ha hH0 (hIm K) hκ0' (hUp K)
  have hcostK' : 0 ≤ groupLabelCost p a P H s fam K' b φ z.1 :=
    groupLabelCost_nonneg p a P H s fam K' b φ hφ z.1 ha hH0 (hIm K') hκ0' (hUp K')
  have hFm : MeasurableSet (observationFilter p a H s z.2 c z.1) :=
    norm_meas_filter ha H s z.2 c hH0 hs z.1
  have hnorm : normalizedObservation p a H s z.2 c z.1 =
      ((((observations p a H s z.2 z.1).restrict (observationFilter p a H s z.2 c z.1)) univ)⁻¹) •
      ((observations p a H s z.2 z.1).restrict (observationFilter p a H s z.2 c z.1)) := rfl
  have hae : ∀ᵐ y ∂(normalizedObservation p a H s z.2 c z.1),
      y ∈ observationFilter p a H s z.2 c z.1 := by
    rw [hnorm]
    exact Measure.ae_smul_measure (ae_restrict_mem (μ := observations p a H s z.2 z.1) hFm) _
  have hmass1 : normalizedObservation p a H s z.2 c z.1 univ ≤ 1 := by
    rw [hnorm, smul_apply, smul_eq_mul]
    exact ennreal_inv_mul_self_le_one _
  have hS : normalizedObservation p a H s z.2 c z.1 (Icc 0 (H * s) ×ˢ (univ : Set (Fin n)))ᶜ = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 hae)
    intro y hy hF
    exact hy ⟨hF.1, mem_univ _⟩
  have hae1 : ∀ᵐ y ∂(normalizedObservation p a H s z.2 c z.1), y.1 ∈ Icc 0 (H * s) :=
    hae.mono (fun y hy => hy.1)
  have hmeas := scaledN_aemeasurable p a ha hH hs z.1 _ hS
  set ν := normalizedObservation p a H s z.2 c z.1 with hν
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (observationRadius p c)⁻¹ := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; exact inv_nonneg.2 hrad_pos.le
  obtain ⟨GK, hGK⟩ : ∃ G : ℝ, G = C7 * logScale p.N ^ A7 * heightUnit K.scale *
      groupLabelCost p a P H s fam K b φ z.1 := ⟨_, rfl⟩
  obtain ⟨GK', hGK'⟩ : ∃ G : ℝ, G = C7 * logScale p.N ^ A7 * heightUnit K'.scale *
      groupLabelCost p a P H s fam K' b φ z.1 := ⟨_, rfl⟩
  obtain ⟨XK, hXK⟩ : ∃ X : ℝ, X = C8 * logScale p.N ^ A8 * heightUnit K.scale *
      groupLabelCost p a P H s fam K b φ z.1 := ⟨_, rfl⟩
  obtain ⟨XK', hXK'⟩ : ∃ X : ℝ, X = C8 * logScale p.N ^ A8 * heightUnit K'.scale *
      groupLabelCost p a P H s fam K' b φ z.1 := ⟨_, rfl⟩
  obtain ⟨SK, hSK⟩ : ∃ f : ℝ × Fin n → ℝ, ∀ y, f y = sSup ((fun ξ => supportGap φ (frameCenter a P H b) ξ
      (frameZ a P H y.1 b y.2) (metricRadius p)) '' groupSlopes p a P H s c fam K b φ) :=
    ⟨fun y => sSup ((fun ξ => supportGap φ (frameCenter a P H b) ξ
      (frameZ a P H y.1 b y.2) (metricRadius p)) '' groupSlopes p a P H s c fam K b φ), fun y => rfl⟩
  obtain ⟨SK', hSK'⟩ : ∃ f : ℝ × Fin n → ℝ, ∀ y, f y = sSup ((fun ξ => supportGap φ (frameCenter a P H b) ξ
      (frameZ a P H y.1 b y.2) (metricRadius p)) '' groupSlopes p a P H s c fam K' b φ) :=
    ⟨fun y => sSup ((fun ξ => supportGap φ (frameCenter a P H b) ξ
      (frameZ a P H y.1 b y.2) (metricRadius p)) '' groupSlopes p a P H s c fam K' b φ), fun y => rfl⟩
  -- pointwise bound on the observation
  have hpt : ∀ y ∈ observationFilter p a H s z.2 c z.1,
      ENNReal.ofReal (|inner ℝ (spaceTimeVector 0 (projection P (scaledN a H y.1 z.1 y.2))) (ξ - ξ')|) ≤
        ENNReal.ofReal (κ * (GK + GK')) +
          (ENNReal.ofReal κ * ENNReal.ofReal (SK y) + ENNReal.ofReal κ * ENNReal.ofReal (SK' y)) := by
    intro y hy
    have hy1 : y.1 ∈ Icc 0 (H * s) := hy.1
    have hyK : y.1 ∈ groupInterior p a H s fam K :=
      (hsupp p a hfix hNs full H s rho hL fam hfam K hK z hzK hy).1
    have hyK' : y.1 ∈ groupInterior p a H s fam K' :=
      (hsupp p a hfix hNs full H s rho hL fam hfam K' hK' z hzK' hy).1
    have hr : observationRadius p c < scaledR a H y.1 z.1 y.2 := hy.2.2.2.2
    have hrpos : 0 < scaledR a H y.1 z.1 y.2 := lt_trans hrad_pos hr
    have hrinv : (scaledR a H y.1 z.1 y.2)⁻¹ ≤ κ := by
      rw [hκ]; exact inv_anti₀ hrad_pos hr.le
    have hzi : frameZ a P H y.1 b z.1 ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p) :=
      hball y.1 hy1 z.1
    have hzl : frameZ a P H y.1 b y.2 ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p) :=
      hball y.1 hy1 y.2
    have gK : ∀ ξ0 ∈ groupSlopes p a P H s c fam K b φ,
        supportGap φ (frameCenter a P H b) ξ0 (frameZ a P H y.1 b z.1) (metricRadius p) ≤ GK := by
      intro ξ0 hξ0
      rw [hGK]
      exact hG7 p a hfix hN7 full P H s rho hd12 hL fam hfam hobs K hK b hb φ hφ z.1 hlK y.1 hyK ξ0 hξ0
    have gK' : ∀ ξ0 ∈ groupSlopes p a P H s c fam K' b φ,
        supportGap φ (frameCenter a P H b) ξ0 (frameZ a P H y.1 b z.1) (metricRadius p) ≤ GK' := by
      intro ξ0 hξ0
      rw [hGK']
      exact hG7 p a hfix hN7 full P H s rho hd12 hL fam hfam hobs K' hK' b hb φ hφ z.1 hlK' y.1 hyK' ξ0 hξ0
    have hsK : ∀ ξ0 ∈ groupSlopes p a P H s c fam K b φ,
        supportGap φ (frameCenter a P H b) ξ0 (frameZ a P H y.1 b y.2) (metricRadius p) ≤ SK y := by
      intro ξ0 hξ0
      rw [hSK]
      exact le_csSup (supportGap_sup_bdd φ hφ (frameCenter a P H b) (metricRadius p) hR _ hcK _)
        ⟨ξ0, hξ0, rfl⟩
    have hsK' : ∀ ξ0 ∈ groupSlopes p a P H s c fam K' b φ,
        supportGap φ (frameCenter a P H b) ξ0 (frameZ a P H y.1 b y.2) (metricRadius p) ≤ SK' y := by
      intro ξ0 hξ0
      rw [hSK']
      exact le_csSup (supportGap_sup_bdd φ hφ (frameCenter a P H b) (metricRadius p) hR _ hcK' _)
        ⟨ξ0, hξ0, rfl⟩
    have hdiff := slope_difference_gap φ hφ (frameCenter a P H b) (metricRadius p)
      (frameZ a P H y.1 b z.1) (frameZ a P H y.1 b y.2) ξ ξ' hzi hzl
    have hB' : |inner ℝ (ξ - ξ') (frameZ a P H y.1 b z.1 - frameZ a P H y.1 b y.2)| ≤
        GK + SK y + (GK' + SK' y) := by
      have g1 := gK ξ hξ
      have g2 := hsK ξ hξ
      have g3 := gK' ξ' hξ'
      have g4 := hsK' ξ' hξ'
      linarith
    have hchord := chord_inner_le ξ ξ' (frameZ a P H y.1 b z.1) (frameZ a P H y.1 b y.2)
      (spaceTimeVector 0 (projection P (scaledN a H y.1 z.1 y.2))) (scaledR a H y.1 z.1 y.2) κ
      (GK + SK y + (GK' + SK' y)) hrpos hrinv (frameZ_chord_w a P H y.1 b z.1 y.2) hB'
    have hreal : |inner ℝ (spaceTimeVector 0 (projection P (scaledN a H y.1 z.1 y.2))) (ξ - ξ')| ≤
        κ * (GK + SK y + (GK' + SK' y)) := by
      rw [real_inner_comm]; exact hchord
    exact slope_ennreal_bound _ κ GK (SK y) GK' (SK' y) hκ0 hreal
  -- measurability and integrals of the partner suprema
  have hSKm : AEMeasurable (fun y : ℝ × Fin n => SK y) ν :=
    (partner_sup_aemeasurable p a ha H s hH0 hs P b φ hφ _ hcK ν hae1).congr
      (ae_of_all _ fun y => (hSK y).symm)
  have hSKm' : AEMeasurable (fun y : ℝ × Fin n => ENNReal.ofReal κ * ENNReal.ofReal (SK y)) ν :=
    (hSKm.ennreal_ofReal).const_mul _
  have hintK : ∫⁻ y, ENNReal.ofReal (SK y) ∂ν ≤ ENNReal.ofReal XK := by
    rw [hXK]
    simpa only [hSK] using hG8 p a hfix hN8 full P H s rho hd12 hL fam hfam hobs K hK b hb φ hφ z.1 hlK z hzK
  have hintK' : ∫⁻ y, ENNReal.ofReal (SK' y) ∂ν ≤ ENNReal.ofReal XK' := by
    rw [hXK']
    simpa only [hSK'] using hG8 p a hfix hN8 full P H s rho hd12 hL fam hfam hobs K' hK' b hb φ hφ z.1 hlK' z hzK'
  -- nonnegativity of the constants
  have hnn : ∀ (Cc A U cc : ℝ), 0 ≤ Cc → 0 ≤ U → 0 ≤ cc → 0 ≤ Cc * logScale p.N ^ A * U * cc :=
    fun Cc A U cc h1 h2 h3 => mul_nonneg (mul_nonneg (mul_nonneg h1 (Real.rpow_nonneg hL0 _)) h2) h3
  have hGK0 : 0 ≤ GK := by rw [hGK]; exact hnn _ _ _ _ hC7.le (hUp K).le hcostK
  have hGK0' : 0 ≤ GK' := by rw [hGK']; exact hnn _ _ _ _ hC7.le (hUp K').le hcostK'
  have hXK0 : 0 ≤ XK := by rw [hXK]; exact hnn _ _ _ _ hC8.le (hUp K).le hcostK
  have hXK0' : 0 ≤ XK' := by rw [hXK']; exact hnn _ _ _ _ hC8.le (hUp K').le hcostK'
  have hA_nn : 0 ≤ κ * (GK + GK') := mul_nonneg hκ0 (add_nonneg hGK0 hGK0')
  have hB_nn : 0 ≤ κ * XK + κ * XK' := add_nonneg (mul_nonneg hκ0 hXK0) (mul_nonneg hκ0 hXK0')
  have hX_nn : 0 ≤ κ * (GK + GK') + (κ * XK + κ * XK') := add_nonneg hA_nn hB_nn
  have e1 : ENNReal.ofReal (κ * XK) = ENNReal.ofReal κ * ENNReal.ofReal XK := ENNReal.ofReal_mul hκ0
  have e2 : ENNReal.ofReal (κ * XK') = ENNReal.ofReal κ * ENNReal.ofReal XK' := ENNReal.ofReal_mul hκ0
  have hconv : ENNReal.ofReal (κ * (GK + GK') + (κ * XK + κ * XK')) =
      ENNReal.ofReal (κ * (GK + GK')) +
        (ENNReal.ofReal κ * ENNReal.ofReal XK + ENNReal.ofReal κ * ENNReal.ofReal XK') := by
    rw [ENNReal.ofReal_add hA_nn hB_nn, ENNReal.ofReal_add (mul_nonneg hκ0 hXK0) (mul_nonneg hκ0 hXK0'),
      e1, e2]
  -- the lintegral over the observation
  have hlint : ∫⁻ y, ENNReal.ofReal (|inner ℝ (spaceTimeVector 0 (projection P (scaledN a H y.1 z.1 y.2))) (ξ - ξ')|)
      ∂ν ≤ ENNReal.ofReal (κ * (GK + GK') + (κ * XK + κ * XK')) := by
    rw [hconv]
    calc ∫⁻ y, ENNReal.ofReal (|inner ℝ (spaceTimeVector 0 (projection P (scaledN a H y.1 z.1 y.2))) (ξ - ξ')|) ∂ν
        ≤ ∫⁻ y, (ENNReal.ofReal (κ * (GK + GK')) +
            (ENNReal.ofReal κ * ENNReal.ofReal (SK y) + ENNReal.ofReal κ * ENNReal.ofReal (SK' y))) ∂ν :=
          lintegral_mono_ae (hae.mono fun y hy => hpt y hy)
      _ = ∫⁻ y, ENNReal.ofReal (κ * (GK + GK')) ∂ν +
          (∫⁻ y, ENNReal.ofReal κ * ENNReal.ofReal (SK y) ∂ν +
            ∫⁻ y, ENNReal.ofReal κ * ENNReal.ofReal (SK' y) ∂ν) := by
          rw [lintegral_add_left measurable_const, lintegral_add_left' hSKm']
      _ = ENNReal.ofReal (κ * (GK + GK')) * ν univ +
          (ENNReal.ofReal κ * ∫⁻ y, ENNReal.ofReal (SK y) ∂ν +
            ENNReal.ofReal κ * ∫⁻ y, ENNReal.ofReal (SK' y) ∂ν) := by
          rw [lintegral_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (κ * (GK + GK')) +
          (ENNReal.ofReal κ * ENNReal.ofReal XK + ENNReal.ofReal κ * ENNReal.ofReal XK') :=
          add_le_add (mul_le_of_le_one_right zero_le hmass1)
            (add_le_add (mul_le_mul' le_rfl hintK) (mul_le_mul' le_rfl hintK'))
  -- change of variables and the constant comparison
  unfold directionLaw
  refine le_trans (integral_map_le_lintegral_w ν (fun y => scaledN a H y.1 z.1 y.2) hmeas
    (fun v => |inner ℝ (spaceTimeVector 0 (projection P v)) (ξ - ξ')|) (fun v => abs_nonneg _)
    _ hX_nn hlint) ?_
  have hLM7 : logScale p.N ^ A7 ≤ logScale p.N ^ (max A7 A8) :=
    Real.rpow_le_rpow_of_exponent_le hLpos (le_max_left _ _)
  have hLM8 : logScale p.N ^ A8 ≤ logScale p.N ^ (max A7 A8) :=
    Real.rpow_le_rpow_of_exponent_le hLpos (le_max_right _ _)
  have hTK : 0 ≤ heightUnit K.scale * groupLabelCost p a P H s fam K b φ z.1 := mul_nonneg (hUp K).le hcostK
  have hTK' : 0 ≤ heightUnit K'.scale * groupLabelCost p a P H s fam K' b φ z.1 :=
    mul_nonneg (hUp K').le hcostK'
  have hGX : GK + XK ≤ (C7 + C8) * logScale p.N ^ (max A7 A8) *
      (heightUnit K.scale * groupLabelCost p a P H s fam K b φ z.1) := by
    rw [hGK, hXK]
    calc C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ z.1 +
          C8 * logScale p.N ^ A8 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ z.1
        = (C7 * logScale p.N ^ A7 + C8 * logScale p.N ^ A8) *
            (heightUnit K.scale * groupLabelCost p a P H s fam K b φ z.1) := by ring
      _ ≤ (C7 * logScale p.N ^ (max A7 A8) + C8 * logScale p.N ^ (max A7 A8)) *
            (heightUnit K.scale * groupLabelCost p a P H s fam K b φ z.1) :=
          mul_le_mul_of_nonneg_right
            (add_le_add (mul_le_mul_of_nonneg_left hLM7 hC7.le) (mul_le_mul_of_nonneg_left hLM8 hC8.le)) hTK
      _ = _ := by ring
  have hGX' : GK' + XK' ≤ (C7 + C8) * logScale p.N ^ (max A7 A8) *
      (heightUnit K'.scale * groupLabelCost p a P H s fam K' b φ z.1) := by
    rw [hGK', hXK']
    calc C7 * logScale p.N ^ A7 * heightUnit K'.scale * groupLabelCost p a P H s fam K' b φ z.1 +
          C8 * logScale p.N ^ A8 * heightUnit K'.scale * groupLabelCost p a P H s fam K' b φ z.1
        = (C7 * logScale p.N ^ A7 + C8 * logScale p.N ^ A8) *
            (heightUnit K'.scale * groupLabelCost p a P H s fam K' b φ z.1) := by ring
      _ ≤ (C7 * logScale p.N ^ (max A7 A8) + C8 * logScale p.N ^ (max A7 A8)) *
            (heightUnit K'.scale * groupLabelCost p a P H s fam K' b φ z.1) :=
          mul_le_mul_of_nonneg_right
            (add_le_add (mul_le_mul_of_nonneg_left hLM7 hC7.le) (mul_le_mul_of_nonneg_left hLM8 hC8.le)) hTK'
      _ = _ := by ring
  have hκe : κ = c⁻¹ * logScale p.N ^ (8 / sigma) := by rw [hκ, hrad_inv]
  have hpow : logScale p.N ^ (8 / sigma + max A7 A8) =
      logScale p.N ^ (8 / sigma) * logScale p.N ^ (max A7 A8) := Real.rpow_add hLp _ _
  calc κ * (GK + GK') + (κ * XK + κ * XK')
      = κ * ((GK + XK) + (GK' + XK')) := by ring
    _ ≤ κ * (((C7 + C8) * logScale p.N ^ (max A7 A8) * (heightUnit K.scale * groupLabelCost p a P H s fam K b φ z.1)) +
          ((C7 + C8) * logScale p.N ^ (max A7 A8) * (heightUnit K'.scale * groupLabelCost p a P H s fam K' b φ z.1))) :=
        mul_le_mul_of_nonneg_left (add_le_add hGX hGX') hκ0
    _ = c⁻¹ * (C7 + C8) * logScale p.N ^ (8 / sigma + max A7 A8) *
          (heightUnit K.scale * groupLabelCost p a P H s fam K b φ z.1 +
            heightUnit K'.scale * groupLabelCost p a P H s fam K' b φ z.1) := by
        rw [hκe, hpow]; ring

end RepulsiveChaos
