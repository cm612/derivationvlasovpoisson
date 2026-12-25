module
public import RepulsiveChaos.Long.Affine.Gap

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Classical

/-- (GB6 error integral) For a tent point `z` of a group and label `i`, with `κ = metricKappa`, `M ≥ 0`, the observed-mark integral of
`κ + 2M·(6U ∫_interior metricKinetic_i) + 2M·metricChord_i(clamp y.1, y.2)` against the normalized observation is at most
`C L^8 U groupLabelCost_i`. This is `gap_observed_anchor_slope` without the pointwise gap step (the gap is bounded pointwise by this integrand). -/
theorem gap_error_integral (D Delta sigma B c M : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) (hc : 0 < c) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ (P : CoordinateProj d) H s rho, (d = 1 ∨ d = 2) → LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ObservationLower p a H s c fam →
    ∀ K ∈ groupKeys p a H s fam, ∀ b : Frame, ‖frameVec b‖ ≤ (p.N:ℝ)^(p.D+2) →
    ∀ φ : Space (d+1) → ℝ, ConvexLip φ → ∀ i ∈ groupLabels p a H s fam K,
    ∀ z ∈ groupTentPoints p a H s fam K,
      (∫⁻ y, ENNReal.ofReal (metricKappa p + 2 * M * (6 * heightUnit K.scale *
          ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) +
          2 * M * metricChord p a P H (pressureClamp H s y.1) b φ i y.2)
        ∂normalizedObservation p a H s z.2 c z.1) ≤
      ENNReal.ofReal (C * (logScale p.N) ^ (8:ℝ) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) := by
  obtain ⟨Cg, hCg, Ng, hobsD⟩ := observer_density_pointwise D Delta sigma B c hD hDelta hσ hσ' hB
  obtain ⟨Ns, hsupp⟩ := observer_support_interior D Delta sigma B c hD hDelta hσ hσ' hB
  obtain ⟨Nt, htent⟩ := tent_point_mass D Delta sigma B c hD hDelta hσ hσ' hB hc
  obtain ⟨Nm, hmark⟩ := marked_ball_membership D hD
  have hκo : 0 < obsKappa := by unfold obsKappa longTheta; norm_num
  refine ⟨(1 + 12 * M) + 2 * M * Cg / (5 * obsKappa), ?_, max (max Ng Ns) (max (max Nt Nm) 2), ?_⟩
  · have h0 : 0 ≤ 2 * M * Cg / (5 * obsKappa) :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM) hCg.le) (by linarith)
    linarith
  intro n d p a hfix hN full P H s rho hd12 hL fam hfam hobs K hK b hb φ hφ i hi z hz
  have hN1 := le_trans (le_max_left (max Ng Ns) (max (max Nt Nm) 2)) hN
  have hN2 := le_trans (le_max_right (max Ng Ns) (max (max Nt Nm) 2)) hN
  have hNg : Ng ≤ p.N := le_trans (le_max_left Ng Ns) hN1
  have hNs : Ns ≤ p.N := le_trans (le_max_right Ng Ns) hN1
  have hNt : Nt ≤ p.N := le_trans (le_trans (le_max_left Nt Nm) (le_max_left _ 2)) hN2
  have hNm : Nm ≤ p.N := le_trans (le_trans (le_max_right Nt Nm) (le_max_left _ 2)) hN2
  have hN2' : 2 ≤ p.N := le_trans (le_max_right _ 2) hN2
  unfold LongData at hL
  have ha : StressData p a := hL.1
  have hH : speedScale p H := hL.2.2.1
  have hs : s ∈ Icc 0 p.T := hL.2.2.2.1
  have hrho : rho ∈ Icc (1/2:ℝ) 1 := hL.2.2.2.2.1
  have hH0 : 0 < H := speedScale_pos hH
  have hLpos : 1 ≤ logScale p.N := one_le_logScale_of hN2'
  obtain ⟨hκpos, hκR⟩ := frameKappa_le_radius p ha.valid
  have hball := hmark p a hfix.1 hNm ha P H s hH hs b hb
  obtain ⟨-, -, -, hlo, hhi, hsubB⟩ := group_base_bounds p a ha H s rho hH hs fam hfam K hK
  have hU : 0 < heightUnit K.scale := by unfold heightUnit; positivity
  have hL2 : 0 ≤ (logScale p.N) ^ 2 := sq_nonneg _
  have hIsub : groupInterior p a H s fam K ⊆ Icc 0 (H * s) := by
    intro x hx
    unfold groupInterior at hx
    exact hsubB ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hIconv : ∀ x ∈ groupInterior p a H s fam K, ∀ y ∈ groupInterior p a H s fam K,
      uIcc x y ⊆ groupInterior p a H s fam K := by
    intro x hx y hy
    unfold groupInterior at hx hy ⊢
    exact Set.uIcc_subset_Icc hx hy
  have hIlen : ∀ x ∈ groupInterior p a H s fam K, ∀ y ∈ groupInterior p a H s fam K,
      |x - y| ≤ 6 * heightUnit K.scale := by
    intro x hx y hy
    unfold groupInterior at hx hy
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hIm : MeasurableSet (groupInterior p a H s fam K) := by
    unfold groupInterior; exact measurableSet_Icc
  have hIcomp : IsCompact (groupInterior p a H s fam K) := by
    unfold groupInterior; exact isCompact_Icc
  have hIK : IntegrableOn (fun τ => metricKinetic p a P H τ b φ i) (groupInterior p a H s fam K) :=
    ((metricKinetic_cont p a ha P H s hH hs b φ hφ i).mono hIsub).integrableOn_compact hIcomp
  have hmwI : ∀ j : Fin n, IntegrableOn (fun τ => markedWeight p a H τ i j * metricChord p a P H τ b φ i j)
      (groupInterior p a H s fam K) := fun j =>
    IntegrableOn.mul_continuousOn ((markedWeight_integrableOn ha hH hs i j).mono_set hIsub)
      ((metricChord_contOn ha P hH hs b hφ i j).mono hIsub) hIcomp
  have hSI : IntegrableOn (fun τ => ∑ j, markedWeight p a H τ i j * metricChord p a P H τ b φ i j)
      (groupInterior p a H s fam K) :=
    integrable_finsetSum _ (fun j _ => hmwI j)
  have hKint0 : 0 ≤ ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i :=
    setIntegral_nonneg hIm (fun τ _ => metricKinetic_nn p a P H τ b φ hφ i)
  have hSint0 : 0 ≤ ∫ τ in groupInterior p a H s fam K, ∑ j, markedWeight p a H τ i j * metricChord p a P H τ b φ i j :=
    setIntegral_nonneg hIm (fun τ _ => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (markedWeight_nonneg_on ha hH0 τ i j) (metricChord_nn p a P H τ b φ hφ i j)))
  have hGdec : groupLabelCost p a P H s fam K b φ i =
      metricKappa p / heightUnit K.scale + (∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) +
        (∫ τ in groupInterior p a H s fam K, ∑ j, markedWeight p a H τ i j * metricChord p a P H τ b φ i j) := by
    unfold groupLabelCost
    rw [integral_add hIK hSI, add_assoc]
  have hobsPt := hobsD p a hfix hNg full H s rho hL fam hfam K hK z hz i hi
  have hsuppPt := hsupp p a hfix hNs full H s rho hL fam hfam K hK z hz
  have hmassPt := htent p a hfix hNt ha H s rho hH hs hrho fam hfam hobs K hK z hz
  have hFm : MeasurableSet (observationFilter p a H s z.2 c z.1) := norm_meas_filter ha H s z.2 c hH0 hs z.1
  have hdensm : Measurable (fun y : ℝ × Fin n => ENNReal.ofReal (observationDensity p a H s z.2 z.1 y)) := by
    apply Measurable.ennreal_ofReal
    apply measurable_from_prod_countable_left
    intro k
    exact observationDensity_section_measurable p a ha H s z.2 hH0 hs z.1 k
  have hdw : ∀ y ∈ observationFilter p a H s z.2 c z.1,
      observationDensity p a H s z.2 z.1 y ≤
        Cg * heightUnit K.scale / tentEta p * markedWeight p a H (pressureClamp H s y.1) i y.2 := by
    intro y hy
    have hy' := hy
    unfold observationFilter at hy'
    obtain ⟨hy1, hy2, -⟩ := hy'
    have hyI : y.1 ∈ groupInterior p a H s fam K := (hsuppPt hy).1
    unfold observationDensity
    rw [if_pos ⟨hy1, hy2⟩, pressureClamp_eq hy1]
    exact hobsPt y hy hyI
  have hν_eq : (observations p a H s z.2 z.1).restrict (observationFilter p a H s z.2 c z.1) =
      ((observationBase n).restrict (observationFilter p a H s z.2 c z.1)).withDensity
        (fun y => ENNReal.ofReal (observationDensity p a H s z.2 z.1 y)) := by
    unfold observations
    rw [restrict_withDensity hFm]
  have hmass' : ENNReal.ofReal (5 * obsKappa) ≤
      ((observations p a H s z.2 z.1).restrict (observationFilter p a H s z.2 c z.1)) univ := by
    rw [Measure.restrict_apply_univ]; exact hmassPt
  have hκo' : 0 < 5 * obsKappa := by linarith
  have hη : 0 < tentEta p := by
    unfold tentEta; exact Real.rpow_pos_of_pos (by linarith) _
  have hη1 : 1 / tentEta p = logScale p.N ^ (8:ℝ) := by
    unfold tentEta; rw [Real.rpow_neg (by linarith), one_div, inv_inv]
  have h8 : logScale p.N ^ (8:ℝ) = logScale p.N ^ 8 := by
    rw [show (8:ℝ) = ((8:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have hCw : Cg * heightUnit K.scale / tentEta p = Cg * heightUnit K.scale * logScale p.N ^ (8:ℝ) := by
    rw [div_eq_mul_one_div, hη1]
  have hwχ : Measurable (fun y : ℝ × Fin n =>
      (Cg * heightUnit K.scale / tentEta p * markedWeight p a H (pressureClamp H s y.1) i y.2) *
        metricChord p a P H (pressureClamp H s y.1) b φ i y.2) := by
    apply measurable_from_prod_countable_left
    intro l
    exact ((markedWeight_clamp_measurable ha P hH hs i l).const_mul _).mul
      (metricChord_clamp_measurable ha P hH hs b hφ i l)
  have hcore := gb6_core (groupInterior p a H s fam K) (observationFilter p a H s z.2 c z.1) hFm
    (fun y hy => hsuppPt hy) (fun y => observationDensity p a H s z.2 z.1 y)
    (fun y => Cg * heightUnit K.scale / tentEta p * markedWeight p a H (pressureClamp H s y.1) i y.2)
    (fun y => metricChord p a P H (pressureClamp H s y.1) b φ i y.2)
    hdensm hwχ (fun y => metricChord_nn p a P H _ b φ hφ i y.2) hdw
    ((observations p a H s z.2 z.1).restrict (observationFilter p a H s z.2 c z.1)) hν_eq
    (5 * obsKappa) hκo' hmass'
    (metricKappa p + 2 * M * (6 * heightUnit K.scale * ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i))
    (2 * M) (by
      have h1 := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hM)
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) hU.le)) hKint0
      linarith [hκpos]) (by linarith)
  have hcnn : 0 ≤ 2 * M * (Cg * heightUnit K.scale / tentEta p) :=
    mul_nonneg (by linarith) (div_nonneg (mul_nonneg hCg.le hU.le) hη.le)
  have hl : ∀ l : Fin n, ∫⁻ u in groupInterior p a H s fam K,
      ENNReal.ofReal (2 * M * ((Cg * heightUnit K.scale / tentEta p * markedWeight p a H (pressureClamp H s u) i l) *
        metricChord p a P H (pressureClamp H s u) b φ i l)) =
      ENNReal.ofReal (∫ u in groupInterior p a H s fam K,
        (2 * M * (Cg * heightUnit K.scale / tentEta p)) * (markedWeight p a H u i l * metricChord p a P H u b φ i l)) := by
    intro l
    have hfi : IntegrableOn (fun u => (2 * M * (Cg * heightUnit K.scale / tentEta p)) *
        (markedWeight p a H u i l * metricChord p a P H u b φ i l)) (groupInterior p a H s fam K) :=
      (hmwI l).const_mul _
    have hnn : 0 ≤ᵐ[volume.restrict (groupInterior p a H s fam K)] (fun u =>
        (2 * M * (Cg * heightUnit K.scale / tentEta p)) *
          (markedWeight p a H u i l * metricChord p a P H u b φ i l)) := by
      refine (ae_restrict_iff' hIm).2 (ae_of_all _ (fun u hu => ?_))
      exact mul_nonneg hcnn (mul_nonneg (markedWeight_nonneg_on ha hH0 u i l) (metricChord_nn p a P H u b φ hφ i l))
    rw [ofReal_integral_eq_lintegral_ofReal hfi hnn]
    refine setLIntegral_congr_fun hIm (fun u hu => ?_)
    rw [pressureClamp_eq (hIsub hu)]
    congr 1
    ring
  have hnnl : ∀ l : Fin n, 0 ≤ ∫ u in groupInterior p a H s fam K,
      (2 * M * (Cg * heightUnit K.scale / tentEta p)) * (markedWeight p a H u i l * metricChord p a P H u b φ i l) :=
    fun l => setIntegral_nonneg hIm (fun u _ => mul_nonneg hcnn
      (mul_nonneg (markedWeight_nonneg_on ha hH0 u i l) (metricChord_nn p a P H u b φ hφ i l)))
  have hsum : ∑ l : Fin n, ENNReal.ofReal (∫ u in groupInterior p a H s fam K,
      (2 * M * (Cg * heightUnit K.scale / tentEta p)) * (markedWeight p a H u i l * metricChord p a P H u b φ i l)) =
      ENNReal.ofReal ((2 * M * (Cg * heightUnit K.scale / tentEta p)) *
        ∫ τ in groupInterior p a H s fam K, ∑ j, markedWeight p a H τ i j * metricChord p a P H τ b φ i j) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ => hnnl l)]
    congr 1
    calc ∑ l : Fin n, ∫ u in groupInterior p a H s fam K,
          (2 * M * (Cg * heightUnit K.scale / tentEta p)) * (markedWeight p a H u i l * metricChord p a P H u b φ i l)
        = ∑ l : Fin n, (2 * M * (Cg * heightUnit K.scale / tentEta p)) *
            ∫ u in groupInterior p a H s fam K, (markedWeight p a H u i l * metricChord p a P H u b φ i l) :=
          Finset.sum_congr rfl (fun l _ => integral_const_mul _ _)
      _ = (2 * M * (Cg * heightUnit K.scale / tentEta p)) *
            ∑ l : Fin n, ∫ u in groupInterior p a H s fam K, (markedWeight p a H u i l * metricChord p a P H u b φ i l) :=
          (Finset.mul_sum _ _ _).symm
      _ = (2 * M * (Cg * heightUnit K.scale / tentEta p)) *
            ∫ u in groupInterior p a H s fam K, ∑ l : Fin n, (markedWeight p a H u i l * metricChord p a P H u b φ i l) := by
          rw [integral_finsetSum _ (fun l _ => hmwI l)]
  have hreal : metricKappa p + 2 * M * (6 * heightUnit K.scale *
        ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) +
      (5 * obsKappa)⁻¹ * ((2 * M * (Cg * heightUnit K.scale / tentEta p)) *
        ∫ τ in groupInterior p a H s fam K, ∑ j, markedWeight p a H τ i j * metricChord p a P H τ b φ i j) ≤
      ((1 + 12 * M) + 2 * M * Cg / (5 * obsKappa)) * (logScale p.N) ^ (8:ℝ) *
        heightUnit K.scale * groupLabelCost p a P H s fam K b φ i := by
    rw [hCw, h8]
    have key := gb6_real (metricKappa p) (heightUnit K.scale)
      (∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i)
      (∫ τ in groupInterior p a H s fam K, ∑ j, markedWeight p a H τ i j * metricChord p a P H τ b φ i j)
      (groupLabelCost p a P H s fam K b φ i) M (M) Cg (obsKappa) (logScale p.N)
      hU hκpos.le hKint0 hSint0 hGdec hM le_rfl hCg.le hκo hLpos
    calc metricKappa p + 2 * M * (6 * heightUnit K.scale *
          ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) +
        (5 * obsKappa)⁻¹ * ((2 * M * (Cg * heightUnit K.scale * logScale p.N ^ 8)) *
          ∫ τ in groupInterior p a H s fam K, ∑ j, markedWeight p a H τ i j * metricChord p a P H τ b φ i j)
        = metricKappa p + 12 * M * (heightUnit K.scale *
            ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) +
          2 * M * (Cg * heightUnit K.scale * logScale p.N ^ 8 *
            ∫ τ in groupInterior p a H s fam K, ∑ j, markedWeight p a H τ i j * metricChord p a P H τ b φ i j) /
            (5 * obsKappa) := by ring
      _ ≤ _ := key
  have hnorm : normalizedObservation p a H s z.2 c z.1 =
      ((((observations p a H s z.2 z.1).restrict (observationFilter p a H s z.2 c z.1)) univ)⁻¹) •
        ((observations p a H s z.2 z.1).restrict (observationFilter p a H s z.2 c z.1)) := rfl
  rw [hnorm]
  refine le_trans hcore ?_
  simp only [hl]
  rw [hsum]
  have hinv : ((((observations p a H s z.2 z.1).restrict (observationFilter p a H s z.2 c z.1)) univ)⁻¹) ≤
      ENNReal.ofReal (5 * obsKappa)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hκo']
    exact ENNReal.inv_le_inv.2 hmass'
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hinv zero_le)) ?_
  have hK0nn : 0 ≤ metricKappa p + 2 * M * (6 * heightUnit K.scale *
      ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) :=
    add_nonneg hκpos.le (mul_nonneg (by linarith) (mul_nonneg (mul_nonneg (by norm_num) hU.le) hKint0))
  have hcS : 0 ≤ (2 * M * (Cg * heightUnit K.scale / tentEta p)) *
      ∫ τ in groupInterior p a H s fam K, ∑ j, markedWeight p a H τ i j * metricChord p a P H τ b φ i j :=
    mul_nonneg hcnn hSint0
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 hκo'.le), ← ENNReal.ofReal_add hK0nn (mul_nonneg (inv_nonneg.2 hκo'.le) hcS)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Inverse of a mass times the mass is at most one. -/
theorem ennreal_inv_mul_self_le_one (a : ENNReal) : a⁻¹ * a ≤ 1 := by
  rcases eq_or_ne a 0 with rfl | h0
  · simp
  rcases eq_or_ne a ⊤ with rfl | ht
  · simp
  exact (ENNReal.inv_mul_cancel h0 ht).le

/-- The kinetic cost along a path inside an interval `I`: `|x - t| ∫_{[t,x]} f ≤ Lw ∫_I f`. -/
theorem kin_path_le (f : ℝ → ℝ) (hf0 : ∀ τ, 0 ≤ f τ) (I : Set ℝ)
    (hIK : IntegrableOn f I) (hIconv : ∀ x ∈ I, ∀ y ∈ I, uIcc x y ⊆ I) (x t Lw : ℝ)
    (hx : x ∈ I) (ht : t ∈ I) (hlen : |x - t| ≤ Lw) :
    |x - t| * (∫ τ in uIcc t x, f τ) ≤ Lw * ∫ τ in I, f τ := by
  have hX : ∫ τ in uIcc t x, f τ ≤ ∫ τ in I, f τ :=
    setIntegral_mono_set hIK (ae_of_all _ (fun τ => hf0 τ))
      (ae_of_all _ (fun τ hτ => hIconv t ht x hx hτ))
  have hX0 : 0 ≤ ∫ τ in uIcc t x, f τ := setIntegral_nonneg measurableSet_uIcc (fun τ _ => hf0 τ)
  exact mul_le_mul hlen hX hX0 (le_trans (abs_nonneg _) hlen)

/-- The gap at `w` is bounded by the gap at `x` plus the squared difference (first conjunct of the pair estimate). -/
theorem gap_pair_of_diff {d : ℕ} (φ : Space d → ℝ) (hφ : ConvexLip φ) (c : Space d) (R κ : ℝ) (hκ : 0 ≤ κ)
    (ξ x w : Space d) (hx : x ∈ Metric.closedBall c R) (hw : w ∈ Metric.closedBall c R) (T C : ℝ)
    (hd : (gapMetric φ c ξ x R κ - gapMetric φ c ξ w R κ) ^ 2 ≤ C * T) :
    supportGap φ c ξ w R + κ ≤ 2 * (supportGap φ c ξ x R + κ) + 2 * C * T := by
  have hx2 := gapMetric_sq_eq φ hφ c R κ hκ ξ x hx
  have hw2 := gapMetric_sq_eq φ hφ c R κ hκ ξ w hw
  set X := gapMetric φ c ξ x R κ
  set W := gapMetric φ c ξ w R κ
  nlinarith [sq_nonneg (2 * X - W), hd, hx2, hw2]

/-- Continuity of the support gap in the point. -/
theorem supportGap_continuous {d : ℕ} (φ : Space d → ℝ) (hφ : ConvexLip φ) (c : Space d) (R : ℝ)
    (ξ : Space d) : Continuous (fun z => supportGap φ c ξ z R) := by
  have hφc : Continuous φ := hφ.2.continuous
  unfold supportGap
  fun_prop

/-- Integrability of the support gap along a bounded measurable path. -/
theorem supportGap_integrable {β : Type*} [MeasurableSpace β] (μ : Measure β) [IsFiniteMeasure μ] {d : ℕ}
    (φ : Space d → ℝ) (hφ : ConvexLip φ) (c : Space d) (R : ℝ) (hR : 0 ≤ R) (ξ : Space d)
    (hξ : ξ ∈ Metric.closedBall (0 : Space d) 1) (Z : β → Space d) (hZm : Measurable Z)
    (hZb : ∀ x, Z x ∈ Metric.closedBall c R) :
    Integrable (fun x => supportGap φ c ξ (Z x) R) μ := by
  refine Integrable.of_bound
    ((supportGap_continuous φ hφ c R ξ).measurable.comp hZm).aestronglyMeasurable (4 * R)
    (ae_of_all _ fun x => ?_)
  obtain ⟨h1, h2⟩ := (supportGap_facts hφ c hR (hZb x)).1 ξ hξ
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- Integrability of `φ` along a bounded measurable path (`φ` is 1-Lipschitz). -/
theorem phi_integrable {β : Type*} [MeasurableSpace β] (μ : Measure β) [IsFiniteMeasure μ] {d : ℕ}
    (φ : Space d → ℝ) (hφ : ConvexLip φ) (c : Space d) (R : ℝ) (Z : β → Space d) (hZm : Measurable Z)
    (hZb : ∀ x, Z x ∈ Metric.closedBall c R) :
    Integrable (fun x => φ (Z x)) μ := by
  refine Integrable.of_bound (hφ.2.continuous.measurable.comp hZm).aestronglyMeasurable
    (|φ c| + R) (ae_of_all _ fun x => ?_)
  have h1 : dist (φ (Z x)) (φ c) ≤ R := by
    have h := hφ.2.dist_le_mul (Z x) c
    have h' : dist (Z x) c ≤ R := Metric.mem_closedBall.1 (hZb x)
    simp only [NNReal.coe_one, one_mul] at h
    exact le_trans h h'
  rw [Real.dist_eq] at h1
  rw [Real.norm_eq_abs]
  linarith [abs_sub_abs_le_abs_sub (φ (Z x)) (φ c)]

/-- (GB7) Conjunct (a) of `group_gap_bound`: for `ξ` in the group slopes, the gap at `Z_i(t)` (any `t` in the interior) is at most
`C L^A U groupLabelCost_i`. Mean gap minimality at the barycentre (`mean_gap_minimal` on the clamped path), the reversed pair estimate
`gap_pair_of_diff` against every observed point, and `GB6`/`gap_error_integral` integrated against the first tent point. -/
theorem gap_group_slopes (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ (P : CoordinateProj d) H s rho, (d = 1 ∨ d = 2) → LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ObservationLower p a H s c fam →
    ∀ K ∈ groupKeys p a H s fam, ∀ b : Frame, ‖frameVec b‖ ≤ (p.N:ℝ)^(p.D+2) →
    ∀ φ : Space (d+1) → ℝ, ConvexLip φ → ∀ i ∈ groupLabels p a H s fam K,
      ∀ t ∈ groupInterior p a H s fam K, ∀ ξ ∈ groupSlopes p a P H s c fam K b φ,
        supportGap φ (frameCenter a P H b) ξ (frameZ a P H t b i) (metricRadius p) ≤
          C * (logScale p.N) ^ A * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i := by
  obtain ⟨C1, hC1, hd1⟩ := gap_square_diff 1 le_rfl
  obtain ⟨C2, hC2, hd2⟩ := gap_square_diff 2 (by norm_num)
  have hM0 : 0 ≤ max C1 C2 := le_trans hC1.le (le_max_left _ _)
  obtain ⟨Ce, hCe, Ne, hE⟩ := gap_error_integral D Delta sigma B c (max C1 C2) hD hDelta hσ hσ' hB hc hM0
  obtain ⟨C6, A6, hC6, hA6, N6, hG6⟩ := gap_observed_anchor_slope D Delta sigma B c hD hDelta hσ hσ' hB hc
  obtain ⟨N1, hG1⟩ := groupObservation_facts D Delta sigma B c hD hDelta hσ hσ' hB hc
  obtain ⟨Nm, hmark⟩ := marked_ball_membership D hD
  obtain ⟨Ns, hsupp⟩ := observer_support_interior D Delta sigma B c hD hDelta hσ hσ' hB
  refine ⟨2 * C6 + Ce, max A6 8, by linarith, le_trans hA6 (le_max_left _ _),
    max (max (max N6 Ne) N1) (max Ns (max Nm 2)), ?_⟩
  intro n d p a hfix hN full P H s rho hd12 hL fam hfam hobs K hK b hb φ hφ i hi t ht ξ hξ
  have hA1 := le_trans (le_max_left (max (max N6 Ne) N1) (max Ns (max Nm 2))) hN
  have hA2 := le_trans (le_max_right (max (max N6 Ne) N1) (max Ns (max Nm 2))) hN
  have hN6 : N6 ≤ p.N := le_trans (le_trans (le_max_left N6 Ne) (le_max_left _ N1)) hA1
  have hNe : Ne ≤ p.N := le_trans (le_trans (le_max_right N6 Ne) (le_max_left _ N1)) hA1
  have hN1p : N1 ≤ p.N := le_trans (le_max_right _ N1) hA1
  have hNs : Ns ≤ p.N := le_trans (le_max_left Ns _) hA2
  have hNm : Nm ≤ p.N := le_trans (le_trans (le_max_left Nm 2) (le_max_right Ns _)) hA2
  have hN2' : 2 ≤ p.N := le_trans (le_max_right Nm 2) (le_trans (le_max_right Ns _) hA2)
  unfold LongData at hL
  have ha : StressData p a := hL.1
  have hH : speedScale p H := hL.2.2.1
  have hs : s ∈ Icc 0 p.T := hL.2.2.2.1
  have hrho : rho ∈ Icc (1/2:ℝ) 1 := hL.2.2.2.2.1
  have hH0 : 0 < H := speedScale_pos hH
  have hLpos : 1 ≤ logScale p.N := one_le_logScale_of hN2'
  obtain ⟨hκpos, hκR⟩ := frameKappa_le_radius p ha.valid
  have hball := hmark p a hfix.1 hNm ha P H s hH hs b hb
  obtain ⟨-, -, -, hlo, hhi, hsubB⟩ := group_base_bounds p a ha H s rho hH hs fam hfam K hK
  have hU : 0 < heightUnit K.scale := by unfold heightUnit; positivity
  have hL2 : 0 ≤ (logScale p.N) ^ 2 := sq_nonneg _
  have hIsub : groupInterior p a H s fam K ⊆ Icc 0 (H * s) := by
    intro x hx
    unfold groupInterior at hx
    exact hsubB ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hIconv : ∀ x ∈ groupInterior p a H s fam K, ∀ y ∈ groupInterior p a H s fam K,
      uIcc x y ⊆ groupInterior p a H s fam K := by
    intro x hx y hy
    unfold groupInterior at hx hy ⊢
    exact Set.uIcc_subset_Icc hx hy
  have hIlen : ∀ x ∈ groupInterior p a H s fam K, ∀ y ∈ groupInterior p a H s fam K,
      |x - y| ≤ 6 * heightUnit K.scale := by
    intro x hx y hy
    unfold groupInterior at hx hy
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hIm : MeasurableSet (groupInterior p a H s fam K) := by
    unfold groupInterior; exact measurableSet_Icc
  have hIcomp : IsCompact (groupInterior p a H s fam K) := by
    unfold groupInterior; exact isCompact_Icc
  have hIK : IntegrableOn (fun τ => metricKinetic p a P H τ b φ i) (groupInterior p a H s fam K) :=
    ((metricKinetic_cont p a ha P H s hH hs b φ hφ i).mono hIsub).integrableOn_compact hIcomp
  have hmwI : ∀ j : Fin n, IntegrableOn (fun τ => markedWeight p a H τ i j * metricChord p a P H τ b φ i j)
      (groupInterior p a H s fam K) := fun j =>
    IntegrableOn.mul_continuousOn ((markedWeight_integrableOn ha hH hs i j).mono_set hIsub)
      ((metricChord_contOn ha P hH hs b hφ i j).mono hIsub) hIcomp
  have hSI : IntegrableOn (fun τ => ∑ j, markedWeight p a H τ i j * metricChord p a P H τ b φ i j)
      (groupInterior p a H s fam K) :=
    integrable_finsetSum _ (fun j _ => hmwI j)
  have hKint0 : 0 ≤ ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i :=
    setIntegral_nonneg hIm (fun τ _ => metricKinetic_nn p a P H τ b φ hφ i)
  have hSint0 : 0 ≤ ∫ τ in groupInterior p a H s fam K, ∑ j, markedWeight p a H τ i j * metricChord p a P H τ b φ i j :=
    setIntegral_nonneg hIm (fun τ _ => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (markedWeight_nonneg_on ha hH0 τ i j) (metricChord_nn p a P H τ b φ hφ i j)))
  have hGdec : groupLabelCost p a P H s fam K b φ i =
      metricKappa p / heightUnit K.scale + (∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) +
        (∫ τ in groupInterior p a H s fam K, ∑ j, markedWeight p a H τ i j * metricChord p a P H τ b φ i j) := by
    unfold groupLabelCost
    rw [integral_add hIK hSI, add_assoc]
  have hne : (groupCentres p a H s fam K).Nonempty := by
    unfold groupLabels at hi
    obtain ⟨q, hq, -⟩ := Finset.mem_biUnion.1 hi
    exact ⟨q, hq⟩
  set q0 := (groupCentres p a H s fam K).min' hne with hq0
  have hq0mem : q0 ∈ groupCentres p a H s fam K := Finset.min'_mem _ hne
  have hz0T : ((fam.centre q0).anchor, (fam.centre q0).time) ∈ groupTentPoints p a H s fam K := by
    unfold groupTentPoints
    refine Finset.mem_biUnion.2 ⟨q0, hq0mem, ?_⟩
    refine Finset.mem_image.2 ⟨(fam.centre q0).time, ?_, rfl⟩
    unfold centreTimes
    split <;> simp
  obtain ⟨z0, hz0, hωeq⟩ : ∃ z0 : Fin n × ℝ, z0 ∈ groupTentPoints p a H s fam K ∧
      groupObservation p a H s c fam K = normalizedObservation p a H s z0.2 c z0.1 :=
    ⟨((fam.centre q0).anchor, (fam.centre q0).time), hz0T, by
      unfold groupObservation
      rw [dif_pos hne]⟩
  have hPr := hG1 p a hfix hN1p full P H s rho hL fam hfam hobs K hK b
  obtain ⟨hprob, hintZ⟩ := hPr
  rw [hωeq] at hprob hintZ
  haveI := hprob
  set ν := normalizedObservation p a H s z0.2 c z0.1 with hν
  have hF1 : ∀ y ∈ observationFilter p a H s z0.2 c z0.1, y.1 ∈ Icc 0 (H * s) := by
    intro y hy
    unfold observationFilter at hy
    exact hy.1
  have hFm : MeasurableSet (observationFilter p a H s z0.2 c z0.1) :=
    norm_meas_filter ha H s z0.2 c hH0 hs z0.1
  have hae : ∀ᵐ y ∂ν, y ∈ observationFilter p a H s z0.2 c z0.1 := by
    have hnorm : ν = ((((observations p a H s z0.2 z0.1).restrict (observationFilter p a H s z0.2 c z0.1)) univ)⁻¹) •
        ((observations p a H s z0.2 z0.1).restrict (observationFilter p a H s z0.2 c z0.1)) := rfl
    rw [hnorm]
    exact Measure.ae_smul_measure (ae_restrict_mem (μ := observations p a H s z0.2 z0.1) hFm) _
  have h0 : 0 ≤ H * s := mul_nonneg hH0.le hs.1
  have hHT : H * s ≤ H * p.T := mul_le_mul_of_nonneg_left hs.2 hH0.le
  have hZm : Measurable (fun y : ℝ × Fin n => frameZ a P H (pressureClamp H s y.1) b y.2) := by
    apply measurable_from_prod_countable_left
    intro l
    exact ((frame_contOn p a ha P H s hH0 hs b l).1.comp_continuous (pressureClamp_cont H s)
      (fun τ => pressureClamp_mem h0 τ)).measurable
  have hZae : (fun y : ℝ × Fin n => frameZ a P H (pressureClamp H s y.1) b y.2) =ᵐ[ν]
      (fun y : ℝ × Fin n => frameZ a P H y.1 b y.2) := by
    filter_upwards [hae] with y hy
    rw [pressureClamp_eq (hF1 y hy)]
  have hZint : Integrable (fun y : ℝ × Fin n => frameZ a P H (pressureClamp H s y.1) b y.2) ν :=
    hintZ.congr hZae.symm
  have hballZ : ∀ y : ℝ × Fin n, frameZ a P H (pressureClamp H s y.1) b y.2 ∈
      Metric.closedBall (frameCenter a P H b) (metricRadius p) :=
    fun y => hball _ (pressureClamp_mem h0 y.1) y.2
  have hR0 : 0 ≤ metricRadius p := le_trans hκpos.le hκR
  have hκ0 : 0 ≤ metricKappa p := hκpos.le
  have hξS : ξ ∈ supportSlopes φ (groupBary p a P H s c fam K b) := hξ
  have hξball : ξ ∈ Metric.closedBall (0 : Space (d+1)) 1 :=
    ConvexProof.supportSlopes_subset_ball hφ _ hξS
  have hbary : ∫ x, frameZ a P H (pressureClamp H s x.1) b x.2 ∂ν = groupBary p a P H s c fam K b := by
    unfold groupBary
    rw [hωeq]
    exact integral_congr_ae hZae
  have hξ' : ξ ∈ supportSlopes φ (∫ x, frameZ a P H (pressureClamp H s x.1) b x.2 ∂ν) := by
    rw [hbary]
    exact hξS
  obtain ⟨ζ, hζ⟩ := (ConvexProof.supportSlopes_compact hφ (frameZ a P H t b i)).1
  have hζball : ζ ∈ Metric.closedBall (0 : Space (d+1)) 1 := ConvexProof.supportSlopes_subset_ball hφ _ hζ
  have hφint := phi_integrable ν φ hφ (frameCenter a P H b) (metricRadius p) _ hZm hballZ
  have hGξint := supportGap_integrable ν φ hφ (frameCenter a P H b) (metricRadius p) hR0 ξ hξball _ hZm hballZ
  have hGζint := supportGap_integrable ν φ hφ (frameCenter a P H b) (metricRadius p) hR0 ζ hζball _ hZm hballZ
  have hmg := (mean_gap_minimal ν φ hφ (frameCenter a P H b) (metricRadius p) _ hZint hballZ hφint ξ hξ' ζ).2
  have hG6' := hG6 p a hfix hN6 full P H s rho hd12 hL fam hfam hobs K hK b hb φ hφ i hi t ht ζ hζ z0 hz0
  have hE' := hE p a hfix hNe full P H s rho hd12 hL fam hfam hobs K hK b hb φ hφ i hi z0 hz0
  have hL0 : 0 ≤ logScale p.N := le_trans zero_le_one hLpos
  have hG0 : 0 ≤ groupLabelCost p a P H s fam K b φ i := by
    rw [hGdec]
    have hκ0' : 0 ≤ metricKappa p / heightUnit K.scale := div_nonneg hκ0 hU.le
    linarith [hKint0, hSint0]
  have hM2 : 0 ≤ 2 * max C1 C2 := by linarith [hM0]
  have hsuppPt := hsupp p a hfix hNs full H s rho hL fam hfam K hK z0 hz0
  have hdiffM : ∀ y ∈ observationFilter p a H s z0.2 c z0.1,
      (gapMetric φ (frameCenter a P H b) ξ (frameZ a P H y.1 b y.2) (metricRadius p) (metricKappa p) -
        gapMetric φ (frameCenter a P H b) ξ (frameZ a P H t b i) (metricRadius p) (metricKappa p)) ^ 2 ≤
        max C1 C2 * (|y.1 - t| * (∫ τ in uIcc t y.1, metricKinetic p a P H τ b φ i) +
          metricChord p a P H y.1 b φ i y.2) := by
    intro y hy
    have hy1 := hF1 y hy
    have hT : 0 ≤ |y.1 - t| * (∫ τ in uIcc t y.1, metricKinetic p a P H τ b φ i) +
        metricChord p a P H y.1 b φ i y.2 :=
      add_nonneg (mul_nonneg (abs_nonneg _) (setIntegral_nonneg measurableSet_uIcc
        (fun τ _ => metricKinetic_nn p a P H τ b φ hφ i))) (metricChord_nn p a P H _ b φ hφ i _)
    have hsl : frameZ a P H y.1 b y.2 ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p) :=
      hball y.1 hy1 y.2
    have hti : ∀ τ ∈ uIcc t y.1,
        frameZ a P H τ b i ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p) :=
      fun τ hτ => hball τ (Set.uIcc_subset_Icc (hIsub ht) hy1 hτ) i
    have hsT : y.1 ≤ H * p.T := hy1.2.trans hHT
    have htT : t ≤ H * p.T := (hIsub ht).2.trans hHT
    have ht0 : 0 ≤ t := (hIsub ht).1
    rcases hd12 with rfl | rfl
    · exact le_trans (hd1 p a P H b φ ha hH0 hφ ξ hξball i y.2 t y.1 ht0 hy1.1 htT hsT hti hsl hκpos hκR)
        (mul_le_mul_of_nonneg_right (le_max_left C1 C2) hT)
    · exact le_trans (hd2 p a P H b φ ha hH0 hφ ξ hξball i y.2 t y.1 ht0 hy1.1 htT hsT hti hsl hκpos hκR)
        (mul_le_mul_of_nonneg_right (le_max_right C1 C2) hT)
  have hpt : ∀ y ∈ observationFilter p a H s z0.2 c z0.1,
      supportGap φ (frameCenter a P H b) ξ (frameZ a P H t b i) (metricRadius p) ≤
        2 * supportGap φ (frameCenter a P H b) ξ (frameZ a P H (pressureClamp H s y.1) b y.2) (metricRadius p) +
        (metricKappa p + 2 * max C1 C2 * (6 * heightUnit K.scale *
          ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) +
          2 * max C1 C2 * metricChord p a P H (pressureClamp H s y.1) b φ i y.2) := by
    intro y hy
    have hy1 := hF1 y hy
    have hyI : y.1 ∈ groupInterior p a H s fam K := (hsuppPt hy).1
    have hsl : frameZ a P H y.1 b y.2 ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p) :=
      hball y.1 hy1 y.2
    have hwt : frameZ a P H t b i ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p) :=
      hball t (hIsub ht) i
    have hpair := gap_pair_of_diff φ hφ (frameCenter a P H b) (metricRadius p) (metricKappa p) hκ0 ξ
      (frameZ a P H y.1 b y.2) (frameZ a P H t b i) hsl hwt
      (|y.1 - t| * (∫ τ in uIcc t y.1, metricKinetic p a P H τ b φ i) + metricChord p a P H y.1 b φ i y.2)
      (max C1 C2) (hdiffM y hy)
    have hTb : |y.1 - t| * (∫ τ in uIcc t y.1, metricKinetic p a P H τ b φ i) ≤
        6 * heightUnit K.scale * (∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) :=
      kin_path_le (fun τ => metricKinetic p a P H τ b φ i)
        (fun τ => metricKinetic_nn p a P H τ b φ hφ i) (groupInterior p a H s fam K) hIK hIconv
        y.1 t (6 * heightUnit K.scale) hyI ht (hIlen y.1 hyI t ht)
    have hMT := mul_le_mul_of_nonneg_left hTb hM2
    have hexp : 2 * max C1 C2 * (|y.1 - t| * (∫ τ in uIcc t y.1, metricKinetic p a P H τ b φ i) +
        metricChord p a P H y.1 b φ i y.2) =
        2 * max C1 C2 * (|y.1 - t| * (∫ τ in uIcc t y.1, metricKinetic p a P H τ b φ i)) +
          2 * max C1 C2 * metricChord p a P H y.1 b φ i y.2 := by ring
    rw [pressureClamp_eq hy1]
    linarith [hpair, hMT, hexp]
  have hGm : Measurable (fun y : ℝ × Fin n => supportGap φ (frameCenter a P H b) ξ
      (frameZ a P H (pressureClamp H s y.1) b y.2) (metricRadius p)) :=
    (supportGap_continuous φ hφ (frameCenter a P H b) (metricRadius p) ξ).measurable.comp hZm
  have hmeas2 : Measurable (fun y : ℝ × Fin n => ENNReal.ofReal (2 * supportGap φ (frameCenter a P H b) ξ
      (frameZ a P H (pressureClamp H s y.1) b y.2) (metricRadius p))) :=
    (measurable_const.mul hGm).ennreal_ofReal
  have hnn2 : 0 ≤ᵐ[ν] (fun y : ℝ × Fin n => 2 * supportGap φ (frameCenter a P H b) ξ
      (frameZ a P H (pressureClamp H s y.1) b y.2) (metricRadius p)) :=
    ae_of_all _ (fun y => mul_nonneg (by norm_num) (supportGap_nonneg_any hφ _ _ _ (hballZ y)))
  have hA : ∫⁻ y, ENNReal.ofReal (2 * supportGap φ (frameCenter a P H b) ξ
      (frameZ a P H (pressureClamp H s y.1) b y.2) (metricRadius p)) ∂ν =
      ENNReal.ofReal (2 * ∫ y, supportGap φ (frameCenter a P H b) ξ
        (frameZ a P H (pressureClamp H s y.1) b y.2) (metricRadius p) ∂ν) := by
    rw [← integral_const_mul]
    exact (ofReal_integral_eq_lintegral_ofReal (hGξint.const_mul 2) hnn2).symm
  have hR60 : 0 ≤ C6 * logScale p.N ^ A6 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i :=
    mul_nonneg (mul_nonneg (mul_nonneg hC6.le (Real.rpow_nonneg hL0 _)) hU.le) hG0
  have hζR : ∫ y, supportGap φ (frameCenter a P H b) ζ
      (frameZ a P H (pressureClamp H s y.1) b y.2) (metricRadius p) ∂ν ≤
      C6 * logScale p.N ^ A6 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i := by
    have hnnζ : 0 ≤ᵐ[ν] (fun y : ℝ × Fin n => supportGap φ (frameCenter a P H b) ζ
        (frameZ a P H (pressureClamp H s y.1) b y.2) (metricRadius p)) :=
      ae_of_all _ (fun y => supportGap_nonneg_any hφ _ _ _ (hballZ y))
    have hlζ : ∫⁻ y, ENNReal.ofReal (supportGap φ (frameCenter a P H b) ζ
        (frameZ a P H (pressureClamp H s y.1) b y.2) (metricRadius p)) ∂ν =
        ∫⁻ y, ENNReal.ofReal (supportGap φ (frameCenter a P H b) ζ
          (frameZ a P H y.1 b y.2) (metricRadius p)) ∂ν :=
      lintegral_congr_ae (hZae.mono fun y hy =>
        congrArg (fun z => ENNReal.ofReal (supportGap φ (frameCenter a P H b) ζ z (metricRadius p))) hy)
    have h1 : ENNReal.ofReal (∫ y, supportGap φ (frameCenter a P H b) ζ
        (frameZ a P H (pressureClamp H s y.1) b y.2) (metricRadius p) ∂ν) ≤
        ENNReal.ofReal (C6 * logScale p.N ^ A6 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) := by
      rw [ofReal_integral_eq_lintegral_ofReal hGζint hnnζ, hlζ]
      exact hG6'
    exact (ENNReal.ofReal_le_ofReal_iff hR60).1 h1
  have hRE0 : 0 ≤ Ce * logScale p.N ^ (8:ℝ) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i :=
    mul_nonneg (mul_nonneg (mul_nonneg hCe.le (Real.rpow_nonneg hL0 _)) hU.le) hG0
  have hgR : ENNReal.ofReal (supportGap φ (frameCenter a P H b) ξ (frameZ a P H t b i) (metricRadius p)) ≤
      ENNReal.ofReal (2 * (C6 * logScale p.N ^ A6 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) +
        Ce * logScale p.N ^ (8:ℝ) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) := by
    calc ENNReal.ofReal (supportGap φ (frameCenter a P H b) ξ (frameZ a P H t b i) (metricRadius p))
        = ∫⁻ _y, ENNReal.ofReal (supportGap φ (frameCenter a P H b) ξ (frameZ a P H t b i) (metricRadius p)) ∂ν := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ y, (ENNReal.ofReal (2 * supportGap φ (frameCenter a P H b) ξ
            (frameZ a P H (pressureClamp H s y.1) b y.2) (metricRadius p)) +
          ENNReal.ofReal (metricKappa p + 2 * max C1 C2 * (6 * heightUnit K.scale *
            ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) +
            2 * max C1 C2 * metricChord p a P H (pressureClamp H s y.1) b φ i y.2)) ∂ν :=
          lintegral_mono_ae (hae.mono fun y hy =>
            (ENNReal.ofReal_le_ofReal (hpt y hy)).trans ENNReal.ofReal_add_le)
      _ = ∫⁻ y, ENNReal.ofReal (2 * supportGap φ (frameCenter a P H b) ξ
            (frameZ a P H (pressureClamp H s y.1) b y.2) (metricRadius p)) ∂ν +
          ∫⁻ y, ENNReal.ofReal (metricKappa p + 2 * max C1 C2 * (6 * heightUnit K.scale *
            ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) +
            2 * max C1 C2 * metricChord p a P H (pressureClamp H s y.1) b φ i y.2) ∂ν :=
          lintegral_add_left hmeas2 _
      _ = ENNReal.ofReal (2 * ∫ y, supportGap φ (frameCenter a P H b) ξ
            (frameZ a P H (pressureClamp H s y.1) b y.2) (metricRadius p) ∂ν) +
          ∫⁻ y, ENNReal.ofReal (metricKappa p + 2 * max C1 C2 * (6 * heightUnit K.scale *
            ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) +
            2 * max C1 C2 * metricChord p a P H (pressureClamp H s y.1) b φ i y.2) ∂ν := by
          rw [hA]
      _ ≤ ENNReal.ofReal (2 * (C6 * logScale p.N ^ A6 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i)) +
          ENNReal.ofReal (Ce * logScale p.N ^ (8:ℝ) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) :=
          add_le_add (ENNReal.ofReal_le_ofReal (by linarith [hmg, hζR])) hE'
      _ = ENNReal.ofReal (2 * (C6 * logScale p.N ^ A6 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) +
          Ce * logScale p.N ^ (8:ℝ) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) :=
          (ENNReal.ofReal_add (mul_nonneg (by norm_num) hR60) hRE0).symm
  have hpos : 0 ≤ 2 * (C6 * logScale p.N ^ A6 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) +
      Ce * logScale p.N ^ (8:ℝ) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i :=
    add_nonneg (mul_nonneg (by norm_num) hR60) hRE0
  have hLA6 : logScale p.N ^ A6 ≤ logScale p.N ^ (max A6 8) :=
    Real.rpow_le_rpow_of_exponent_le hLpos (le_max_left _ _)
  have hL8 : logScale p.N ^ (8:ℝ) ≤ logScale p.N ^ (max A6 8) :=
    Real.rpow_le_rpow_of_exponent_le hLpos (le_max_right _ _)
  have hX : 0 ≤ heightUnit K.scale * groupLabelCost p a P H s fam K b φ i := mul_nonneg hU.le hG0
  have e6 : C6 * logScale p.N ^ A6 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i ≤
      C6 * logScale p.N ^ (max A6 8) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i := by
    calc C6 * logScale p.N ^ A6 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i
        = C6 * (heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) * logScale p.N ^ A6 := by ring
      _ ≤ C6 * (heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) * logScale p.N ^ (max A6 8) :=
          mul_le_mul_of_nonneg_left hLA6 (mul_nonneg hC6.le hX)
      _ = C6 * logScale p.N ^ (max A6 8) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i := by ring
  have e8 : Ce * logScale p.N ^ (8:ℝ) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i ≤
      Ce * logScale p.N ^ (max A6 8) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i := by
    calc Ce * logScale p.N ^ (8:ℝ) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i
        = Ce * (heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) * logScale p.N ^ (8:ℝ) := by ring
      _ ≤ Ce * (heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) * logScale p.N ^ (max A6 8) :=
          mul_le_mul_of_nonneg_left hL8 (mul_nonneg hCe.le hX)
      _ = Ce * logScale p.N ^ (max A6 8) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i := by ring
  have hsum : 2 * (C6 * logScale p.N ^ A6 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) +
      Ce * logScale p.N ^ (8:ℝ) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i ≤
      (2 * C6 + Ce) * logScale p.N ^ (max A6 8) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i := by
    have hid : (2 * C6 + Ce) * logScale p.N ^ (max A6 8) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i =
        2 * (C6 * logScale p.N ^ (max A6 8) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) +
        Ce * logScale p.N ^ (max A6 8) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i := by ring
    rw [hid]
    linarith [e6, e8]
  exact le_trans ((ENNReal.ofReal_le_ofReal_iff hpos).1 hgR) hsum

/-- The gap at `x` is bounded by the gap at `w` plus the squared difference (second conjunct of the pair estimate). -/
theorem gap_pair_of_diff_fwd {d : ℕ} (φ : Space d → ℝ) (hφ : ConvexLip φ) (c : Space d) (R κ : ℝ) (hκ : 0 ≤ κ)
    (ξ x w : Space d) (hx : x ∈ Metric.closedBall c R) (hw : w ∈ Metric.closedBall c R) (T C : ℝ)
    (hd : (gapMetric φ c ξ x R κ - gapMetric φ c ξ w R κ) ^ 2 ≤ C * T) :
    supportGap φ c ξ x R + κ ≤ 2 * (supportGap φ c ξ w R + κ) + 2 * C * T := by
  have hx2 := gapMetric_sq_eq φ hφ c R κ hκ ξ x hx
  have hw2 := gapMetric_sq_eq φ hφ c R κ hκ ξ w hw
  set X := gapMetric φ c ξ x R κ
  set W := gapMetric φ c ξ w R κ
  nlinarith [sq_nonneg (X - 2 * W), hd, hx2, hw2]

/-- (GB8) Conjunct (b) of `group_gap_bound`: the supremum over the group slopes of the gap at the observed points is bounded
in the integral against the first tent point. Pointwise, the gap at `Z_l(s)` is at most `2·gap_ξ(Z_i(t_*)) + κ + 2C(...)`, and the
gap at `Z_i(t_*)` is bounded uniformly in `ξ ∈ groupSlopes` by `gap_group_slopes`; the right-hand side does not depend on `ξ`, so the
supremum is bounded pointwise; then `gap_error_integral` integrates the error. -/
theorem gap_sup_integral (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ (P : CoordinateProj d) H s rho, (d = 1 ∨ d = 2) → LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ObservationLower p a H s c fam →
    ∀ K ∈ groupKeys p a H s fam, ∀ b : Frame, ‖frameVec b‖ ≤ (p.N:ℝ)^(p.D+2) →
    ∀ φ : Space (d+1) → ℝ, ConvexLip φ → ∀ i ∈ groupLabels p a H s fam K,
      ∀ z ∈ groupTentPoints p a H s fam K,
        (∫⁻ y, ENNReal.ofReal (sSup ((fun ξ => supportGap φ (frameCenter a P H b) ξ
            (frameZ a P H y.1 b y.2) (metricRadius p)) '' groupSlopes p a P H s c fam K b φ))
          ∂normalizedObservation p a H s z.2 c z.1) ≤
        ENNReal.ofReal (C * (logScale p.N) ^ A * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) := by
  obtain ⟨C7, A7, hC7, hA7, N7, hG7⟩ := gap_group_slopes D Delta sigma B c hD hDelta hσ hσ' hB hc
  obtain ⟨C1, hC1, hd1⟩ := gap_square_diff 1 le_rfl
  obtain ⟨C2, hC2, hd2⟩ := gap_square_diff 2 (by norm_num)
  have hM0 : 0 ≤ max C1 C2 := le_trans hC1.le (le_max_left _ _)
  obtain ⟨Ce, hCe, Ne, hE⟩ := gap_error_integral D Delta sigma B c (max C1 C2) hD hDelta hσ hσ' hB hc hM0
  obtain ⟨Nm, hmark⟩ := marked_ball_membership D hD
  obtain ⟨Ns, hsupp⟩ := observer_support_interior D Delta sigma B c hD hDelta hσ hσ' hB
  obtain ⟨Ni, hInner⟩ := group_inner_contains D Delta sigma B hD hDelta hσ hσ' hB
  refine ⟨2 * C7 + Ce, max A7 8, by linarith, le_trans hA7 (le_max_left _ _),
    max (max (max N7 Ne) (max Ns Nm)) (max Ni 2), ?_⟩
  intro n d p a hfix hN full P H s rho hd12 hL fam hfam hobs K hK b hb φ hφ i hi z hz
  have hA1 := le_trans (le_max_left (max (max N7 Ne) (max Ns Nm)) (max Ni 2)) hN
  have hA2 := le_trans (le_max_right (max (max N7 Ne) (max Ns Nm)) (max Ni 2)) hN
  have hN7p : N7 ≤ p.N := le_trans (le_trans (le_max_left N7 Ne) (le_max_left _ (max Ns Nm))) hA1
  have hNe : Ne ≤ p.N := le_trans (le_trans (le_max_right N7 Ne) (le_max_left _ (max Ns Nm))) hA1
  have hNs : Ns ≤ p.N := le_trans (le_trans (le_max_left Ns Nm) (le_max_right (max N7 Ne) (max Ns Nm))) hA1
  have hNm : Nm ≤ p.N := le_trans (le_trans (le_max_right Ns Nm) (le_max_right (max N7 Ne) (max Ns Nm))) hA1
  have hNi : Ni ≤ p.N := le_trans (le_max_left Ni 2) hA2
  have hN2' : 2 ≤ p.N := le_trans (le_max_right Ni 2) hA2
  unfold LongData at hL
  have ha : StressData p a := hL.1
  have hH : speedScale p H := hL.2.2.1
  have hs : s ∈ Icc 0 p.T := hL.2.2.2.1
  have hrho : rho ∈ Icc (1/2:ℝ) 1 := hL.2.2.2.2.1
  have hH0 : 0 < H := speedScale_pos hH
  have hLpos : 1 ≤ logScale p.N := one_le_logScale_of hN2'
  obtain ⟨hκpos, hκR⟩ := frameKappa_le_radius p ha.valid
  have hball := hmark p a hfix.1 hNm ha P H s hH hs b hb
  obtain ⟨-, -, -, hlo, hhi, hsubB⟩ := group_base_bounds p a ha H s rho hH hs fam hfam K hK
  have hU : 0 < heightUnit K.scale := by unfold heightUnit; positivity
  have hL2 : 0 ≤ (logScale p.N) ^ 2 := sq_nonneg _
  have hIsub : groupInterior p a H s fam K ⊆ Icc 0 (H * s) := by
    intro x hx
    unfold groupInterior at hx
    exact hsubB ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hIconv : ∀ x ∈ groupInterior p a H s fam K, ∀ y ∈ groupInterior p a H s fam K,
      uIcc x y ⊆ groupInterior p a H s fam K := by
    intro x hx y hy
    unfold groupInterior at hx hy ⊢
    exact Set.uIcc_subset_Icc hx hy
  have hIlen : ∀ x ∈ groupInterior p a H s fam K, ∀ y ∈ groupInterior p a H s fam K,
      |x - y| ≤ 6 * heightUnit K.scale := by
    intro x hx y hy
    unfold groupInterior at hx hy
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hIm : MeasurableSet (groupInterior p a H s fam K) := by
    unfold groupInterior; exact measurableSet_Icc
  have hIcomp : IsCompact (groupInterior p a H s fam K) := by
    unfold groupInterior; exact isCompact_Icc
  have hIK : IntegrableOn (fun τ => metricKinetic p a P H τ b φ i) (groupInterior p a H s fam K) :=
    ((metricKinetic_cont p a ha P H s hH hs b φ hφ i).mono hIsub).integrableOn_compact hIcomp
  have hmwI : ∀ j : Fin n, IntegrableOn (fun τ => markedWeight p a H τ i j * metricChord p a P H τ b φ i j)
      (groupInterior p a H s fam K) := fun j =>
    IntegrableOn.mul_continuousOn ((markedWeight_integrableOn ha hH hs i j).mono_set hIsub)
      ((metricChord_contOn ha P hH hs b hφ i j).mono hIsub) hIcomp
  have hSI : IntegrableOn (fun τ => ∑ j, markedWeight p a H τ i j * metricChord p a P H τ b φ i j)
      (groupInterior p a H s fam K) :=
    integrable_finsetSum _ (fun j _ => hmwI j)
  have hKint0 : 0 ≤ ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i :=
    setIntegral_nonneg hIm (fun τ _ => metricKinetic_nn p a P H τ b φ hφ i)
  have hSint0 : 0 ≤ ∫ τ in groupInterior p a H s fam K, ∑ j, markedWeight p a H τ i j * metricChord p a P H τ b φ i j :=
    setIntegral_nonneg hIm (fun τ _ => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (markedWeight_nonneg_on ha hH0 τ i j) (metricChord_nn p a P H τ b φ hφ i j)))
  have hGdec : groupLabelCost p a P H s fam K b φ i =
      metricKappa p / heightUnit K.scale + (∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) +
        (∫ τ in groupInterior p a H s fam K, ∑ j, markedWeight p a H τ i j * metricChord p a P H τ b φ i j) := by
    unfold groupLabelCost
    rw [integral_add hIK hSI, add_assoc]
  have ht0 : longCellMid (heightUnit K.scale) K.cell ∈ groupInterior p a H s fam K := by
    have hsub := hInner p a hfix hNi full H s rho hL fam hfam K hK
    apply hsub
    rw [Set.mem_Icc]
    constructor <;> linarith
  have hκ0 : 0 ≤ metricKappa p := hκpos.le
  have hM2 : 0 ≤ 2 * max C1 C2 := by linarith [hM0]
  have hL0 : 0 ≤ logScale p.N := le_trans zero_le_one hLpos
  have hG0 : 0 ≤ groupLabelCost p a P H s fam K b φ i := by
    rw [hGdec]
    have hκ0' : 0 ≤ metricKappa p / heightUnit K.scale := div_nonneg hκ0 hU.le
    linarith [hKint0, hSint0]
  have hX7 : 0 ≤ C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i :=
    mul_nonneg (mul_nonneg (mul_nonneg hC7.le (Real.rpow_nonneg hL0 _)) hU.le) hG0
  have hsuppPt := hsupp p a hfix hNs full H s rho hL fam hfam K hK z hz
  have hF1 : ∀ y ∈ observationFilter p a H s z.2 c z.1, y.1 ∈ Icc 0 (H * s) := by
    intro y hy
    unfold observationFilter at hy
    exact hy.1
  have hFm : MeasurableSet (observationFilter p a H s z.2 c z.1) :=
    norm_meas_filter ha H s z.2 c hH0 hs z.1
  set ν := normalizedObservation p a H s z.2 c z.1 with hν
  have hnorm : ν = ((((observations p a H s z.2 z.1).restrict (observationFilter p a H s z.2 c z.1)) univ)⁻¹) •
      ((observations p a H s z.2 z.1).restrict (observationFilter p a H s z.2 c z.1)) := rfl
  have hae : ∀ᵐ y ∂ν, y ∈ observationFilter p a H s z.2 c z.1 := by
    rw [hnorm]
    exact Measure.ae_smul_measure (ae_restrict_mem (μ := observations p a H s z.2 z.1) hFm) _
  have hmass1 : ν univ ≤ 1 := by
    rw [hnorm, Measure.smul_apply, smul_eq_mul]
    exact ennreal_inv_mul_self_le_one _
  have h0 : 0 ≤ H * s := mul_nonneg hH0.le hs.1
  have hHT : H * s ≤ H * p.T := mul_le_mul_of_nonneg_left hs.2 hH0.le
  have hEnn : ∀ y : ℝ × Fin n, 0 ≤ metricKappa p + 2 * max C1 C2 * (6 * heightUnit K.scale *
      ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) +
      2 * max C1 C2 * metricChord p a P H (pressureClamp H s y.1) b φ i y.2 := fun y =>
    add_nonneg (add_nonneg hκ0 (mul_nonneg hM2 (mul_nonneg (mul_nonneg (by norm_num) hU.le) hKint0)))
      (mul_nonneg hM2 (metricChord_nn p a P H _ b φ hφ i y.2))
  have hG8 : ∀ ξ ∈ groupSlopes p a P H s c fam K b φ, ∀ y ∈ observationFilter p a H s z.2 c z.1,
      supportGap φ (frameCenter a P H b) ξ (frameZ a P H y.1 b y.2) (metricRadius p) ≤
        2 * (C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) +
        (metricKappa p + 2 * max C1 C2 * (6 * heightUnit K.scale *
          ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) +
          2 * max C1 C2 * metricChord p a P H (pressureClamp H s y.1) b φ i y.2) := by
    intro ξ hξ y hy
    have hξS : ξ ∈ supportSlopes φ (groupBary p a P H s c fam K b) := hξ
    have hξball : ξ ∈ Metric.closedBall (0 : Space (d+1)) 1 :=
      ConvexProof.supportSlopes_subset_ball hφ _ hξS
    have hy1 := hF1 y hy
    have hyI : y.1 ∈ groupInterior p a H s fam K := (hsuppPt hy).1
    have hsl : frameZ a P H y.1 b y.2 ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p) :=
      hball y.1 hy1 y.2
    have hwt : frameZ a P H (longCellMid (heightUnit K.scale) K.cell) b i ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p) :=
      hball _ (hIsub ht0) i
    have hti : ∀ τ ∈ uIcc (longCellMid (heightUnit K.scale) K.cell) y.1,
        frameZ a P H τ b i ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p) :=
      fun τ hτ => hball τ (Set.uIcc_subset_Icc (hIsub ht0) hy1 hτ) i
    have hsT : y.1 ≤ H * p.T := hy1.2.trans hHT
    have htT : longCellMid (heightUnit K.scale) K.cell ≤ H * p.T := (hIsub ht0).2.trans hHT
    have ht0' : 0 ≤ longCellMid (heightUnit K.scale) K.cell := (hIsub ht0).1
    have hT : 0 ≤ |y.1 - longCellMid (heightUnit K.scale) K.cell| *
        (∫ τ in uIcc (longCellMid (heightUnit K.scale) K.cell) y.1, metricKinetic p a P H τ b φ i) +
        metricChord p a P H y.1 b φ i y.2 :=
      add_nonneg (mul_nonneg (abs_nonneg _) (setIntegral_nonneg measurableSet_uIcc
        (fun τ _ => metricKinetic_nn p a P H τ b φ hφ i))) (metricChord_nn p a P H _ b φ hφ i _)
    have hdiff : (gapMetric φ (frameCenter a P H b) ξ (frameZ a P H y.1 b y.2) (metricRadius p) (metricKappa p) -
        gapMetric φ (frameCenter a P H b) ξ (frameZ a P H (longCellMid (heightUnit K.scale) K.cell) b i)
          (metricRadius p) (metricKappa p)) ^ 2 ≤
        max C1 C2 * (|y.1 - longCellMid (heightUnit K.scale) K.cell| *
          (∫ τ in uIcc (longCellMid (heightUnit K.scale) K.cell) y.1, metricKinetic p a P H τ b φ i) +
          metricChord p a P H y.1 b φ i y.2) := by
      rcases hd12 with rfl | rfl
      · exact le_trans (hd1 p a P H b φ ha hH0 hφ ξ hξball i y.2 _ y.1 ht0' hy1.1 htT hsT hti hsl hκpos hκR)
          (mul_le_mul_of_nonneg_right (le_max_left C1 C2) hT)
      · exact le_trans (hd2 p a P H b φ ha hH0 hφ ξ hξball i y.2 _ y.1 ht0' hy1.1 htT hsT hti hsl hκpos hκR)
          (mul_le_mul_of_nonneg_right (le_max_right C1 C2) hT)
    have hpair := gap_pair_of_diff_fwd φ hφ (frameCenter a P H b) (metricRadius p) (metricKappa p) hκ0 ξ
      (frameZ a P H y.1 b y.2) (frameZ a P H (longCellMid (heightUnit K.scale) K.cell) b i) hsl hwt
      (|y.1 - longCellMid (heightUnit K.scale) K.cell| *
          (∫ τ in uIcc (longCellMid (heightUnit K.scale) K.cell) y.1, metricKinetic p a P H τ b φ i) +
        metricChord p a P H y.1 b φ i y.2)
      (max C1 C2) hdiff
    have hGb7 := hG7 p a hfix hN7p full P H s rho hd12 hL fam hfam hobs K hK b hb φ hφ i hi _ ht0 ξ hξ
    have hTb : |y.1 - longCellMid (heightUnit K.scale) K.cell| *
        (∫ τ in uIcc (longCellMid (heightUnit K.scale) K.cell) y.1, metricKinetic p a P H τ b φ i) ≤
        6 * heightUnit K.scale * (∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) :=
      kin_path_le (fun τ => metricKinetic p a P H τ b φ i)
        (fun τ => metricKinetic_nn p a P H τ b φ hφ i) (groupInterior p a H s fam K) hIK hIconv
        y.1 _ (6 * heightUnit K.scale) hyI ht0 (hIlen y.1 hyI _ ht0)
    have hMT := mul_le_mul_of_nonneg_left hTb hM2
    have hexp : 2 * max C1 C2 * (|y.1 - longCellMid (heightUnit K.scale) K.cell| *
        (∫ τ in uIcc (longCellMid (heightUnit K.scale) K.cell) y.1, metricKinetic p a P H τ b φ i) +
        metricChord p a P H y.1 b φ i y.2) =
        2 * max C1 C2 * (|y.1 - longCellMid (heightUnit K.scale) K.cell| *
          (∫ τ in uIcc (longCellMid (heightUnit K.scale) K.cell) y.1, metricKinetic p a P H τ b φ i)) +
          2 * max C1 C2 * metricChord p a P H y.1 b φ i y.2 := by ring
    rw [pressureClamp_eq hy1]
    linarith [hpair, hGb7, hMT, hexp]
  have hE' := hE p a hfix hNe full P H s rho hd12 hL fam hfam hobs K hK b hb φ hφ i hi z hz
  have hsSup : ∀ y ∈ observationFilter p a H s z.2 c z.1,
      sSup ((fun ξ => supportGap φ (frameCenter a P H b) ξ (frameZ a P H y.1 b y.2) (metricRadius p)) ''
        groupSlopes p a P H s c fam K b φ) ≤
        2 * (C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) +
        (metricKappa p + 2 * max C1 C2 * (6 * heightUnit K.scale *
          ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) +
          2 * max C1 C2 * metricChord p a P H (pressureClamp H s y.1) b φ i y.2) := by
    intro y hy
    apply Real.sSup_le
    · rintro _ ⟨ξ, hξ, rfl⟩
      exact hG8 ξ hξ y hy
    · exact add_nonneg (by linarith [hX7]) (hEnn y)
  have hRE0 : 0 ≤ Ce * logScale p.N ^ (8:ℝ) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i :=
    mul_nonneg (mul_nonneg (mul_nonneg hCe.le (Real.rpow_nonneg hL0 _)) hU.le) hG0
  have hLA7 : logScale p.N ^ A7 ≤ logScale p.N ^ (max A7 8) :=
    Real.rpow_le_rpow_of_exponent_le hLpos (le_max_left _ _)
  have hL8 : logScale p.N ^ (8:ℝ) ≤ logScale p.N ^ (max A7 8) :=
    Real.rpow_le_rpow_of_exponent_le hLpos (le_max_right _ _)
  have hX : 0 ≤ heightUnit K.scale * groupLabelCost p a P H s fam K b φ i := mul_nonneg hU.le hG0
  have e7 : C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i ≤
      C7 * logScale p.N ^ (max A7 8) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i := by
    calc C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i
        = C7 * (heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) * logScale p.N ^ A7 := by ring
      _ ≤ C7 * (heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) * logScale p.N ^ (max A7 8) :=
          mul_le_mul_of_nonneg_left hLA7 (mul_nonneg hC7.le hX)
      _ = C7 * logScale p.N ^ (max A7 8) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i := by ring
  have e8 : Ce * logScale p.N ^ (8:ℝ) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i ≤
      Ce * logScale p.N ^ (max A7 8) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i := by
    calc Ce * logScale p.N ^ (8:ℝ) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i
        = Ce * (heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) * logScale p.N ^ (8:ℝ) := by ring
      _ ≤ Ce * (heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) * logScale p.N ^ (max A7 8) :=
          mul_le_mul_of_nonneg_left hL8 (mul_nonneg hCe.le hX)
      _ = Ce * logScale p.N ^ (max A7 8) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i := by ring
  have hfin : 2 * (C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) +
      Ce * logScale p.N ^ (8:ℝ) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i ≤
      (2 * C7 + Ce) * logScale p.N ^ (max A7 8) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i := by
    have hid : (2 * C7 + Ce) * logScale p.N ^ (max A7 8) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i =
        2 * (C7 * logScale p.N ^ (max A7 8) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) +
        Ce * logScale p.N ^ (max A7 8) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i := by ring
    rw [hid]
    linarith [e7, e8]
  have hpos : 0 ≤ 2 * (C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) +
      Ce * logScale p.N ^ (8:ℝ) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i :=
    add_nonneg (mul_nonneg (by norm_num) hX7) hRE0
  have hmeasC : Measurable (fun _ : ℝ × Fin n => ENNReal.ofReal (2 * (C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i))) :=
    measurable_const
  calc ∫⁻ y, ENNReal.ofReal (sSup ((fun ξ => supportGap φ (frameCenter a P H b) ξ
            (frameZ a P H y.1 b y.2) (metricRadius p)) '' groupSlopes p a P H s c fam K b φ)) ∂ν
      ≤ ∫⁻ y, (ENNReal.ofReal (2 * (C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i)) +
          ENNReal.ofReal (metricKappa p + 2 * max C1 C2 * (6 * heightUnit K.scale *
            ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) +
            2 * max C1 C2 * metricChord p a P H (pressureClamp H s y.1) b φ i y.2)) ∂ν :=
        lintegral_mono_ae (hae.mono fun y hy =>
          (ENNReal.ofReal_le_ofReal (hsSup y hy)).trans ENNReal.ofReal_add_le)
    _ = ∫⁻ _y, ENNReal.ofReal (2 * (C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i)) ∂ν +
          ∫⁻ y, ENNReal.ofReal (metricKappa p + 2 * max C1 C2 * (6 * heightUnit K.scale *
            ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) +
            2 * max C1 C2 * metricChord p a P H (pressureClamp H s y.1) b φ i y.2) ∂ν :=
        lintegral_add_left hmeasC _
    _ = ENNReal.ofReal (2 * (C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i)) * ν univ +
          ∫⁻ y, ENNReal.ofReal (metricKappa p + 2 * max C1 C2 * (6 * heightUnit K.scale *
            ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) +
            2 * max C1 C2 * metricChord p a P H (pressureClamp H s y.1) b φ i y.2) ∂ν := by
        rw [lintegral_const]
    _ ≤ ENNReal.ofReal (2 * (C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i)) +
          ENNReal.ofReal (Ce * logScale p.N ^ (8:ℝ) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) :=
        add_le_add (mul_le_of_le_one_right zero_le hmass1) hE'
    _ = ENNReal.ofReal (2 * (C7 * logScale p.N ^ A7 * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) +
          Ce * logScale p.N ^ (8:ℝ) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) :=
        (ENNReal.ofReal_add (mul_nonneg (by norm_num) hX7) hRE0).symm
    _ ≤ ENNReal.ofReal ((2 * C7 + Ce) * logScale p.N ^ (max A7 8) * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) :=
        ENNReal.ofReal_le_ofReal (le_trans hfin le_rfl)

/-- The group label cost is nonnegative: `κ/U` plus an integral of a nonnegative integrand over the interior. -/
theorem groupLabelCost_nonneg {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d)
    (H s : ℝ) (fam : CentreFamily n) (K : GroupKey) (b : Frame) (φ : Space (d+1) → ℝ) (hφ : ConvexLip φ)
    (i : Fin n) (ha : StressData p a) (hH0 : 0 < H) (hIm : MeasurableSet (groupInterior p a H s fam K))
    (hκ : 0 ≤ metricKappa p) (hU : 0 < heightUnit K.scale) :
    0 ≤ groupLabelCost p a P H s fam K b φ i := by
  unfold groupLabelCost
  have h1 : 0 ≤ metricKappa p / heightUnit K.scale := div_nonneg hκ hU.le
  have h2 : 0 ≤ ∫ t in groupInterior p a H s fam K, (metricKinetic p a P H t b φ i +
      ∑ j, markedWeight p a H t i j * metricChord p a P H t b φ i j) :=
    setIntegral_nonneg hIm (fun t _ => add_nonneg (metricKinetic_nn p a P H t b φ hφ i)
      (Finset.sum_nonneg (fun j _ => mul_nonneg (markedWeight_nonneg_on ha hH0 t i j)
        (metricChord_nn p a P H t b φ hφ i j))))
  linarith

/-- The group observation is concentrated, almost surely, in the ball of the frame centre, given the marked
ball membership on the filtered observation times. The empty-centre case contradicts probability. -/
theorem groupObservation_ae_ball {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d)
    (H s c : ℝ) (fam : CentreFamily n) (K : GroupKey) (b : Frame) (ha : StressData p a) (hH0 : 0 < H)
    (hs : s ∈ Icc 0 p.T) (hprob : IsProbabilityMeasure (groupObservation p a H s c fam K))
    (hball : ∀ τ ∈ Icc 0 (H * s), ∀ i, frameZ a P H τ b i ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p)) :
    ∀ᵐ z ∂(groupObservation p a H s c fam K),
      frameZ a P H z.1 b z.2 ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p) := by
  by_cases hne : (groupCentres p a H s fam K).Nonempty
  · obtain ⟨z0, hωeq⟩ : ∃ z0 : Fin n × ℝ,
        groupObservation p a H s c fam K = normalizedObservation p a H s z0.2 c z0.1 :=
      ⟨((fam.centre ((groupCentres p a H s fam K).min' hne)).anchor,
        (fam.centre ((groupCentres p a H s fam K).min' hne)).time), by
        unfold groupObservation
        rw [dif_pos hne]⟩
    rw [hωeq]
    have hFm : MeasurableSet (observationFilter p a H s z0.2 c z0.1) :=
      norm_meas_filter ha H s z0.2 c hH0 hs z0.1
    have hae : ∀ᵐ y ∂(normalizedObservation p a H s z0.2 c z0.1),
        y ∈ observationFilter p a H s z0.2 c z0.1 := by
      have hnorm : normalizedObservation p a H s z0.2 c z0.1 =
          ((((observations p a H s z0.2 z0.1).restrict (observationFilter p a H s z0.2 c z0.1)) univ)⁻¹) •
          ((observations p a H s z0.2 z0.1).restrict (observationFilter p a H s z0.2 c z0.1)) := rfl
      rw [hnorm]
      exact Measure.ae_smul_measure (ae_restrict_mem (μ := observations p a H s z0.2 z0.1) hFm) _
    filter_upwards [hae] with y hy
    unfold observationFilter at hy
    exact hball y.1 hy.1 y.2
  · exfalso
    have hz : groupObservation p a H s c fam K = 0 := by
      unfold groupObservation
      rw [dif_neg hne]
    have h := hprob.measure_univ
    rw [hz] at h
    simp at h

/-- Monotonicity of the cost constant in the exponent and the leading constant, for nonnegative factors. -/
theorem cost_mono_aux (C C' A A' L U G : ℝ) (hC : C ≤ C') (hC0 : 0 ≤ C) (hA : A ≤ A') (hL : 1 ≤ L)
    (hU : 0 ≤ U) (hG : 0 ≤ G) : C * L ^ A * U * G ≤ C' * L ^ A' * U * G := by
  have h1 : L ^ A ≤ L ^ A' := Real.rpow_le_rpow_of_exponent_le hL hA
  have hP : 0 ≤ L ^ A := Real.rpow_nonneg (zero_le_one.trans hL) _
  have h2 : C * L ^ A ≤ C' * L ^ A' := mul_le_mul hC h1 hP (le_trans hC0 hC)
  have h3 : C * L ^ A * U ≤ C' * L ^ A' * U := mul_le_mul_of_nonneg_right h2 hU
  exact mul_le_mul_of_nonneg_right h3 hG

end RepulsiveChaos
