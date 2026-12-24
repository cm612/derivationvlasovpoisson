module
public import RepulsiveChaos.Long.Affine.Gap

@[expose] public section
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

end RepulsiveChaos
