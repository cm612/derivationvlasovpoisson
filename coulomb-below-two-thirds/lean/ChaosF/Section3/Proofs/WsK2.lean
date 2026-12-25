module

public import ChaosF.Section3.Proofs.WsK1

/-! # Part F, `sel:signed`: radial integration by parts and the radial remainder for an abstract kernel (prefix `ws_`)

The adaptation of `Radial.lean`, `Remainder.lean`, `KDerivInt.lean` and `MemberSplit.lean` of the growing corollary of Part D. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace ChaosF.Proofs

open ChaosF RepulsiveChaos StressChord StressRest MeasureTheory Set Filter Topology

variable [ProfileFamily] {n : ℕ} {p : StressParams} {a : StressPaths n} {Cs : ℝ} {M M' : Fin n → ℝ → ws_Op}
  {Q : Fin n → ℝ → ℝ}

theorem ws_correction_le (hp : p.Valid) {r : ℝ} (hr : 0 < r) :
    |correctionC p 1 r| ≤ corrM * (p.lam * stressMu r) := by
  have hC : 0 ≤ ProfileFamily.Cg := zero_le_one.trans ProfileFamily.one_le
  have h1 := correction_le_dimStress hp hr
  have h2 := mul_le_mul_of_nonneg_left (dimStress_le_mu hp hr) corrK_pos.le
  unfold corrM
  linarith

theorem ws_correction_contOn (ha : StressData p a) {i l : Fin n} (hil : i ≠ l) :
    ContinuousOn (fun t => correctionC p 1 (relR a t i l)) (Icc 0 p.T) := by
  have hcC : ContDiffOn ℝ 1 (correctionC p 1) (Ioi 0) := (correction_primitive_facts p 1 ha.valid one_pos).1
  have hR : ContinuousOn (fun t => relR a t i l) (Icc 0 p.T) := ((ha.continuous_x i).sub (ha.continuous_x l)).norm
  exact hcC.continuousOn.comp hR (fun t ht => ha.distinct t ht i l hil)

/-- The pointwise majorant of `c(r) K'` without its free part. -/
noncomputable def ws_maj (p : StressParams) (a : StressPaths n) (Cs Cψ : ℝ) (i l : Fin n) (t : ℝ) : ℝ :=
  corrM * (Cψ + 1) * Cs * p.lam * (stressMu (relR a t i l) * (‖dimAccel p a t i‖ + ‖dimAccel p a t l‖)) +
    2 * corrM * Cs * (dimForce p (relR a t i l) * stressPsi (relV a t i l) * ‖perpV a t i l‖)

theorem ws_maj_nonneg (hp : p.Valid) (hCs : 0 ≤ Cs) {Cψ : ℝ} (hCψ : 0 ≤ Cψ) (i l : Fin n) (t : ℝ) :
    0 ≤ ws_maj p a Cs Cψ i l t := by
  have hlam : 0 ≤ p.lam := (hp.2.2.2.2.2.2.2.1).le
  have hM := corrM_pos.le
  have hμ := (stressMu_pos_le_one (relR a t i l)).1.le
  have hF := dimForce_nonneg hlam (norm_nonneg (relX a t i l))
  have hψ := (stressPsi_facts.2.1 (relV a t i l)).1
  unfold ws_maj
  exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hM (by linarith)) hCs) hlam)
    (mul_nonneg hμ (add_nonneg (norm_nonneg _) (norm_nonneg _))))
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM) hCs) (mul_nonneg (mul_nonneg hF hψ) (norm_nonneg _)))

theorem ws_maj_integrable (ha : StressData p a) (Cs Cψ : ℝ) {i l : Fin n} (hil : i ≠ l) :
    IntegrableOn (ws_maj p a Cs Cψ i l) (Icc 0 p.T) :=
  ((pair_acc_integrableOn a ha hil).const_mul _).add ((pair_trans_integrableOn a ha hil).const_mul _)

theorem ws_muQ_integrable (ha : StressData p a) (hK : ws_Ker p a Cs M M' Q) {i l : Fin n} (hil : i ≠ l) :
    IntegrableOn (fun t => p.lam * stressMu (relR a t i l) * Q l t) (Icc 0 p.T) :=
  (hK.Qint l).continuousOn_mul (continuousOn_const.mul (StressRest.budget_pair_cont p a ha i l hil).2.1) isCompact_Icc

theorem ws_cKd_bound (ha : StressData p a) (hK : ws_Ker p a Cs M M' Q) {Cψ : ℝ}
    (hCψ : ∀ w : Pos, ‖fderiv ℝ stressPsi w‖ ≤ Cψ) {i l : Fin n} (hil : i ≠ l) :
    ∀ᵐ t, t ∈ Ioo 0 p.T → |correctionC p 1 (relR a t i l) * deriv (ws_K a M i l) t| ≤
      ws_maj p a Cs Cψ i l t + corrM * (p.lam * stressMu (relR a t i l) * Q l t) := by
  filter_upwards [ws_K_deriv ha hK hCψ hil] with t ht htI
  have htc := Ioo_subset_Icc_self htI
  have hr : 0 < relR a t i l := ha.distinct t htc i l hil
  have hCs := hK.nonneg
  have hCψ0 : 0 ≤ Cψ := (norm_nonneg _).trans (hCψ 0)
  have hlam : 0 ≤ p.lam := (ha.valid.2.2.2.2.2.2.2.1).le
  have hμ := stressMu_pos_le_one (relR a t i l)
  have hψ := stressPsi_facts.2.1 (relV a t i l)
  have hc := ws_correction_le ha.valid hr
  have hc' : |correctionC p 1 (relR a t i l)| ≤ corrM * (relR a t i l * dimForce p (relR a t i l)) := by
    refine (correction_le_dimStress ha.valid hr).trans ?_
    exact mul_le_mul_of_nonneg_right corrK_le_corrM (mul_nonneg hr.le (dimForce_nonneg hlam hr.le))
  set c := |correctionC p 1 (relR a t i l)| with hcdef
  have hc0 : 0 ≤ c := abs_nonneg _
  set A := ‖dimAccel p a t i‖ + ‖dimAccel p a t l‖ with hA
  have hA0 : 0 ≤ A := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hQ := hK.Q0 l t
  have hX0 : 0 ≤ (Cψ + 1) * Cs * A + Q l t := add_nonneg (mul_nonneg (mul_nonneg (by linarith) hCs) hA0) hQ
  have f1 := mul_le_mul_of_nonneg_right hc hX0
  have hY0 : 0 ≤ 2 * Cs * (stressPsi (relV a t i l) * ((relR a t i l)⁻¹ * ‖perpV a t i l‖)) :=
    mul_nonneg (mul_nonneg (by norm_num) hCs)
      (mul_nonneg hψ.1 (mul_nonneg (inv_nonneg.2 hr.le) (norm_nonneg _)))
  have f2 := mul_le_mul_of_nonneg_right hc' hY0
  have e : corrM * (relR a t i l * dimForce p (relR a t i l)) *
      (2 * Cs * (stressPsi (relV a t i l) * ((relR a t i l)⁻¹ * ‖perpV a t i l‖))) =
      2 * corrM * Cs * (dimForce p (relR a t i l) * stressPsi (relV a t i l) * ‖perpV a t i l‖) := by
    field_simp
  rw [abs_mul, ← hcdef]
  refine (mul_le_mul_of_nonneg_left (ht htI).2 hc0).trans ?_
  unfold ws_maj
  rw [← hA]
  rw [mul_add]
  have e2 : corrM * (p.lam * stressMu (relR a t i l)) * ((Cψ + 1) * Cs * A + Q l t) =
      corrM * (Cψ + 1) * Cs * p.lam * (stressMu (relR a t i l) * A) +
        corrM * (p.lam * stressMu (relR a t i l) * Q l t) := by ring
  linarith

theorem ws_deriv_aem (i l : Fin n) :
    AEStronglyMeasurable (fun t => deriv (ws_K a M i l) t) (volume.restrict (Icc 0 p.T)) :=
  (measurable_deriv _).aestronglyMeasurable

theorem ws_cKd_integrable (ha : StressData p a) (hK : ws_Ker p a Cs M M' Q) {i l : Fin n} (hil : i ≠ l) :
    IntegrableOn (fun t => correctionC p 1 (relR a t i l) * deriv (ws_K a M i l) t) (Icc 0 p.T) := by
  obtain ⟨-, -, -, -, -, Cψ, hCψ0, hCψ⟩ := stressPsi_facts
  have hmaj : IntegrableOn (fun t => ws_maj p a Cs Cψ i l t + corrM * (p.lam * stressMu (relR a t i l) * Q l t))
      (Icc 0 p.T) := (ws_maj_integrable ha Cs Cψ hil).add ((ws_muQ_integrable ha hK hil).const_mul corrM)
  refine Integrable.mono' hmaj
    (((ws_correction_contOn ha hil).aestronglyMeasurable measurableSet_Icc).mul (ws_deriv_aem i l)) ?_
  have hI : volume.restrict (Icc 0 p.T) = volume.restrict (Ioo 0 p.T) :=
    Measure.restrict_congr_set (Ioo_ae_eq_Icc' (by simp) (by simp)).symm
  rw [hI, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [ws_cKd_bound ha hK hCψ hil] with t ht htI
  rw [Real.norm_eq_abs]
  exact ht htI

theorem ws_theta_contOn (ha : StressData p a) (hK : ws_Ker p a Cs M M' Q) {i l : Fin n} (hil : i ≠ l) :
    ContinuousOn (fun t => deriv stressTheta (relR a t i l) * inner ℝ (relN a t i l) (relV a t i l) * ws_K a M i l t)
      (Icc 0 p.T) := by
  have hr := theta_pair_continuousOn a ha hil
  have hX : ContinuousOn (fun t => relX a t i l) (Icc 0 p.T) := (ha.continuous_x i).sub (ha.continuous_x l)
  have hR : ContinuousOn (fun t => relR a t i l) (Icc 0 p.T) := hX.norm
  have hn : ContinuousOn (fun t => relN a t i l) (Icc 0 p.T) :=
    (hR.inv₀ (fun t ht => (ha.distinct t ht i l hil).ne')).smul hX
  have hv : ContinuousOn (fun t => relV a t i l) (Icc 0 p.T) := (ha.continuous_v i).sub (ha.continuous_v l)
  exact (hr.mul (hn.inner hv)).mul (ws_K_contOn ha hK hil)

theorem ws_force_contOn (ha : StressData p a) (hK : ws_Ker p a Cs M M' Q) {i l : Fin n} (hil : i ≠ l) :
    ContinuousOn (fun t => dimForce p (relR a t i l) * inner ℝ (relN a t i l) (relV a t i l) * ws_K a M i l t)
      (Icc 0 p.T) := by
  have hX : ContinuousOn (fun t => relX a t i l) (Icc 0 p.T) := (ha.continuous_x i).sub (ha.continuous_x l)
  have hR : ContinuousOn (fun t => relR a t i l) (Icc 0 p.T) := hX.norm
  have hn : ContinuousOn (fun t => relN a t i l) (Icc 0 p.T) :=
    (hR.inv₀ (fun t ht => (ha.distinct t ht i l hil).ne')).smul hX
  have hv : ContinuousOn (fun t => relV a t i l) (Icc 0 p.T) := (ha.continuous_v i).sub (ha.continuous_v l)
  exact (((StressRest.budget_pair_cont p a ha i l hil).1).mul (hn.inner hv)).mul (ws_K_contOn ha hK hil)

/-- Radial integration by parts on the membership interval `[t₀,T]` of one pair. -/
theorem ws_radial_ibp (ha : StressData p a) (hK : ws_Ker p a Cs M M' Q) {i l : Fin n} (hil : i ≠ l) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc 0 p.T) :
    ∫ t in Icc t₀ p.T, dimForce p (relR a t i l) * inner ℝ (relN a t i l) (relV a t i l) * ws_K a M i l t =
      correctionC p 1 (relR a t₀ i l) * ws_K a M i l t₀ - correctionC p 1 (relR a p.T i l) * ws_K a M i l p.T +
        (∫ t in Icc t₀ p.T, correctionC p 1 (relR a t i l) * deriv (ws_K a M i l) t) +
        (corrC0 p) * p.lam * ∫ t in Icc t₀ p.T, deriv stressTheta (relR a t i l) *
          inner ℝ (relN a t i l) (relV a t i l) * ws_K a M i l t := by
  obtain ⟨-, -, -, -, -, Cψ, hCψ0, hCψ⟩ := stressPsi_facts
  have hT : (0:ℝ) ≤ p.T := ha.valid.2.2.1
  have ht0 : 0 ≤ t₀ := ht₀.1
  have ht_le : t₀ ≤ p.T := ht₀.2
  have hpos : ∀ t ∈ Icc 0 p.T, 0 < relR a t i l := fun t ht => ha.distinct t ht i l hil
  have hcC : ContDiffOn ℝ 1 (correctionC p 1) (Ioi 0) := (correction_primitive_facts p 1 ha.valid one_pos).1
  have hdc : ∀ r : ℝ, 0 < r → deriv (correctionC p 1) r =
      -dimForce p r / 1 ^ 2 + (corrC0 p) * ell p 1 * deriv stressTheta r :=
    fun r hr => ((correction_primitive_facts p 1 ha.valid one_pos).2 r hr).2
  have hr_ac := relR_ac a ha i l hil
  have hf_ac : AbsolutelyContinuousOnInterval (fun τ => correctionC p 1 (relR a τ i l)) 0 p.T :=
    ac_comp_contDiffOn isOpen_Ioi hcC hT hr_ac (fun t ht => hpos t ht)
  have hK_ac := ws_K_ac ha hK hil
  have hf_d : ∀ τ ∈ Ioo 0 p.T, HasDerivAt (fun σ => correctionC p 1 (relR a σ i l))
      (deriv (correctionC p 1) (relR a τ i l) * inner ℝ (relN a τ i l) (relV a τ i l)) τ := by
    intro τ hτ
    have hdiff : HasDerivAt (correctionC p 1) (deriv (correctionC p 1) (relR a τ i l)) (relR a τ i l) :=
      ((hcC.differentiableOn (by norm_num)).differentiableAt
        (Ioi_mem_nhds (hpos τ (Ioo_subset_Icc_self hτ)))).hasDerivAt
    exact HasDerivAt.comp τ (h₂ := correctionC p 1) (h := fun σ => relR a σ i l) hdiff (relR_hasDerivAt a ha i l hil hτ)
  have hsub : uIcc t₀ p.T ⊆ uIcc 0 p.T := by
    rw [uIcc_of_le ht_le, uIcc_of_le hT]
    exact Icc_subset_Icc ht0 le_rfl
  have hf_sub := hf_ac.mono hsub
  have hK_sub := hK_ac.mono hsub
  have hfd_sub : ∀ᵐ t, t ∈ Ioo t₀ p.T → HasDerivAt (fun σ => correctionC p 1 (relR a σ i l))
      (deriv (correctionC p 1) (relR a t i l) * inner ℝ (relN a t i l) (relV a t i l)) t :=
    ae_of_all _ (fun t ht => hf_d t ⟨lt_of_le_of_lt ht0 ht.1, ht.2⟩)
  have hgd_sub : ∀ᵐ t, t ∈ Ioo t₀ p.T → HasDerivAt (ws_K a M i l) (deriv (ws_K a M i l) t) t := by
    filter_upwards [ws_K_deriv ha hK hCψ hil] with t ht hmem
    exact (ht ⟨lt_of_le_of_lt ht0 hmem.1, hmem.2⟩).1.hasDerivAt
  obtain ⟨hi_fp, -, hibp⟩ := StressChord.ac_ibp ht_le hf_sub hK_sub hfd_sub hgd_sub
  have e : ∀ h : ℝ → ℝ, ∫ t in t₀..p.T, h t = ∫ t in Icc t₀ p.T, h t := fun h => by
    rw [intervalIntegral.integral_of_le ht_le, integral_Icc_eq_integral_Ioc]
  rw [e, e] at hibp
  have hsubI : Icc t₀ p.T ⊆ Icc 0 p.T := Icc_subset_Icc ht0 le_rfl
  have hcK : ContinuousOn (ws_K a M i l) (Icc t₀ p.T) := (ws_K_contOn ha hK hil).mono hsubI
  have hθint : IntegrableOn (fun t => deriv stressTheta (relR a t i l) *
      inner ℝ (relN a t i l) (relV a t i l) * ws_K a M i l t) (Icc t₀ p.T) :=
    ((ws_theta_contOn ha hK hil).mono hsubI).integrableOn_compact isCompact_Icc
  have hi_fp' : IntegrableOn (fun t => deriv (correctionC p 1) (relR a t i l) *
      inner ℝ (relN a t i l) (relV a t i l)) (Icc t₀ p.T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht_le).1 hi_fp
  have hfK : IntegrableOn (fun t => deriv (correctionC p 1) (relR a t i l) *
      inner ℝ (relN a t i l) (relV a t i l) * ws_K a M i l t) (Icc t₀ p.T) :=
    hi_fp'.mul_continuousOn hcK isCompact_Icc
  have hpt : ∀ t ∈ Icc t₀ p.T,
      dimForce p (relR a t i l) * inner ℝ (relN a t i l) (relV a t i l) * ws_K a M i l t =
        -(deriv (correctionC p 1) (relR a t i l) * inner ℝ (relN a t i l) (relV a t i l) * ws_K a M i l t) +
          (corrC0 p) * p.lam * (deriv stressTheta (relR a t i l) *
            inner ℝ (relN a t i l) (relV a t i l) * ws_K a M i l t) := by
    intro t ht
    rw [hdc _ (hpos t (hsubI ht)), show ell p 1 = p.lam by simp [ell]]
    ring
  have hLHS : ∫ t in Icc t₀ p.T, dimForce p (relR a t i l) * inner ℝ (relN a t i l) (relV a t i l) *
      ws_K a M i l t =
      -(∫ t in Icc t₀ p.T, deriv (correctionC p 1) (relR a t i l) * inner ℝ (relN a t i l) (relV a t i l) *
        ws_K a M i l t) + (corrC0 p) * p.lam * ∫ t in Icc t₀ p.T, deriv stressTheta (relR a t i l) *
          inner ℝ (relN a t i l) (relV a t i l) * ws_K a M i l t := by
    have hneg : IntegrableOn (fun t => -(deriv (correctionC p 1) (relR a t i l) *
        inner ℝ (relN a t i l) (relV a t i l) * ws_K a M i l t)) (Icc t₀ p.T) := hfK.neg
    rw [setIntegral_congr_fun measurableSet_Icc hpt, integral_add hneg (hθint.const_mul _),
      integral_neg, integral_const_mul]
  rw [hLHS]
  linarith [hibp]

/-- The transfer to indicator integrals over `[0,T]`. -/
theorem ws_pair_transfer (ha : StressData p a) (hK : ws_Ker p a Cs M M' Q) {m : ℝ → Finset (Fin n)}
    (hm : GrowingList p m) {i l : Fin n} (hil : i ≠ l) :
    |(∫ t in Icc 0 p.T, (growingPairSet m p.T i l).indicator
          (fun t => dimForce p (relR a t i l) * inner ℝ (relN a t i l) (relV a t i l) * ws_K a M i l t) t) -
      (∫ t in Icc 0 p.T, (growingPairSet m p.T i l).indicator
          (fun t => correctionC p 1 (relR a t i l) * deriv (ws_K a M i l) t) t) -
      (corrC0 p) * p.lam * (∫ t in Icc 0 p.T, (growingPairSet m p.T i l).indicator
          (fun t => deriv stressTheta (relR a t i l) * inner ℝ (relN a t i l) (relV a t i l) * ws_K a M i l t) t)| ≤
      2 * (corrM * p.lam * Cs) := by
  have hT : 0 ≤ p.T := ha.valid.2.2.1
  have hlam : 0 ≤ p.lam := (ha.valid.2.2.2.2.2.2.2.1).le
  have hCs := hK.nonneg
  have hcost : ∀ t ∈ Icc 0 p.T, |correctionC p 1 (relR a t i l) * ws_K a M i l t| ≤ corrM * p.lam * Cs := by
    intro t ht
    rw [abs_mul]
    refine mul_le_mul ?_ (ws_K_abs_le hK i l ht) (abs_nonneg _) (mul_nonneg corrM_pos.le hlam)
    refine (ws_correction_le ha.valid (ha.distinct t ht i l hil)).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hlam (stressMu_pos_le_one _).2) corrM_pos.le
  have h0 : 0 ≤ corrM * p.lam * Cs := mul_nonneg (mul_nonneg corrM_pos.le hlam) hCs
  have hSm : MeasurableSet (growingPairSet m p.T i l) := growingPairSet_measurable hm i l
  have hS0 : growingPairSet m p.T i l ⊆ Icc 0 p.T := fun s hs => hs.1
  by_cases hne : (growingPairSet m p.T i l).Nonempty
  · obtain ⟨hmem, hsub, hcov⟩ := growingPairSet_structure hm i l hne
    have hG := ws_radial_ibp ha hK hil hmem
    rw [indicator_setIntegral_eq hSm hS0 hsub hcov, indicator_setIntegral_eq hSm hS0 hsub hcov,
      indicator_setIntegral_eq hSm hS0 hsub hcov, hG]
    have h1 := hcost _ hmem
    have h2 := hcost p.T ⟨hT, le_rfl⟩
    have h3 := abs_sub (correctionC p 1 (relR a (sInf (growingPairSet m p.T i l)) i l) *
        ws_K a M i l (sInf (growingPairSet m p.T i l))) (correctionC p 1 (relR a p.T i l) * ws_K a M i l p.T)
    refine le_trans (le_of_eq ?_) (h3.trans (by linarith))
    congr 1
    ring
  · have hSe : growingPairSet m p.T i l = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
    simp only [hSe, Set.indicator_empty, integral_zero, mul_zero, sub_zero, abs_zero]
    exact mul_nonneg (by norm_num) h0

/-- The radial part of one pair up to the transition term. -/
theorem ws_cKd_le (ha : StressData p a) (hK : ws_Ker p a Cs M M' Q) {Cψ : ℝ}
    (hCψ : ∀ w : Pos, ‖fderiv ℝ stressPsi w‖ ≤ Cψ) {S : Set ℝ} (hS : MeasurableSet S) {i l : Fin n} (hil : i ≠ l) :
    |∫ t in Icc 0 p.T, S.indicator (fun t => correctionC p 1 (relR a t i l) * deriv (ws_K a M i l) t) t| ≤
      (∫ t in Icc 0 p.T, ws_maj p a Cs Cψ i l t) +
        corrM * ∫ t in Icc 0 p.T, S.indicator (fun t => p.lam * stressMu (relR a t i l) * Q l t) t := by
  have hCs := hK.nonneg
  have hCψ0 : 0 ≤ Cψ := (norm_nonneg _).trans (hCψ 0)
  have hq := (ws_muQ_integrable ha hK hil).indicator hS
  have hmaj := ws_maj_integrable ha Cs Cψ hil
  have hI : volume.restrict (Icc 0 p.T) = volume.restrict (Ioo 0 p.T) :=
    Measure.restrict_congr_set (Ioo_ae_eq_Icc' (by simp) (by simp)).symm
  rw [← integral_const_mul corrM, ← integral_add hmaj (hq.const_mul corrM), ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hmaj.add (hq.const_mul corrM)) ?_
  rw [hI, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [ws_cKd_bound ha hK hCψ hil] with t ht htI
  by_cases h : t ∈ S
  · rw [indicator_of_mem h, indicator_of_mem h, Real.norm_eq_abs]
    exact ht htI
  · rw [indicator_of_notMem h, indicator_of_notMem h, norm_zero, mul_zero, add_zero]
    exact ws_maj_nonneg ha.valid hCs hCψ0 i l t

/-- `ws_Qint` as a sum over the pairs of the indicator integrals. -/
theorem ws_Qint_eq (ha : StressData p a) (hK : ws_Ker p a Cs M M' Q) {m : ℝ → Finset (Fin n)} (hm : GrowingList p m) :
    ws_Qint p a m Q = ∑ i, ∑ l ∈ Finset.Ioi i, ∫ t in Icc 0 p.T,
      (growingPairSet m p.T i l).indicator (fun t => p.lam * stressMu (relR a t i l) * Q l t) t := by
  unfold ws_Qint
  exact memSum_integral_eq hm (fun i l t => p.lam * stressMu (relR a t i l) * Q l t)
    (fun i l hil => ws_muQ_integrable ha hK hil.ne)

/-- The radial part: the signed force work of `K` is the transition term plus budgets. -/
theorem ws_radial (sigma B : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    p.sigma = sigma → p.extBound = B → StressData p a → ∀ (m : ℝ → Finset (Fin n)), GrowingList p m →
    ∀ (Cs : ℝ) (M M' : Fin n → ℝ → ws_Op) (Q : Fin n → ℝ → ℝ), ws_Ker p a Cs M M' Q →
    |(∑ i, ∑ l ∈ Finset.Ioi i, ∫ t in Icc 0 p.T, (growingPairSet m p.T i l).indicator
          (fun t => dimForce p (relR a t i l) * inner ℝ (relN a t i l) (relV a t i l) * ws_K a M i l t) t) -
      (corrC0 p) * p.lam * (∑ i, ∑ l ∈ Finset.Ioi i, ∫ t in Icc 0 p.T, (growingPairSet m p.T i l).indicator
          (fun t => deriv stressTheta (relR a t i l) * inner ℝ (relN a t i l) (relV a t i l) * ws_K a M i l t) t)| ≤
      C * Cs * (p.lam * (p.k : ℝ) ^ 2 + budgetT p a p.T + budgetW p a p.T +
        p.lam * (budgetB p a p.T + p.k * budgetE a p.T)) + corrM * ws_Qint p a m Q := by
  obtain ⟨-, -, -, -, -, Cψ, hCψ0, hCψ⟩ := stressPsi_facts
  obtain ⟨Cc, hCc, hchord⟩ := stress_chord_bound
  have hCψ1 : 0 ≤ Cψ + 1 := by linarith
  have hM := corrM_pos
  refine ⟨2 * corrM + corrM * (Cψ + 1) * Cc, ?_, ?_⟩
  · have := mul_nonneg (mul_nonneg hM.le hCψ1) hCc.le
    linarith
  intro n p a _ _ ha m hm Cs M M' Q hK
  have hT : 0 ≤ p.T := ha.valid.2.2.1
  have hCs := hK.nonneg
  have hlam : 0 ≤ p.lam := (ha.valid.2.2.2.2.2.2.2.1).le
  have hTmem : p.T ∈ Icc 0 p.T := ⟨hT, le_rfl⟩
  obtain ⟨-, -, -, hnn, -⟩ := StressRest.budgets_continuous_nonneg p a ha
  obtain ⟨hWn, hTn, hBn, hEn⟩ := hnn p.T hTmem
  set V := budgetB p a p.T + p.k * budgetE a p.T with hV
  have hV0 : 0 ≤ V := add_nonneg hBn (mul_nonneg (Nat.cast_nonneg _) hEn)
  have hS1 : ∫ t in Icc 0 p.T, ∑ i, ∑ l ∈ Finset.Ioi i,
      stressMu (relR a t i l) * (‖dimAccel p a t i‖ + ‖dimAccel p a t l‖) ≤ Cc * V := by
    have hcv : FrameTests.Valid (⟨∅, fun _ _ => (0:ℝ)⟩ : FrameTests 0) := fun b hb => by simp at hb
    have h := (hchord (d := 0) p a ha ⟨fun x => x.elim0, by intro x; exact x.elim0⟩ 1 p.T
      (pressure_speed_one p ha.valid) hTmem _ hcv).1
    simp only [one_mul, div_one, scaledR, scaledAccel, one_pow, inv_one, one_smul] at h
    exact h
  have hS2 := transverse_budget p a ha
  have hA : ∀ i : Fin n, ∀ l ∈ Finset.Ioi i, IntegrableOn
      (fun t => stressMu (relR a t i l) * (‖dimAccel p a t i‖ + ‖dimAccel p a t l‖)) (Icc 0 p.T) :=
    fun i l hl => pair_acc_integrableOn a ha (Finset.mem_Ioi.1 hl).ne
  have hR : ∀ i : Fin n, ∀ l ∈ Finset.Ioi i, IntegrableOn
      (fun t => dimForce p (relR a t i l) * stressPsi (relV a t i l) * ‖perpV a t i l‖) (Icc 0 p.T) :=
    fun i l hl => pair_trans_integrableOn a ha (Finset.mem_Ioi.1 hl).ne
  have hsum : ∀ (f : Fin n → Fin n → ℝ → ℝ), (∀ i, ∀ l ∈ Finset.Ioi i, IntegrableOn (f i l) (Icc 0 p.T)) →
      ∑ i, ∑ l ∈ Finset.Ioi i, ∫ t in Icc 0 p.T, f i l t = ∫ t in Icc 0 p.T, ∑ i, ∑ l ∈ Finset.Ioi i, f i l t := by
    intro f hf
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (hf i))]
    exact Finset.sum_congr rfl (fun i _ => (integral_finsetSum _ (hf i)).symm)
  have hmajsum : ∑ i, ∑ l ∈ Finset.Ioi i, ∫ t in Icc 0 p.T, ws_maj p a Cs Cψ i l t ≤
      corrM * (Cψ + 1) * Cs * p.lam * (Cc * V) + 2 * corrM * Cs * (budgetT p a p.T + budgetW p a p.T) := by
    have e : ∀ i : Fin n, ∀ l ∈ Finset.Ioi i, ∫ t in Icc 0 p.T, ws_maj p a Cs Cψ i l t =
        corrM * (Cψ + 1) * Cs * p.lam * (∫ t in Icc 0 p.T,
          stressMu (relR a t i l) * (‖dimAccel p a t i‖ + ‖dimAccel p a t l‖)) +
        2 * corrM * Cs * ∫ t in Icc 0 p.T,
          dimForce p (relR a t i l) * stressPsi (relV a t i l) * ‖perpV a t i l‖ := by
      intro i l hl
      unfold ws_maj
      rw [integral_add ((hA i l hl).const_mul _) ((hR i l hl).const_mul _), integral_const_mul, integral_const_mul]
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (e i))]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum _ hA, hsum _ hR]
    exact add_le_add (mul_le_mul_of_nonneg_left hS1
      (mul_nonneg (mul_nonneg (mul_nonneg hM.le hCψ1) hCs) hlam))
      (mul_le_mul_of_nonneg_left hS2 (mul_nonneg (mul_nonneg (by norm_num) hM.le) hCs))
  have hE : ∑ i : Fin n, ∑ _l ∈ Finset.Ioi i, 2 * (corrM * p.lam * Cs) ≤ 2 * corrM * Cs * (p.lam * (p.k:ℝ) ^ 2) := by
    have h := pair_constants_sum_le ha.count (show 0 ≤ 2 * (corrM * p.lam * Cs) from
      mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hM.le hlam) hCs))
    exact h.trans_eq (by ring)
  set X1 := ∑ i, ∑ l ∈ Finset.Ioi i, ∫ t in Icc 0 p.T, (growingPairSet m p.T i l).indicator
    (fun t => dimForce p (relR a t i l) * inner ℝ (relN a t i l) (relV a t i l) * ws_K a M i l t) t with hX1
  set X2 := ∑ i, ∑ l ∈ Finset.Ioi i, ∫ t in Icc 0 p.T, (growingPairSet m p.T i l).indicator
    (fun t => correctionC p 1 (relR a t i l) * deriv (ws_K a M i l) t) t with hX2
  set X3 := ∑ i, ∑ l ∈ Finset.Ioi i, ∫ t in Icc 0 p.T, (growingPairSet m p.T i l).indicator
    (fun t => deriv stressTheta (relR a t i l) * inner ℝ (relN a t i l) (relV a t i l) * ws_K a M i l t) t with hX3
  have h1 : |X1 - X2 - corrC0 p * p.lam * X3| ≤ 2 * corrM * Cs * (p.lam * (p.k:ℝ) ^ 2) := by
    refine le_trans ?_ hE
    rw [hX1, hX2, hX3]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun l hl => ?_))
    have h := ws_pair_transfer ha hK hm (Finset.mem_Ioi.1 hl).ne
    simpa only [Finset.mul_sum] using h
  have h2 : |X2| ≤ corrM * (Cψ + 1) * Cs * p.lam * (Cc * V) +
      2 * corrM * Cs * (budgetT p a p.T + budgetW p a p.T) + corrM * ws_Qint p a m Q := by
    have h : |X2| ≤ (∑ i, ∑ l ∈ Finset.Ioi i, ∫ t in Icc 0 p.T, ws_maj p a Cs Cψ i l t) +
        corrM * ws_Qint p a m Q := by
      rw [ws_Qint_eq ha hK hm, hX2]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun l hl => ?_))
      exact ws_cKd_le ha hK hCψ (growingPairSet_measurable hm i l) (Finset.mem_Ioi.1 hl).ne
    linarith
  have hfin : |X1 - corrC0 p * p.lam * X3| ≤ |X1 - X2 - corrC0 p * p.lam * X3| + |X2| := by
    have h := abs_add_le (X1 - X2 - corrC0 p * p.lam * X3) X2
    have e : X1 - X2 - corrC0 p * p.lam * X3 + X2 = X1 - corrC0 p * p.lam * X3 := by ring
    rwa [e] at h
  refine hfin.trans ((add_le_add h1 h2).trans ?_)
  set U := budgetT p a p.T + budgetW p a p.T with hU
  have hU0 : 0 ≤ U := add_nonneg hTn hWn
  have eX : p.lam * (p.k:ℝ) ^ 2 + budgetT p a p.T + budgetW p a p.T + p.lam * V =
      p.lam * (p.k:ℝ) ^ 2 + U + p.lam * V := by rw [hU]; ring
  rw [eX]
  have hL : 0 ≤ p.lam * (p.k:ℝ) ^ 2 := mul_nonneg hlam (sq_nonneg _)
  have hlV : 0 ≤ p.lam * V := mul_nonneg hlam hV0
  have hcc : 0 ≤ corrM * (Cψ + 1) * Cc := mul_nonneg (mul_nonneg hM.le hCψ1) hCc.le
  have p1 := mul_nonneg (mul_nonneg hcc hCs) (add_nonneg hL hU0)
  have p2 := mul_nonneg (mul_nonneg hM.le hCs) hlV
  nlinarith [p1, p2]

end ChaosF.Proofs
