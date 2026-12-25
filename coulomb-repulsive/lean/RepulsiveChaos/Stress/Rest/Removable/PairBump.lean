module
public import RepulsiveChaos.Stress.Rest.Removable.GatedDefs
public import RepulsiveChaos.Stress.Rest.Growing.Radial
public import RepulsiveChaos.Stress.Rest.Growing.MemberSplit
public import RepulsiveChaos.Stress.Rest.Growing.PairPieces

/-!
# Part IV (pair level): radial integration by parts to an endpoint `e`, and one bump

RS17 `radial_ibp_to` (copy of `radial_ibp` with right endpoint `e`), RS18 `pairSet_Iio_integral`,
RS20 `pair_bump_transfer`, RS23 `scalarK_bump_le`.
-/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology
open Classical
open StressChord

/-- (RS17) G7 with right endpoint `e ∈ [t₀,T]` instead of `T`.  Copy of `radial_ibp` (the only changes: `p.T` replaced by `e`
in the integration interval and in the points where the one-sided derivative bound is used). -/
theorem radial_ibp_to {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a) {Cs : ℝ}
    (g : ℝ × Phase → ℝ) (hg : StressScore p Cs g) (i j : Fin n) (hij : i ≠ j) {t₀ e : ℝ}
    (ht₀ : t₀ ∈ Icc 0 p.T) (he : e ∈ Icc 0 p.T) (hte : t₀ ≤ e) :
    ∫ t in Icc t₀ e, dimForce p (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j =
      correctionC p 1 (relR a t₀ i j) * scalarK g a t₀ i j - correctionC p 1 (relR a e i j) * scalarK g a e i j +
        (∫ t in Icc t₀ e, correctionC p 1 (relR a t i j) * scalarKDeriv p g a t i j) +
        (corrC0 p) * p.lam * ∫ t in Icc t₀ e, deriv stressTheta (relR a t i j) *
          inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j := by
  have hT : (0:ℝ) ≤ p.T := ha.valid.2.2.1
  have ht0 : 0 ≤ t₀ := ht₀.1
  have he_le : e ≤ p.T := he.2
  have hpos : ∀ t ∈ Icc 0 p.T, 0 < relR a t i j := fun t ht => ha.distinct t ht i j hij
  have hcC : ContDiffOn ℝ 1 (correctionC p 1) (Ioi 0) :=
    (correction_primitive_facts p 1 ha.valid one_pos).1
  have hdc : ∀ r : ℝ, 0 < r → deriv (correctionC p 1) r =
      -dimForce p r / 1 ^ 2 + (corrC0 p) * ell p 1 * deriv stressTheta r :=
    fun r hr => ((correction_primitive_facts p 1 ha.valid one_pos).2 r hr).2
  have hr_ac := relR_ac a ha i j hij
  have hf_ac : AbsolutelyContinuousOnInterval (fun τ => correctionC p 1 (relR a τ i j)) 0 p.T :=
    ac_comp_contDiffOn isOpen_Ioi hcC hT hr_ac (fun t ht => hpos t ht)
  obtain ⟨hK_ac, hK_d⟩ := scalarK_ac_deriv a ha g hg i j hij
  have hf_d : ∀ τ ∈ Ioo 0 p.T, HasDerivAt (fun σ => correctionC p 1 (relR a σ i j))
      (deriv (correctionC p 1) (relR a τ i j) * inner ℝ (relN a τ i j) (relV a τ i j)) τ := by
    intro τ hτ
    have hdiff : HasDerivAt (correctionC p 1) (deriv (correctionC p 1) (relR a τ i j)) (relR a τ i j) :=
      ((hcC.differentiableOn (by norm_num)).differentiableAt
        (Ioi_mem_nhds (hpos τ (Ioo_subset_Icc_self hτ)))).hasDerivAt
    exact HasDerivAt.comp τ (h₂ := correctionC p 1) (h := fun σ => relR a σ i j) hdiff (relR_hasDerivAt a ha i j hij hτ)
  have hsub : uIcc t₀ e ⊆ uIcc 0 p.T := by
    rw [uIcc_of_le hte, uIcc_of_le hT]
    exact Icc_subset_Icc ht0 he_le
  have hf_sub := hf_ac.mono hsub
  have hK_sub := hK_ac.mono hsub
  have hfd_sub : ∀ᵐ t, t ∈ Ioo t₀ e → HasDerivAt (fun σ => correctionC p 1 (relR a σ i j))
      (deriv (correctionC p 1) (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j)) t :=
    ae_of_all _ (fun t ht => hf_d t ⟨lt_of_le_of_lt ht0 ht.1, ht.2.trans_le he_le⟩)
  have hgd_sub : ∀ᵐ t, t ∈ Ioo t₀ e → HasDerivAt (fun σ => scalarK g a σ i j) (scalarKDeriv p g a t i j) t := by
    filter_upwards [hK_d] with t ht hmem
    exact ht ⟨lt_of_le_of_lt ht0 hmem.1, hmem.2.trans_le he_le⟩
  obtain ⟨hi_fp, -, hibp⟩ := StressChord.ac_ibp hte hf_sub hK_sub hfd_sub hgd_sub
  have hint : ∀ h : ℝ → ℝ, ∫ t in t₀..e, h t = ∫ t in Icc t₀ e, h t := fun h => by
    rw [intervalIntegral.integral_of_le hte, integral_Icc_eq_integral_Ioc]
  rw [hint, hint] at hibp
  have hsubI : Icc t₀ e ⊆ Icc 0 p.T := Icc_subset_Icc ht0 he_le
  have hcr : ContinuousOn (fun t => relR a t i j) (Icc t₀ e) :=
    (hr_ac.continuousOn).mono (by rw [uIcc_of_le hT]; exact hsubI)
  have hcK : ContinuousOn (fun t => scalarK g a t i j) (Icc t₀ e) :=
    (hK_ac.continuousOn).mono (by rw [uIcc_of_le hT]; exact hsubI)
  have hXi : ContinuousOn (fun t => a.x t i) (Icc t₀ e) := (ha.continuous_x i).mono hsubI
  have hXj : ContinuousOn (fun t => a.x t j) (Icc t₀ e) := (ha.continuous_x j).mono hsubI
  have hVi : ContinuousOn (fun t => a.v t i) (Icc t₀ e) := (ha.continuous_v i).mono hsubI
  have hVj : ContinuousOn (fun t => a.v t j) (Icc t₀ e) := (ha.continuous_v j).mono hsubI
  have hcN : ContinuousOn (fun t => relN a t i j) (Icc t₀ e) :=
    (hcr.inv₀ (fun t ht => (hpos t (hsubI ht)).ne')).smul (hXi.sub hXj)
  have hcV : ContinuousOn (fun t => relV a t i j) (Icc t₀ e) := hVi.sub hVj
  have hcrp : ContinuousOn (fun t => inner ℝ (relN a t i j) (relV a t i j)) (Icc t₀ e) :=
    hcN.inner hcV
  have hθC : ContDiff ℝ (⊤ : ℕ∞) stressTheta :=
    StressChord.smoothSwitch_contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hθd : Continuous (deriv stressTheta) := hθC.continuous_deriv (by simp)
  have hcθ : ContinuousOn (fun t => deriv stressTheta (relR a t i j)) (Icc t₀ e) :=
    hθd.comp_continuousOn hcr
  have hcont : ContinuousOn (fun t => deriv stressTheta (relR a t i j) *
      inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j) (Icc t₀ e) :=
    (hcθ.mul hcrp).mul hcK
  have hθint : IntegrableOn (fun t => deriv stressTheta (relR a t i j) *
      inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j) (Icc t₀ e) :=
    hcont.integrableOn_compact isCompact_Icc
  have hi_fp' : IntegrableOn (fun t => deriv (correctionC p 1) (relR a t i j) *
      inner ℝ (relN a t i j) (relV a t i j)) (Icc t₀ e) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hte).1 hi_fp
  have hfK : IntegrableOn (fun t => deriv (correctionC p 1) (relR a t i j) *
      inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j) (Icc t₀ e) :=
    hi_fp'.mul_continuousOn hcK isCompact_Icc
  have hpt : ∀ t ∈ Icc t₀ e,
      dimForce p (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j =
        -(deriv (correctionC p 1) (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j) +
          (corrC0 p) * p.lam * (deriv stressTheta (relR a t i j) *
            inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j) := by
    intro t ht
    rw [hdc _ (hpos t (hsubI ht)), show ell p 1 = p.lam by simp [ell]]
    ring
  have hLHS : ∫ t in Icc t₀ e, dimForce p (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) *
      scalarK g a t i j =
      -(∫ t in Icc t₀ e, deriv (correctionC p 1) (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) *
        scalarK g a t i j) + (corrC0 p) * p.lam * ∫ t in Icc t₀ e, deriv stressTheta (relR a t i j) *
          inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j := by
    have hneg : IntegrableOn (fun t => -(deriv (correctionC p 1) (relR a t i j) *
        inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j)) (Icc t₀ e) := hfK.neg
    rw [setIntegral_congr_fun measurableSet_Icc hpt, integral_add hneg (hθint.const_mul _),
      integral_neg, integral_const_mul]
  rw [hLHS]
  linarith [hibp]

/-- (RS18) Indicator integral over `S_ij ∩ Iio ρ`: it is the integral of `f` over `[c_ij, ρ]` when `c_ij < ρ`, and `0` otherwise. -/
theorem pairSet_Iio_integral {n : ℕ} {p : StressParams} {M : ℝ → Finset (Fin n)} (hM : GrowingList p M)
    (i j : Fin n) {ρ : ℝ} (hρ : ρ ∈ Icc 0 p.T) (f : ℝ → ℝ) :
    ∫ t in Icc 0 p.T, ((growingPairSet M p.T i j) ∩ Iio ρ).indicator f t =
      if (growingPairSet M p.T i j).Nonempty ∧ sInf (growingPairSet M p.T i j) < ρ then
        ∫ t in Icc (sInf (growingPairSet M p.T i j)) ρ, f t else 0 := by
  have hS0 : growingPairSet M p.T i j ⊆ Icc 0 p.T := fun s hs => hs.1
  have hSm : MeasurableSet (growingPairSet M p.T i j) := growingPairSet_measurable hM i j
  by_cases hc : (growingPairSet M p.T i j).Nonempty ∧ sInf (growingPairSet M p.T i j) < ρ
  · obtain ⟨hmem, hsub, hcov⟩ := growingPairSet_structure hM i j hc.1
    have hS' : growingPairSet M p.T i j ∩ Iio ρ ⊆ Icc 0 p.T := fun t ht => hS0 ht.1
    rw [setIntegral_indicator (hSm.inter measurableSet_Iio), inter_eq_right.2 hS']
    simp only [hc.1, hc.2, and_self, ↓reduceIte]
    refine setIntegral_congr_set ?_
    rw [ae_eq_set]
    constructor
    · have hd : (growingPairSet M p.T i j ∩ Iio ρ) \ Icc (sInf (growingPairSet M p.T i j)) ρ = ∅ := by
        apply sdiff_eq_empty.2
        intro t ht
        exact ⟨(hsub ht.1).1, (mem_Iio.1 ht.2).le⟩
      rw [hd, measure_empty]
    · have hsub' : Icc (sInf (growingPairSet M p.T i j)) ρ \ (growingPairSet M p.T i j ∩ Iio ρ) ⊆ {sInf (growingPairSet M p.T i j)} ∪ {ρ} := by
        intro t ht
        by_contra hn
        simp only [mem_union, mem_singleton_iff, not_or] at hn
        have hct : sInf (growingPairSet M p.T i j) < t := lt_of_le_of_ne ht.1.1 (Ne.symm hn.1)
        have htρ : t < ρ := lt_of_le_of_ne ht.1.2 hn.2
        have htS : t ∈ growingPairSet M p.T i j :=
          (hcov ⟨hct.le, htρ.le.trans hρ.2⟩).resolve_right (fun h => hn.1 (mem_singleton_iff.1 h))
        exact ht.2 ⟨htS, htρ⟩
      exact measure_mono_null hsub' (measure_union_null (measure_singleton _) (measure_singleton _))
  · have hE : growingPairSet M p.T i j ∩ Iio ρ = ∅ := by
      ext t
      simp only [mem_inter_iff, mem_Iio, mem_empty_iff_false, iff_false, not_and]
      intro htS htρ
      exact hc ⟨⟨t, htS⟩, lt_of_le_of_lt (csInf_le ⟨0, fun s hs => hs.1.1⟩ htS) htρ⟩
    rw [hE]
    simp [hc]

/-- (RS20) G7 transferred to indicator integrals for one pair and one bump, on `[c_ij, ρ]`. -/
theorem pair_bump_transfer {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a) {Cs : ℝ}
    {h : ℝ × Phase → ℝ} (hh : StressScore p Cs h) {M : ℝ → Finset (Fin n)} (hM : GrowingList p M)
    {i j : Fin n} (hij : i ≠ j) {ρ : ℝ} (hρ : ρ ∈ Icc 0 p.T) :
    ∫ t in Icc 0 p.T, ((growingPairSet M p.T i j) ∩ Iio ρ).indicator
        (fun t => dimForce p (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) * scalarK h a t i j) t =
      (if (growingPairSet M p.T i j).Nonempty ∧ sInf (growingPairSet M p.T i j) < ρ then
        correctionC p 1 (relR a (sInf (growingPairSet M p.T i j)) i j) *
            scalarK h a (sInf (growingPairSet M p.T i j)) i j -
          correctionC p 1 (relR a ρ i j) * scalarK h a ρ i j else 0) +
      (∫ t in Icc 0 p.T, ((growingPairSet M p.T i j) ∩ Iio ρ).indicator
        (fun t => correctionC p 1 (relR a t i j) * scalarKDeriv p h a t i j) t) +
      (corrC0 p) * p.lam * (∫ t in Icc 0 p.T, ((growingPairSet M p.T i j) ∩ Iio ρ).indicator
        (fun t => deriv stressTheta (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) *
          scalarK h a t i j) t) := by
  rw [pairSet_Iio_integral hM i j hρ, pairSet_Iio_integral hM i j hρ, pairSet_Iio_integral hM i j hρ]
  split_ifs with hc
  · obtain ⟨hmem, -, -⟩ := growingPairSet_structure hM i j hc.1
    have G := radial_ibp_to p a ha h hh i j hij hmem hρ (le_of_lt hc.2)
    linarith [G]
  · simp

/-- Pointwise bound for one bump: `|K_α(t)| ≤ Jc ψ(relV) ∫_u positiveBump(free - c_α)` on `[0,T]`. -/
theorem scalarK_bump_le {n m : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a) (Tn : ℝ)
    (c : Fin m → Phase) (β : Fin m → Phase → ℝ) {A Jc : ℝ} (hP : Packed p Tn c β A Jc) (α : Fin m)
    {t : ℝ} (ht : t ∈ Icc 0 p.T) (i j : Fin n) :
    |scalarK (bumpIn Tn (c α) (β α)) a t i j| ≤
      Jc * (stressPsi (relV a t i j) *
        ∫ u in Icc (0 : ℝ) 1, positiveBump (freeCoordinate Tn t (chordPt a t i j u) - c α)) := by
  have hcont : Continuous (fun u : ℝ => Jc * positiveBump (freeCoordinate Tn t (chordPt a t i j u) - c α)) := by
    have hfc : Continuous (fun z : Phase => freeCoordinate Tn t z - c α) := by
      unfold freeCoordinate; fun_prop
    exact continuous_const.mul (positiveBump_contDiff.continuous.comp (hfc.comp (chordPt_continuous_u a t i j)))
  have hpt : ∀ u : ℝ, ‖hessNN (bumpIn Tn (c α) (β α)) a t i j u‖ ≤
      Jc * positiveBump (freeCoordinate Tn t (chordPt a t i j u) - c α) := by
    intro u
    have hN := relN_norm_le_one a t i j
    have hV := hP.2.2 α t ht (chordPt a t i j u)
    unfold hessNN
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hop := ContinuousLinearMap.le_opNorm
      (velHess (bumpIn Tn (c α) (β α)) t (chordPt a t i j u)) (relN a t i j)
    have h1 : ‖relN a t i j‖ * ‖velHess (bumpIn Tn (c α) (β α)) t (chordPt a t i j u) (relN a t i j)‖ ≤
        ‖velHess (bumpIn Tn (c α) (β α)) t (chordPt a t i j u)‖ := by
      have := mul_le_mul hN (hop.trans (mul_le_mul_of_nonneg_left hN (norm_nonneg _)))
        (norm_nonneg _) zero_le_one
      nlinarith [norm_nonneg (velHess (bumpIn Tn (c α) (β α)) t (chordPt a t i j u)), hN]
    exact h1.trans hV
  have hI : ‖∫ u in Icc (0 : ℝ) 1, hessNN (bumpIn Tn (c α) (β α)) a t i j u‖ ≤
      Jc * ∫ u in Icc (0 : ℝ) 1, positiveBump (freeCoordinate Tn t (chordPt a t i j u) - c α) := by
    have hint : IntegrableOn (fun u : ℝ => Jc * positiveBump (freeCoordinate Tn t (chordPt a t i j u) - c α))
        (Icc (0 : ℝ) 1) := hcont.continuousOn.integrableOn_compact isCompact_Icc
    have h := norm_integral_le_of_norm_le hint (ae_of_all _ hpt)
    rw [integral_const_mul] at h
    exact h
  have hψ := StressChord.stressPsi_facts.2.1 (relV a t i j)
  unfold scalarK
  rw [abs_mul, abs_of_nonneg hψ.1, Real.norm_eq_abs] at *
  calc stressPsi (relV a t i j) * |∫ u in Icc (0 : ℝ) 1, hessNN (bumpIn Tn (c α) (β α)) a t i j u|
      ≤ stressPsi (relV a t i j) * (Jc * ∫ u in Icc (0 : ℝ) 1,
          positiveBump (freeCoordinate Tn t (chordPt a t i j u) - c α)) :=
        mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hI) hψ.1
    _ = Jc * (stressPsi (relV a t i j) *
          ∫ u in Icc (0 : ℝ) 1, positiveBump (freeCoordinate Tn t (chordPt a t i j u) - c α)) := by ring

end RepulsiveChaos.StressRest
end
