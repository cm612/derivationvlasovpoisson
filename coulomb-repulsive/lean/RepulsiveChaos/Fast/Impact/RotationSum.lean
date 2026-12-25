module
public import RepulsiveChaos.Fast.Impact.RotationBudget
public import RepulsiveChaos.Fast.Impact.ExteriorBudget

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

theorem activeGood_as_tsum {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s rho c τ : ℝ) (i j : Fin n) :
    activeGoodDurationENN p a H s rho c τ i j =
      ∑' e : ℝ × ℝ, if retainedExcursion a H s rho i j e ∧
        (fastPassage p a H c i j e ∧ fastExteriorGood a H c i j e) ∧ τ ∈ Ioo e.1 e.2
        then ENNReal.ofReal (e.2-e.1) else 0 := by
  classical
  unfold activeGoodDurationENN
  apply tsum_congr
  intro e
  by_cases h : retainedExcursion a H s rho i j e
  · simp [h,retained_ne h,and_assoc]
  · simp [h]

theorem forceDir_nonneg {n : ℕ} (p : StressParams) (a : StressPaths n) (hp : p.Valid) (H τ : ℝ) (i j : Fin n) :
    0 ≤ forceDir p a H τ i j := by
  rw [forceDir_eq_anchors]
  exact add_nonneg (forceDirAnchor_nonneg p a hp H τ i j) (forceDirAnchor_nonneg p a hp H τ j i)

/-- The good-excursion rotation sum is charged to one force integral
and the all-fast exterior duration integral. -/
theorem omega_rotation_charge :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
      (hσ : p.sigma ≤ 1/2) (H s rho c K : ℝ), speedScale p H → s ∈ Icc 0 p.T →
      rho ∈ Icc (1/2:ℝ) 1 → 1 ≤ K → FastGeometryAt c K →
      ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,∑' e : ℝ × ℝ,
        if retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e ∧ fastExteriorGood a H c i j e then
          ENNReal.ofReal (∫ τ in Icc e.1 e.2, ‖deriv (fun u => fastDirection a H u i j) τ‖) else 0) ≤
      ENNReal.ofReal (C₁*K)*((∫⁻ τ in Icc 0 (H*s),forceDirPart p a H s rho c (fun _ _ _ => True) τ) +
        ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,∫⁻ τ in Icc 0 (H*s),
          activeFastDurationENN p a H s rho c τ i j*ENNReal.ofReal ((‖a.f (τ/H) i‖+‖a.f (τ/H) j‖)/H^2))) := by
  obtain ⟨C₁,hC₁,hder⟩ := omega_deriv_le
  refine ⟨C₁,hC₁,?_⟩
  intro n p a ha hσ H s rho c K hH hs hrho hK hgeom
  have hHp := StressChord.speedScale_pos hH
  have hKK : 0 ≤ C₁*K := by positivity
  let F (i j : Fin n) (τ : ℝ) := forceDir p a H (pressureClamp H s τ) i j
  let E (i j : Fin n) (τ : ℝ) := (‖a.f (τ/H) i‖+‖a.f (τ/H) j‖)/H^2
  have hF (i j : Fin n) : Measurable (F i j) := forceDir_clamp_measurable p a ha H s hH hs i j
  have hE (i j : Fin n) : Measurable (E i j) :=
    (((ha.ext_meas i).comp (measurable_id.div_const H)).norm.add
      ((ha.ext_meas j).comp (measurable_id.div_const H)).norm).div_const _
  have hFn (i j : Fin n) (τ : ℝ) : 0 ≤ F i j τ := forceDir_nonneg p a ha.valid H _ i j
  have hEn (i j : Fin n) (τ : ℝ) : 0 ≤ E i j τ := by unfold E; positivity
  let G (i j : Fin n) (τ : ℝ) := F i j τ+E i j τ
  let D (i j : Fin n) (τ : ℝ) := activeGoodDurationENN p a H s rho c τ i j
  let A (i j : Fin n) (τ : ℝ) := activeFastDurationENN p a H s rho c τ i j
  let f (i j : Fin n) (e : ℝ × ℝ) : ℝ≥0∞ :=
    if retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e ∧ fastExteriorGood a H c i j e then
      ENNReal.ofReal (∫ τ in Icc e.1 e.2, ‖deriv (fun u => fastDirection a H u i j) τ‖) else 0
  have hpair (i j : Fin n) : (∑' e,f i j e) ≤ ENNReal.ofReal (C₁*K)*
      (∫⁻ τ in Icc 0 (H*s),D i j τ*ENNReal.ofReal (G i j τ)) := by
    have hswap := retained_tsum_swap a H s rho i j
      (fun e => fastPassage p a H c i j e ∧ fastExteriorGood a H c i j e)
      (fun e => e.2-e.1) (G i j) ((hF i j).add (hE i j))
    have hswap' : (∑' e : ℝ × ℝ, if retainedExcursion a H s rho i j e ∧
        (fastPassage p a H c i j e ∧ fastExteriorGood a H c i j e) then
        ENNReal.ofReal (e.2-e.1)*(∫⁻ τ in Icc e.1 e.2, ENNReal.ofReal (G i j τ)) else 0) =
        ∫⁻ τ in Icc 0 (H*s),D i j τ*ENNReal.ofReal (G i j τ) := by
      refine Eq.trans ?_ (hswap.trans ?_)
      · apply tsum_congr
        intro e
        by_cases he : retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e ∧ fastExteriorGood a H c i j e <;> simp [he]
      apply lintegral_congr
      intro τ
      rw [show D i j τ = activeGoodDurationENN p a H s rho c τ i j from rfl,activeGood_as_tsum]
      congr 1
      apply tsum_congr
      intro e
      by_cases he : retainedExcursion a H s rho i j e ∧
        (fastPassage p a H c i j e ∧ fastExteriorGood a H c i j e) ∧ τ ∈ Ioo e.1 e.2 <;> simp [he]
    clear hswap
    rw [← hswap',← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro e
    by_cases he : retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e ∧ fastExteriorGood a H c i j e
    · unfold f
      rw [if_pos he,if_pos he]
      have hv (τ : ℝ) (ht : τ ∈ Icc e.1 e.2) := (hgeom p a ha hσ H s rho hH hs hrho i j e (retained_ne he.1) he.1 he.2.1 he.2.2 τ ht).1
      have hI := (fastDirection_regular p a ha H s rho K hHp hs hrho hK i j (retained_ne he.1) e he.1 hv).2.2.1
      have hnon : 0 ≤ e.2-e.1 := sub_nonneg.mpr he.1.1.2.1.le
      rw [ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall (fun _ => norm_nonneg _)),
        ← mul_assoc,← ENNReal.ofReal_mul hKK,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono_ae
      filter_upwards [hder p a ha H s rho K hH hs hrho hK i j e (retained_ne he.1) he.1 hv,
        ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=e.1) (b:=e.2))] with τ ht hτ
      rw [← ENNReal.ofReal_mul (mul_nonneg hKK hnon)]
      apply ENNReal.ofReal_le_ofReal
      have ht' := retained_time_mem he.1 hτ
      simpa [G,F,E,pressureClamp_eq ht',mul_assoc] using ht
    · simp [f,he]
  change ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,∑' e,f i j e) ≤ _
  calc
    _ ≤ ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,ENNReal.ofReal (C₁*K)*
          (∫⁻ τ in Icc 0 (H*s),D i j τ*ENNReal.ofReal (G i j τ))) := by
      gcongr
      exact hpair _ _
    _ = ENNReal.ofReal (C₁*K)*(ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,
          ∫⁻ τ in Icc 0 (H*s),D i j τ*ENNReal.ofReal (G i j τ))) := by
      simp_rw [← Finset.mul_sum]
      ac_rfl
    _ ≤ _ := by
      apply mul_le_mul_right
      have hmeas (i j : Fin n) : Measurable (fun τ => D i j τ*ENNReal.ofReal (G i j τ)) :=
        (activeGoodDuration_measurable p a H s rho c i j).mul ((hF i j).add (hE i j)).ennreal_ofReal
      have heq (i : Fin n) : (∑ j ∈ Finset.Ioi i,∫⁻ τ in Icc 0 (H*s),D i j τ*ENNReal.ofReal (G i j τ)) =
          ∫⁻ τ in Icc 0 (H*s),∑ j ∈ Finset.Ioi i,D i j τ*ENNReal.ofReal (G i j τ) :=
        (lintegral_finsetSum _ (fun j _ => hmeas i j)).symm
      simp_rw [heq]
      rw [← lintegral_finsetSum _ (fun i _ => Finset.measurable_sum _ (fun j _ => hmeas i j)),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hAmeas (i j : Fin n) : Measurable (fun τ => A i j τ*ENNReal.ofReal (E i j τ)) :=
        (activeFastDuration_measurable p a H s rho c i j).mul (hE i j).ennreal_ofReal
      have hEx : ENNReal.ofReal (ell p H) * (∑ i,∑ j ∈ Finset.Ioi i,∫⁻ τ in Icc 0 (H*s),A i j τ*ENNReal.ofReal (E i j τ)) =
          ∫⁻ τ in Icc 0 (H*s),ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,A i j τ*ENNReal.ofReal (E i j τ)) := by
        have hh (i : Fin n) := (lintegral_finsetSum (μ:=volume.restrict (Icc 0 (H*s))) (Finset.Ioi i) (fun j _ => hAmeas i j)).symm
        simp_rw [hh]
        rw [← lintegral_finsetSum _ (fun i _ => Finset.measurable_sum _ (fun j _ => hAmeas i j)),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      change _ ≤ (∫⁻ τ in Icc 0 (H*s),forceDirPart p a H s rho c (fun _ _ _ => True) τ)+_
      rw [hEx]
      have hme : Measurable (fun τ => ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,A i j τ*ENNReal.ofReal (E i j τ))) :=
        measurable_const.mul (Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ => hAmeas i j)))
      rw [← lintegral_add_right (forceDirPart p a H s rho c (fun _ _ _ => True)) hme]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=H*s))] with τ ht
      rw [forceDirPart_eq_pairs p a ha H s rho c τ]
      simp_rw [show ∀ i j, G i j τ = F i j τ+E i j τ from fun _ _ => rfl,
        ENNReal.ofReal_add (hFn _ _ τ) (hEn _ _ τ)]
      simp only [F,pressureClamp_eq ht,mul_add,Finset.sum_add_distrib]
      apply add_le_add_right
      apply mul_le_mul_right
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_left (activeGood_le p a H s rho c τ i j) _

end RepulsiveChaos
