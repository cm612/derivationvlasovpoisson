module
public import RepulsiveChaos.Fast.Impact.ForceRotation
public import RepulsiveChaos.Fast.Impact.TripleTensor
public import RepulsiveChaos.Fast.Count.Basic
public import RepulsiveChaos.Stress.Rest.Budgets
public import RepulsiveChaos.Stress.Pressure.BudgetBScalars

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open Classical
open scoped ENNReal

/-- A finite collection of selected retained excursions, with disjoint interiors,
can be charged to one integrable nonnegative prefix majorant. -/
theorem retained_integral_charge {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1/2:ℝ) 1)
    (i j : Fin n) (sel : (ℝ × ℝ) → Prop) (f g : ℝ → ℝ)
    (hf : IntegrableOn f (Icc 0 (H*s))) (hg : IntegrableOn g (Icc 0 (H*s)))
    (hgn : ∀ t ∈ Icc 0 (H*s), 0 ≤ g t)
    (hfg : ∀ e, retainedExcursion a H s rho i j e → sel e →
      ∀ t ∈ Icc e.1 e.2, 0 ≤ f t ∧ f t ≤ g t) :
    (∑' e : ℝ × ℝ, if retainedExcursion a H s rho i j e ∧ sel e then
      ENNReal.ofReal (∫ t in Icc e.1 e.2, f t) else 0) ≤
      ENNReal.ofReal (∫ t in Icc 0 (H*s),g t) := by
  classical
  obtain ⟨hfin,_⟩ := FastProofs.retained_card_le p a ha H s rho hH hs hrho i j
  let S := hfin.toFinset.filter sel
  have hS (e : ℝ × ℝ) : e ∈ S ↔ retainedExcursion a H s rho i j e ∧ sel e := by simp [S]
  let F (e : ℝ × ℝ) := if retainedExcursion a H s rho i j e ∧ sel e then
      ENNReal.ofReal (∫ t in Icc e.1 e.2,f t) else 0
  change ∑' e,F e ≤ _
  rw [tsum_eq_sum (s:=S) (fun e he => if_neg (fun hh => he ((hS e).2 hh)))]
  have hdom (e : ℝ × ℝ) (he : e ∈ S) :
      F e ≤ ENNReal.ofReal (∫ t in Ioo e.1 e.2,g t) := by
    have h := (hS e).1 he
    have hsub := retained_time_mem h.1
    simp only [F,h,if_true]
    rw [integral_Icc_eq_integral_Ioo]
    apply ENNReal.ofReal_le_ofReal
    exact setIntegral_mono_on (hf.mono_set (Ioo_subset_Icc_self.trans hsub)) (hg.mono_set (Ioo_subset_Icc_self.trans hsub))
      measurableSet_Ioo (fun t ht => (hfg e h.1 h.2 t (Ioo_subset_Icc_self ht)).2)
  refine (Finset.sum_le_sum hdom).trans ?_
  have hsub (e : ℝ × ℝ) (he : e ∈ S) : Ioo e.1 e.2 ⊆ Icc 0 (H*s) :=
    Ioo_subset_Icc_self.trans (retained_time_mem ((hS e).1 he).1)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun e he => setIntegral_nonneg measurableSet_Ioo (fun t ht => hgn t (hsub e he ht)))]
  apply ENNReal.ofReal_le_ofReal
  have hdisj : Set.Pairwise (↑S : Set (ℝ × ℝ)) (fun e e' => Disjoint (Ioo e.1 e.2) (Ioo e'.1 e'.2)) :=
    fun e he e' he' hne => deep_excursion_disjoint ((hS e).1 he).1.1 ((hS e').1 he').1.1 hne
  rw [← integral_biUnion_finset S (fun _ _ => measurableSet_Ioo) hdisj (fun e he => hg.mono_set (hsub e he))]
  apply setIntegral_mono_set hg (ae_restrict_of_forall_mem measurableSet_Icc hgn)
  apply Filter.Eventually.of_forall
  intro t ht
  obtain ⟨e,ht⟩ := Set.mem_iUnion.mp ht
  obtain ⟨he,ht⟩ := Set.mem_iUnion.mp ht
  exact hsub e he ht

noncomputable def fastCrossMajorant {n : ℕ} (p : StressParams) (a : StressPaths n) (t : ℝ) (i j : Fin n) : ℝ :=
  (if ‖relV a t i j‖ ≤ 1 then dimForce p (relR a t i j)*‖perpV a t i j‖ else 0) +
    dimForce p (relR a t i j)*‖relV a t i j‖*min 1 ‖relV a t i j‖

theorem fastCrossMajorant_nonneg {n : ℕ} (p : StressParams) (a : StressPaths n) (hl : 0 ≤ p.lam)
    (t : ℝ) (i j : Fin n) : 0 ≤ fastCrossMajorant p a t i j := by
  unfold fastCrossMajorant
  have hF := dimForce_nonneg hl (show 0 ≤ relR a t i j from norm_nonneg _)
  apply add_nonneg
  · split <;> positivity
  · exact mul_nonneg (mul_nonneg hF (norm_nonneg _)) (le_min zero_le_one (norm_nonneg _))

theorem fastCrossMajorant_integrable {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (i j : Fin n) (hij : i ≠ j) :
    IntegrableOn (fun t => fastCrossMajorant p a t i j) (Icc 0 p.T) := by
  obtain ⟨hF,_,hV,hP⟩ := StressRest.budget_pair_cont p a ha i j hij
  have hT := ha.valid.2.2.1
  let U := fun t => dimForce p (relR a t i j)*‖perpV a t i j‖
  have hU : IntegrableOn U (Icc 0 p.T) := (hF.mul hP.norm).integrableOn_Icc
  let S : Set ℝ := {t | ‖relV a (StressRest.restClamp p.T t) i j‖ ≤ 1}
  have hC : Continuous (fun t => relV a (StressRest.restClamp p.T t) i j) :=
    hV.comp_continuous (StressRest.restClamp_cont _) (StressRest.restClamp_mem hT)
  have hS : MeasurableSet S := measurableSet_le hC.norm.measurable measurable_const
  have hI := hU.indicator hS
  have hI' : IntegrableOn (fun t => if ‖relV a t i j‖ ≤ 1 then U t else 0) (Icc 0 p.T) := by
    refine hI.congr_fun (fun t ht => ?_) measurableSet_Icc
    by_cases he : ‖relV a t i j‖ ≤ 1
    · have heS : t ∈ S := by simpa only [S,mem_setOf_eq,StressRest.restClamp_eq ht] using he
      rw [indicator_of_mem heS,if_pos he]
    · have heS : t ∉ S := by simpa only [S,mem_setOf_eq,StressRest.restClamp_eq ht] using he
      rw [indicator_of_notMem heS,if_neg he]
  exact hI'.add (((hF.mul hV.norm).mul (continuous_min.comp_continuousOn (continuousOn_const.prodMk hV.norm))).integrableOn_Icc)

theorem fastCrossMajorant_scaled_integrable {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (i j : Fin n) (hij : i ≠ j) :
    IntegrableOn (fun τ => fastCrossMajorant p a (τ/H) i j/H^3) (Icc 0 (H*s)) := by
  have h0 := (fastCrossMajorant_integrable p a ha i j hij).mono_set (Icc_subset_Icc le_rfl hs.2)
  have h1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).2 h0
  have h2 : IntervalIntegrable (fun t => fastCrossMajorant p a (H⁻¹*t) i j)
      volume (0/H⁻¹) (s/H⁻¹) := h1.comp_mul_left
  rw [zero_div,div_inv_eq_mul,mul_comm s H] at h2
  have h3 : IntervalIntegrable (fun τ => fastCrossMajorant p a (τ/H) i j) volume 0 (H*s) := by
    simpa [div_eq_inv_mul] using h2
  exact ((intervalIntegrable_iff_integrableOn_Icc_of_le (mul_nonneg hH.le hs.1)).1 h3).div_const _

theorem fastCross_majorized {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H τ : ℝ) (hH : 0 < H) (ht : τ/H ∈ Icc 0 p.T) (i j : Fin n) (hij : i ≠ j)
    (hr : scaledR a H τ i j ≤ 1) :
    ell p H*crossNorm (relX a (τ/H) i j) (scaledW a H τ i j) ≤
      ProfileFamily.Cg*fastCrossMajorant p a (τ/H) i j/H^3 := by
  let r := scaledR a H τ i j
  let X := relX a (τ/H) i j
  let V := relV a (τ/H) i j
  let N := relN a (τ/H) i j
  have hrp : 0 < r := ha.distinct (τ/H) ht i j hij
  have hN : ‖N‖ = 1 := by
    change ‖r⁻¹ • X‖ = 1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hrp.le),show ‖X‖=r from rfl,inv_mul_cancel₀ hrp.ne']
  have hX : X = r • N := by
    change X = r • (r⁻¹ • X)
    rw [smul_smul,mul_inv_cancel₀ hrp.ne',one_smul]
  have hV : scaledW a H τ i j=H⁻¹ • V := by unfold scaledW scaledV V relV; rw [smul_sub]
  have hcross : crossNorm X (scaledW a H τ i j)=r*H⁻¹*‖perpV a (τ/H) i j‖ := by
    rw [hX,hV,fast_crossNorm_smul_left,crossNorm_smul_right,crossNorm_symm N V,crossNorm_residual _ _ hN,
      abs_of_nonneg hrp.le,abs_of_nonneg (inv_nonneg.mpr hH.le)]
    unfold perpV V N
    ring
  have hP : ‖perpV a (τ/H) i j‖ ≤ ‖V‖ := by
    change ‖fastPerp N V‖ ≤ ‖V‖
    rw [fastPerp_norm N V hN,crossNorm_symm]
    exact crossNorm_le_norm _ _ hN
  have hl := ha.valid.2.2.2.2.2.2.2.1
  have hσ := ha.valid.2.2.2.2.2.1
  have hCg : (0:ℝ) < ProfileFamily.Cg := zero_lt_one.trans_le ProfileFamily.one_le
  have hforce : p.lam*r ≤ ProfileFamily.Cg*dimForce p r := by
    have h1 := pressure_dimForce_core_ge p ha.valid r hrp hr
    have h2 : r ≤ r^(1-p.sigma) := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (y:=1) (z:=1-p.sigma) hrp hr (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 hl.le
    have h4 := mul_le_mul_of_nonneg_left h1 hCg.le
    rw [← mul_assoc, mul_inv_cancel₀ hCg.ne', one_mul] at h4
    linarith
  have hF : 0 ≤ dimForce p r := dimForce_nonneg hl.le hrp.le
  rw [show relX a (τ/H) i j=X from rfl,hcross]
  unfold fastCrossMajorant
  change ell p H*(r*H⁻¹*‖perpV a (τ/H) i j‖) ≤
    ProfileFamily.Cg*((if ‖V‖≤1 then dimForce p r*‖perpV a (τ/H) i j‖ else 0) +
      dimForce p r*‖V‖*min 1 ‖V‖)/H^3
  have hfP : p.lam*r*‖perpV a (τ/H) i j‖ ≤ ProfileFamily.Cg*(dimForce p r*‖perpV a (τ/H) i j‖) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hforce (norm_nonneg _)
  have hP' : ell p H*(r*H⁻¹*‖perpV a (τ/H) i j‖) = (p.lam*r*‖perpV a (τ/H) i j‖)/H^3 := by
    unfold ell
    field_simp
  rw [hP']
  apply div_le_div_of_nonneg_right _ (by positivity)
  split
  · exact hfP.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hF (norm_nonneg _)) (le_min zero_le_one (norm_nonneg _)))) hCg.le)
  · rename_i hn
    rw [zero_add,min_eq_left (le_of_not_ge hn),mul_one]
    exact hfP.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP hF) hCg.le)

/-- P6.3: charge the crossed position-velocity terms to the two physical budgets. -/
theorem impact_cross_budget {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (hσ : p.sigma ≤ 1 / 2) (H s rho c : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T)
    (hrho : rho ∈ Icc (1 / 2 : ℝ) 1) :
    ENNReal.ofReal (ell p H) * ∑ i, ∑ j ∈ Finset.Ioi i, ∑' e : ℝ × ℝ,
      (if retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e ∧ fastExteriorGood a H c i j e ∧
          (∀ τ ∈ Icc e.1 e.2, ‖scaledW a H τ i j‖ ≤ 2) then
        ENNReal.ofReal (∫ τ in Icc e.1 e.2, crossNorm (relX a (τ / H) i j) (scaledW a H τ i j)) else 0) ≤
      ENNReal.ofReal (ProfileFamily.Cg * (budgetT p a s + budgetW p a s) / H ^ 2) := by
  classical
  have hHp := StressChord.speedScale_pos hH
  have hH1 := hH.choose_spec.2.1
  have hl := ha.valid.2.2.2.2.2.2.2.1
  have hell : 0 ≤ ell p H := by unfold ell; positivity
  let G (i j : Fin n) (t : ℝ) := fastCrossMajorant p a t i j
  have hCg0 : (0:ℝ) < ProfileFamily.Cg := zero_lt_one.trans_le ProfileFamily.one_le
  have hpair (i j : Fin n) (hij : i ≠ j) :
      ENNReal.ofReal (ell p H) * (∑' e : ℝ × ℝ,
        if retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e ∧ fastExteriorGood a H c i j e ∧
          (∀ τ ∈ Icc e.1 e.2, ‖scaledW a H τ i j‖ ≤ 2) then
          ENNReal.ofReal (∫ τ in Icc e.1 e.2, crossNorm (relX a (τ/H) i j) (scaledW a H τ i j)) else 0) ≤
      ENNReal.ofReal (ProfileFamily.Cg * (∫ t in Icc 0 s,G i j t)/H^2) := by
    let sel (e : ℝ × ℝ) := fastPassage p a H c i j e ∧ fastExteriorGood a H c i j e ∧
      (∀ τ ∈ Icc e.1 e.2, ‖scaledW a H τ i j‖ ≤ 2)
    let f (τ : ℝ) := crossNorm (relX a (τ/H) i j) (scaledW a H τ i j)
    let g (τ : ℝ) := ProfileFamily.Cg * (G i j (τ/H)/H^3)
    have hf : IntegrableOn f (Icc 0 (H*s)) := crossNorm_relX_integrable p a ha H s hHp hs i j le_rfl le_rfl
    have hg : IntegrableOn g (Icc 0 (H*s)) := (fastCrossMajorant_scaled_integrable p a ha H s hHp hs i j hij).const_mul _
    have hgn (t : ℝ) (ht : t ∈ Icc 0 (H*s)) : 0 ≤ g t := mul_nonneg hCg0.le (div_nonneg (fastCrossMajorant_nonneg p a hl.le _ i j) (by positivity))
    have hfg (e : ℝ × ℝ) (he : retainedExcursion a H s rho i j e) (hsel : sel e) (t : ℝ) (ht : t ∈ Icc e.1 e.2) :
        0 ≤ ell p H*f t ∧ ell p H*f t ≤ g t :=
      ⟨mul_nonneg hell (crossNorm_nonneg _ _),by
        have := fastCross_majorized p a ha H t hHp
          (map_time_mem hH1 hs (retained_time_mem he ht)) i j hij ((retained_radius_le he t ht).trans hrho.2)
        rwa [mul_div_assoc] at this⟩
    have hcharge := retained_integral_charge p a ha H s rho hH hs hrho i j sel _ g (hf.const_mul _) hg hgn hfg
    change ENNReal.ofReal (ell p H)*(∑' e : ℝ × ℝ,
      if retainedExcursion a H s rho i j e ∧ sel e then ENNReal.ofReal (∫ τ in Icc e.1 e.2,f τ) else 0) ≤ _
    rw [← ENNReal.tsum_mul_left]
    have heq (e : ℝ × ℝ) :
        ENNReal.ofReal (ell p H)*(if retainedExcursion a H s rho i j e ∧ sel e then ENNReal.ofReal (∫ τ in Icc e.1 e.2,f τ) else 0) =
        if retainedExcursion a H s rho i j e ∧ sel e then ENNReal.ofReal (∫ τ in Icc e.1 e.2,ell p H*f τ) else 0 := by
      split <;> simp [ENNReal.ofReal_mul hell,integral_const_mul]
    simp_rw [heq]
    refine le_trans ?_ (hcharge.trans_eq ?_)
    · apply le_of_eq
      apply tsum_congr
      intro e
      by_cases hh : retainedExcursion a H s rho i j e ∧ sel e <;> simp [hh]
    · congr 1
      change (∫ τ in Icc 0 (H*s),ProfileFamily.Cg * (G i j (τ/H)/H^3)) = _
      rw [integral_const_mul,integral_div,integral_scale_div _ hHp hs.1]
      field_simp
  have hGnon (i j : Fin n) : 0 ≤ ∫ t in Icc 0 s,G i j t := setIntegral_nonneg measurableSet_Icc (fun t _ => fastCrossMajorant_nonneg p a hl.le t i j)
  simp only [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j hj => hpair i j (ne_of_lt (Finset.mem_Ioi.mp hj))))).trans_eq ?_
  simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => div_nonneg (mul_nonneg hCg0.le (hGnon _ j)) (sq_nonneg _))]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => div_nonneg (mul_nonneg hCg0.le (hGnon i j)) (sq_nonneg _))]
  congr 1
  simp_rw [div_eq_mul_inv,← Finset.sum_mul,← Finset.mul_sum]
  congr 2
  unfold budgetT budgetW
  have hGI (i j : Fin n) (hij : i ≠ j) : IntegrableOn (G i j) (Icc 0 s) :=
    (fastCrossMajorant_integrable p a ha i j hij).mono_set (Icc_subset_Icc_right hs.2)
  have hinner (i : Fin n) : (∑ j ∈ Finset.Ioi i, ∫ t in Icc 0 s,G i j t) =
      ∫ t in Icc 0 s, ∑ j ∈ Finset.Ioi i,G i j t :=
    (integral_finsetSum _ (fun j hj => hGI i j (ne_of_lt (Finset.mem_Ioi.mp hj)))).symm
  simp_rw [hinner]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j hj => hGI i j (ne_of_lt (Finset.mem_Ioi.mp hj))))]
  dsimp [G,fastCrossMajorant]
  simp only [Finset.sum_add_distrib]
  obtain ⟨hWi,hTi,_⟩ := StressRest.budget_integrable p a ha
  exact integral_add (hTi.mono_set (Icc_subset_Icc_right hs.2)) (hWi.mono_set (Icc_subset_Icc_right hs.2))

end RepulsiveChaos
