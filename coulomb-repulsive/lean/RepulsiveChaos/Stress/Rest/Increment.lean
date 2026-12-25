module
public import RepulsiveChaos.Stress.Rest.Enumeration
public import RepulsiveChaos.Stress.Rest.Budgets

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

/-- Pair contribution, without the positive prefactor ell. -/
noncomputable def pairLevel {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d)
    (H s rho : ℝ) (c : FrameTests d) (i j : Fin n) : ℝ≥0∞ :=
  ∑' e : ℝ × ℝ, if retainedExcursion a H s rho i j e then
    ENNReal.ofReal (excursionDirection a H i j e+excursionAffine a P H c i j e) else 0

/-- Exact change of variables on an arbitrary ordered interval. -/
theorem relV_scale_integral {n : ℕ} (a : StressPaths n) {H s t : ℝ} (hH : 0 < H) (hst : s ≤ t)
    (i j : Fin n) :
    (∫ u in Ioc (H*s) (H*t), ‖scaledW a H u i j‖) =
      ∫ u in Ioc s t, ‖relV a u i j‖ := by
  have hst' := mul_le_mul_of_nonneg_left hst hH.le
  have he (u : ℝ) : ‖scaledW a H u i j‖ = H⁻¹ * ‖relV a (u/H) i j‖ := by
    unfold scaledW scaledV relV
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hH.le)]
  simp_rw [he,← intervalIntegral.integral_of_le hst',← intervalIntegral.integral_of_le hst]
  rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_div (fun u => ‖relV a u i j‖) hH.ne',
      mul_div_cancel_left₀ _ hH.ne',mul_div_cancel_left₀ _ hH.ne',smul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hH.ne',one_mul]

/-- The integral of the extended radius derivative is bounded by physical
relative path length, on a scaled prefix. -/
theorem radius_derivative_lintegral_le {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s t : ℝ} (hH : speedScale p H) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ p.T)
    (i j : Fin n) (hij : i ≠ j) (g : ℝ → ℝ)
    (hd : ∀ u ∈ Icc 0 (H*t), deriv g u = inner ℝ (scaledN a H u i j) (scaledW a H u i j)) :
    (∫⁻ u in Ioc (H*s) (H*t), ENNReal.ofReal |deriv g u|) ≤
      ENNReal.ofReal (∫ u in Ioc s t, ‖relV a u i j‖) := by
  obtain ⟨_,_,hH1,_⟩ := hH
  have hH0 : 0 < H := by linarith
  have ht0 := hs.trans hst
  have hsub : Ioc (H*s) (H*t) ⊆ Icc 0 (H*t) := fun u hu =>
    ⟨(mul_nonneg hH0.le hs).trans hu.1.le,hu.2⟩
  have hv (l : Fin n) : ContinuousOn (fun u => H⁻¹ • a.v (u/H) l) (Icc 0 (H*t)) :=
    (continuousOn_time (ha.continuous_v l) hH1 ⟨ht0,ht⟩).const_smul H⁻¹
  have hW : ContinuousOn (fun u => ‖scaledW a H u i j‖) (Icc 0 (H*t)) := ( (hv i).sub (hv j)).norm
  have hWI : IntegrableOn (fun u => ‖scaledW a H u i j‖) (Ioc (H*s) (H*t)) volume := (hW.integrableOn_compact isCompact_Icc).mono_set hsub
  calc
    _ ≤ ∫⁻ u in Ioc (H*s) (H*t), ENNReal.ofReal ‖scaledW a H u i j‖ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with u hu
      have hmem := hsub hu
      have hr : 0 < relR a (u/H) i j := ha.distinct _ (map_time_mem hH1 ⟨ht0,ht⟩ hmem) i j hij
      have hn : ‖scaledN a H u i j‖ = 1 := by
        unfold scaledN relN
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hr.le)]
        change (relR a (u/H) i j)⁻¹ * relR a (u/H) i j = 1
        exact inv_mul_cancel₀ hr.ne'
      rw [hd u hmem]
      exact ENNReal.ofReal_le_ofReal ((abs_real_inner_le_norm _ _).trans_eq (by rw [hn,one_mul]))
    _ = ENNReal.ofReal (∫ u in Ioc (H*s) (H*t), ‖scaledW a H u i j‖) :=
      (ofReal_integral_eq_lintegral_ofReal hWI (Eventually.of_forall fun u => norm_nonneg _)).symm
    _ = _ := by rw [relV_scale_integral a hH0 hst i j]

/-- A measurable weight for the deep-exit inequality. The cap is explicit
and valid globally, even off the physical time square. -/
noncomputable def exitWeight {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d)
    (H t C : ℝ) (c : FrameTests d) (i j : Fin n) (e : ℝ × ℝ) : ℝ≥0∞ :=
  if e ∈ Icc 0 (H*t) ×ˢ Icc 0 (H*t) ∧
      ‖scaledW a H (restClamp (H*t) e.1) i j‖ ≤ 1 ∧
      ‖scaledW a H (restClamp (H*t) e.2) i j‖ ≤ 1 then
    min (ENNReal.ofReal C) (ENNReal.ofReal (excursionDirection a H i j e+excursionAffine a P H c i j e))
  else 0

theorem exitWeight_measurable {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H t C : ℝ} (hH : speedScale p H) (ht : t ∈ Icc 0 p.T) (P : CoordinateProj d)
    (c : FrameTests d) (hc : c.Valid) (i j : Fin n) (hij : i ≠ j) :
    Measurable (exitWeight a P H t C c i j) := by
  classical
  have hW := (scaledW_clamp_cont p a ha hH ht i j).measurable.norm
  have hS : MeasurableSet {e : ℝ × ℝ | e ∈ Icc 0 (H*t) ×ˢ Icc 0 (H*t) ∧
      ‖scaledW a H (restClamp (H*t) e.1) i j‖ ≤ 1 ∧
      ‖scaledW a H (restClamp (H*t) e.2) i j‖ ≤ 1} :=
    (measurableSet_Icc.prod measurableSet_Icc).inter
      ((measurableSet_le (hW.comp measurable_fst) measurable_const).inter
        (measurableSet_le (hW.comp measurable_snd) measurable_const))
  let w : ℝ × ℝ → ℝ≥0∞ := fun e => if e ∈ Icc 0 (H*t) ×ˢ Icc 0 (H*t) then
    ENNReal.ofReal (excursionDirection a H i j e + excursionAffine a P H c i j e) else 0
  have hw : Measurable w := excursion_weight_measurable p a ha hH ht P c hc i j hij
  have h : Measurable (fun e => if e ∈ Icc 0 (H*t) ×ˢ Icc 0 (H*t) ∧
      ‖scaledW a H (restClamp (H*t) e.1) i j‖ ≤ 1 ∧
      ‖scaledW a H (restClamp (H*t) e.2) i j‖ ≤ 1 then min (ENNReal.ofReal C) (w e) else 0) :=
    Measurable.ite hS (measurable_const.min hw) measurable_const
  convert h using 1
  funext e
  by_cases he : e ∈ Icc 0 (H*t) ×ˢ Icc 0 (H*t) ∧
      ‖scaledW a H (restClamp (H*t) e.1) i j‖ ≤ 1 ∧
      ‖scaledW a H (restClamp (H*t) e.2) i j‖ ≤ 1
  · simp only [exitWeight,if_pos he,w,if_pos he.1]
  · simp only [exitWeight,if_neg he]

theorem exitWeight_le {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d) (H t C : ℝ)
    (c : FrameTests d) (i j : Fin n) (e : ℝ × ℝ) : exitWeight a P H t C c i j e ≤ ENNReal.ofReal C := by
  unfold exitWeight
  split
  · exact min_le_left _ _
  · exact zero_le

theorem exitWeight_eq {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d) (H t C rho : ℝ)
    (c : FrameTests d) (i j : Fin n) (e : ℝ × ℝ)
    (h : retainedExcursion a H t rho i j e)
    (hcap : excursionDirection a H i j e + excursionAffine a P H c i j e ≤ C) :
    exitWeight a P H t C c i j e =
      ENNReal.ofReal (excursionDirection a H i j e + excursionAffine a P H c i j e) := by
  have hleft : e.1 ∈ Icc 0 (H*t) := ⟨h.1.1,h.1.2.1.le.trans h.1.2.2.1⟩
  have hright : e.2 ∈ Icc 0 (H*t) := ⟨h.1.1.trans h.1.2.1.le,h.1.2.2.1⟩
  have hcond : e ∈ Icc 0 (H*t) ×ˢ Icc 0 (H*t) ∧
      ‖scaledW a H (restClamp (H*t) e.1) i j‖ ≤ 1 ∧
      ‖scaledW a H (restClamp (H*t) e.2) i j‖ ≤ 1 := by
    refine ⟨⟨hleft,hright⟩,?_,?_⟩
    · rw [restClamp_eq hleft]; exact h.2.1
    · rw [restClamp_eq hright]; exact h.2.2
  rw [exitWeight,if_pos hcond,min_eq_right (ENNReal.ofReal_le_ofReal hcap)]

/-- A8, one pair: the deep-exit increment follows from the coarea theorem
and an externally supplied uniform excursion-cost bound. -/
theorem pairLevel_increment_of_cost {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) {H s t C : ℝ} (hH : speedScale p H) (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ p.T) (P : CoordinateProj d) (c : FrameTests d) (hc : c.Valid)
    (i j : Fin n) (hij : i ≠ j) (hC : 0 ≤ C)
    (hcost : ∀ e : ℝ × ℝ, excursionDirection a H i j e + excursionAffine a P H c i j e ≤ C) :
    (∫⁻ rho in Icc (1/2:ℝ) 1, pairLevel a P H t rho c i j) ≤
      (∫⁻ rho in Icc (1/2:ℝ) 1, pairLevel a P H s rho c i j) +
      ENNReal.ofReal (C * ∫ u in Ioc s t, ‖relV a u i j‖) := by
  classical
  have ht0 := hs.trans hst
  have hsT : s ∈ Icc 0 p.T := ⟨hs,hst.trans ht⟩
  have htT : t ∈ Icc 0 p.T := ⟨ht0,ht⟩
  obtain ⟨g,hg,hge,hd,_⟩ := scaledR_c1_extension p a ha hH htT hij
  obtain ⟨k,hk,hH1,hH2⟩ := hH
  have hH : speedScale p H := ⟨k,hk,hH1,hH2⟩
  have hH0 : 0 < H := by linarith
  have hst' := mul_le_mul_of_nonneg_left hst hH0.le
  let w := exitWeight a P H t C c i j
  have hw : Measurable w := exitWeight_measurable p a ha hH htT P c hc i j hij
  let J := fun rho => ∑' e : ℝ × ℝ, if DeepExcursion g (H*t) rho e ∧ H*s < e.2 then w e else 0
  have hJ : (∫⁻ rho in Icc (1/2:ℝ) 1,J rho) ≤ ENNReal.ofReal C *
      (∫⁻ u in Ioc (H*s) (H*t), ENNReal.ofReal |deriv g u|) :=
    deep_exits_increment g (mul_nonneg hH0.le hs) hst' hg (fun _ e => w e)
      (hw.comp measurable_snd) C hC (fun _ e => exitWeight_le a P H t C c i j e)
  have hdom (rho : ℝ) : pairLevel a P H t rho c i j ≤ pairLevel a P H s rho c i j+J rho := by
    unfold pairLevel J
    rw [← ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum
    intro e
    by_cases he : retainedExcursion a H t rho i j e
    · by_cases hsmall : e.2 ≤ H*s
      · have hsret := (retained_horizon a hH0 hst i j e).2 he hsmall
        rw [if_pos he,if_pos hsret]
        exact le_self_add
      · have hlarge := lt_of_not_ge hsmall
        have hdeep := (deep_congr_interval hge e).mpr he.1
        have hn : ¬retainedExcursion a H s rho i j e := fun h => hsmall h.1.2.2.1
        have hw_eq : w e = _ := exitWeight_eq a P H t C rho c i j e he (hcost e)
        rw [if_pos he,if_neg hn,if_pos (show DeepExcursion g (H*t) rho e ∧ H*s < e.2 from ⟨hdeep,hlarge⟩),hw_eq,zero_add]
    · rw [if_neg he]
      exact zero_le
  have hm : AEMeasurable (fun rho => pairLevel a P H s rho c i j) (volume.restrict (Icc (1/2:ℝ) 1)) :=
    pairBudget_aemeasurable p a ha hH hsT P c hc i j hij
  calc
    _ ≤ ∫⁻ rho in Icc (1/2:ℝ) 1,pairLevel a P H s rho c i j+J rho := lintegral_mono hdom
    _ = (∫⁻ rho in Icc (1/2:ℝ) 1,pairLevel a P H s rho c i j)+(∫⁻ rho in Icc (1/2:ℝ) 1,J rho) :=
      lintegral_add_left' hm J
    _ ≤ (∫⁻ rho in Icc (1/2:ℝ) 1,pairLevel a P H s rho c i j) +
        ENNReal.ofReal C * (∫⁻ u in Ioc (H*s) (H*t), ENNReal.ofReal |deriv g u|) :=
      add_le_add le_rfl hJ
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul hC]
      exact add_le_add le_rfl (by gcongr; exact radius_derivative_lintegral_le p a ha hH hs hst ht i j hij g hd)

/-- Sum/integral exchange for the level budget with true selector. -/
theorem levelBudget_lintegral_eq {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (P : CoordinateProj d)
    (c : FrameTests d) (hc : c.Valid) :
    (∫⁻ rho in Icc (1/2:ℝ) 1, levelBudget p a P H s rho c (fun _ _ _ => True)) =
      ENNReal.ofReal (ell p H) * ∑ i, ∑ j ∈ Finset.Ioi i,
        ∫⁻ rho in Icc (1/2:ℝ) 1, pairLevel a P H s rho c i j := by
  classical
  let μ := volume.restrict (Icc (1/2:ℝ) 1)
  have hm (i j : Fin n) (hj : j ∈ Finset.Ioi i) : AEMeasurable (fun rho => pairLevel a P H s rho c i j) μ :=
    pairBudget_aemeasurable p a ha hH hs P c hc i j (Finset.mem_Ioi.mp hj).ne
  have hrow (i : Fin n) : AEMeasurable (fun rho => ∑ j ∈ Finset.Ioi i, pairLevel a P H s rho c i j) μ := by
    have h := Finset.aemeasurable_sum (Finset.Ioi i) (fun j hj => hm i j hj)
    convert h using 1
    funext rho; rw [Finset.sum_apply]
  have heq (rho : ℝ) : levelBudget p a P H s rho c (fun _ _ _ => True) =
      ENNReal.ofReal (ell p H) * ∑ i,∑ j ∈ Finset.Ioi i, pairLevel a P H s rho c i j := by
    simp only [levelBudget,and_true,pairLevel]
  simp_rw [heq]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_finsetSum' _ (fun i _ => hrow i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact lintegral_finsetSum' _ (fun j hj => hm i j hj)

/-- Nonnegative physical relative path-length sum is integrable, and the
time integral commutes with the finite pair sum. -/
theorem relV_sum_integral {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ p.T) :
    (∫ u in Ioc s t, ∑ i, ∑ j ∈ Finset.Ioi i, ‖relV a u i j‖) =
      ∑ i, ∑ j ∈ Finset.Ioi i, ∫ u in Ioc s t, ‖relV a u i j‖ := by
  have hsub : Ioc s t ⊆ Icc 0 p.T := fun u hu => ⟨hs.trans hu.1.le,hu.2.trans ht⟩
  have hpair (i j : Fin n) : IntegrableOn (fun u => ‖relV a u i j‖) (Ioc s t) volume := by
    have hV : ContinuousOn (fun u => relV a u i j) (Icc 0 p.T) :=
      (ha.continuous_v i).sub (ha.continuous_v j)
    exact (hV.norm.integrableOn_compact isCompact_Icc).mono_set hsub
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hpair i j))]
  apply Finset.sum_congr rfl
  intro i _
  exact integral_finsetSum _ (fun j _ => hpair i j)

/-- A8 (reduction): only the uniform excursion-cost bound is required from
the counting group. No geometric cardinality assumption is used here. -/
theorem levelBudget_increment_of_cost {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) {H s t C : ℝ} (hH : speedScale p H) (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ p.T) (P : CoordinateProj d) (c : FrameTests d)
    (hc : c.Valid) (hC : 0 ≤ C)
    (hcost : ∀ i j : Fin n, i ≠ j → ∀ e : ℝ × ℝ,
      excursionDirection a H i j e + excursionAffine a P H c i j e ≤ C) :
    (∫⁻ rho in Icc (1/2:ℝ) 1, levelBudget p a P H t rho c (fun _ _ _ => True)) ≤
      (∫⁻ rho in Icc (1/2:ℝ) 1, levelBudget p a P H s rho c (fun _ _ _ => True)) +
      ENNReal.ofReal (C*p.lam*∫ u in Ioc s t, ∑ i, ∑ j ∈ Finset.Ioi i, ‖relV a u i j‖) := by
  classical
  have hsT : s ∈ Icc 0 p.T := ⟨hs,hst.trans ht⟩
  have htT : t ∈ Icc 0 p.T := ⟨hs.trans hst,ht⟩
  have hpair (i j : Fin n) (hj : j ∈ Finset.Ioi i) :=
    pairLevel_increment_of_cost p a ha hH hs hst ht P c hc i j
      (Finset.mem_Ioi.mp hj).ne hC (hcost i j (Finset.mem_Ioi.mp hj).ne)
  let L := fun i j : Fin n => ∫ u in Ioc s t, ‖relV a u i j‖
  have hL (i j : Fin n) : 0 ≤ L i j := integral_nonneg fun _ => norm_nonneg _
  let A := ENNReal.ofReal (ell p H)
  have hA : A ≤ ENNReal.ofReal p.lam := by
    obtain ⟨_,_,hH1,_⟩ := hH
    have hlam := ha.valid.2.2.2.2.2.2.2.1.le
    apply ENNReal.ofReal_le_ofReal
    unfold ell
    apply div_le_self hlam
    nlinarith
  rw [levelBudget_lintegral_eq p a ha hH htT P c hc,levelBudget_lintegral_eq p a ha hH hsT P c hc]
  have hsum : (∑ i : Fin n,∑ j ∈ Finset.Ioi i, ∫⁻ rho in Icc (1/2:ℝ) 1, pairLevel a P H t rho c i j) ≤
      ∑ i : Fin n,∑ j ∈ Finset.Ioi i, ((∫⁻ rho in Icc (1/2:ℝ) 1, pairLevel a P H s rho c i j) +
        ENNReal.ofReal (C*L i j)) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => hpair i j hj
  simp only [Finset.sum_add_distrib] at hsum
  have hcostsum : (∑ i : Fin n,∑ j ∈ Finset.Ioi i, ENNReal.ofReal (C*L i j)) =
      ENNReal.ofReal (C*(∑ i : Fin n,∑ j ∈ Finset.Ioi i, L i j)) := by
    rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg hC (Finset.sum_nonneg fun j _ => hL i j))]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg hC (hL i j))]
  rw [hcostsum,← relV_sum_integral p a ha hs hst ht] at hsum
  let U := ∑ i : Fin n,∑ j ∈ Finset.Ioi i, ∫⁻ rho in Icc (1/2:ℝ) 1, pairLevel a P H t rho c i j
  let V := ∑ i : Fin n,∑ j ∈ Finset.Ioi i, ∫⁻ rho in Icc (1/2:ℝ) 1, pairLevel a P H s rho c i j
  let R := ∫ u in Ioc s t, ∑ i : Fin n,∑ j ∈ Finset.Ioi i, ‖relV a u i j‖
  change A*U ≤ A*V+ENNReal.ofReal (C*p.lam*R)
  have hmul : A*U ≤ A*(V+ENNReal.ofReal (C*R)) := by
    gcongr
  calc
    _ ≤ A*(V+ENNReal.ofReal (C*R)) := hmul
    _ = A*V+A*ENNReal.ofReal (C*R) := mul_add _ _ _
    _ ≤ _ := by
      apply add_le_add le_rfl
      calc
        _ ≤ ENNReal.ofReal p.lam * ENNReal.ofReal (C*R) := by gcongr
        _ = _ := by
          rw [← ENNReal.ofReal_mul ha.valid.2.2.2.2.2.2.2.1.le]
          congr 1; ring

end RepulsiveChaos.StressRest
