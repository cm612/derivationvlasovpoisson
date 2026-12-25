module
public import RepulsiveChaos.Stress.Rest.PairSpecialize
public import RepulsiveChaos.Stress.Rest.Budgets
public import RepulsiveChaos.Stress.Chord.Budget

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

/-- Each deep excursion with a marked endpoint accounts for at least one
marked regular crossing; distinct complete excursions have distinct signed endpoints. -/
theorem fast_deep_count_le_crossing {r : ℝ → ℝ} {T ρ : ℝ} (hT : 0 ≤ T)
    (hr : ContDiff ℝ 1 r) (hreg : ρ ∉ CriticalValues r T) (h0 : r 0 ≠ ρ) (hTρ : r T ≠ ρ)
    (Q : ℝ → Prop) :
    (∑' e : ℝ × ℝ, if DeepExcursion r T ρ e ∧ (Q e.1 ∨ Q e.2) then (1 : ℝ≥0∞) else 0) ≤
      crossingWeight r T (fun t => if Q t then 1 else 0) ρ := by
  classical
  obtain ⟨X,P,U,hX,hP,hsgn,_,_,_⟩ := crossing_pairs r hT hr hreg h0 hTρ
  let A := P.image Prod.fst
  let B := P.image Prod.snd
  let w : ℝ → ℝ≥0∞ := fun t => if Q t then 1 else 0
  have hc (e : ℝ × ℝ) (he : DeepExcursion r T ρ e) : CompleteExcursion r T ρ e :=
    ⟨he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1⟩
  have hA : A ⊆ X := by
    intro u hu
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hu
    exact (hsgn e he).1
  have hB : B ⊆ X := by
    intro u hu
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hu
    exact (hsgn e he).2.1
  have hinjA : Set.InjOn (Prod.fst : ℝ × ℝ → ℝ) ↑P := fun e he f hf hh =>
    complete_fst_inj ((hP e).mp he) ((hP f).mp hf) hh
  have hinjB : Set.InjOn (Prod.snd : ℝ × ℝ → ℝ) ↑P := fun e he f hf hh =>
    complete_snd_inj ((hP e).mp he) ((hP f).mp hf) hh
  have hab : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro u huA huB
    obtain ⟨e,he,heq⟩ := Finset.mem_image.mp huA
    obtain ⟨f,hf,hfq⟩ := Finset.mem_image.mp huB
    have ha := (hsgn e he).2.2.1
    have hb := (hsgn f hf).2.2.2
    change e.1 = u at heq
    change f.2 = u at hfq
    rw [heq] at ha
    rw [hfq] at hb
    linarith
  rw [tsum_eq_sum (s:=P)]
  swap
  · intro e he
    exact if_neg (fun h => he ((hP e).mpr (hc e h.1)))
  unfold crossingWeight
  rw [tsum_eq_sum (s:=X)]
  swap
  · intro t ht
    exact if_neg (fun h => ht ((hX t).mpr h))
  have hXX : (∑ t ∈ X, if regularCrossing r T ρ t then w t else 0) = ∑ t ∈ X,w t :=
    Finset.sum_congr rfl (fun t ht => if_pos ((hX t).mp ht))
  change (∑ e ∈ P, if DeepExcursion r T ρ e ∧ (Q e.1 ∨ Q e.2) then 1 else 0) ≤
    ∑ t ∈ X, if regularCrossing r T ρ t then w t else 0
  rw [hXX]
  calc
    _ ≤ ∑ e ∈ P, (w e.1 + w e.2) := by
      apply Finset.sum_le_sum
      intro e he
      by_cases h : DeepExcursion r T ρ e ∧ (Q e.1 ∨ Q e.2)
      · rw [if_pos h]
        rcases h.2 with h1|h2
        · simp [w,h1]
        · simp [w,h2]
      · rw [if_neg h]; exact bot_le
    _ = (∑ t ∈ A,w t) + ∑ t ∈ B,w t := by
      rw [Finset.sum_add_distrib,Finset.sum_image hinjA,Finset.sum_image hinjB]
    _ = ∑ t ∈ A ∪ B,w t := (Finset.sum_union hab).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.union_subset hA hB)


/-- B8 for one physical pair, including the measurability needed to sum it. -/
theorem fast_pair_budget {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (i j : Fin n) (hij : i ≠ j) :
    ∃ F : ℝ → ℝ≥0∞, AEMeasurable F volume ∧
      (∀ᵐ ρ ∂volume.restrict (Icc (1/2:ℝ) 1),
        (∑' e : ℝ × ℝ, if DeepExcursion (fun τ => scaledR a H τ i j) (H*s) ρ e ∧
          (1 < ‖scaledW a H e.1 i j‖ ∨ 1 < ‖scaledW a H e.2 i j‖) then (1 : ℝ≥0∞) else 0) ≤ F ρ) ∧
      ENNReal.ofReal (ell p H) * (∫⁻ ρ, F ρ) ≤
        ENNReal.ofReal ((2*ProfileFamily.Cg) * ∫ t in Icc 0 s,
          dimForce p (relR a t i j)*‖relV a t i j‖* min 1 ‖relV a t i j‖) := by
  obtain ⟨g,hg,heq,hd,_⟩ := scaledR_c1_extension p a ha hH hs hij
  have hH0 := StressChord.speedScale_pos hH
  have hH1 : 1 ≤ H := by obtain ⟨_,_,hh,_⟩ := hH; exact hh
  have ht := mul_nonneg hH0.le hs.1
  let W := fun τ => scaledW a H (restClamp (H*s) τ) i j
  have hW : Continuous W := scaledW_clamp_cont p a ha hH hs i j
  let Q := fun τ => g τ ∈ Icc (1/2:ℝ) 1 ∧ 1 < ‖W τ‖
  let w : ℝ → ℝ≥0∞ := fun τ => if Q τ then 1 else 0
  have hw : Measurable w := Measurable.ite ((hg.continuous.measurable measurableSet_Icc).inter
    (measurableSet_lt measurable_const hW.norm.measurable)) measurable_const measurable_const
  obtain ⟨hF,hFint⟩ := level_coarea g ht hg w hw
  refine ⟨crossingWeight g (H*s) w,hF,?_,?_⟩
  · have hc : ∀ᵐ ρ : ℝ ∂volume, ρ ∉ CriticalValues g (H*s) := by
      rw [ae_iff]; simpa only [not_not,setOf_mem_eq] using criticalValues_null g (H*s) hg
    have h0 : ∀ᵐ ρ : ℝ ∂volume, g 0 ≠ ρ := by
      rw [ae_iff]; simp only [not_ne_iff]
      have he : {ρ : ℝ | g 0 = ρ} = {g 0} := by ext x; simp [eq_comm]
      rw [he,measure_singleton]
    have hT : ∀ᵐ ρ : ℝ ∂volume, g (H*s) ≠ ρ := by
      rw [ae_iff]; simp only [not_ne_iff]
      have he : {ρ : ℝ | g (H*s) = ρ} = {g (H*s)} := by ext x; simp [eq_comm]
      rw [he,measure_singleton]
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc,
      ae_mono Measure.restrict_le_self hc,ae_mono Measure.restrict_le_self h0,ae_mono Measure.restrict_le_self hT] with ρ hρ hcrit hleft hright
    have hh := fast_deep_count_le_crossing ht hg hcrit hleft hright Q
    have hh' : (∑' e : ℝ × ℝ, if DeepExcursion g (H*s) ρ e ∧ (Q e.1 ∨ Q e.2) then (1:ℝ≥0∞) else 0) ≤ crossingWeight g (H*s) w ρ := by
      convert hh using 1
      · apply tsum_congr; intro e; split_ifs <;> rfl
      · unfold w; congr 1; funext t; split_ifs <;> rfl
    refine le_trans ?_ hh'
    apply le_of_eq
    apply tsum_congr
    intro e
    have hdeep := deep_congr_interval heq e (rho := ρ)
    by_cases he : DeepExcursion g (H*s) ρ e
    · have he1 : e.1 ∈ Icc 0 (H*s) := ⟨he.1,he.2.1.le.trans he.2.2.1⟩
      have he2 : e.2 ∈ Icc 0 (H*s) := ⟨he.1.trans he.2.1.le,he.2.2.1⟩
      simp only [hdeep.mp he,he,true_and,Q,W,he.2.2.2.1,he.2.2.2.2.1,hρ,restClamp_eq he1,restClamp_eq he2]
    · have hn : ¬DeepExcursion (fun τ => scaledR a H τ i j) (H*s) ρ e := fun h => he (hdeep.mpr h)
      simp [he,hn]
  · rw [hFint]
    let k := fun t => dimForce p (relR a t i j)*‖relV a t i j‖*min 1 ‖relV a t i j‖
    have hlam : 0 ≤ p.lam := by obtain ⟨_,_,_,_,_,_,_,hl,_⟩ := ha.valid; exact hl.le
    have hσ : p.sigma < 1 := ha.valid.2.2.2.2.2.2.1
    have hσ0 : 0 < p.sigma := ha.valid.2.2.2.2.2.1
    have hkn (t : ℝ) : 0 ≤ k t := mul_nonneg (mul_nonneg (dimForce_nonneg hlam (norm_nonneg _)) (norm_nonneg _))
      (le_min zero_le_one (norm_nonneg _))
    obtain ⟨hFc,_,hVc,_⟩ := budget_pair_cont p a ha i j hij
    have hkc : ContinuousOn k (Icc 0 p.T) := (hFc.mul hVc.norm).mul (continuous_min.comp_continuousOn (continuousOn_const.prodMk hVc.norm))
    have hkc' : ContinuousOn (fun τ => (2*ProfileFamily.Cg/H)*k (τ/H)) (Icc 0 (H*s)) := continuousOn_const.mul
      (hkc.comp (continuous_id.div_const H).continuousOn (map_time_mem hH1 hs))
    have hK : IntegrableOn (fun τ => (2*ProfileFamily.Cg/H)*k (τ/H)) (Icc 0 (H*s)) volume := hkc'.integrableOn_Icc
    have hpt : ∀ᵐ τ ∂volume.restrict (Ioo 0 (H*s)),
        ENNReal.ofReal (ell p H) * (w τ * ENNReal.ofReal |deriv g τ|) ≤ ENNReal.ofReal ((2*ProfileFamily.Cg/H)*k (τ/H)) := by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with τ hτ
      have hm : τ ∈ Icc 0 (H*s) := Ioo_subset_Icc_self hτ
      by_cases hq : Q τ
      · have hr : relR a (τ/H) i j ∈ Icc (1/2:ℝ) 1 := by
          change scaledR a H τ i j ∈ Icc (1/2:ℝ) 1
          rw [← heq τ hm]
          exact hq.1
        have hv : 1 < ‖scaledW a H τ i j‖ := by
          simpa [W,restClamp_eq hm] using hq.2
        have hvp : 1 < ‖relV a (τ/H) i j‖ := by
          rw [StressChord.scaledW_norm_eq a hH0] at hv
          have h := (lt_div_iff₀ hH0).mp hv
          linarith
        have hCg1 : 1 ≤ ProfileFamily.Cg := ProfileFamily.one_le
        have hCg0 : 0 < ProfileFamily.Cg := by linarith
        have hFmin : p.lam ≤ 2*ProfileFamily.Cg*dimForce p (relR a (τ/H) i j) := by
          have hr0 : 0 < relR a (τ/H) i j := by linarith [hr.1]
          have henv := env_le_dimForce hσ0 hσ hlam hr0
          have hpw : relR a (τ/H) i j ≤ min (relR a (τ/H) i j ^ (1-p.sigma)) (relR a (τ/H) i j ^ (-2:ℝ)) := by
            refine le_min ?_ ?_
            · conv_lhs => rw [← Real.rpow_one (relR a (τ/H) i j)]
              exact Real.rpow_le_rpow_of_exponent_ge hr0 hr.2 (by linarith)
            · calc relR a (τ/H) i j ≤ 1 := hr.2
                _ ≤ relR a (τ/H) i j ^ (-2:ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr.2 (by norm_num)
          have h1 := mul_le_mul_of_nonneg_left hpw hlam
          have h2 := mul_le_mul_of_nonneg_left henv hCg0.le
          rw [← mul_assoc, mul_inv_cancel₀ hCg0.ne', one_mul] at h2
          nlinarith [mul_le_mul_of_nonneg_left hr.1 hlam]
        have hn : ‖scaledN a H τ i j‖ = 1 :=
          norm_relN_eq_one a (τ/H) i j (ha.distinct _ (map_time_mem hH1 hs hm) i j hij).ne'
        have hder : |deriv g τ| ≤ ‖scaledW a H τ i j‖ := by
          rw [hd τ hm]
          simpa [hn] using abs_real_inner_le_norm (scaledN a H τ i j) (scaledW a H τ i j)
        have hell : 0 ≤ ell p H := by unfold ell; positivity
        have hell' : ell p H ≤ p.lam := by unfold ell; exact div_le_self hlam (by nlinarith)
        rw [show w τ = 1 by simp [w,hq],one_mul,← ENNReal.ofReal_mul hell]
        apply ENNReal.ofReal_le_ofReal
        have h1 := mul_le_mul_of_nonneg_left hder hell
        rw [StressChord.scaledW_norm_eq a hH0] at h1
        have h2 := mul_le_mul_of_nonneg_right hell' (by positivity : 0 ≤ ‖relV a (τ/H) i j‖/H)
        have h3 := mul_le_mul_of_nonneg_right hFmin (by positivity : 0 ≤ ‖relV a (τ/H) i j‖/H)
        unfold k
        rw [min_eq_left hvp.le]
        calc
          _ ≤ p.lam * (‖relV a (τ/H) i j‖/H) := h1.trans h2
          _ ≤ 2*ProfileFamily.Cg*(dimForce p (relR a (τ/H) i j)*(‖relV a (τ/H) i j‖/H)) := by linarith [h3]
          _ = _ := by ring
      · simp [w,hq]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc
      _ ≤ ∫⁻ τ in Ioo 0 (H*s), ENNReal.ofReal ((2*ProfileFamily.Cg/H)*k (τ/H)) := lintegral_mono_ae hpt
      _ = ENNReal.ofReal (∫ τ in Icc 0 (H*s), (2*ProfileFamily.Cg/H)*k (τ/H)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hK.mono_set Ioo_subset_Icc_self)
          (Eventually.of_forall (fun τ => mul_nonneg (div_nonneg (by have := ProfileFamily.one_le; linarith) hH0.le) (hkn _))),integral_Icc_eq_integral_Ioo]
      _ = _ := by
        apply congrArg ENNReal.ofReal
        change (∫ τ in Icc 0 (H*s), (2*ProfileFamily.Cg/H)*k (τ/H)) = (2*ProfileFamily.Cg)*(∫ t in Icc 0 s,k t)
        rw [integral_const_mul,integral_scale_div k hH0 hs.1]
        field_simp


theorem fast_endpoint_excursions :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ {H s : ℝ}, speedScale p H → s ∈ Icc 0 p.T →
      ENNReal.ofReal (ell p H) * (∫⁻ ρ in Icc (1 / 2 : ℝ) 1, ∑ i, ∑ j ∈ Finset.Ioi i, ∑' e : ℝ × ℝ,
        if DeepExcursion (fun τ => scaledR a H τ i j) (H * s) ρ e ∧
            (1 < ‖scaledW a H e.1 i j‖ ∨ 1 < ‖scaledW a H e.2 i j‖) then (1 : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (C * budgetW p a s) := by
  refine ⟨2*ProfileFamily.Cg,by have := ProfileFamily.one_le; linarith,?_⟩
  intro n p a ha H s hH hs
  classical
  let μ := volume.restrict (Icc (1/2:ℝ) 1)
  let X := fun (i j : Fin n) ρ => ∑' e : ℝ × ℝ, if DeepExcursion (fun τ => scaledR a H τ i j) (H*s) ρ e ∧
      (1 < ‖scaledW a H e.1 i j‖ ∨ 1 < ‖scaledW a H e.2 i j‖) then (1:ℝ≥0∞) else 0
  let k := fun (i j : Fin n) t => dimForce p (relR a t i j)*‖relV a t i j‖*min 1 ‖relV a t i j‖
  let G : Fin n → Fin n → ℝ → ℝ≥0∞ := fun i j => if hij : i ≠ j then
    Classical.choose (fast_pair_budget p a ha hH hs i j hij) else 0
  have hG (i j : Fin n) (hij : i ≠ j) : AEMeasurable (G i j) volume ∧
      (∀ᵐ ρ ∂μ, X i j ρ ≤ G i j ρ) ∧
      ENNReal.ofReal (ell p H) * (∫⁻ ρ,G i j ρ) ≤ ENNReal.ofReal ((2*ProfileFamily.Cg)*∫ t in Icc 0 s,k i j t) := by
    unfold G
    rw [dif_pos hij]
    exact Classical.choose_spec (fast_pair_budget p a ha hH hs i j hij)
  have hh : ∀ᵐ ρ ∂μ, ∑ i,∑ j ∈ Finset.Ioi i,X i j ρ ≤ ∑ i,∑ j ∈ Finset.Ioi i,G i j ρ := by
    have h : ∀ᵐ ρ ∂μ, ∀ i : Fin n, ∀ j ∈ Finset.Ioi i, X i j ρ ≤ G i j ρ := by
      rw [ae_all_iff]
      intro i
      rw [ae_all_iff]
      intro j
      by_cases hj : j ∈ Finset.Ioi i
      · exact (hG i j (ne_of_lt (Finset.mem_Ioi.mp hj))).2.1.mono (fun ρ h _ => h)
      · exact Eventually.of_forall (fun _ h => (hj h).elim)
    exact h.mono (fun ρ h => Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j hj => h i j hj)))
  have hm (i j : Fin n) (hj : j ∈ Finset.Ioi i) : AEMeasurable (G i j) μ :=
    (hG i j (ne_of_lt (Finset.mem_Ioi.mp hj))).1.mono_measure Measure.restrict_le_self
  have hrow (i : Fin n) : AEMeasurable (fun ρ => ∑ j ∈ Finset.Ioi i,G i j ρ) μ := by
    have h := Finset.aemeasurable_sum (Finset.Ioi i) (fun j hj => hm i j hj)
    convert h using 1
    funext ρ; rw [Finset.sum_apply]
  have hlin : (∫⁻ ρ,∑ i,∑ j ∈ Finset.Ioi i,G i j ρ ∂μ) =
      ∑ i,∑ j ∈ Finset.Ioi i,∫⁻ ρ,G i j ρ ∂μ := by
    rw [lintegral_finsetSum' _ (fun i _ => hrow i)]
    exact Finset.sum_congr rfl (fun i _ => lintegral_finsetSum' _ (fun j hj => hm i j hj))
  have hlam : 0 ≤ p.lam := by obtain ⟨_,_,_,_,_,_,_,hl,_⟩ := ha.valid; exact hl.le
  have hk0 (i j : Fin n) (t : ℝ) : 0 ≤ k i j t := mul_nonneg
    (mul_nonneg (dimForce_nonneg hlam (norm_nonneg _)) (norm_nonneg _)) (le_min zero_le_one (norm_nonneg _))
  have hki (i j : Fin n) (hij : i ≠ j) : IntegrableOn (k i j) (Icc 0 s) volume := by
    obtain ⟨hF,_,hV,_⟩ := budget_pair_cont p a ha i j hij
    exact (((hF.mul hV.norm).mul (continuous_min.comp_continuousOn
      (continuousOn_const.prodMk hV.norm))).integrableOn_Icc).mono_set (Icc_subset_Icc_right hs.2)
  have hsum : (∑ i : Fin n,∑ j ∈ Finset.Ioi i,∫ t in Icc 0 s,k i j t) = budgetW p a s := by
    unfold budgetW
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j hj => hki i j (ne_of_lt (Finset.mem_Ioi.mp hj))))]
    exact Finset.sum_congr rfl (fun i _ => (integral_finsetSum _ (fun j hj => hki i j (ne_of_lt (Finset.mem_Ioi.mp hj)))).symm)
  change ENNReal.ofReal (ell p H) * (∫⁻ ρ,∑ i, ∑ j ∈ Finset.Ioi i,X i j ρ ∂μ) ≤ _
  calc
    _ ≤ ENNReal.ofReal (ell p H)*(∫⁻ ρ,∑ i,∑ j ∈ Finset.Ioi i,G i j ρ ∂μ) :=
      mul_le_mul_of_nonneg_left (lintegral_mono_ae hh) bot_le
    _ = ∑ i,∑ j ∈ Finset.Ioi i, ENNReal.ofReal (ell p H)*(∫⁻ ρ,G i j ρ ∂μ) := by
      rw [hlin]; simp_rw [Finset.mul_sum]
    _ ≤ ∑ i,∑ j ∈ Finset.Ioi i,ENNReal.ofReal ((2*ProfileFamily.Cg)*∫ t in Icc 0 s,k i j t) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      exact (mul_le_mul_of_nonneg_left (lintegral_mono' Measure.restrict_le_self (le_refl _)) bot_le).trans
        (hG i j (ne_of_lt (Finset.mem_Ioi.mp hj))).2.2
    _ = _ := by
      rw [← hsum,Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg]
      · apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg]
        exact fun j hj => mul_nonneg (by have := ProfileFamily.one_le; linarith) (integral_nonneg (hk0 i j))
      · exact fun i hi => mul_nonneg (by have := ProfileFamily.one_le; linarith) (Finset.sum_nonneg (fun j hj => integral_nonneg (hk0 i j)))

end RepulsiveChaos.StressRest
