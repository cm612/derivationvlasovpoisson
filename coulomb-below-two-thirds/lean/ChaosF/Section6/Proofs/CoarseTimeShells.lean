module
public import ChaosF.Section6.Proofs.CoarseMomentSum
public import ChaosF.Section6.Proofs.DyadicRadii

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Dyadic shell summation for time-integrated inverse spatial powers.
The first entry of the sum handles distances greater than 1 by the
trivial time bound. The other entries are occupation lengths. -/
theorem coarse_time_shell_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (I : Set ℝ) (hI : MeasurableSet I) (d : Ω × ℝ → ℝ) (hd : Measurable d) (hd0 : ∀ x, 0 ≤ d x)
    (R : ℝ) (hR : 0 < R) (hR1 : R ≤ 1) (m p : ℕ) (hp : 1 ≤ p)
    (K : ℝ≥0∞) (a : ℝ → ℝ≥0∞) (hTime : (volume I)^p ≤ K)
    (hM : ∀ r, R ≤ r → ∫⁻ z, (volume {t ∈ I | d (z,t) ≤ r})^p ∂μ ≤ K*(a r)^p) :
    ∃ k : ℕ, (k:ℝ)+1 ≤ Real.logb 2 (1/R)+2 ∧
      (∫⁻ z, (∫⁻ t in I, ENNReal.ofReal (((R+d (z,t))^m)⁻¹))^p ∂μ) ≤
        K*(1+∑ j ∈ Finset.range (k+1), ENNReal.ofReal ((2/(R*2^j))^m)*a (R*2^j))^p := by
  classical
  obtain ⟨k,hk,hsc,hcover⟩ := dyadic_radii R 1 hR hR1
  refine ⟨k,hk,?_⟩
  let y := fun j : ℕ => R*(2:ℝ)^j
  let V := fun j z => {t ∈ I | d (z,t) ≤ y j}
  let w := fun j : ℕ => ENNReal.ofReal ((2/y j)^m)
  let G := fun j : ℕ => fun z : Ω => w j*volume (V j z)
  have hy (j : ℕ) : R ≤ y j := by unfold y; exact le_mul_of_one_le_right hR.le (one_le_pow₀ (by norm_num))
  have hypos (j : ℕ) : 0 < y j := hR.trans_le (hy j)
  have hVm (j : ℕ) : MeasurableSet {x : Ω × ℝ | x.2 ∈ V j x.1} :=
    (measurable_snd hI).inter (measurableSet_le hd measurable_const)
  have hGm (j : ℕ) : Measurable (G j) := by
    have hh : (fun z => volume (V j z)) = fun z => ∫⁻ t, ({x : Ω × ℝ | x.2 ∈ V j x.1}).indicator (1 : (Ω × ℝ) → ℝ≥0∞) (z,t) := by
      funext z
      have hm : MeasurableSet (V j z) := (measurable_const.prodMk measurable_id) (hVm j)
      rw [←lintegral_indicator_one hm]
      apply lintegral_congr
      intro t
      by_cases hv : t ∈ V j z <;> simp [hv]
    have hL : Measurable (fun z => volume (V j z)) := by
      rw [hh]
      exact (measurable_const.indicator (hVm j)).lintegral_prod_right'
    exact measurable_const.mul hL
  have hdom (z : Ω) :
      ∫⁻ t in I, ENNReal.ofReal (((R+d (z,t))^m)⁻¹) ≤ volume I+∑ j ∈ Finset.range (k+1), G j z := by
    have hpoint (t : ℝ) : ENNReal.ofReal (((R+d (z,t))^m)⁻¹) ≤
        1+∑ j ∈ Finset.range (k+1), {u : ℝ | d (z,u) ≤ y j}.indicator (fun _ => w j) t := by
      by_cases ht : d (z,t) ≤ 1
      · obtain ⟨j,hj,h1,h2⟩ := hcover (d (z,t)) (hd0 _) ht
        have h3 : d (z,t) ≤ y j := h1.trans (min_le_right _ _)
        have he : t ∈ {u : ℝ | d (z,u) ≤ y j} := h3
        refine le_trans ?_ (le_trans (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_range.mpr (by omega : j < k+1))) le_add_self)
        rw [indicator_of_mem he]
        apply ENNReal.ofReal_le_ofReal
        have hh : y j ≤ 2*(R+d (z,t)) := h2.trans (mul_le_mul_of_nonneg_left (max_le (by linarith [hd0 (z,t)]) (by linarith)) (by norm_num))
        have hi : (R+d (z,t))⁻¹ ≤ 2/y j := by rw [inv_eq_one_div,div_le_div_iff₀ (by linarith [hd0 (z,t)]) (hypos j)]; linarith
        rw [←inv_pow]
        exact pow_le_pow_left₀ (inv_nonneg.mpr (by linarith [hd0 (z,t)])) hi _
      · refine le_trans ?_ le_self_add
        rw [←ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (show 1 ≤ R+d (z,t) by linarith [lt_of_not_ge ht]))
    have hmeas (j : ℕ) : Measurable ({u : ℝ | d (z,u) ≤ y j}.indicator (fun _ => w j)) :=
      measurable_const.indicator (measurableSet_le (hd.comp (measurable_const.prodMk measurable_id)) measurable_const)
    calc
      _ ≤ ∫⁻ t in I, 1+∑ j ∈ Finset.range (k+1), {u : ℝ | d (z,u) ≤ y j}.indicator (fun _ => w j) t := lintegral_mono hpoint
      _ = volume I+∑ j ∈ Finset.range (k+1), G j z := by
        rw [lintegral_add_left measurable_const,lintegral_const,one_mul,Measure.restrict_apply_univ,
          lintegral_finsetSum' _ (fun j _ => (hmeas j).aemeasurable)]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        have hDj : MeasurableSet {u : ℝ | d (z,u) ≤ y j} := measurableSet_le (hd.comp (measurable_const.prodMk measurable_id)) measurable_const
        rw [lintegral_indicator hDj,lintegral_const,Measure.restrict_restrict hDj,Measure.restrict_apply_univ,inter_comm]
        rfl
  let f₁ := fun j : ℕ => fun z : Ω => if j=0 then volume I else G (j-1) z
  let a₁ := fun j : ℕ => if j=0 then 1 else w (j-1)*a (y (j-1))
  have hm (j : ℕ) : Measurable (f₁ j) := by
    unfold f₁
    split_ifs <;> first | exact measurable_const | exact hGm _
  have hMom (j : ℕ) : ∫⁻ z, (f₁ j z)^p ∂μ ≤ K*(a₁ j)^p := by
    by_cases hj : j=0
    · simp [f₁,a₁,hj,hTime]
    · simp only [f₁,a₁,if_neg hj,mul_pow]
      unfold G
      simp_rw [mul_pow]
      rw [lintegral_const_mul' _ _ (by unfold w; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
      calc
        _ ≤ w (j-1)^p * (K*(a (y (j-1)))^p) := mul_le_mul_right (hM (y (j-1)) (hy _)) _
        _ = _ := by ac_rfl
  have hsum (z : Ω) : ∑ j ∈ Finset.range (k+2), f₁ j z = volume I+∑ j ∈ Finset.range (k+1), G j z := by
    rw [Finset.sum_range_succ']
    simp [f₁,add_comm]
  have hsum' : ∑ j ∈ Finset.range (k+2), a₁ j = 1+∑ j ∈ Finset.range (k+1), w j*a (y j) := by
    rw [Finset.sum_range_succ']
    simp [a₁,add_comm]
  calc
    _ ≤ ∫⁻ z, (∑ j ∈ Finset.range (k+2), f₁ j z)^p ∂μ := by
      apply lintegral_mono
      intro z
      change (∫⁻ t in I, ENNReal.ofReal (((R+d (z,t))^m)⁻¹))^p ≤ (∑ j ∈ Finset.range (k+2), f₁ j z)^p
      rw [hsum]
      gcongr
      exact hdom z
    _ ≤ K*(∑ j ∈ Finset.range (k+2), a₁ j)^p := coarse_moment_sum μ _ p hp f₁ (fun j _ => hm j) K a₁ (fun j _ => hMom j)
    _ = _ := by rw [hsum']

end ChaosF.Proofs
