module
public import ChaosF.Section6.Proofs.CoarseTimeShells
public import ChaosF.Section6.Proofs.CoarseShellWeights

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical ChaosF.S6
open scoped ENNReal

/-- Deterministic shell sum for a path with occupation estimate
volume{distance≤r} ≤ D r. No velocity density is needed. -/
theorem coarse_fast_integral (I : Set ℝ) (hI : MeasurableSet I) (d : ℝ → ℝ) (hd : Measurable d)
    (hd0 : ∀ t, 0 ≤ d t) (R D τ : ℝ) (hR : 0 < R) (hR1 : R ≤ 1) (hD : 0 ≤ D) (hτ : 0 ≤ τ)
    (hTime : volume I ≤ ENNReal.ofReal τ)
    (hOcc : ∀ r, R ≤ r → volume {t ∈ I | d t ≤ r} ≤ ENNReal.ofReal (D*r)) :
    ∫⁻ t in I, ENNReal.ofReal (((R+d t)^2)⁻¹) ≤ ENNReal.ofReal (τ+8*D/R) := by
  obtain ⟨k,hk,hsc,hcover⟩ := dyadic_radii R 1 hR hR1
  let y := fun j : ℕ => R*(2:ℝ)^j
  let V := fun j : ℕ => {t ∈ I | d t ≤ y j}
  let w := fun j : ℕ => ENNReal.ofReal ((2/y j)^2)
  have hy (j : ℕ) : R ≤ y j := le_mul_of_one_le_right hR.le (one_le_pow₀ (by norm_num))
  have hyp (j : ℕ) : 0 < y j := hR.trans_le (hy j)
  have hpoint (t : ℝ) : ENNReal.ofReal (((R+d t)^2)⁻¹) ≤
      1+∑ j ∈ Finset.range (k+1), {u : ℝ | d u ≤ y j}.indicator (fun _ => w j) t := by
    by_cases ht : d t ≤ 1
    · obtain ⟨j,hj,h1,h2⟩ := hcover (d t) (hd0 _) ht
      have h3 : d t ≤ y j := h1.trans (min_le_right _ _)
      refine le_trans ?_ (le_trans (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_range.mpr (by omega : j<k+1))) le_add_self)
      rw [indicator_of_mem h3]
      apply ENNReal.ofReal_le_ofReal
      have hh : y j ≤ 2*(R+d t) := h2.trans (mul_le_mul_of_nonneg_left (max_le (by linarith [hd0 t]) (by linarith)) (by norm_num))
      have hi : (R+d t)⁻¹ ≤ 2/y j := by rw [inv_eq_one_div,div_le_div_iff₀ (by linarith [hd0 t]) (hyp j)]; linarith
      rw [←inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr (by linarith [hd0 t])) hi _
    · refine le_trans ?_ le_self_add
      rw [←ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (show 1 ≤ R+d t by linarith [lt_of_not_ge ht]))
  have hmeas (j : ℕ) : Measurable ({u : ℝ | d u ≤ y j}.indicator (fun _ => w j)) :=
    measurable_const.indicator (measurableSet_le hd measurable_const)
  have hsum : ∑ j ∈ Finset.range (k+1), w j*volume (V j) ≤ ENNReal.ofReal (8*D/R) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (k+1), w j*ENNReal.ofReal (D*y j) := Finset.sum_le_sum fun j _ => mul_le_mul_right (hOcc _ (hy j)) _
      _ = ∑ j ∈ Finset.range (k+1), ENNReal.ofReal (4*D/R*(1/2:ℝ)^j) := by
        apply Finset.sum_congr rfl
        intro j _
        unfold w
        rw [←ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1
        unfold y
        rw [div_pow,div_pow]
        field_simp [hR.ne']
        ring
      _ = ENNReal.ofReal (4*D/R*∑ j ∈ Finset.range (k+1), (1/2:ℝ)^j) := by
        rw [←ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity),Finset.mul_sum]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hg := coarse_geom_sum (k+1) (1/2:ℝ) (by norm_num) (by norm_num)
        norm_num at hg
        exact (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 4*D/R)).trans_eq (by ring)
  calc
    _ ≤ ∫⁻ t in I, 1+∑ j ∈ Finset.range (k+1), {u : ℝ | d u ≤ y j}.indicator (fun _ => w j) t := lintegral_mono hpoint
    _ = volume I+∑ j ∈ Finset.range (k+1), w j*volume (V j) := by
      rw [lintegral_add_left measurable_const,lintegral_const,one_mul,Measure.restrict_apply_univ,
        lintegral_finsetSum' _ (fun j _ => (hmeas j).aemeasurable)]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      have hDj : MeasurableSet {u : ℝ | d u ≤ y j} := measurableSet_le hd measurable_const
      rw [lintegral_indicator hDj,lintegral_const,Measure.restrict_restrict hDj,Measure.restrict_apply_univ,inter_comm]
      rfl
    _ ≤ ENNReal.ofReal τ+ENNReal.ofReal (8*D/R) := add_le_add hTime hsum
    _ = _ := (ENNReal.ofReal_add hτ (by positivity)).symm
end ChaosF.Proofs
