module
public import RieszChaos.ProofsB.InfoData.VariantMixedProduct

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Finset
open scoped ENNReal

/-- One-coordinate Newton majorant, using the actual variant force.
It remains continuous along collision trajectories when the cutoff is positive. -/
noncomputable def w1_variant_rowBudget {N : ℕ} (α ρ : ℝ) (χ : ℝ→ℝ) (i : Fin N) (Z : Config N) : ℝ :=
  1+(N:ℝ)⁻¹*∑ j∈univ.erase i,‖variantKernel α ρ χ (configPosition Z i-configPosition Z j)‖

theorem w1_variant_rowBudget_nonneg {N : ℕ} (α ρ : ℝ) (χ : ℝ→ℝ) (i : Fin N) (Z : Config N) :
    0≤w1_variant_rowBudget α ρ χ i Z := by unfold w1_variant_rowBudget; positivity

theorem w1_variant_rowBudget_measurable {N : ℕ} {α ρ : ℝ} {χ : ℝ→ℝ}
    (hχ : VariantTailCutoff χ) (hα : 1<α) (hρ : 0≤ρ) (i : Fin N) :
    Measurable (w1_variant_rowBudget α ρ χ i) := by
  unfold w1_variant_rowBudget
  exact measurable_const.add (measurable_const.mul (Finset.measurable_sum _ fun j _=>
    (w1_variant_kernel_norm_measurable _ _ _ hχ hα hρ).comp
      (((continuous_fst.comp (continuous_apply i)).sub (continuous_fst.comp (continuous_apply j))).measurable)))

theorem w1_variant_accel_le_rowBudget {N : ℕ} (α ρ : ℝ) (χ : ℝ→ℝ) (i : Fin N) (Z : Config N) :
    1+‖variantRieszAcceleration α ρ χ Z i‖≤w1_variant_rowBudget α ρ χ i Z := by
  unfold w1_variant_rowBudget
  apply add_le_add_right
  rw [variantRieszAcceleration,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg N))

/-- Integrating each differentiated coordinate against its W
replacement costs O(1), hence the full derivative costs O(N). -/
theorem w1_variant_replacement_moment {M : ℕ} {T : ℝ} {α ρ : ℕ→ℝ} {χ : ℝ→ℝ} {x : VariantDatumRaw}
    (hx : IsFiniteVariantDatum M T α ρ χ x) (hχ : VariantTailCutoff χ)
    (hα : ∀ N≥2,1<α N ∧ α N≤2) (hρ : ∀ N≥2,0≤ρ N) :
    ∃ C : ℝ,0≤C ∧ ∀ (choice : FixedQChoice) (N : ℕ) (t : ℝ),2≤N →
      t∈fixedTimeInterval T→∀ i : Fin N,
      ∫⁻ Z : Config N,ENNReal.ofReal
        (w1_replaceDensity (fixedQ choice (variantDatumProfile x N) N t) i Z*
          w1_variant_rowBudget (α N) (ρ N) χ i Z)≤ENNReal.ofReal C := by
  classical
  obtain ⟨B,hB,hrow⟩ := w1_variant_force_row hx hχ hα hρ
  refine ⟨1+B,by positivity,?_⟩
  intro choice N t hN ht i
  let q := fixedQ choice (variantDatumProfile x N) N t
  let g := fun j : Fin N=>if j=i then fixedW else q
  let μ := fun j=>oneParticleMeasure (g j)
  have hqm : Measurable q := by
    cases choice
    · exact (hx.contDiff_time N hN t ht).continuous.measurable
    · exact (measurable_const.mul (hx.contDiff_time N hN t ht).continuous.measurable).add
        (measurable_const.mul fixedW_measurable)
  have hqn : ∀ z,0≤q z := fixedQ_nonneg choice (fun z=>(hx.positive N hN t ht z).le)
  have hg (j : Fin N) : Measurable (g j) := by
    by_cases hj : j=i
    · simpa [g,hj] using fixedW_measurable
    · simpa [g,hj] using hqm
  have hn (j : Fin N) (z : Phase) : 0≤g j z := by
    by_cases hj : j=i
    · simpa [g,hj] using (fixedW_pos z).le
    · simpa [g,hj] using hqn z
  letI (j : Fin N) : IsProbabilityMeasure (μ j) := by
    by_cases hj : j=i
    · simpa [μ,g,hj] using (isProbabilityMeasure_oneParticleMeasure fixedW_integrable (fun z=>(fixedW_pos z).le) fixedW_integral_one)
    · have H : IsProbabilityMeasure (oneParticleMeasure q) :=
        hx.toIsVariantDatumCore.referenceMeasure_isProbability choice hN ht
      simpa [μ,g,hj] using H
  let ν := Measure.pi μ
  let K := fun p : Phase×Phase=>ENNReal.ofReal ‖variantKernel (α N) (ρ N) χ (position p.1-position p.2)‖
  have hK : Measurable K := ENNReal.measurable_ofReal.comp
    ((w1_variant_kernel_norm_measurable _ _ _ hχ (hα N hN).1 (hρ N hN)).comp
      (((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).measurable))
  let U := w1_variant_rowBudget (α N) (ρ N) χ i
  have hU : Measurable (fun Z=>ENNReal.ofReal (U Z)) :=
    ENNReal.measurable_ofReal.comp (w1_variant_rowBudget_measurable hχ (hα N hN).1 (hρ N hN) i)
  have hD : Measurable (fun Z : Config N=>ENNReal.ofReal (∏ j,g j (Z j))) :=
    ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun j _=>(hg j).comp (measurable_pi_apply j))
  have hNpos : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hν : ν=(volume : Measure (Config N)).withDensity (fun Z=>ENNReal.ofReal (∏ j,g j (Z j))) :=
    w1_product_measure_hetero g hg hn
  have he (Z : Config N) : ENNReal.ofReal (U Z)=1+(N:ℝ≥0∞)⁻¹*(∑ j∈univ.erase i,K (Z i,Z j)) := by
    unfold U w1_variant_rowBudget
    rw [ENNReal.ofReal_add zero_le_one (by positivity),ENNReal.ofReal_one,
      ENNReal.ofReal_mul (inv_nonneg.mpr hNpos.le),ENNReal.ofReal_inv_of_pos hNpos,ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg (fun j _=>norm_nonneg _)]
    rfl
  have hsum : Measurable (fun Z : Config N=>∑ j∈univ.erase i,K (Z i,Z j)) :=
    Finset.measurable_sum _ fun j _=>hK.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  have H : ∫⁻ Z,ENNReal.ofReal (U Z) ∂ν≤ENNReal.ofReal (1+B) := by
    simp_rw [he]
    have hjm (j : Fin N) : Measurable (fun Z : Config N=>K (Z i,Z j)) :=
      hK.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
      lintegral_const_mul _ hsum,lintegral_finsetSum _ (fun j _=>hjm j)]
    have Hsum : ∑ j∈univ.erase i,∫⁻ Z : Config N,K (Z i,Z j) ∂ν≤(N:ℝ≥0∞)*ENNReal.ofReal B := by
      calc
        _ ≤ ∑ j∈univ.erase i,ENNReal.ofReal B := by
          apply Finset.sum_le_sum
          intro j hj
          have hji := (Finset.mem_erase.mp hj).1
          rw [w1_lintegral_pair_hetero N μ i j (Ne.symm hji) K hK]
          calc
            _ ≤ ∫⁻ z,ENNReal.ofReal B ∂μ i := by
              apply lintegral_mono
              intro z
              simpa [μ,g,hji,K,q] using hrow choice N t hN ht (position z)
            _ = _ := by simp
        _ ≤ _ := by
          simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N 1) bot_le
    refine (add_le_add_right (mul_le_mul_of_nonneg_left Hsum bot_le) _).trans ?_
    have hnz : (N:ℝ≥0∞)≠0 := by exact_mod_cast (show N≠0 by omega)
    rw [←mul_assoc,ENNReal.inv_mul_cancel hnz (ENNReal.natCast_ne_top N),one_mul,
      ENNReal.ofReal_add zero_le_one hB,ENNReal.ofReal_one]
  rw [hν,lintegral_withDensity_eq_lintegral_mul _ hD hU] at H
  refine le_trans (le_of_eq ?_) H
  apply lintegral_congr
  intro Z
  change ENNReal.ofReal (w1_replaceDensity q i Z*U Z)=
    ENNReal.ofReal (∏ j,g j (Z j))*ENNReal.ofReal (U Z)
  rw [w1_replaceDensity_hetero,ENNReal.ofReal_mul (Finset.prod_nonneg fun j _=>hn j (Z j))]

end RieszChaos.ProofsB
