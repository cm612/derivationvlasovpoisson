module
public import RieszChaos.ProofsB.InfoData.AffinityForceRow
public import RieszChaos.ProofsB.InfoData.PairMoment
public import RieszChaos.ProofsB.InfoData.AffinityPullback

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Finset
open scoped ENNReal

/-- Nonnegative Newton rate budget, using the ordered pairs of the actual
particle system. -/
noncomputable def w1_forceBudget (N : ℕ) (Z : Config N) : ℝ :=
  N+(N:ℝ)⁻¹*∑ i : Fin N,∑ j ∈ univ.erase i,
    ‖rieszKernel 2 (configPosition Z i-configPosition Z j)‖

theorem w1_forceBudget_nonneg (N : ℕ) (Z : Config N) : 0≤w1_forceBudget N Z := by
  unfold w1_forceBudget
  positivity

theorem w1_forceBudget_measurable (N : ℕ) : Measurable (w1_forceBudget N) := by
  unfold w1_forceBudget
  simp_rw [w1_coulomb_norm]
  exact measurable_const.add (measurable_const.mul
    (Finset.measurable_sum _ fun i _=>Finset.measurable_sum _ fun j _=>
      (((continuous_fst.comp (continuous_apply i)).sub
        (continuous_fst.comp (continuous_apply j))).norm.measurable).pow_const _))

theorem w1_accel_budget (N : ℕ) (Z : Config N) :
    (N:ℝ)+∑ i : Fin N,‖rieszAcceleration 2 Z i‖≤w1_forceBudget N Z := by
  unfold w1_forceBudget
  apply add_le_add_right
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [rieszAcceleration,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg N))

/-- The force budget has expectation at most (1+C)N under the true
time-dependent reference product law, for both comparison choices. -/
theorem w1_forceBudget_reference {T : ℝ} {x : FixedDatumRaw} (hx : IsFiniteFixedDatum 1 T x) :
    ∃ C : ℝ,0≤C ∧ ∀ (choice : FixedQChoice) (N : ℕ) (t : ℝ),
      1≤N → t∈fixedTimeInterval T →
      ∫⁻ Z : Config N,ENNReal.ofReal (w1_forceBudget N Z) ∂fixedReferenceLaw choice (fixedDatumProfile x) N t≤
        ENNReal.ofReal (C*N) := by
  obtain ⟨B,hB,hrow⟩ := w1_fixedQ_force_row hx
  refine ⟨1+B,by positivity,?_⟩
  intro choice N t hN ht
  let f := fixedDatumProfile x
  let q := fixedQ choice f N t
  let μ := oneParticleMeasure q
  let K := fun p : Phase×Phase=>ENNReal.ofReal ‖rieszKernel 2 (position p.1-position p.2)‖
  have hK : Measurable K := by
    unfold K
    simp_rw [w1_coulomb_norm]
    exact ENNReal.measurable_ofReal.comp
      (((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).norm.measurable.pow_const _)
  letI : IsProbabilityMeasure μ := hx.toFixedDatumCore.referenceMeasure_isProbability choice ht
  let ν := (Measure.pi fun _ : Fin N=>μ)
  letI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin N=>μ))
  have H := w1_pair_pi_sum_le μ N K hK (ENNReal.ofReal B) (fun z=>hrow choice N t ht (position z))
  have hNp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have he (Z : Config N) : ENNReal.ofReal (w1_forceBudget N Z)=
      (N:ℝ≥0∞)+(N:ℝ≥0∞)⁻¹*(∑ i : Fin N,∑ j∈univ.erase i,K (Z i,Z j)) := by
    unfold w1_forceBudget
    rw [ENNReal.ofReal_add (Nat.cast_nonneg N) (by positivity),ENNReal.ofReal_natCast,
      ENNReal.ofReal_mul (inv_nonneg.mpr hNp.le),ENNReal.ofReal_inv_of_pos hNp,ENNReal.ofReal_natCast]
    congr 2
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _=>Finset.sum_nonneg fun j _=>norm_nonneg _)]
    apply Finset.sum_congr rfl
    intro i _
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _=>norm_nonneg _)]
    rfl
  change ∫⁻ Z,ENNReal.ofReal (w1_forceBudget N Z) ∂ν≤_
  simp_rw [he]
  have hm : Measurable (fun Z : Config N=>∑ i : Fin N,∑ j∈univ.erase i,K (Z i,Z j)) :=
    Finset.measurable_sum _ fun i _=>Finset.measurable_sum _ fun j _=>
      hK.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
    lintegral_const_mul _ hm]
  refine (add_le_add_right (mul_le_mul_of_nonneg_left H bot_le) _).trans ?_
  have hNne : (N:ℝ≥0∞)≠0 := by exact_mod_cast (show N≠0 by omega)
  have hNtop : (N:ℝ≥0∞)≠⊤ := ENNReal.natCast_ne_top N
  rw [←mul_assoc,←mul_assoc,ENNReal.inv_mul_cancel hNne hNtop,one_mul]
  rw [ENNReal.ofReal_mul (by positivity : 0≤1+B),ENNReal.ofReal_add zero_le_one hB,
    ENNReal.ofReal_one,ENNReal.ofReal_natCast,add_mul,one_mul]
  apply add_le_add_right
  rw [mul_comm (ENNReal.ofReal B)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N 1) bot_le

end RieszChaos.ProofsB
