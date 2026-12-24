module
public import RepulsiveChaos.Likelihood.Outer.ExteriorPrimitive
public import RepulsiveChaos.Likelihood.Outer.ExteriorAlgebra

@[expose] public section
namespace RepulsiveChaos
open CoulombCutoff MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

/-- The soft core and the two smooth pieces have a common polynomial cap
and are odd and continuous. -/
theorem outer_exterior_kernels {δ σ : ℝ} {N : ℕ} {χ : ℝ → ℝ}
    (hχ : RadialCutoff χ) (hN : 1 ≤ N) (hδ : 0 < δ)
    (hσ : 0 < σ) (hσ' : σ < 1) :
    ∀ K ∈ ({middleForce χ δ σ N,outerForce χ δ σ N} : Set (Pos → Pos)),
      Continuous K ∧ (∀ x, K (-x) = -K x) ∧ (∀ x, ‖K x‖ ≤ 2*(N:ℝ)^2) := by
  have he := coreRadius_pos hN δ
  have hK := coreForce_bound he hσ hσ'
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn : (0:ℝ) < N := zero_lt_one.trans_le hn1
  have hcore : ∀ x, ‖coreForce (coreRadius δ N) σ x‖ ≤ (N:ℝ)^2 := by
    intro x
    refine (hK.2 x).trans ?_
    rw [coreRadius,← Real.rpow_mul hn.le,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num; linarith)
  have hrad (r : ℝ) : Continuous (radialForce χ (coreForce (coreRadius δ N) σ) r) ∧
      (∀ x, radialForce χ (coreForce (coreRadius δ N) σ) r (-x) =
        -radialForce χ (coreForce (coreRadius δ N) σ) r x) ∧
      (∀ x, ‖radialForce χ (coreForce (coreRadius δ N) σ) r x‖ ≤ (N:ℝ)^2) := by
    unfold radialForce
    refine ⟨(hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul hK.1,?_,?_⟩
    · intro x; rw [norm_neg,coreForce_odd,smul_neg]
    · intro x; rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hχ.range _).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ.range _).2).trans (hcore x)
  have hR := hrad (radiusR δ N)
  have hτ := hrad (avgTau δ N)
  intro K hmem
  rcases hmem with h | h
  · subst K
    unfold middleForce nearForce
    refine ⟨hτ.1.sub hR.1,fun x => by rw [hτ.2.1,hR.2.1,neg_sub_neg,neg_sub],fun x => ?_⟩
    exact (norm_sub_le _ _).trans (by linarith [hτ.2.2 x,hR.2.2 x])
  · have h : K = outerForce χ δ σ N := mem_singleton_iff.mp h
    subst K
    unfold outerForce
    refine ⟨hK.1.sub hτ.1,fun x => by rw [coreForce_odd,hτ.2.1,neg_sub_neg,neg_sub],fun x => ?_⟩
    exact (norm_sub_le _ _).trans (by linarith [hcore x,hτ.2.2 x])

/-- Uniform pair sum bound for a bounded two-mark function. -/
theorem outer_pair_sum_cap {N : ℕ} (U : Phase → Phase → ℝ)
    (Z : Config N) {M : ℝ} (hM : 0 ≤ M) (hU : ∀ z z', |U z z'| ≤ M) :
    |pairSum Finset.univ U Z| ≤ (N:ℝ)^2*M := by
  unfold pairSum
  calc _ ≤ ∑ i : Fin N, |∑ j ∈ Finset.univ.filter (fun j => i < j), U (Z i) (Z j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin N, (N:ℝ)*M := by
      apply Finset.sum_le_sum
      intro i _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin N => i < j), M :=
          Finset.sum_le_sum fun j _ => hU _ _
        _ ≤ (N:ℝ)*M := by
          rw [Finset.sum_const,nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ hM
          exact_mod_cast (show (Finset.univ.filter (fun j : Fin N => i < j)).card ≤ N from
            (Finset.card_filter_le _ _).trans_eq (by simp))
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]; ring

/-- The running-average kernel has no inverse-window loss in its crude cap. -/
theorem outer_primitiveB_cap {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : TransportsReference T pad f φ) {K : Pos → Pos}
    (hKc : Continuous K) (hKodd : ∀ x, K (-x) = -K x)
    {M : ℝ} (hM : 0 ≤ M) (hKb : ∀ x, ‖K x‖ ≤ M)
    {τ t : ℝ} (ht : averagingWindow T pad τ t)
    {N : ℕ} (hN : 1 ≤ N) (z z' : Phase) :
    |primitiveB f φ K N τ t z z'| ≤ 8*C*M := by
  let ν := volume.restrict (Icc (0:ℝ) τ)
  haveI : IsFiniteMeasure ν := ⟨by simp [ν,Real.volume_Icc]⟩
  have hq0 : 0 ≤ charge N := by unfold charge; positivity
  have hq1 : charge N ≤ 1 := by unfold charge; apply inv_le_one_of_one_le₀; exact_mod_cast hN
  have hτ := ht.2.2
  have hcap : ∀ᵐ u ∂ν, ‖τ⁻¹*centredScore f K (t+u) (φ (t+u) t z) (φ (t+u) t z')‖ ≤ τ⁻¹*(8*C*M) := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with u hu
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hτ.le)]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hτ.le)
    exact outer_score_cap hf hKc hKodd hM hKb (ht.2.1 ⟨by linarith [hu.1],by linarith [hu.2]⟩) _ _
  have hI := norm_integral_le_of_norm_le_const (μ:=ν) hcap
  have hv : ν.real univ = τ := by
    rw [measureReal_def,show ν univ = volume (Icc 0 τ) by simp [ν],Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hτ.le]
  rw [hv] at hI
  unfold primitiveB
  rw [← Real.norm_eq_abs,norm_mul,Real.norm_eq_abs (charge N),abs_of_nonneg hq0]
  calc _ ≤ ‖∫ u in Icc 0 τ, τ⁻¹*centredScore f K (t+u) (φ (t+u) t z) (φ (t+u) t z')‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hq1
    _ ≤ τ⁻¹*(8*C*M)*τ := hI
    _ = _ := by field_simp

/-- Joint Borel regularity of the force row under the physical-time clamp. -/
theorem outer_forceRow_joint {T pad C c δ σ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {N : ℕ} (hN : 1 ≤ N)
    (hσ : 0 < σ) (hσ' : σ < 1) (i j : Fin N) :
    Continuous (fun q : ℝ × Config N => forceRow δ σ f (tpClamp T q.1) q.2 i j) := by
  classical
  by_cases hij : i = j
  · simp only [forceRow,hij,ite_true]; exact continuous_const
  simp only [forceRow,hij,ite_false]
  have hK := (coreForce_bound (coreRadius_pos hN δ) hσ hσ').1
  have hE := reference_clamped_field hf (tpClamp T) (tpClamp_continuous T)
    (fun t => stop_padded hf (tpClamp_mem hf.T_pos.le t))
  have hi : Continuous (fun q : ℝ × Config N => (q.2 i).1) := by fun_prop
  have hj : Continuous (fun q : ℝ × Config N => (q.2 j).1) := by fun_prop
  exact ((show Continuous (fun _ : ℝ × Config N => charge N) from continuous_const).smul
    (hK.comp (hi.sub hj))).sub
    ((show Continuous (fun _ : ℝ × Config N => ((N:ℝ)-1)⁻¹) from continuous_const).smul
      (hE.comp (continuous_fst.prodMk hi)))

/-- Joint measurability for the whole correction. No moving-distance cuts
are necessary here: only its three separate fixed-time estimates use cuts. -/
theorem outer_triple_joint {T pad C c δ σ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {N : ℕ} (hN : 1 ≤ N) (hσ : 0 < σ) (hσ' : σ < 1)
    {φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hg : Measurable (fun q : ℝ × Phase × Phase => middleGrad χ δ σ N f φ (tpClamp T q.1) q.2.1 q.2.2)) :
    Measurable (fun q : ℝ × Config N => tripleForceError χ δ σ f φ (tpClamp T q.1) q.2) := by
  unfold tripleForceError
  apply Finset.measurable_sum
  intro i _
  apply Finset.measurable_sum
  intro j _
  apply Finset.measurable_sum
  intro k _
  exact (hg.comp (show Measurable (fun q : ℝ × Config N => (q.1,q.2 i,q.2 j)) by fun_prop)).inner
    (outer_forceRow_joint hf hN hσ hσ' i k).measurable

end RepulsiveChaos
