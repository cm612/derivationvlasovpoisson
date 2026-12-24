module
public import ThermalChaos.Stop.Time.Kernels
public import ThermalChaos.Stop.Time.Basic
public import ThermalChaos.Chaos.Defs
public import ThermalChaos.Infra.Torus.SplitIdentity
public import ThermalChaos.Chaos.Entropy.Density

@[expose] public section
namespace ThermalChaos.ChaosProofs
open ThermalChaos ThermalChaos.StopProofs MeasureTheory Set
open scoped ENNReal

/-- Every bounded kernel has bounded centred pair sum, without requiring positivity. -/
theorem Bkernel_abs_bounded {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (h : α → α → ℝ) (b : ℝ)
    (hb : ∀ x y, |h x y| ≤ b) (hb0 : 0 ≤ b) (N : ℕ) :
    ∀ X : Fin N → α, |Bkernel μ h N X| ≤ q N * (N:ℝ)^2 * (4*b) := by
  have habs (x y : ℝ) : |x-y| ≤ |x|+|y| := by simpa [sub_eq_add_neg] using abs_add_le x (-y)
  have hrow (x : α) : |rowMean μ h x| ≤ b := by
    simpa [rowMean,Real.norm_eq_abs] using
      (norm_integral_le_of_norm_le_const (μ:=μ) (f:=h x) (Filter.Eventually.of_forall fun y=>by simpa [Real.norm_eq_abs] using hb x y))
  have hmean : |∫ x, rowMean μ h x ∂μ| ≤ b := by
    simpa [Real.norm_eq_abs] using
      (norm_integral_le_of_norm_le_const (μ:=μ) (f:=rowMean μ h) (Filter.Eventually.of_forall fun x=>by simpa [Real.norm_eq_abs] using hrow x))
  have hc (x y : α) : |centered μ h x y| ≤ 4*b := by
    unfold centered
    calc
      _ ≤ |h x y-rowMean μ h x-rowMean μ h y| + |∫ z,rowMean μ h z ∂μ| := abs_add_le _ _
      _ ≤ (|h x y-rowMean μ h x| + |rowMean μ h y|) + b :=
        add_le_add (habs _ _) hmean
      _ ≤ 4*b := by linarith [habs (h x y) (rowMean μ h x),hb x y,hrow x,hrow y]
  intro X
  have hq : 0 ≤ q N := by unfold q;positivity
  unfold Bkernel
  rw [abs_mul,abs_of_nonneg hq]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hq
  calc
    _ ≤ ∑ i : Fin N, |∑ j ∈ Finset.Ioi i, centered μ h (X i) (X j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (4*b) := by
      apply Finset.sum_le_sum
      intro i hi
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj=>hc _ _)
    _ ≤ ∑ i : Fin N, ∑ _j : Fin N, (4*b) := by
      apply Finset.sum_le_sum
      intro i hi
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>by positivity)
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]; ring

/-- A capped kernel is bounded for every fixed N, not just N sufficiently large. -/
theorem kl_D_bounded (g : Geometry) (hg : ValidGeometry g) (Cρ a : ℝ) (hCρ : 0 < Cρ)
    (ha : 0 < a) (ha' : a < 1/16) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g Cρ ρ) (N : ℕ) (hN : 2 ≤ N) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ X : Fin N → Position g, |Dval g a ρ X| ≤ b := by
  obtain ⟨C,hC,h⟩ := GreenProofs.green_split_proof (.trap 1) (by norm_num [ValidGeometry]) Cρ hCρ
  have hs := (h a ha ha').2.1
  have hq : 0 < q N := by unfold q;positivity
  have hK (z : Pos) : |hKernel g a N z| ≤ (q N)⁻¹ + C/a := by
    rw [hKernel_radial g a ha ha' N hN,radialCap]
    have habs (x y : ℝ) : |x-y| ≤ |x|+|y| := by simpa [sub_eq_add_neg] using abs_add_le x (-y)
    apply (habs _ _).trans
    rw [abs_of_nonneg (inv_nonneg.mpr (hq.le.trans (le_max_right _ _)))]
    exact add_le_add (inv_anti₀ hq (le_max_right _ _)) (hs _)
  letI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  refine ⟨q N*(N:ℝ)^2*(4*((q N)⁻¹+C/a)),by positivity,?_⟩
  exact Bkernel_abs_bounded (mu g ρ) _ _ (fun x y=>hK _) (by positivity) N

/-- The stop event is strictly false at all times before the stopping horizon. -/
theorem kl_pre_stop (g : Geometry) (hg : ValidGeometry g) (s : Sign) (a : ℝ)
    (ρ : Position g → ℝ) (M A T : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (Z : Config g N) (hZ : Z ∈ commonLevel g s a ρ A T N M)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    survives g s t Z ∧ ¬ StopEvent g s a ρ M A t (liveFlow g s t Z) ∧ InitGood g a ρ M Z := by
  have htime : ENNReal.ofReal t < stopTime g s a ρ M A Z :=
    (ENNReal.ofReal_le_ofReal ht.2).trans_lt hZ
  have hs := (FlowProofs.fb_survives_iff g s Z t ht.1).mpr
    (htime.trans_le (stop_le_lifetime g hg s a ρ M A N hN Z))
  refine ⟨hs,fun he=>not_lt_of_ge (stop_le_of_event g s a ρ M A Z t ht.1 hs he) htime,?_⟩
  by_contra hbad
  unfold stopTime at htime
  rw [if_neg hbad] at htime
  exact not_lt_zero htime


theorem kl_J_nonneg (g : Geometry) (N : ℕ) (X : Fin N → Position g) : 0 ≤ Jval g X := by
  unfold Jval jKernel
  apply mul_nonneg
  · unfold q; positivity
  · exact Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>le_max_right _ _

theorem kl_J_meas (g : Geometry) (N : ℕ) :
    Measurable (Jval g (N:=N)) := by
  have hJM : Measurable (jKernel g N) := by
    unfold jKernel
    exact ((measurable_const.div (ballDistance_meas g)).sub_const _).max measurable_const
  unfold Jval
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro i hi
  apply Finset.measurable_sum
  intro j hj
  exact hJM.comp
    ((measurable_subtype_coe.comp (measurable_pi_apply i)).sub
      (measurable_subtype_coe.comp (measurable_pi_apply j)))

theorem kl_J_bound (g : Geometry) (N : ℕ) (hN : 2≤N) (X : Fin N → Position g)
    (hclose : ¬ CloseReach g X) : Jval g X ≤ q N*(N:ℝ)^2*((q N)^2)⁻¹ := by
  have hq : 0<q N := by unfold q;positivity
  have hj (i j : Fin N) (hij : i<j) : jKernel g N ((X i).val-(X j).val) ≤ ((q N)^2)⁻¹ := by
    have hdist : (q N)^2 < pairDist g X i j :=
      lt_of_not_ge (fun h=>hclose ⟨i,j,hij.ne,h⟩)
    have he : distance g ((X i).val-(X j).val) 0 = pairDist g X i j := by
      cases g <;> simp [pairDist,distance]
    unfold jKernel
    rw [he,one_div]
    exact max_le ((sub_le_self _ (inv_nonneg.mpr hq.le)).trans (inv_anti₀ (by positivity) hdist.le)) (by positivity)
  unfold Jval
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hq.le
  calc
    _ ≤ ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, ((q N)^2)⁻¹ :=
      Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j hj'=>hj i j (Finset.mem_Ioi.mp hj')
    _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, ((q N)^2)⁻¹ := by
      apply Finset.sum_le_sum
      intro i hi
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>by positivity)
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]; ring

end ThermalChaos.ChaosProofs
