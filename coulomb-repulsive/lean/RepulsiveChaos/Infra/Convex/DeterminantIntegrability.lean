module

public import RepulsiveChaos.Infra.Convex.HessianAction
public import RepulsiveChaos.Infra.Convex.DeterminantPowers
public import RepulsiveChaos.Infra.Convex.DensitySupport
import Mathlib.Topology.Instances.Matrix

/-! Determinant integrability from the action bound, by positive truncation and Fatou. -/
@[expose] public section
namespace RepulsiveChaos.ConvexProof

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal

noncomputable def ballMassReal (n : ℕ) : ℝ := (volume (closedBall (0 : Space n) 1)).toReal

theorem ballMassReal_pos (n : ℕ) : 0 < ballMassReal n :=
  ENNReal.toReal_pos (measure_closedBall_pos volume _ zero_lt_one).ne' measure_closedBall_lt_top.ne

private theorem hessianEntry_continuous {n : ℕ} {φ : Space n → ℝ} (hφ : AdmissibleTest φ)
    (i j : Fin n) : Continuous (fun x => hessianMatrix φ x i j) := by
  have hc := (contDiff_gradient_one (hφ.2.1.of_le (by norm_num))).continuous_fderiv one_ne_zero
  exact (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp
    ((ContinuousLinearMap.apply ℝ (Space n) (EuclideanSpace.single j 1)).continuous.comp hc)

private theorem hessianEntry_bound {n : ℕ} {φ : Space n → ℝ} {C : ℝ}
    (hC : ∀ x, ‖fderiv ℝ (gradient φ) x‖ ≤ C) (x : Space n) (i j : Fin n) :
    ‖hessianMatrix φ x i j‖ ≤ C := by
  let L := fderiv ℝ (gradient φ) x
  let v : Space n := EuclideanSpace.single j 1
  change ‖(L v) i‖ ≤ C
  calc
    _ ≤ ‖L v‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖L‖ * ‖v‖ := L.le_opNorm v
    _ = ‖L‖ := by simp [v, EuclideanSpace.single, PiLp.norm_single]
    _ ≤ C := hC x

private theorem traceAction_integrable {n : ℕ} {M : Space n → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, Integrable (fun z => M z i j) volume) {φ : Space n → ℝ} (hφ : AdmissibleTest φ) :
    Integrable (fun z => pairTrace (M z) (hessianMatrix φ z)) volume := by
  obtain ⟨C,hC0,hC⟩ := hφ.2.2
  unfold pairTrace
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  apply ((hM i j).norm.mul_const C).mono'
    ((hM i j).aestronglyMeasurable.mul (hessianEntry_continuous hφ j i).aestronglyMeasurable)
  exact Eventually.of_forall fun z => by
    simp only [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_left (hessianEntry_bound hC z j i) (norm_nonneg _)

private theorem traceAction_nonneg_ae {n : ℕ} (hn : 1 ≤ n)
    {M : Space n → Matrix (Fin n) (Fin n) ℝ} (hM : ∀ z, PSD (M z))
    {φ : Space n → ℝ} (hφ : AdmissibleTest φ) :
    ∀ᵐ z ∂(volume : Measure (Space n)), 0 ≤ pairTrace (M z) (hessianMatrix φ z) := by
  filter_upwards [smooth_hessian_psd_ae hφ] with z hz
  exact (mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg
    (mul_nonneg (finiteDim_posSemidef (hM z)).det_nonneg (finiteDim_posSemidef hz).det_nonneg) _)).trans
    (trace_det_amgm_proof hn (M z) _ (hM z) hz)

private theorem traceAction_measurable {n : ℕ} {M : Space n → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, Measurable (fun z => M z i j)) {φ : Space n → ℝ} (hφ : AdmissibleTest φ) :
    Measurable (fun z => pairTrace (M z) (hessianMatrix φ z)) := by
  unfold pairTrace
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (hM i j).mul (hessianEntry_continuous hφ j i).measurable

private theorem traceAction_continuous {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun A => pairTrace M A) := by
  unfold pairTrace
  fun_prop

noncomputable def detBoundConstant (d : ℕ) : ℝ :=
  (((d:ℝ)+1) * (ballMassReal (d+1))^(1/((d:ℝ)+1)))⁻¹ ^ (1+1/(d:ℝ))

private theorem positive_truncation_mass_bound {d : ℕ} (hd : 1 ≤ d)
    (M : Space (d+1) → Matrix (Fin (d+1)) (Fin (d+1)) ℝ)
    (hMm : ∀ i j, Measurable (fun z => M z i j))
    (hMi : ∀ i j, Integrable (fun z => M z i j) volume) (hM : ∀ z, PSD (M z))
    (B : ℝ) (hB : 0 ≤ B)
    (hact : ∀ φ, AdmissibleTest φ → (∫ z, pairTrace (M z) (hessianMatrix φ z)) ≤ B)
    (g : Space (d+1) → ℝ) (hg : Measurable g) (hg0 : ∀ z, 0 ≤ g z)
    (hgi : Integrable g volume) (hgb : ∃ C : ℝ, ∀ z, g z ≤ C) (hgc : HasCompactSupport g)
    (hgcap : ∀ z, g z ≤ (M z).det^(1/(d:ℝ))) (hm : 0 < ∫ z, g z) :
    (∫ z, g z) ≤ detBoundConstant d * B^(1+1/(d:ℝ)) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hn : 1 ≤ d+1 := by omega
  let m := ∫ z, g z
  let v := ballMassReal (d+1)
  let c := ((d:ℝ)+1)*(v/m)^(1/((d:ℝ)+1))
  have hv : 0 < v := ballMassReal_pos _
  have hc : 0 ≤ c := by dsimp [c]; positivity
  obtain ⟨φ,hφ,hgt⟩ := density_support_volume hn g hg hg0 hgi hgb hgc hm
  obtain ⟨φn,hφn,happrox⟩ := smooth_hessian_approx φ hφ
  have hlow := density_hessian_lower hn g hg hg0 hgi hgb hm φ hφ hgt
  let F (n : ℕ) (z : Space (d+1)) := ENNReal.ofReal (pairTrace (M z) (hessianMatrix (φn n) z))
  have hF (n : ℕ) : Measurable (F n) := (traceAction_measurable hMm (hφn n)).ennreal_ofReal
  have hFn (n : ℕ) : ∫⁻ z, F n z ≤ ENNReal.ofReal B := by
    unfold F
    rw [← ofReal_integral_eq_lintegral_ofReal (traceAction_integrable hMi (hφn n))
      (traceAction_nonneg_ae hn hM (hφn n))]
    exact ENNReal.ofReal_le_ofReal (hact _ (hφn n))
  have hpt : ∀ᵐ z ∂(volume : Measure (Space (d+1))),
      ENNReal.ofReal (c*g z) ≤ liminf (fun n => F n z) atTop := by
    filter_upwards [happrox,hlow] with z ha hl
    obtain ⟨ξ,L,hL,he,ht⟩ := ha
    obtain ⟨ξ',L',_,he',hl'⟩ := hl
    have hsame := slopeExpansion_unique hφ he he'
    rw [← hsame] at hl'
    have hP := mapMatrix_posSemidef L hL
    have ht' : Tendsto (fun n => F n z) atTop (𝓝 (ENNReal.ofReal (pairTrace (M z) (mapMatrix L)))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp ((traceAction_continuous (M z)).tendsto _ |>.comp ht)
    rw [ht'.liminf_eq]
    apply ENNReal.ofReal_le_ofReal
    have ht := trace_det_amgm_proof hn (M z) (mapMatrix L) (hM z) hP
    rw [det_mapMatrix, Nat.cast_add, Nat.cast_one] at ht
    exact (detPower_pointwise hd' hv hm (hg0 z)
      (by rw [← det_mapMatrix]; exact (finiteDim_posSemidef hP).det_nonneg) hl'
      (finiteDim_posSemidef (hM z)).det_nonneg (hgcap z)).trans ht
  have hchain := (lintegral_mono_ae hpt).trans ((lintegral_liminf_le hF).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall hFn)))
  rw [← ofReal_integral_eq_lintegral_ofReal (hgi.const_mul c)
    (Eventually.of_forall fun z => mul_nonneg hc (hg0 z)), integral_const_mul] at hchain
  have hb' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hchain
  rw [ENNReal.toReal_ofReal (mul_nonneg hc hm.le), ENNReal.toReal_ofReal hB] at hb'
  exact detPower_mass hd' hv hm hB hb'

private noncomputable def detTruncate {n : ℕ} (f : Space n → ℝ) (k : ℕ) : Space n → ℝ :=
  (closedBall (0 : Space n) (k:ℝ)).indicator (fun z => min (k:ℝ) (f z))

/-- The action inequality controls the full determinant power, without assuming its integrability. -/
theorem determinant_integrability (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ M : Space (d+1) → Matrix (Fin (d+1)) (Fin (d+1)) ℝ,
      (∀ i j, Measurable (fun z => M z i j)) →
      (∀ i j, Integrable (fun z => M z i j) volume) →
      (∀ z, PSD (M z)) →
      ∀ B : ℝ, 0 ≤ B →
      (∀ φ, AdmissibleTest φ →
        (∫ z, pairTrace (M z) (hessianMatrix φ z)) ≤ B) →
      (∫⁻ z, ENNReal.ofReal ((Matrix.det (M z)) ^ (1 / (d : ℝ)))) ≤
        ENNReal.ofReal (C * B^(1+1/(d:ℝ))) := by
  refine ⟨detBoundConstant d, ?_, ?_⟩
  · unfold detBoundConstant
    have := ballMassReal_pos (d+1)
    positivity
  intro M hMm hMi hM B hB hact
  let f (z : Space (d+1)) := (M z).det^(1/(d:ℝ))
  have hdM : Measurable (fun z => (M z).det) := by
    simp_rw [Matrix.det_apply']
    exact Finset.measurable_sum _ fun σ _ => measurable_const.mul
      (Finset.measurable_prod _ fun i _ => hMm (σ i) i)
  have hf : Measurable f := hdM.pow_const _
  have hf0 : ∀ z, 0 ≤ f z := fun z => Real.rpow_nonneg (finiteDim_posSemidef (hM z)).det_nonneg _
  let g := detTruncate f
  have hg (k : ℕ) : Measurable (g k) := (measurable_const.min hf).indicator measurableSet_closedBall
  have hg0 (k : ℕ) (z : Space (d+1)) : 0 ≤ g k z :=
    indicator_nonneg (fun z _ => le_min (Nat.cast_nonneg k) (hf0 z)) _
  have hgb (k : ℕ) (z : Space (d+1)) : g k z ≤ (k:ℝ) := by
    by_cases hz : z ∈ closedBall (0 : Space (d+1)) (k:ℝ)
    · simp [g, detTruncate, hz]
    · simp [g, detTruncate, hz]
  have hgcap (k : ℕ) (z : Space (d+1)) : g k z ≤ f z := by
    by_cases hz : z ∈ closedBall (0 : Space (d+1)) (k:ℝ)
    · simp [g, detTruncate, hz]
    · simpa [g, detTruncate, hz] using hf0 z
  have hgi (k : ℕ) : Integrable (g k) volume := by
    let S := closedBall (0 : Space (d+1)) (k:ℝ)
    have hvol : volume S < ∞ := measure_closedBall_lt_top
    haveI : IsFiniteMeasure ((volume : Measure (Space (d+1))).restrict S) :=
      ⟨by simpa using hvol⟩
    apply (integrable_indicator_iff measurableSet_closedBall).mpr
    exact (integrable_const (k:ℝ)).mono' (measurable_const.min hf).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (le_min (Nat.cast_nonneg k) (hf0 z))]; exact min_le_left _ _)
  have hgc (k : ℕ) : HasCompactSupport (g k) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) (by intro z hz; exact support_indicator_subset hz)
  have hmon : Monotone (fun k => fun z => ENNReal.ofReal (g k z)) := by
    intro k l hkl z
    apply ENNReal.ofReal_le_ofReal
    by_cases hz : z ∈ closedBall (0 : Space (d+1)) (k:ℝ)
    · have hz' : z ∈ closedBall (0 : Space (d+1)) (l:ℝ) :=
        closedBall_subset_closedBall (by exact_mod_cast hkl) hz
      simp only [g, detTruncate, indicator_of_mem hz, indicator_of_mem hz']
      exact min_le_min_right _ (by exact_mod_cast hkl)
    · simpa [g, detTruncate, indicator_of_notMem hz] using hg0 l z
  have hsup : (fun z => ENNReal.ofReal (f z)) = fun z => ⨆ k : ℕ, ENNReal.ofReal (g k z) := by
    funext z
    apply le_antisymm _ (iSup_le fun k => ENNReal.ofReal_le_ofReal (hgcap k z))
    obtain ⟨k,hk⟩ := exists_nat_gt (max ‖z‖ (f z))
    have hk' : z ∈ closedBall (0 : Space (d+1)) (k:ℝ) := by
      rw [mem_closedBall, dist_zero_right]
      exact ((le_max_left _ _).trans_lt hk).le
    exact le_iSup_of_le k (by simp [g, detTruncate, hk', min_eq_right ((le_max_right _ _).trans_lt hk).le])
  change (∫⁻ z, ENNReal.ofReal (f z)) ≤ _
  rw [hsup, lintegral_iSup (fun k => (hg k).ennreal_ofReal) hmon]
  apply iSup_le
  intro k
  rw [← ofReal_integral_eq_lintegral_ofReal (hgi k) (Eventually.of_forall (hg0 k))]
  apply ENNReal.ofReal_le_ofReal
  by_cases hm : 0 < ∫ z, g k z
  · exact positive_truncation_mass_bound hd M hMm hMi hM B hB hact _ (hg k) (hg0 k) (hgi k)
      ⟨k,hgb k⟩ (hgc k) (hgcap k) hm
  · exact (le_of_not_gt hm).trans (by have := ballMassReal_pos (d+1); unfold detBoundConstant; positivity)

end RepulsiveChaos.ConvexProof
