module

public import VPFPChaos.Endgame.Integrand
public import VPFPChaos.Endgame.Comparison

/-! Time integration of the drift energy and a reusable Gronwall step. -/

@[expose] public section

namespace VPFPChaos.Endgame

open CoulombCutoff MeasureTheory Set Filter
open VPFPChaos.Hierarchy VPFPChaos.Stops VPFPChaos.Girsanov
open scoped NNReal ENNReal

variable {I : Interaction} {α Mα Λ Cρ Cℓ : ℝ} {T : ℝ≥0} {c : StopConsts}

private theorem bounded_fubini_time {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : Ω → ℝ → ℝ) (hF : Measurable (Function.uncurry F)) {M : ℝ}
    (hbound : ∀ p u, ‖F p u‖ ≤ M) (t : ℝ≥0) :
    (∫ p, (∫ u in (0 : ℝ)..(t : ℝ), F p u) ∂P) = ∫ u in (0 : ℝ)..(t : ℝ), ∫ p, F p u ∂P := by
  let μ := volume.restrict (Ioc (0 : ℝ) (t : ℝ))
  letI : IsFiniteMeasure μ := ⟨by
    change volume.restrict _ univ < ⊤
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have hfin : Integrable (Function.uncurry F) (P.prod μ) :=
    Integrable.of_bound hF.aestronglyMeasurable M (Filter.Eventually.of_forall fun p => hbound p.1 p.2)
  calc
    _ = ∫ p, ∫ u, F p u ∂μ ∂P := integral_congr_ae
      (Filter.Eventually.of_forall fun p => intervalIntegral.integral_of_le t.2)
    _ = ∫ u, ∫ p, F p u ∂P ∂μ := integral_integral_swap hfin
    _ = _ := (intervalIntegral.integral_of_le t.2).symm

private theorem bounded_time_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : Ω → ℝ → ℝ) (hF : Measurable (Function.uncurry F)) {M : ℝ}
    (hbound : ∀ p u, ‖F p u‖ ≤ M) (t : ℝ≥0) :
    IntervalIntegrable (fun u => ∫ p, F p u ∂P) volume 0 t := by
  have hG : Measurable (Function.uncurry fun u p => F p u) := hF.comp measurable_swap
  have hm : Measurable (fun u : ℝ => ∫ p, F p u ∂P) :=
    (hG.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  letI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (t : ℝ))) := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le t.2).2
  refine Integrable.of_bound hm.aestronglyMeasurable M (Filter.Eventually.of_forall fun u => ?_)
  refine (norm_integral_le_integral_norm _).trans ?_
  exact (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (integrable_const _) (Filter.Eventually.of_forall fun p => hbound p u)).trans_eq (by simp)

namespace CompSetting

variable (S : CompSetting I α Mα Λ T c Cρ Cℓ)

private theorem driftTime_meas (hδ : S.DeltaGood) :
    Measurable (Function.uncurry fun (p : Sp S.N) (u : ℝ) => ∑ i, ‖S.delta u.toNNReal p i‖^2) := by
  have hp : Measurable (fun q : Sp S.N × ℝ => (q.2.toNNReal,q.1)) :=
    (continuous_real_toNNReal.measurable.comp measurable_snd).prodMk measurable_fst
  have hh := (S.driftSum_measurable hδ).comp hp
  exact hh

private theorem sum_sq_bound {N : ℕ} (f : Fin N → ℝ) (B : ℝ)
    (h0 : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ B) : ‖∑ i, f i ^ 2‖ ≤ (N : ℝ)*B^2 := by
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  calc
    _ ≤ ∑ _i : Fin N, B^2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (h0 i) (h i) 2
    _ = _ := by simp [nsmul_eq_mul]

private theorem driftTime_bound (hδ : S.DeltaGood) :
    ∃ B : ℝ, ∀ (p : Sp S.N) (u : ℝ), ‖∑ i, ‖S.delta u.toNNReal p i‖^2‖ ≤ B := by
  obtain ⟨B,hB⟩ := hδ.2.2.1
  refine ⟨(S.N : ℝ)*B^2,fun p u => ?_⟩
  exact sum_sq_bound (fun i => ‖S.delta u.toNNReal p i‖) B (fun i => norm_nonneg _) (hB u.toNNReal p)

theorem calA_eq_integral_drift2 (hδ : S.DeltaGood) (t : ℝ≥0) :
    S.calA t = ∫ u in (0 : ℝ)..(t : ℝ), (2*I.σ) * S.drift2 u.toNNReal := by
  have hm := S.driftTime_meas hδ
  obtain ⟨M,hM⟩ := S.driftTime_bound hδ
  have h := bounded_fubini_time (P := S.P) (fun p u => ∑ i, ‖S.delta u.toNNReal p i‖^2) hm hM t
  unfold calA driftEnergy
  rw [intervalIntegral.integral_const_mul]
  exact congrArg (fun x : ℝ => (2*I.σ)*x) h

theorem intervalIntegrable_drift2 (hδ : S.DeltaGood) :
    IntervalIntegrable (fun u : ℝ => S.drift2 u.toNNReal) volume 0 T := by
  have hm := S.driftTime_meas hδ
  obtain ⟨M,hM⟩ := S.driftTime_bound hδ
  exact bounded_time_integrable (P := S.P) (fun p u => ∑ i, ‖S.delta u.toNNReal p i‖^2) hm hM T

/-- Gronwall applied with an integrable source. The source can be bounded
only after time integration, as in the occupation estimate. -/
theorem calA_source_gronwall (hδ : S.DeltaGood) {C R : ℝ} (hC : 0 ≤ C)
    (r : ℝ → ℝ) (hr : IntervalIntegrable r volume 0 T) (hr0 : ∀ u ∈ Icc (0 : ℝ) T, 0 ≤ r u)
    (hR : ∫ u in (0 : ℝ)..(T : ℝ), r u ≤ R)
    (h : ∀ u ∈ Icc (0 : ℝ) T, S.drift2 u.toNNReal ≤ C * (S.calA u.toNNReal + r u)) :
    S.calA T ≤ ((2*I.σ)*C) * R * Real.exp (((2*I.σ)*C) * T) := by
  have hσ : 0 ≤ 2*I.σ := by linarith [I.σ_pos]
  let a (u : ℝ) := (2*I.σ) * S.drift2 u.toNNReal
  let U (u : ℝ) := S.calA u.toNNReal
  have he := gronwall_source (T := (T : ℝ)) T.2 (u := U) (a := a) (r := r)
    (mul_nonneg hσ hC) (fun u hu => by
      change S.calA u.toNNReal = _
      rw [S.calA_eq_integral_drift2 hδ u.toNNReal, Real.coe_toNNReal _ hu.1])
    ((S.intervalIntegrable_drift2 hδ).const_mul _) hr hr0 (fun u _ => S.calA_nonnegative _)
    hR (fun u hu => by
      change (2*I.σ)*S.drift2 u.toNNReal ≤ _
      have hh := mul_le_mul_of_nonneg_left (h u hu) hσ
      simpa only [U, mul_assoc] using hh)
  simpa [U] using he

end CompSetting

/-- The comparison energy bound from the coarse E3 costs. -/
theorem calA_bound (I : Interaction) (α Mα Λ : ℝ) (T : ℝ≥0) (c : StopConsts) (Cρ Cℓ : ℝ) :
    ∃ (C : ℝ) (N0 : ℕ), ∀ S : CompSetting I α Mα Λ T c Cρ Cℓ, N0 ≤ S.N →
    S.calA T ≤ C * (S.N : ℝ) ^ (17 / 25 : ℝ) := by
  obtain ⟨C,N,hC⟩ := integrand_bound I α Mα Λ T c Cρ Cℓ
  let B := (2*I.σ) * (4 * max C 0)
  have hσ : 0 ≤ 2*I.σ := by linarith [I.σ_pos]
  refine ⟨B * Real.exp (B*T),N,fun S hN => ?_⟩
  have hδ : S.DeltaGood := delta_good S
  have he : S.CompEqOriginal := comp_eq_original S
  have hEt : S.CompEntropyTime := fun t ht => comp_entropy_time S t ht
  have hn : 1 ≤ S.N := by have := S.hN; omega
  have hn0 : 0 < (S.N : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  let Q : ℝ := (S.N : ℝ) ^ (17 / 25 : ℝ)
  have hQ : 0 ≤ Q := Real.rpow_nonneg hn0.le _
  obtain ⟨ha,hb,hc,hd,he',_⟩ := exponents S.N hn
  have hi (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) :
      S.drift2 u.toNNReal ≤ 4 * max C 0 * (S.calA u.toNNReal + Q) := by
    have hut : u.toNNReal ≤ T := NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ hu.1]; exact hu.2)
    refine (hC S hδ he hEt hN u.toNNReal hut).trans ?_
    have hpos := S.calA_nonnegative u.toNNReal
    have hdpos : 0 < Dd S.N := Real.rpow_pos_of_pos hn0 _
    have hbpos : 0 < bR S.N := Real.rpow_pos_of_pos hn0 _
    have hsum : 0 ≤ S.calA u.toNNReal + (Dd S.N)⁻¹ + (S.N : ℝ)^2 * bR S.N ^ (d0 - 1) +
        bR S.N ^ (d0 - 4) + (S.N : ℝ) ^ (1 + 1 / 256 : ℝ) * Dd S.N ^ (2 * (d0 - 2)) := by
      exact add_nonneg (add_nonneg (add_nonneg (add_nonneg hpos (inv_nonneg.mpr hdpos.le))
        (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hbpos.le _))) (Real.rpow_nonneg hbpos.le _))
        (mul_nonneg (Real.rpow_nonneg hn0.le _) (Real.rpow_nonneg hdpos.le _))
    apply (mul_le_mul_of_nonneg_right (le_max_left C 0) hsum).trans
    rw [mul_comm (4:ℝ), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
    linarith [hc.trans he', hd.trans he']
  have hR : (∫ _u in (0 : ℝ)..(T : ℝ), Q) ≤ Q := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    simpa using mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr S.hT1) hQ
  have hG := S.calA_source_gronwall hδ (mul_nonneg (by norm_num : 0 ≤ (4:ℝ)) (le_max_right C 0))
    (fun _ => Q) intervalIntegrable_const (fun _ _ => hQ) hR hi
  change S.calA T ≤ B * Real.exp (B*T) * Q
  simpa only [B, mul_right_comm] using hG

end VPFPChaos.Endgame
