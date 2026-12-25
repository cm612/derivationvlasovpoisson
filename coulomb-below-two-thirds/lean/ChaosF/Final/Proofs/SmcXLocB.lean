module

public import ChaosF.Final.Proofs.SmcXLocA

@[expose] public section

namespace ChaosF.Proofs.SmcX

open MeasureTheory Set Filter Metric
open scoped ENNReal

section Avg2

theorem smx_M_sh_eq (K : Pos → Pos) (f : ℝ → Phase → ℝ) (t : ℝ) {N : ℕ} (hN : 0 < N)
    {A : Set Pos} (hA : MeasurableSet A) (y : Pos) :
    smx_M K f t hN (smx_sh y A) = ∫⁻ x, A.indicator (fun _ => (1 : ℝ≥0∞)) (x + y) ∂(smx_M K f t hN) := by
  rw [← lintegral_indicator_one (smx_sh_meas y hA)]
  rfl

theorem smx_M_sh_meas (K : Pos → Pos) (f : ℝ → Phase → ℝ) (t : ℝ) {N : ℕ} (hN : 0 < N)
    [IsFiniteMeasure (smx_M K f t hN)] {A : Set Pos} (hA : MeasurableSet A) :
    Measurable (fun y : Pos => smx_M K f t hN (smx_sh y A)) := by
  have h : (fun y : Pos => smx_M K f t hN (smx_sh y A)) =
      fun y => ∫⁻ x, (fun p : Pos × Pos => A.indicator (fun _ => (1 : ℝ≥0∞)) (p.2 + p.1)) (y, x)
        ∂(smx_M K f t hN) := by
    funext y
    exact smx_M_sh_eq K f t hN hA y
  rw [h]
  exact Measurable.lintegral_prod_right'
    (f := fun p : Pos × Pos => A.indicator (fun _ => (1 : ℝ≥0∞)) (p.2 + p.1))
    ((measurable_const.indicator hA).comp (measurable_snd.add measurable_fst))

/-- Tonelli: integrating the shifted first-marginal masses over the ball gives the ball-average of the marginal. -/
theorem smx_int_ball (K : Pos → Pos) (f : ℝ → Phase → ℝ) (t : ℝ) {N : ℕ} (hN : 0 < N)
    [IsFiniteMeasure (smx_M K f t hN)] {A : Set Pos} (hA : MeasurableSet A) (r : ℝ) :
    ∫⁻ y in closedBall (0 : Pos) r, smx_M K f t hN (smx_sh y A) =
      ∫⁻ a in A, smx_M K f t hN (closedBall a r) := by
  set M := smx_M K f t hN with hMdef
  haveI : IsFiniteMeasure M := inferInstance
  have hB : MeasurableSet (closedBall (0 : Pos) r) := measurableSet_closedBall
  set Kl : Pos → Pos → ℝ≥0∞ := fun x y =>
    (closedBall (0 : Pos) r).indicator (fun y => A.indicator (fun _ => (1 : ℝ≥0∞)) (x + y)) y with hKl
  have hKm : Measurable (fun p : Pos × Pos => Kl p.1 p.2) := by
    have hG : Measurable (fun q : Pos × Pos => A.indicator (fun _ => (1 : ℝ≥0∞)) (q.1 + q.2)) :=
      (measurable_const.indicator hA).comp (measurable_fst.add measurable_snd)
    have h : (fun p : Pos × Pos => Kl p.1 p.2) = fun p =>
        ({q : Pos × Pos | q.2 ∈ closedBall (0 : Pos) r}).indicator
          (fun q => A.indicator (fun _ => (1 : ℝ≥0∞)) (q.1 + q.2)) p := by
      funext p
      simp only [hKl]
      by_cases hp : p.2 ∈ closedBall (0 : Pos) r
      · rw [Set.indicator_of_mem hp,
          Set.indicator_of_mem (show p ∈ {q : Pos × Pos | q.2 ∈ closedBall (0 : Pos) r} from hp)]
      · rw [Set.indicator_of_notMem hp,
          Set.indicator_of_notMem (show p ∉ {q : Pos × Pos | q.2 ∈ closedBall (0 : Pos) r} from hp)]
    rw [h]
    exact hG.indicator (hB.preimage measurable_snd)
  have step1 : ∀ y, (closedBall (0 : Pos) r).indicator (fun y => M (smx_sh y A)) y = ∫⁻ x, Kl x y ∂M := by
    intro y
    by_cases hy : y ∈ closedBall (0 : Pos) r
    · simp only [hKl, Set.indicator_of_mem hy]
      exact smx_M_sh_eq K f t hN hA y
    · simp [hKl, Set.indicator_of_notMem hy]
  have hL : ∫⁻ y in closedBall (0 : Pos) r, M (smx_sh y A) = ∫⁻ y, ∫⁻ x, Kl x y ∂M := by
    rw [← lintegral_indicator hB]
    exact lintegral_congr step1
  rw [hL, ← lintegral_lintegral_swap hKm.aemeasurable]
  have inner : ∀ x : Pos, ∫⁻ y, Kl x y =
      ∫⁻ a, A.indicator (fun _ => (1 : ℝ≥0∞)) a * (closedBall (0 : Pos) r).indicator (fun _ => (1 : ℝ≥0∞)) (a - x) := by
    intro x
    have hpt : ∀ y, Kl x y = (fun a => A.indicator (fun _ => (1 : ℝ≥0∞)) a *
        (closedBall (0 : Pos) r).indicator (fun _ => (1 : ℝ≥0∞)) (a - x)) (x + y) := by
      intro y
      have e : x + y - x = y := add_sub_cancel_left x y
      by_cases hy : y ∈ closedBall (0 : Pos) r
      · simp [hKl, Set.indicator_of_mem hy, e]
      · simp [hKl, Set.indicator_of_notMem hy, e, hy]
    rw [lintegral_congr hpt]
    exact lintegral_add_left_eq_self (fun a => A.indicator (fun _ => (1 : ℝ≥0∞)) a *
      (closedBall (0 : Pos) r).indicator (fun _ => (1 : ℝ≥0∞)) (a - x)) x
  rw [lintegral_congr inner]
  have hF : Measurable (fun p : Pos × Pos => A.indicator (fun _ => (1 : ℝ≥0∞)) p.2 *
      (closedBall (0 : Pos) r).indicator (fun _ => (1 : ℝ≥0∞)) (p.2 - p.1)) := by
    refine Measurable.mul ((measurable_const.indicator hA).comp measurable_snd) ?_
    exact (measurable_const.indicator hB).comp (measurable_snd.sub measurable_fst)
  rw [lintegral_lintegral_swap hF.aemeasurable]
  have inner2 : ∀ a : Pos, ∫⁻ x, A.indicator (fun _ => (1 : ℝ≥0∞)) a *
      (closedBall (0 : Pos) r).indicator (fun _ => (1 : ℝ≥0∞)) (a - x) ∂M = A.indicator (fun a => M (closedBall a r)) a := by
    intro a
    have hpt : ∀ x, (closedBall (0 : Pos) r).indicator (fun _ => (1 : ℝ≥0∞)) (a - x) =
        (closedBall a r).indicator (fun _ => (1 : ℝ≥0∞)) x := by
      intro x
      have hmem : (a - x) ∈ closedBall (0 : Pos) r ↔ x ∈ closedBall a r := by
        rw [mem_closedBall_zero_iff, mem_closedBall, dist_eq_norm, norm_sub_rev]
      by_cases h : x ∈ closedBall a r
      · simp [Set.indicator_of_mem h, hmem.mpr h]
      · have h' : (a - x) ∉ closedBall (0 : Pos) r := fun hh => h (hmem.mp hh)
        simp [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
    simp_rw [hpt]
    rw [lintegral_const_mul' _ _ (by by_cases h : a ∈ A <;> simp [h]),
      lintegral_indicator_const measurableSet_closedBall, one_mul]
    by_cases h : a ∈ A <;> simp [h]
  rw [lintegral_congr inner2, ← lintegral_indicator hA]

end Avg2

section Final

/-- Cancellation of a finite nonzero factor in `ℝ≥0∞`. -/
theorem smx_cancel {a b c : ℝ≥0∞} (ha0 : a ≠ 0) (ha : a ≠ ⊤) (h : a * b ≤ a * c) : b ≤ c := by
  have h' := mul_le_mul_of_nonneg_left h (show (0 : ℝ≥0∞) ≤ a⁻¹ from zero_le)
  rwa [← mul_assoc, ENNReal.inv_mul_cancel ha0 ha, one_mul, ← mul_assoc, ENNReal.inv_mul_cancel ha0 ha,
    one_mul] at h'

theorem smx_symm_int (K : Pos → Pos) (f : ℝ → Phase → ℝ) (t : ℝ) {N : ℕ} (hN : 0 < N)
    [IsFiniteMeasure (smx_M K f t hN)] {A : Set Pos} (r : ℝ) :
    ∫⁻ y in closedBall (0 : Pos) r, smx_M K f t hN (smx_sh (-y) A) =
      ∫⁻ y in closedBall (0 : Pos) r, smx_M K f t hN (smx_sh y A) := by
  rw [← lintegral_indicator measurableSet_closedBall, ← lintegral_indicator measurableSet_closedBall]
  have hsym : ∀ y : Pos, (closedBall (0 : Pos) r).indicator (fun y => smx_M K f t hN (smx_sh (-y) A)) y =
      (closedBall (0 : Pos) r).indicator (fun y => smx_M K f t hN (smx_sh y A)) (-y) := by
    intro y
    by_cases h : y ∈ closedBall (0 : Pos) r
    · have h' : -y ∈ closedBall (0 : Pos) r := by simpa [mem_closedBall_zero_iff] using h
      rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
    · have h' : -y ∉ closedBall (0 : Pos) r := by simpa [mem_closedBall_zero_iff] using h
      rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
  rw [lintegral_congr hsym]
  exact lintegral_neg_eq_self _

/-- The averaged inequality: `vol(B) M(A) <= e^{C/2} ∫_A M(B(a, r)) da` for `|y| <= r`, `N r^2 = 1`. -/
theorem smx_avg (β : ℝ) {K : Pos → Pos} {CK ε : ℝ} (hK : smx_Force ε CK K) {T pad C₀ c₀ C : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C₀ c₀ f)
    (hH : ∀ (z : Phase) (y : Pos),
      |Real.log (f 0 (z.1 + y, z.2)) + Real.log (f 0 (z.1 - y, z.2)) - 2 * Real.log (f 0 z)| ≤ C * ‖y‖ ^ 2)
    (hC : 0 ≤ C) {N : ℕ} (hN : 0 < N) (t : ℝ) [IsFiniteMeasure (smx_M K f t hN)]
    {A : Set Pos} (hA : MeasurableSet A) (r : ℝ) (hr : 0 ≤ r) (hNr : (N : ℝ) * r ^ 2 = 1) :
    volume (closedBall (0 : Pos) r) * smx_M K f t hN A ≤
      ENNReal.ofReal (Real.exp (C / 2)) * ∫⁻ a in A, smx_M K f t hN (closedBall a r) := by
  have hy : ∀ y ∈ closedBall (0 : Pos) r,
      2 * smx_M K f t hN A ≤
        ENNReal.ofReal (Real.exp (C / 2)) *
          (smx_M K f t hN (smx_sh (-y) A) + smx_M K f t hN (smx_sh y A)) := by
    intro y hy
    have hyn : ‖y‖ ≤ r := by simpa using hy
    have hsq : ‖y‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hyn 2
    have hNy : (N : ℝ) * ‖y‖ ^ 2 ≤ 1 := by
      rw [← hNr]
      exact mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg N)
    have hk : C * N * ‖y‖ ^ 2 / 2 ≤ C / 2 := by
      have e : C * N * ‖y‖ ^ 2 = C * ((N : ℝ) * ‖y‖ ^ 2) := by ring
      rw [e]
      nlinarith [hNy, hC]
    have hexp : ENNReal.ofReal (Real.exp (C * N * ‖y‖ ^ 2 / 2)) ≤ ENNReal.ofReal (Real.exp (C / 2)) :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hk)
    have hc := smx_cyl_ineq β hK hf (smx_dens_of hK hf (show 1 ≤ N by omega)) hH hN t hA y
    rw [← smx_M_apply K f t hN hA, ← smx_M_apply K f t hN (smx_sh_meas (-y) hA),
      ← smx_M_apply K f t hN (smx_sh_meas y hA)] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right hexp zero_le)
  have hint : ∫⁻ y in closedBall (0 : Pos) r, 2 * smx_M K f t hN A ≤
      ∫⁻ y in closedBall (0 : Pos) r, ENNReal.ofReal (Real.exp (C / 2)) *
        (smx_M K f t hN (smx_sh (-y) A) + smx_M K f t hN (smx_sh y A)) :=
    setLIntegral_mono' measurableSet_closedBall hy
  have hm1 : Measurable (fun y : Pos => smx_M K f t hN (smx_sh (-y) A)) :=
    (smx_M_sh_meas K f t hN hA).comp measurable_neg
  have hm2 : Measurable (fun y : Pos => smx_M K f t hN (smx_sh y A)) :=
    smx_M_sh_meas K f t hN hA
  rw [setLIntegral_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left hm1 (fun y : Pos => smx_M K f t hN (smx_sh y A)),
    smx_symm_int K f t hN r, smx_int_ball K f t hN hA r, ← two_mul] at hint
  have h2 : (2 : ℝ≥0∞) * (volume (closedBall (0 : Pos) r) * smx_M K f t hN A) ≤
      2 * (ENNReal.ofReal (Real.exp (C / 2)) * ∫⁻ a in A, smx_M K f t hN (closedBall a r)) := by
    calc (2 : ℝ≥0∞) * (volume (closedBall (0 : Pos) r) * smx_M K f t hN A)
        = 2 * smx_M K f t hN A * volume (closedBall (0 : Pos) r) := by ring
      _ ≤ ENNReal.ofReal (Real.exp (C / 2)) * (2 * ∫⁻ a in A, smx_M K f t hN (closedBall a r)) := hint
      _ = 2 * (ENNReal.ofReal (Real.exp (C / 2)) * ∫⁻ a in A, smx_M K f t hN (closedBall a r)) := by ring
  exact smx_cancel two_ne_zero ENNReal.ofNat_ne_top h2

end Final

section Last

theorem smx_M_finite (β : ℝ) {K : Pos → Pos} {CK ε : ℝ} (hK : smx_Force ε CK K) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C₀ c₀ f) {N : ℕ} (hN : 0 < N) (t : ℝ) :
    IsFiniteMeasure (smx_M K f t hN) := by
  have hprob : IsProbabilityMeasure (General.particleLaw (N := N) K f t) :=
    (smx_dens_of hK hf (show 1 ≤ N by omega)).2.1 t
  have hu : smx_cyl hN (Set.univ : Set Pos) = Set.univ := by
    ext Z
    simp [smx_cyl]
  exact ⟨by rw [smx_M_apply K f t hN MeasurableSet.univ, hu]; exact measure_lt_top _ _⟩

/-- The first marginal is absolutely continuous (its cylinders over null sets are null). -/
theorem smx_M_ac (β : ℝ) {K : Pos → Pos} {CK ε : ℝ} (hK : smx_Force ε CK K) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C₀ c₀ f) {N : ℕ} (hN : 0 < N) (t : ℝ) :
    smx_M K f t hN ≪ volume := by
  intro s hs
  have hT : volume (toMeasurable volume s) = 0 := by
    rw [measure_toMeasurable]; exact hs
  refine measure_mono_null (subset_toMeasurable volume s) ?_
  rw [smx_M_apply K f t hN (measurableSet_toMeasurable _ _),
    smx_mu_eq (smx_dens_of hK hf (show 1 ≤ N by omega)) t]
  have hcyl : volume (smx_cyl hN (toMeasurable volume s)) = 0 := by
    have h0 : volume (toMeasurable volume s ×ˢ (Set.univ : Set Pos)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, hT, zero_mul]
    have he : smx_cyl hN (toMeasurable volume s) =
        (fun Z : Config N => Z ⟨0, hN⟩) ⁻¹' (toMeasurable volume s ×ˢ (Set.univ : Set Pos)) := by
      ext Z
      simp [smx_cyl]
    rw [he]
    exact Measure.pi_eval_preimage_null (fun _ : Fin N => (volume : Measure Phase)) h0
  exact withDensity_absolutelyContinuous _ _ hcyl

/-- **F5 (conditional on the Hessian bound `flx_HessStmt`)**: the local bound for the spatial density of `F_N(t)`. -/
theorem smx_F5_of (β T pad C₀ c₀ C₁ : ℝ) (hH : flx_HessStmt T pad C₀ c₀) :
    smx_F5Stmt β T pad C₀ c₀ C₁ := by
  obtain ⟨CH, hCH, hHf⟩ := hH
  have hκfin : volume (ball (0 : Pos) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hκ0 : volume (ball (0 : Pos) 1) ≠ 0 := (measure_ball_pos volume (0 : Pos) one_pos).ne'
  have hκ'pos : 0 < (volume (ball (0 : Pos) 1)).toReal := ENNReal.toReal_pos hκ0 hκfin
  refine ⟨Real.exp (CH / 2) / (volume (ball (0 : Pos) 1)).toReal, by positivity, ?_⟩
  intro f hf N hN K hK t _ht
  have hN0 : 0 < N := by omega
  haveI := smx_M_finite β hK hf hN0 t
  set κ' := (volume (ball (0 : Pos) 1)).toReal with hκ'
  set r : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ)) with hr
  have hr0 : 0 ≤ r := by positivity
  have hNr : (N : ℝ) * r ^ 2 = 1 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    exact mul_inv_cancel₀ (by exact_mod_cast hN0.ne')
  have hXr : (N : ℝ) ^ (3 / 2 : ℝ) * r ^ 3 = 1 := by
    rw [hr, ← Real.rpow_natCast ((N : ℝ) ^ (-(1 / 2 : ℝ))) 3, ← Real.rpow_mul (by positivity),
      ← Real.rpow_add (by exact_mod_cast hN0)]
    norm_num
  have hV : volume (closedBall (0 : Pos) r) = ENNReal.ofReal (r ^ 3) * volume (ball (0 : Pos) 1) := by
    rw [Measure.addHaar_closedBall volume (0 : Pos) hr0, finrank_euclideanSpace_fin]
  have hκeq : volume (ball (0 : Pos) 1) = ENNReal.ofReal κ' := (ENNReal.ofReal_toReal hκfin).symm
  have hXV : ENNReal.ofReal (Real.exp (CH / 2) / κ' * (N : ℝ) ^ (3 / 2 : ℝ)) * volume (closedBall (0 : Pos) r) =
      ENNReal.ofReal (Real.exp (CH / 2)) := by
    rw [hV, hκeq, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have e : Real.exp (CH / 2) / κ' * (N : ℝ) ^ (3 / 2 : ℝ) * r ^ 3 * κ' =
        Real.exp (CH / 2) * ((N : ℝ) ^ (3 / 2 : ℝ) * r ^ 3) := by
      field_simp
    rw [e, hXr, mul_one]
  have hE0 : ENNReal.ofReal (Real.exp (CH / 2)) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hEtop : ENNReal.ofReal (Real.exp (CH / 2)) ≠ ⊤ := ENNReal.ofReal_ne_top
  set ρ := (smx_M K f t hN0).rnDeriv volume with hρdef
  have hρM : ∀ A : Set Pos, MeasurableSet A → smx_M K f t hN0 A = ∫⁻ x in A, ρ x := by
    intro A hA
    rw [← withDensity_apply _ hA, Measure.withDensity_rnDeriv_eq _ _ (smx_M_ac β hK hf hN0 t)]
  have hρm : Measurable ρ := Measure.measurable_rnDeriv _ _
  have hgm : Measurable (fun a : Pos => smx_M K f t hN0 (closedBall a r)) := by
    have hset : (fun a : Pos => smx_M K f t hN0 (closedBall a r)) =
        fun a => smx_M K f t hN0 (Prod.mk a ⁻¹' {p : Pos × Pos | dist p.2 p.1 ≤ r}) := by
      funext a
      congr 1
    rw [hset]
    exact measurable_measure_prodMk_left (measurableSet_le (measurable_snd.dist measurable_fst) measurable_const)
  have hint : ∀ A : Set Pos, MeasurableSet A →
      ∫⁻ x in A, volume (closedBall (0 : Pos) r) * ρ x ≤
        ∫⁻ x in A, ENNReal.ofReal (Real.exp (CH / 2)) * smx_M K f t hN0 (closedBall x r) := by
    intro A hA
    rw [lintegral_const_mul (volume (closedBall (0 : Pos) r)) hρm,
      lintegral_const_mul' (ENNReal.ofReal (Real.exp (CH / 2)))
        (fun x => smx_M K f t hN0 (closedBall x r)) ENNReal.ofReal_ne_top, ← hρM A hA]
    exact smx_avg β hK hf (hHf f hf) hCH.le hN0 t hA r hr0 hNr
  have hae := ae_le_of_forall_setLIntegral_le_of_sigmaFinite (measurable_const.mul hρm)
    (fun A hA _ => hint A hA)
  filter_upwards [hae] with x hx
  have hx' : volume (closedBall (0 : Pos) r) * ρ x ≤
      ENNReal.ofReal (Real.exp (CH / 2)) * smx_M K f t hN0 (closedBall x r) := hx
  show ρ x ≤ ENNReal.ofReal (Real.exp (CH / 2) / κ' * (N : ℝ) ^ (3 / 2 : ℝ)) * ∫⁻ z in closedBall x r, ρ z
  rw [← hρM _ measurableSet_closedBall]
  have h3 : ENNReal.ofReal (Real.exp (CH / 2)) * ρ x ≤
      ENNReal.ofReal (Real.exp (CH / 2)) *
        (ENNReal.ofReal (Real.exp (CH / 2) / κ' * (N : ℝ) ^ (3 / 2 : ℝ)) * smx_M K f t hN0 (closedBall x r)) := by
    calc ENNReal.ofReal (Real.exp (CH / 2)) * ρ x
        = ENNReal.ofReal (Real.exp (CH / 2) / κ' * (N : ℝ) ^ (3 / 2 : ℝ)) * volume (closedBall (0 : Pos) r) * ρ x := by
          rw [hXV]
      _ = ENNReal.ofReal (Real.exp (CH / 2) / κ' * (N : ℝ) ^ (3 / 2 : ℝ)) * (volume (closedBall (0 : Pos) r) * ρ x) := by
          ring
      _ ≤ ENNReal.ofReal (Real.exp (CH / 2) / κ' * (N : ℝ) ^ (3 / 2 : ℝ)) *
            (ENNReal.ofReal (Real.exp (CH / 2)) * smx_M K f t hN0 (closedBall x r)) :=
          mul_le_mul_of_nonneg_left hx' zero_le
      _ = _ := by ring
  exact smx_cancel hE0 hEtop h3

end Last

/-- **F5** (`smx_F5Stmt`): the local bound for `rho_N(t,·)`. It is `smx_F5_of` applied to the Hessian bound `flx_hessian`
(sorry-free, standard axioms only). -/
theorem smx_F5_proof (β T pad C₀ c₀ C₁ : ℝ) : smx_F5Stmt β T pad C₀ c₀ C₁ :=
  smx_F5_of β T pad C₀ c₀ C₁ (flx_hessian T pad C₀ c₀)

end ChaosF.Proofs.SmcX
