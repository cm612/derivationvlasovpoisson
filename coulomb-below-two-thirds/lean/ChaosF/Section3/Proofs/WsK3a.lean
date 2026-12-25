module

public import ChaosF.Section3.Proofs.WsK2

/-! # Part F, `sel:signed`: excursion increments of `K` (prefix `ws_`)

The adaptation of `TransitionDerivative.lean` and `TransitionFrozen.lean` of the growing corollary of Part D. -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace ChaosF.Proofs

open ChaosF RepulsiveChaos StressChord StressRest MeasureTheory Set Filter Topology Classical

variable [ProfileFamily] {n : ℕ} {p : StressParams} {a : StressPaths n} {Cs : ℝ} {M M' : Fin n → ℝ → ws_Op}
  {Q : Fin n → ℝ → ℝ}

/-- The common time majorant: that of Part D plus the free derivative on the membership set `S`. -/
noncomputable def ws_D (p : StressParams) (a : StressPaths n) (Cs Cψ : ℝ) (Q : Fin n → ℝ → ℝ) (S : Set ℝ)
    (i l : Fin n) (t : ℝ) : ℝ :=
  growingTransitionDensity p a Cs Cψ i l t + S.indicator (fun t => stressMu (relR a t i l) * Q l t) t

theorem ws_muQ_nonneg (hK : ws_Ker p a Cs M M' Q) (S : Set ℝ) (i l : Fin n) (t : ℝ) :
    0 ≤ S.indicator (fun t => stressMu (relR a t i l) * Q l t) t :=
  indicator_nonneg (fun s _ => mul_nonneg (stressMu_pos_le_one _).1.le (hK.Q0 l s)) t

theorem ws_D_nonneg (ha : StressData p a) (hK : ws_Ker p a Cs M M' Q) {Cψ : ℝ} (hCψ : 0 ≤ Cψ) (S : Set ℝ)
    (i l : Fin n) (t : ℝ) : 0 ≤ ws_D p a Cs Cψ Q S i l t :=
  add_nonneg (growingTransitionDensity_nonneg a ha.valid hK.nonneg hCψ i l t) (ws_muQ_nonneg hK S i l t)

theorem ws_muQ1_integrable (ha : StressData p a) (hK : ws_Ker p a Cs M M' Q) {S : Set ℝ} (hS : MeasurableSet S)
    {i l : Fin n} (hil : i ≠ l) :
    IntegrableOn (S.indicator (fun t => stressMu (relR a t i l) * Q l t)) (Icc 0 p.T) := by
  refine Integrable.indicator ?_ hS
  exact (hK.Qint l).continuousOn_mul (StressRest.budget_pair_cont p a ha i l hil).2.1 isCompact_Icc

theorem ws_D_integrable (ha : StressData p a) (hK : ws_Ker p a Cs M M' Q) {Cψ : ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    {i l : Fin n} (hil : i ≠ l) : IntegrableOn (ws_D p a Cs Cψ Q S i l) (Icc 0 p.T) :=
  (growingTransitionDensity_integrable a ha Cs Cψ hil).add (ws_muQ1_integrable ha hK hS hil)

theorem ws_D_integral (ha : StressData p a) (hK : ws_Ker p a Cs M M' Q) {Cψ : ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    {i l : Fin n} (hil : i ≠ l) :
    p.lam * (∫ t in Icc 0 p.T, ws_D p a Cs Cψ Q S i l t) =
      p.lam * (∫ t in Icc 0 p.T, growingTransitionDensity p a Cs Cψ i l t) +
        ∫ t in Icc 0 p.T, S.indicator (fun t => p.lam * stressMu (relR a t i l) * Q l t) t := by
  have e : (fun t => S.indicator (fun t => p.lam * stressMu (relR a t i l) * Q l t) t) =
      fun t => p.lam * S.indicator (fun t => stressMu (relR a t i l) * Q l t) t := by
    funext t
    by_cases h : t ∈ S
    · rw [indicator_of_mem h, indicator_of_mem h, mul_assoc]
    · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
  unfold ws_D
  rw [e, integral_add (growingTransitionDensity_integrable a ha Cs Cψ hil) (ws_muQ1_integrable ha hK hS hil),
    integral_const_mul, mul_add]

theorem ws_Qint_nonneg (ha : StressData p a) (hK : ws_Ker p a Cs M M' Q) (m : ℝ → Finset (Fin n)) :
    0 ≤ ws_Qint p a m Q := by
  have hlam : 0 ≤ p.lam := (ha.valid.2.2.2.2.2.2.2.1).le
  unfold ws_Qint
  exact integral_nonneg (fun t => Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun l _ =>
    mul_nonneg (mul_nonneg hlam (stressMu_pos_le_one _).1.le) (hK.Q0 l t))))

/-- On the shallow band. -/
theorem ws_shallow_variation (ha : StressData p a) (hK : ws_Ker p a Cs M M' Q) {Cψ : ℝ}
    (hCψ : ∀ w : Pos, ‖fderiv ℝ stressPsi w‖ ≤ Cψ) {i j : Fin n} (hij : i ≠ j) {ρ : ℝ} (hρ : ρ ∈ Icc (1/2:ℝ) 1)
    {e : ℝ × ℝ} (he : CompleteExcursion (fun t => relR a t i j) p.T ρ e)
    (hn : ¬DeepExcursion (fun t => relR a t i j) p.T ρ e) {S : Set ℝ} (hS : Ioo e.1 e.2 ⊆ S) :
    |ws_K a M i j e.2 - ws_K a M i j e.1| ≤ ∫ t in Ioo e.1 e.2, ws_D p a Cs Cψ Q S i j t := by
  have hT := ha.valid.2.2.1
  have hsub : Ioo e.1 e.2 ⊆ Icc 0 p.T := Ioo_subset_Icc_self.trans (Icc_subset_Icc he.1 he.2.2.1)
  have hCs := hK.nonneg
  have hCψ0 : 0 ≤ Cψ := (norm_nonneg _).trans (hCψ 0)
  have hlam : 0 < p.lam := ha.valid.2.2.2.2.2.2.2.1
  have hσ := ha.valid.2.2.2.2.2.2.1
  have hσ0 := ha.valid.2.2.2.2.2.1
  have hCg1 : (1:ℝ) ≤ ProfileFamily.Cg := ProfileFamily.one_le
  have hCg : (0:ℝ) < ProfileFamily.Cg := zero_lt_one.trans_le hCg1
  have hD : IntegrableOn (ws_D p a Cs Cψ Q univ i j) (Ioo e.1 e.2) :=
    (ws_D_integrable ha hK MeasurableSet.univ hij).mono_set hsub
  have hDS : ∀ t ∈ Ioo e.1 e.2, ws_D p a Cs Cψ Q S i j t = ws_D p a Cs Cψ Q univ i j t := by
    intro t ht
    unfold ws_D
    rw [indicator_of_mem (hS ht), indicator_of_mem (mem_univ t)]
  rw [setIntegral_congr_fun measurableSet_Ioo hDS]
  have hd : ∀ᵐ t, t ∈ Ioo 0 p.T → HasDerivAt (ws_K a M i j) (deriv (ws_K a M i j) t) t := by
    filter_upwards [ws_K_deriv ha hK hCψ hij] with t ht hmem
    exact (ht hmem).1.hasDerivAt
  obtain ⟨_, hftc⟩ := ac_ftc_subinterval hT (ws_K_ac ha hK hij) hd
  rw [hftc _ _ he.1 he.2.1.le he.2.2.1, integral_Icc_eq_integral_Ioo, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hD ?_
  have hne : ∀ᵐ t : ℝ, t ≠ p.T := by simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo, ae_restrict_of_ae (ws_K_deriv ha hK hCψ hij)]
    with t ht hder
  have htI : t ∈ Ioo 0 p.T := ⟨lt_of_le_of_lt he.1 ht.1, lt_of_lt_of_le ht.2 he.2.2.1⟩
  have hr : relR a t i j ∈ Icc (1/4:ℝ) 1 := shallow_band hρ he hn ht
  have hr0 : 0 < relR a t i j := by linarith [hr.1]
  have hF : p.lam/(4*ProfileFamily.Cg) ≤ dimForce p (relR a t i j) := by
    have h1 := env_le_dimForce hσ0 hσ hlam.le hr0
    have hpw : relR a t i j ≤ relR a t i j ^ (1-p.sigma) := by
      conv_lhs => rw [← Real.rpow_one (relR a t i j)]
      exact Real.rpow_le_rpow_of_exponent_ge hr0 hr.2 (by linarith)
    have hq : (1:ℝ) ≤ relR a t i j ^ (-2:ℝ) := by
      rw [Real.rpow_neg hr0.le]
      exact (one_le_inv₀ (by positivity)).2 (Real.rpow_le_one hr0.le hr.2 (by norm_num))
    have hmin : (1/4:ℝ) ≤ min (relR a t i j ^ (1-p.sigma)) (relR a t i j ^ (-2:ℝ)) :=
      le_min (hr.1.trans hpw) (by linarith)
    refine le_trans ?_ h1
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hmin hlam.le
    have e : ProfileFamily.Cg⁻¹ * (p.lam * min (relR a t i j ^ (1-p.sigma)) (relR a t i j ^ (-2:ℝ))) *
        (4*ProfileFamily.Cg) = 4 * (p.lam * min (relR a t i j ^ (1-p.sigma)) (relR a t i j ^ (-2:ℝ))) := by
      field_simp
    rw [e]; linarith
  have hinv : (relR a t i j)⁻¹ ≤ 4 := by
    rw [inv_eq_one_div, div_le_iff₀ hr0]
    linarith [hr.1]
  have hF' : 8 ≤ 32 * ProfileFamily.Cg * dimForce p (relR a t i j) / p.lam := by
    rw [le_div_iff₀ hlam]
    have := mul_le_mul_of_nonneg_left hF (show 0 ≤ 32*ProfileFamily.Cg by positivity)
    have e : 32*ProfileFamily.Cg*(p.lam/(4*ProfileFamily.Cg)) = 8*p.lam := by field_simp; ring
    linarith
  have hψ := stressPsi_facts.2.1 (relV a t i j)
  have hR : 2*Cs*(stressPsi (relV a t i j) * ((relR a t i j)⁻¹*‖perpV a t i j‖)) ≤
      (32*ProfileFamily.Cg*Cs/p.lam)*(dimForce p (relR a t i j)*stressPsi (relV a t i j)*‖perpV a t i j‖) := by
    have hh : 2*(relR a t i j)⁻¹ ≤ 32*ProfileFamily.Cg*dimForce p (relR a t i j)/p.lam :=
      (by linarith : 2*(relR a t i j)⁻¹ ≤ 8).trans hF'
    calc
      _ = (2*(relR a t i j)⁻¹)*(Cs*stressPsi (relV a t i j)*‖perpV a t i j‖) := by ring
      _ ≤ (32*ProfileFamily.Cg*dimForce p (relR a t i j)/p.lam)*(Cs*stressPsi (relV a t i j)*‖perpV a t i j‖) :=
        mul_le_mul_of_nonneg_right hh (mul_nonneg (mul_nonneg hCs hψ.1) (norm_nonneg _))
      _ = _ := by ring
  have h0 : 0 ≤ Cs/(1+p.T) := div_nonneg hCs (by linarith)
  rw [Real.norm_eq_abs]
  refine (hder htI).2.trans ?_
  unfold ws_D growingTransitionDensity
  rw [indicator_of_mem (mem_univ t), stressMu_eq_one_of_le hr.2, one_mul, one_mul]
  linarith

/-- The frozen direction along the whole excursion. -/
theorem ws_frozen_time (ha : StressData p a) (hK : ws_Ker p a Cs M M' Q) {Cψ : ℝ}
    (hCψ : ∀ w : Pos, ‖fderiv ℝ stressPsi w‖ ≤ Cψ) {i j : Fin n} (hij : i ≠ j) (z : Pos) (hz : ‖z‖ = 1)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ p.T) (hr : ∀ t ∈ Ioo x y, relR a t i j ≤ 1)
    {S : Set ℝ} (hS : Ioo x y ⊆ S) :
    |ws_frozen a M i j z y - ws_frozen a M i j z x| ≤ ∫ t in Ioo x y, ws_D p a Cs Cψ Q S i j t := by
  have hT := ha.valid.2.2.1
  have hlam := ha.valid.2.2.2.2.2.2.2.1
  have hCs := hK.nonneg
  have hCψ0 : 0 ≤ Cψ := (norm_nonneg _).trans (hCψ 0)
  have hsub : Ioo x y ⊆ Icc 0 p.T := Ioo_subset_Icc_self.trans (Icc_subset_Icc hx hy)
  have hD : IntegrableOn (ws_D p a Cs Cψ Q univ i j) (Ioo x y) :=
    (ws_D_integrable ha hK MeasurableSet.univ hij).mono_set hsub
  have hDS : ∀ t ∈ Ioo x y, ws_D p a Cs Cψ Q S i j t = ws_D p a Cs Cψ Q univ i j t := by
    intro t ht
    unfold ws_D
    rw [indicator_of_mem (hS ht), indicator_of_mem (mem_univ t)]
  rw [setIntegral_congr_fun measurableSet_Ioo hDS]
  have hd : ∀ᵐ t, t ∈ Ioo 0 p.T → HasDerivAt (ws_frozen a M i j z) (deriv (ws_frozen a M i j z) t) t := by
    filter_upwards [ws_frozen_deriv ha hK hCψ i j] with t ht hmem
    exact (ht hmem z hz).1.hasDerivAt
  obtain ⟨_, hftc⟩ := ac_ftc_subinterval hT (ws_frozen_ac ha hK i j z) hd
  rw [hftc x y hx hxy hy, integral_Icc_eq_integral_Ioo, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hD ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo, ae_restrict_of_ae (ws_frozen_deriv ha hK hCψ i j)]
    with t ht hder
  have htI : t ∈ Ioo 0 p.T := ⟨lt_of_le_of_lt hx ht.1, lt_of_lt_of_le ht.2 hy⟩
  rw [Real.norm_eq_abs]
  refine (hder htI z hz).2.trans ?_
  unfold ws_D growingTransitionDensity
  rw [indicator_of_mem (mem_univ t), stressMu_eq_one_of_le (hr t ht), one_mul, one_mul]
  have hF := dimForce_nonneg hlam.le (norm_nonneg (relX a t i j))
  have hψ := (stressPsi_facts.2.1 (relV a t i j)).1
  have hCg0 : (0:ℝ) ≤ ProfileFamily.Cg := zero_le_one.trans ProfileFamily.one_le
  have h0 : 0 ≤ Cs/(1+p.T) := div_nonneg hCs (by linarith)
  have h1 : 0 ≤ (32*ProfileFamily.Cg*Cs/p.lam)*(dimForce p (relR a t i j)*stressPsi (relV a t i j)*‖perpV a t i j‖) :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCg0) hCs) hlam.le)
      (mul_nonneg (mul_nonneg hF hψ) (norm_nonneg _))
  linarith

/-- The deep retained estimate. -/
theorem ws_deep_variation (ha : StressData p a) (hK : ws_Ker p a Cs M M' Q) {Cψ : ℝ}
    (hCψ : ∀ w : Pos, ‖fderiv ℝ stressPsi w‖ ≤ Cψ) {i j : Fin n} (hij : i ≠ j) {ρ : ℝ} (hρ : ρ ≤ 1)
    {e : ℝ × ℝ} (he : CompleteExcursion (fun t => relR a t i j) p.T ρ e) {S : Set ℝ} (hS : Ioo e.1 e.2 ⊆ S) :
    |ws_K a M i j e.2 - ws_K a M i j e.1| ≤
      (∫ t in Ioo e.1 e.2, ws_D p a Cs Cψ Q S i j t) + 4*Cs*excursionDirection a 1 i j e := by
  have h1 : e.1 ∈ Icc 0 p.T := ⟨he.1, he.2.1.le.trans he.2.2.1⟩
  have h2 : e.2 ∈ Icc 0 p.T := ⟨he.1.trans he.2.1.le, he.2.2.1⟩
  have hn1 := ws_relN_unit ha hij h1
  have hn2 := ws_relN_unit ha hij h2
  have hdir := ws_direction_le hK i j hn2 hn1 h2
  have ht := ws_frozen_time ha hK hCψ hij (relN a e.1 i j) hn1 he.1 he.2.1.le he.2.2.1
    (fun t ht => (he.2.2.2.2.2 t ht).le.trans hρ) hS
  rw [ws_K_eq_frozen, ws_K_eq_frozen]
  have hh := abs_sub_le (ws_frozen a M i j (relN a e.2 i j) e.2) (ws_frozen a M i j (relN a e.1 i j) e.2)
    (ws_frozen a M i j (relN a e.1 i j) e.1)
  have hsym : crossNorm (relN a e.2 i j) (relN a e.1 i j) = excursionDirection a 1 i j e := by
    unfold excursionDirection scaledN crossNorm
    simp [div_one, real_inner_comm, hn1, hn2]
  rw [hsym] at hdir
  linarith

end ChaosF.Proofs
