module
public import RepulsiveChaos.Long.DiscardBudget
public import RepulsiveChaos.Stress.Setting
public import RepulsiveChaos.Long.Affine.FinalClean
public import RepulsiveChaos.Long.Observations
public import RepulsiveChaos.Fast.Metric.TrimBudget
public import RepulsiveChaos.Stress.Correction

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.LongFinal
open MeasureTheory Set
open scoped ENNReal
open Classical

/-- (LF5) Splitting of the long passages. -/
theorem levelBudget_split {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d) (H s rho : ℝ)
    (tests : FrameTests d) (s₁ s₂ : Fin n → Fin n → ℝ × ℝ → Prop) :
    levelBudget p a P H s rho tests s₁ ≤
      levelBudget p a P H s rho tests (fun i j e => s₁ i j e ∧ s₂ i j e) +
        levelBudget p a P H s rho tests (fun i j e => s₁ i j e ∧ ¬ s₂ i j e) := by
  unfold levelBudget
  dsimp only
  rw [← mul_add]
  gcongr
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← tsum_add]
  refine tsum_le_tsum fun e => ?_
  by_cases hr : retainedExcursion a H s rho i j e ∧ s₁ i j e
  · by_cases hs2 : s₂ i j e
    · have h1 : retainedExcursion a H s rho i j e ∧ (s₁ i j e ∧ s₂ i j e) := ⟨hr.1, hr.2, hs2⟩
      have h2 : ¬ (retainedExcursion a H s rho i j e ∧ (s₁ i j e ∧ ¬ s₂ i j e)) :=
        fun h => h.2.2 hs2
      rw [ite_eq_left hr, ite_eq_left h1, ite_eq_right h2, add_zero]
    · have h1 : ¬ (retainedExcursion a H s rho i j e ∧ (s₁ i j e ∧ s₂ i j e)) :=
        fun h => hs2 h.2.2
      have h2 : retainedExcursion a H s rho i j e ∧ (s₁ i j e ∧ ¬ s₂ i j e) := ⟨hr.1, hr.2, hs2⟩
      rw [ite_eq_left hr, ite_eq_right h1, ite_eq_left h2, zero_add]
  · rw [ite_eq_right hr]
    exact zero_le

/-- (LF6) The library statement. -/
theorem long_passage_bound_proof (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ full : FullStress p a, full.Valid p a → ∀ (P : CoordinateProj d) H s rho, (d=1 ∨ d=2) →
    speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → negativeTentBudget p a full H s rho →
    ∀ tests : FrameTests d, tests.Valid →
    levelBudget p a P H s rho tests (fun i _ e => longPassage p a H s i e) ≤
      ENNReal.ofReal (C*(logScale p.N)^A*
        (Real.sqrt (ell p H)*(stressJReal p a s)^(3/2:ℝ)+ell p H*(stressJReal p a s)^2)) := by
  obtain ⟨Ct, hCt, Nt, htrim⟩ := trim_frame_budget_select D hD
  obtain ⟨C4, A4, hC4, hA4, N4, hL4⟩ := clean_long_budget D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨Cd, Ad, hCd, hAd, Nd, hLd⟩ := long_discard_budget D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨Cs, hCs, Ns, hsa⟩ := stress_action_bound D Delta sigma B hDelta hD hσ (by linarith) hB
  refine ⟨Ct + C4 + Cd, max A4 Ad, by positivity, le_max_of_le_left hA4,
    max (max (max Nt N4) Nd) Ns, ?_⟩
  intro n d p a hfix hN ha full hfv P H s rho hd hspeed hs hrho hNTB tests htests
  have hNle : ∀ m, m ≤ max (max (max Nt N4) Nd) Ns → m ≤ p.N := fun m hm => le_trans hm hN
  have hNt : Nt ≤ p.N := hNle _ (by simp)
  have hN4 : N4 ≤ p.N := hNle _ (by simp)
  have hNd : Nd ≤ p.N := hNle _ (by simp)
  have hNs : Ns ≤ p.N := hNle _ (by simp)
  have hLD : LongData p a full H s rho := by
    unfold LongData; exact ⟨ha, hfv, hspeed, hs, hrho, hNTB⟩
  obtain ⟨-, hJ, hkJ⟩ := hsa p a hfix hNs ha s hs
  have hJ0 : 0 ≤ stressJReal p a s := by unfold stressJReal; exact ENNReal.toReal_nonneg
  have hk0 : (0:ℝ) ≤ p.k := Nat.cast_nonneg _
  have hkJ2 : (p.k:ℝ)^2 ≤ (stressJReal p a s)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hkJ) (add_nonneg hJ0 hk0)]
  have hℓ : 0 ≤ ell p H := by
    have hv := ha.valid
    unfold StressParams.Valid at hv
    obtain ⟨-, -, -, -, -, -, -, hlam, -⟩ := hv
    unfold ell
    exact div_nonneg hlam.le (sq_nonneg _)
  have hTV : (trimFrames p tests).Valid := by
    intro b hb
    unfold trimFrames at hb
    exact htests b (Finset.mem_filter.1 hb).1
  have hTN : ∀ b ∈ (trimFrames p tests).frames, ‖frameVec b‖ ≤ (p.N:ℝ)^(p.D+2) := by
    intro b hb
    unfold trimFrames at hb
    exact (Finset.mem_filter.1 hb).2
  have hT1 := htrim p a hfix.1 hNt ha P H s rho hspeed hs hrho tests htests
    (fun i _ e => longPassage p a H s i e)
  have hX := hL4 p a hfix hN4 full P H s rho hd hLD (trimFrames p tests) hTV hTN
  have hY := hLd p a hfix hNd ha P H s rho hd hspeed hs hrho (trimFrames p tests) hTV
  have hsplit := levelBudget_split p a P H s rho (trimFrames p tests)
    (fun i _ e => longPassage p a H s i e) (fun i j e => cleanLong p a H s i j e)
  set L := logScale p.N with hLdef
  set J := stressJReal p a s with hJdef
  set ℓ := ell p H with hℓdef
  set S := Real.sqrt ℓ * J^(3/2:ℝ) with hSdef
  have hL1 : 1 ≤ L := one_le_logScale_of ha.valid.1
  have hLpos : 0 < L := by linarith
  have hA4le : A4 ≤ max A4 Ad := le_max_left _ _
  have hAdle : Ad ≤ max A4 Ad := le_max_right _ _
  have hAnn : 0 ≤ max A4 Ad := le_max_of_le_left hA4
  have hLA1 : 1 ≤ L^(max A4 Ad) := Real.one_le_rpow hL1 hAnn
  have hLA4 : L^A4 ≤ L^(max A4 Ad) := Real.rpow_le_rpow_of_exponent_le hL1 hA4le
  have hLAd : L^Ad ≤ L^(max A4 Ad) := Real.rpow_le_rpow_of_exponent_le hL1 hAdle
  have hLAn : 0 ≤ L^(max A4 Ad) := by linarith
  have hS0 : 0 ≤ S := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hJ0 _)
  have hJ2 : 0 ≤ J^2 := sq_nonneg _
  have hℓJ : 0 ≤ ℓ * J^2 := mul_nonneg hℓ hJ2
  have hXn : 0 ≤ C4 * L^A4 * S := mul_nonneg (mul_nonneg hC4.le (Real.rpow_nonneg hLpos.le _)) hS0
  have hYn : 0 ≤ Cd * L^Ad * ℓ * J^2 := mul_nonneg (mul_nonneg (mul_nonneg hCd.le (Real.rpow_nonneg hLpos.le _)) hℓ) hJ2
  have hZn : 0 ≤ Ct * ℓ * J^2 := mul_nonneg (mul_nonneg hCt.le hℓ) hJ2
  have hZle : Ct * ℓ * (p.k:ℝ)^2 ≤ Ct * ℓ * J^2 := mul_le_mul_of_nonneg_left hkJ2 (mul_nonneg hCt.le hℓ)
  have hXle : C4 * L^A4 * S ≤ C4 * L^(max A4 Ad) * S :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLA4 hC4.le) hS0
  have hYle : Cd * L^Ad * ℓ * J^2 ≤ Cd * L^(max A4 Ad) * ℓ * J^2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLAd hCd.le) hℓ) hJ2
  have hZle2 : Ct * ℓ * J^2 ≤ Ct * L^(max A4 Ad) * ℓ * J^2 := by
    have h := mul_le_mul_of_nonneg_left hLA1 hZn
    linarith
  have hsum : (C4 * L^(max A4 Ad) * S + Cd * L^(max A4 Ad) * ℓ * J^2 + Ct * L^(max A4 Ad) * ℓ * J^2) ≤
      (Ct + C4 + Cd) * L^(max A4 Ad) * (S + ℓ * J^2) := by
    have hextra : 0 ≤ Ct * L^(max A4 Ad) * S + Cd * L^(max A4 Ad) * S + C4 * L^(max A4 Ad) * (ℓ * J^2) := by
      have := mul_nonneg (mul_nonneg hCt.le hLAn) hS0
      have := mul_nonneg (mul_nonneg hCd.le hLAn) hS0
      have := mul_nonneg (mul_nonneg hC4.le hLAn) hℓJ
      linarith
    linarith
  refine le_trans hT1 (le_trans (add_le_add hsplit le_rfl) ?_)
  refine le_trans (add_le_add (add_le_add hX hY) (ENNReal.ofReal_le_ofReal hZle)) ?_
  rw [← ENNReal.ofReal_add hXn hYn, ← ENNReal.ofReal_add (add_nonneg hXn hYn) hZn]
  apply ENNReal.ofReal_le_ofReal
  linarith [hXle, hYle, hZle2, hsum]

end RepulsiveChaos.LongFinal
