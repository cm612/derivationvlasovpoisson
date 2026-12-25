module
public import RepulsiveChaos.Fast.Impact.ActiveGood
public import RepulsiveChaos.Fast.Count.Ranks

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

noncomputable def goodDuration {n : ℕ} (p : StressParams) (a : StressPaths n) (H s rho c τ : ℝ) (i j : Fin n) : ℝ :=
  (activeGoodDurationENN p a H s rho c τ i j).toReal

theorem activeGood_finite {n : ℕ} (p : StressParams) (a : StressPaths n) (H s rho c τ : ℝ) (i j : Fin n) :
    activeGoodDurationENN p a H s rho c τ i j < ⊤ :=
  (activeGood_le p a H s rho c τ i j).trans_lt (active_duration_finite_checked p a H s rho c τ i j)

theorem goodDuration_ofReal {n : ℕ} (p : StressParams) (a : StressPaths n) (H s rho c τ : ℝ) (i j : Fin n) :
    ENNReal.ofReal (goodDuration p a H s rho c τ i j) = activeGoodDurationENN p a H s rho c τ i j :=
  ENNReal.ofReal_toReal (activeGood_finite p a H s rho c τ i j).ne

theorem goodDuration_le {n : ℕ} (p : StressParams) (a : StressPaths n) (H s rho c τ : ℝ) (i j : Fin n) :
    goodDuration p a H s rho c τ i j ≤ activeFastDuration p a H s rho c τ i j :=
  ENNReal.toReal_mono (active_duration_finite_checked p a H s rho c τ i j).ne (activeGood_le p a H s rho c τ i j)

theorem goodDuration_nonneg {n : ℕ} (p : StressParams) (a : StressPaths n) (H s rho c τ : ℝ) (i j : Fin n) :
    0 ≤ goodDuration p a H s rho c τ i j := ENNReal.toReal_nonneg

theorem goodDuration_active {n : ℕ} (p : StressParams) (a : StressPaths n) (H s rho c τ : ℝ) (i j : Fin n)
    (h : 0 < goodDuration p a H s rho c τ i j) :
    ∃ e, ActiveAt p a H s rho c τ i j e ∧ fastExteriorGood a H c i j e ∧
      goodDuration p a H s rho c τ i j=e.2-e.1 := by
  classical
  by_contra! hn
  have hnone : ¬ ∃ e, ActiveAt p a H s rho c τ i j e ∧ fastExteriorGood a H c i j e := by
    rintro ⟨e,ha,hg⟩
    have hval : activeGoodDurationENN p a H s rho c τ i j=ENNReal.ofReal (e.2-e.1) := by
      unfold activeGoodDurationENN
      rw [tsum_eq_single e]
      · exact if_pos ⟨ha.1,ha.2.1,ha.2.2.1,hg,ha.2.2.2⟩
      · intro e' hne
        apply if_neg
        intro he'
        exact hne (retained_interior_unique a H s rho i j he'.2.1 ha.2.1 he'.2.2.2.2 ha.2.2.2)
    exact hn e ha hg (by unfold goodDuration; rw [hval,ENNReal.toReal_ofReal (sub_nonneg.mpr ha.2.1.1.2.1.le)])
  have hz : activeGoodDurationENN p a H s rho c τ i j=0 := by
    unfold activeGoodDurationENN
    have hnot (e : ℝ × ℝ) : ¬(i ≠ j ∧ retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e ∧ fastExteriorGood a H c i j e ∧ τ ∈ Ioo e.1 e.2) :=
      fun he => hnone ⟨e,⟨he.1,he.2.1,he.2.2.1,he.2.2.2.2⟩,he.2.2.2.1⟩
    simp_rw [hnot,if_false,tsum_zero]
  unfold goodDuration at h
  rw [hz,ENNReal.toReal_zero] at h
  linarith

theorem good_duration_row_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ H s rho c, speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → 0 < c → c ≤ 1 →
      ∀ τ ∈ Icc 0 (H*s), ∀ i : Fin n,
      ENNReal.ofReal (ell p H) * (∑ j, activeGoodDurationENN p a H s rho c τ i j) ≤
        ENNReal.ofReal (C*Real.sqrt (ell p H*p.k)) := by
  obtain ⟨C,hC,h⟩ := fast_ranks_core
  refine ⟨C,hC,?_⟩
  intro n p a ha H s rho c hH hs hrho hc hc1 τ hτ i
  have hell : 0 ≤ ell p H := by unfold ell; have hlam := ha.valid.2.2.2.2.2.2.2.1; positivity
  have h₁ := (h p a ha H s rho c hH hs hrho hc hc1 τ hτ i).2
  have hsum : (∑ j, activeGoodDurationENN p a H s rho c τ i j) =
      ENNReal.ofReal (∑ j, goodDuration p a H s rho c τ i j) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => goodDuration_nonneg p a H s rho c τ i _)]
    simp_rw [goodDuration_ofReal]
  rw [hsum,← ENNReal.ofReal_mul hell]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => goodDuration_le p a H s rho c τ i j)) hell).trans h₁

theorem good_duration_squared_bound (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), p.D = D → StressData p a →
      ∀ H s rho c, speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → 0 < c → c ≤ 1 →
      ∀ τ ∈ Icc 0 (H*s), ∀ i : Fin n,
      ell p H*(∑ j, (goodDuration p a H s rho c τ i j)^2) ≤ C*logScale p.N := by
  obtain ⟨C,hC,h⟩ := fast_ranks_sq D hD
  refine ⟨C,hC,?_⟩
  intro n p a hp ha H s rho c hH hs hrho hc hc1 τ ht i
  have hell : 0 ≤ ell p H := by unfold ell; have hlam := ha.valid.2.2.2.2.2.2.2.1; positivity
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => ?_)) hell)
    (h p a hp ha H s rho c hH hs hrho hc hc1 τ ht i)
  exact pow_le_pow_left₀ (goodDuration_nonneg p a H s rho c τ i j) (goodDuration_le p a H s rho c τ i j) 2

end RepulsiveChaos
