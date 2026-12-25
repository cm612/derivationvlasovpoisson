module
public import RepulsiveChaos.Long.Discard.Cells
public import RepulsiveChaos.Stress.Rest.FrozenBudget

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology Classical
open scoped ENNReal

/-- DB8: the acceleration exclusion is paid once over the disjoint retained excursions. -/
theorem accel_clause_count (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ H s rho, speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 →
      (∑ i, ∑ j ∈ Finset.Ioi i, ∑' e : ℝ × ℝ,
        if retainedExcursion a H s rho i j e ∧
          1 < ∫ u in Icc e.1 e.2, ‖scaledAccel p a H u i‖ + ‖scaledAccel p a H u j‖ then (1 : ℝ≥0∞) else 0) ≤
        ENNReal.ofReal (C / H * (budgetB p a s + p.k * budgetE a s)) := by
  refine ⟨1,by norm_num,0,?_⟩
  intro n p a hp hN ha H s rho hH hs hrho
  let F (i j : Fin n) (u : ℝ) := stressMu (scaledR a H u i j) *
    (‖scaledAccel p a H u i‖+‖scaledAccel p a H u j‖)
  have hF0 (i j : Fin n) (u : ℝ) : 0 ≤ F i j u :=
    mul_nonneg (stressMu_pos_le_one _).1.le (by positivity)
  have hFI (i j : Fin n) : IntegrableOn (F i j) (Icc 0 (H*s)) :=
    StressChord.mu_accel_integrable p a ha hH hs i j
  have hpair (i j : Fin n) (hij : i < j) :
      (∑' e : ℝ × ℝ, if retainedExcursion a H s rho i j e ∧
          1 < ∫ u in Icc e.1 e.2, ‖scaledAccel p a H u i‖ + ‖scaledAccel p a H u j‖
          then (1:ℝ≥0∞) else 0) ≤ ENNReal.ofReal (∫ u in Icc 0 (H*s), F i j u) := by
    obtain ⟨count,pairs,_,_,henum⟩ := StressRest.scaled_deep_enum p a ha hH hs i j hij.ne
    obtain ⟨h1,h2,h3⟩ := henum rho hrho
    let es := ((Finset.range (count rho)).image (fun m => pairs m rho)).filter
      (fun e => retainedExcursion a H s rho i j e)
    have hes (e : ℝ × ℝ) : e ∈ es ↔ retainedExcursion a H s rho i j e := by
      constructor
      · exact fun he => (Finset.mem_filter.mp he).2
      · intro he
        obtain ⟨m,hm,hme⟩ := h2 e he.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨m,Finset.mem_range.mpr hm,hme⟩,he⟩
    calc
      _ ≤ ∑' e : ℝ × ℝ, if retainedExcursion a H s rho i j e then
          ∫⁻ u in Icc e.1 e.2, ENNReal.ofReal (F i j u) else 0 := by
        apply ENNReal.tsum_le_tsum
        intro e
        by_cases h : retainedExcursion a H s rho i j e ∧
          1 < ∫ u in Icc e.1 e.2, ‖scaledAccel p a H u i‖ + ‖scaledAccel p a H u j‖
        · rw [if_pos h,if_pos h.1]
          obtain ⟨he1,_,he2,her⟩ := lof_retained hrho h.1
          have hsub : Icc e.1 e.2 ⊆ Icc 0 (H*s) := Icc_subset_Icc he1 he2
          rw [← ofReal_integral_eq_lintegral_ofReal ((hFI i j).mono_set hsub) (ae_of_all _ (hF0 i j))]
          have heq : (∫ u in Icc e.1 e.2,F i j u) =
              ∫ u in Icc e.1 e.2, ‖scaledAccel p a H u i‖ + ‖scaledAccel p a H u j‖ := by
            apply setIntegral_congr_fun measurableSet_Icc
            intro u hu
            dsimp [F]
            rw [StressChord.stressMu_eq_one_of_le (her u hu),one_mul]
          rw [heq,← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal h.2.le
        · rw [if_neg h]
          exact bot_le
      _ ≤ _ := by
        rw [ofReal_integral_eq_lintegral_ofReal (hFI i j) (ae_of_all _ (hF0 i j))]
        exact StressRest.retained_lintegral_le a i j es hes _
  have h0 (i j : Fin n) : 0 ≤ ∫ u in Icc 0 (H*s),F i j u :=
    integral_nonneg (hF0 i j)
  calc
    _ ≤ ∑ i, ∑ j ∈ Finset.Ioi i, ENNReal.ofReal (∫ u in Icc 0 (H*s),F i j u) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => hpair i j (Finset.mem_Ioi.mp hj)
    _ = ENNReal.ofReal (∑ i, ∑ j ∈ Finset.Ioi i, ∫ u in Icc 0 (H*s),F i j u) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      · apply Finset.sum_congr rfl
        intro i _
        rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => h0 i j)]
      · exact fun i _ => Finset.sum_nonneg fun j _ => h0 i j
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have heq : (∑ i, ∑ j ∈ Finset.Ioi i, ∫ u in Icc 0 (H*s),F i j u) =
          ∫ u in Icc 0 (H*s),∑ i,∑ j ∈ Finset.Ioi i,F i j u := by
        rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hFI i j))]
        apply Finset.sum_congr rfl
        intro i _
        rw [integral_finsetSum _ (fun j _ => hFI i j)]
      rw [heq]
      exact stress_chord_first p a ha H s hH hs

end RepulsiveChaos
