module
public import RepulsiveChaos.Stress.Rest.PairLevel

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology Classical
open scoped ENNReal

/-- Translating a complete excursion on a suffix yields precisely the complete
excursions of the full path whose left endpoint is in that suffix. -/
theorem complete_suffix_iff {r : ℝ → ℝ} {l T ρ : ℝ} (hl : 0 ≤ l)
    (e : ℝ × ℝ) :
    CompleteExcursion (fun t => r (t+l)) (T-l) ρ e ↔
      CompleteExcursion r T ρ (e.1+l,e.2+l) ∧ l ≤ e.1+l := by
  constructor
  · intro h
    obtain ⟨h0,h12,hT,h1,h2,hin⟩ := h
    refine ⟨⟨by dsimp; linarith,by dsimp; linarith,by dsimp; linarith,h1,h2,?_⟩,by linarith⟩
    intro t ht
    have hh := hin (t-l) ⟨by dsimp at ht; linarith [ht.1],by dsimp at ht; linarith [ht.2]⟩
    simpa only [sub_add_cancel] using hh
  · rintro ⟨⟨_,h12,hT,h1,h2,hin⟩,h0⟩
    refine ⟨by linarith,by dsimp at h12; linarith,by dsimp at hT; linarith,h1,h2,?_⟩
    intro t ht
    exact hin (t+l) ⟨by dsimp; linarith [ht.1],by dsimp; linarith [ht.2]⟩

/-- Coarea on a suffix: unmatched entrance/exit cost does not depend on the
membership time. Unlike a time indicator, the translated scalar is continuous
all the way to the new endpoints. -/
theorem suffix_pair_level_formula {r I : ℝ → ℝ} {l T CI Cθ : ℝ}
    (hl : l ∈ Icc 0 T) (hr : ContDiff ℝ 1 r) (hI : ContinuousOn I (Icc 0 T))
    (hCI : ∀ u ∈ Icc 0 T, |I u| ≤ CI)
    (hθ : ∀ r, 0 ≤ deriv stressTheta r ∧ deriv stressTheta r ≤ Cθ) :
    |(∫ u in Icc l T, deriv stressTheta (r u)*deriv r u*I u) -
      ∫ ρ in Icc (1/2:ℝ) 1, deriv stressTheta ρ *
        ∑' e : ℝ × ℝ, if CompleteExcursion r T ρ e ∧ l ≤ e.1 then I e.2-I e.1 else 0| ≤
      2*Cθ*CI := by
  let r' := fun t => r (t+l)
  let I' := fun t => I (t+l)
  have hT : 0 ≤ T-l := sub_nonneg.mpr hl.2
  have hshift : ∀ t ∈ Icc 0 (T-l), t+l ∈ Icc 0 T := by
    intro t ht
    exact ⟨by linarith [ht.1,hl.1],by linarith [ht.2]⟩
  have hr' : ContDiff ℝ 1 r' := hr.comp (contDiff_id.add contDiff_const)
  have hI' : ContinuousOn I' (Icc 0 (T-l)) :=
    hI.comp (continuous_id.add continuous_const).continuousOn hshift
  have hcap : ∀ t ∈ Icc 0 (T-l), |I' t| ≤ CI :=
    fun t ht => hCI _ (hshift t ht)
  have h := generic_pair_level_formula hT hr' hI' hcap hθ
  have hder (t : ℝ) : deriv r' t = deriv r (t+l) := by
    have hd := ((hr.differentiable (by norm_num)) (t+l)).hasDerivAt
    simpa only [r',Function.comp_def,mul_one,id_eq] using (hd.comp t ((hasDerivAt_id t).add_const l)).deriv
  have hleft : (∫ t in Icc 0 (T-l), deriv stressTheta (r' t)*deriv r' t*I' t) =
      ∫ t in Icc l T, deriv stressTheta (r t)*deriv r t*I t := by
    simp only [hder,r',I']
    rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_of_le hl.2]
    have hh := intervalIntegral.integral_comp_add_right
      (fun t => deriv stressTheta (r t)*deriv r t*I t) l (a := 0) (b := T-l)
    simpa using hh
  let E : ℝ × ℝ ≃ ℝ × ℝ :=
    { toFun := fun e => (e.1+l,e.2+l)
      invFun := fun e => (e.1-l,e.2-l)
      left_inv := by intro e; ext <;> simp
      right_inv := by intro e; ext <;> simp }
  have hright (ρ : ℝ) :
      (∑' e : ℝ × ℝ, if CompleteExcursion r' (T-l) ρ e then I' e.2-I' e.1 else 0) =
        ∑' e : ℝ × ℝ, if CompleteExcursion r T ρ e ∧ l ≤ e.1 then I e.2-I e.1 else 0 := by
    rw [← E.tsum_eq (fun e : ℝ × ℝ => if CompleteExcursion r T ρ e ∧ l ≤ e.1 then I e.2-I e.1 else 0)]
    apply tsum_congr
    intro e
    change (if CompleteExcursion r' (T-l) ρ e then I (e.2+l)-I (e.1+l) else 0) =
      if CompleteExcursion r T ρ (e.1+l,e.2+l) ∧ l ≤ e.1+l then I (e.2+l)-I (e.1+l) else 0
    rw [complete_suffix_iff hl.1]
    split_ifs <;> rfl
  simp only [hleft,hright] at h
  exact h

end RepulsiveChaos.StressRest
