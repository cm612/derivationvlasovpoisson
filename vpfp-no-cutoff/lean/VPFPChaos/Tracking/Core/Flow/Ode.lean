module

public import VPFPChaos.Tracking.S2.Gronwall

/-!
# Integral solutions of Lipschitz ODEs in a normed space

For a time-dependent field `G : ℝ → V → V` on a normed space `V`, an integral solution on `[a,b]`
is a continuous `γ` with `γ u = γ a + ∫_a^u G r (γ r) dr`.  This file proves the uniqueness
estimate (Grönwall) and the gluing of solutions on adjacent intervals.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core.Flow

open MeasureTheory Set

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

set_option linter.unusedSectionVars false

/-- Integral solution of `γ' = G r (γ r)` on `[a,b]`. -/
def trkCF_IsSol (G : ℝ → V → V) (a b : ℝ) (γ : ℝ → V) : Prop :=
  ContinuousOn γ (Icc a b) ∧ ∀ u ∈ Icc a b, γ u = γ a + ∫ r in a..u, G r (γ r)

/-- The integrand `r ↦ G r (γ r)` is continuous on `[a,b]` when `G` is jointly continuous on
`[0,T] × V` and `γ` is continuous on `[a,b] ⊆ [0,T]`. -/
lemma trkCF_integrand_continuousOn {G : ℝ → V → V} {T a b : ℝ}
    (hc : ContinuousOn (fun p : ℝ × V => G p.1 p.2) (Icc 0 T ×ˢ univ))
    (hsub : Icc a b ⊆ Icc 0 T) {γ : ℝ → V} (hγ : ContinuousOn γ (Icc a b)) :
    ContinuousOn (fun r => G r (γ r)) (Icc a b) := by
  have h1 : ContinuousOn (fun r : ℝ => (r, γ r)) (Icc a b) :=
    continuousOn_id.prodMk hγ
  exact hc.comp h1 (fun r hr => ⟨hsub hr, mem_univ _⟩)

/-- Grönwall estimate for two integral solutions of the same equation on `[a,b] ⊆ [0,T]`. -/
theorem trkCF_diff_le {G : ℝ → V → V} {T L : ℝ}
    (hc : ContinuousOn (fun p : ℝ × V => G p.1 p.2) (Icc 0 T ×ˢ univ))
    (hlip : ∀ r ∈ Icc (0 : ℝ) T, ∀ y y' : V, ‖G r y - G r y'‖ ≤ L * ‖y - y'‖)
    (hL : 0 ≤ L) {a b : ℝ} (hsub : Icc a b ⊆ Icc 0 T) (hab : a ≤ b)
    {γ₁ γ₂ : ℝ → V} (h₁ : trkCF_IsSol G a b γ₁) (h₂ : trkCF_IsSol G a b γ₂) :
    ∀ u ∈ Icc a b, ‖γ₁ u - γ₂ u‖ ≤ ‖γ₁ a - γ₂ a‖ * Real.exp (L * (u - a)) := by
  set v : ℝ → ℝ := fun u => ‖γ₁ u - γ₂ u‖ with hv
  have hvc : ContinuousOn v (Icc a b) := (h₁.1.sub h₂.1).norm
  have hvnn : ∀ t ∈ Icc a b, 0 ≤ v t := fun t _ => norm_nonneg _
  have hf1 := trkCF_integrand_continuousOn hc hsub h₁.1
  have hf2 := trkCF_integrand_continuousOn hc hsub h₂.1
  refine VPFPChaos.Tracking.S2.trkS2_gronwall_integral hab hvc hvnn (norm_nonneg _) hL ?_
  intro t ht
  have ht' : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  have hI1 : IntervalIntegrable (fun r => G r (γ₁ r)) volume a t :=
    (hf1.mono ht').intervalIntegrable_of_Icc ht.1
  have hI2 : IntervalIntegrable (fun r => G r (γ₂ r)) volume a t :=
    (hf2.mono ht').intervalIntegrable_of_Icc ht.1
  have hdiff : γ₁ t - γ₂ t = (γ₁ a - γ₂ a) +
      ∫ r in a..t, (G r (γ₁ r) - G r (γ₂ r)) := by
    rw [h₁.2 t ht, h₂.2 t ht, intervalIntegral.integral_sub hI1 hI2]
    abel
  have hnorm_int : ‖∫ r in a..t, (G r (γ₁ r) - G r (γ₂ r))‖ ≤
      ∫ r in a..t, L * v r := by
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
    refine intervalIntegral.integral_mono_on ht.1 ?_ ?_ ?_
    · exact ((hI1.sub hI2)).norm
    · exact (((hvc.mono ht').const_mul L).intervalIntegrable_of_Icc ht.1)
    · intro r hr
      have hr' : r ∈ Icc (0 : ℝ) T := hsub (ht' hr)
      exact hlip r hr' _ _
  calc v t = ‖γ₁ t - γ₂ t‖ := rfl
    _ ≤ ‖γ₁ a - γ₂ a‖ + ‖∫ r in a..t, (G r (γ₁ r) - G r (γ₂ r))‖ := by
        rw [hdiff]; exact norm_add_le _ _
    _ ≤ ‖γ₁ a - γ₂ a‖ + ∫ r in a..t, L * v r := by gcongr
    _ = ‖γ₁ a - γ₂ a‖ + L * ∫ r in a..t, v r := by
        rw [intervalIntegral.integral_const_mul]

/-- Gluing two integral solutions on adjacent intervals `[a,c]` and `[c,d]`. -/
theorem trkCF_glue {G : ℝ → V → V} {T a c d : ℝ}
    (hc : ContinuousOn (fun p : ℝ × V => G p.1 p.2) (Icc 0 T ×ˢ univ))
    (hsub : Icc a d ⊆ Icc 0 T) (hac : a ≤ c) (hcd : c ≤ d)
    {γ₁ γ₂ : ℝ → V} (h₁ : trkCF_IsSol G a c γ₁) (h₂ : trkCF_IsSol G c d γ₂)
    (hj : γ₂ c = γ₁ c) :
    ∃ γ : ℝ → V, trkCF_IsSol G a d γ ∧ (∀ u ∈ Icc a c, γ u = γ₁ u) := by
  set γ : ℝ → V := fun u => γ₁ (min u c) + γ₂ (max u c) - γ₁ c with hγdef
  have hA : ∀ u ∈ Icc a c, γ u = γ₁ u := by
    intro u hu
    simp [hγdef, min_eq_left hu.2, max_eq_right hu.2, hj]
  have hB : ∀ u ∈ Icc c d, γ u = γ₂ u := by
    intro u hu
    simp [hγdef, min_eq_right hu.1, max_eq_left hu.1]
  have hmin : ContinuousOn (fun u : ℝ => γ₁ (min u c)) (Icc a d) := by
    refine h₁.1.comp (continuous_id.min continuous_const).continuousOn ?_
    intro u hu
    exact ⟨le_min hu.1 hac, min_le_right _ _⟩
  have hmax : ContinuousOn (fun u : ℝ => γ₂ (max u c)) (Icc a d) := by
    refine h₂.1.comp (continuous_id.max continuous_const).continuousOn ?_
    intro u hu
    exact ⟨le_max_right _ _, max_le hu.2 hcd⟩
  have hcont : ContinuousOn γ (Icc a d) := (hmin.add hmax).sub continuousOn_const
  have hcI : ContinuousOn (fun r => G r (γ r)) (Icc a d) :=
    trkCF_integrand_continuousOn hc hsub hcont
  have hγa : γ a = γ₁ a := hA a ⟨le_rfl, hac⟩
  refine ⟨γ, ⟨hcont, ?_⟩, hA⟩
  intro t ht
  rcases le_total t c with htc | htc
  · have hEq : ∫ r in a..t, G r (γ₁ r) = ∫ r in a..t, G r (γ r) := by
      refine intervalIntegral.integral_congr ?_
      intro r hr
      rw [uIcc_of_le ht.1] at hr
      simp only
      rw [hA r ⟨hr.1, hr.2.trans htc⟩]
    rw [hA t ⟨ht.1, htc⟩, h₁.2 t ⟨ht.1, htc⟩, hγa, hEq]
  · have hI_ac : IntervalIntegrable (fun r => G r (γ r)) volume a c :=
      (hcI.mono (Icc_subset_Icc le_rfl hcd)).intervalIntegrable_of_Icc hac
    have hI_ct : IntervalIntegrable (fun r => G r (γ r)) volume c t :=
      (hcI.mono (Icc_subset_Icc (hac.trans le_rfl) ht.2)).intervalIntegrable_of_Icc htc
    have hEq_ac : ∫ r in a..c, G r (γ₁ r) = ∫ r in a..c, G r (γ r) := by
      refine intervalIntegral.integral_congr ?_
      intro r hr
      rw [uIcc_of_le hac] at hr
      simp only
      rw [hA r hr]
    have hEq_ct : ∫ r in c..t, G r (γ₂ r) = ∫ r in c..t, G r (γ r) := by
      refine intervalIntegral.integral_congr ?_
      intro r hr
      rw [uIcc_of_le htc] at hr
      simp only
      rw [hB r ⟨hr.1, hr.2.trans ht.2⟩]
    have hs : t ∈ Icc c d := ⟨htc, ht.2⟩
    calc γ t = γ₂ t := hB t hs
      _ = γ₂ c + ∫ r in c..t, G r (γ₂ r) := h₂.2 t hs
      _ = γ₁ c + ∫ r in c..t, G r (γ r) := by rw [hj, hEq_ct]
      _ = (γ₁ a + ∫ r in a..c, G r (γ₁ r)) + ∫ r in c..t, G r (γ r) := by
          rw [← h₁.2 c ⟨hac, le_rfl⟩]
      _ = γ a + ((∫ r in a..c, G r (γ r)) + (∫ r in c..t, G r (γ r))) := by
          rw [hγa, hEq_ac]; abel
      _ = γ a + ∫ r in a..t, G r (γ r) := by
          rw [intervalIntegral.integral_add_adjacent_intervals hI_ac hI_ct]

end VPFPChaos.Tracking.Core.Flow
