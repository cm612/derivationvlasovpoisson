module
public import RepulsiveChaos.Stress.Rest.Removable.GatedBudget
public import RepulsiveChaos.Stress.Rest.Growing.RadialAC
public import RepulsiveChaos.Stress.Rest.CorrectionFTC

/-!
# Part V (jump structure): RS28 `K_total_jump_structure`

The gated scalar `K = scalarK (gatedSum ..)` has bounded modulus and the jump formula: on `[t₁,t₂]`,
`K(t₂) - K(t₁) = ∫ Kdsum + ∑_α 1[t₁ < ρ_α ≤ t₂] (-K_α(ρ_α))`, from the FTC for each bump (`ac_ftc_subinterval`).
-/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology
open Classical

/-- Alive sum as a sum of indicators `1[τ < ρ_α]`. -/
theorem alive_indicator_eq {m : ℕ} (ρ : Fin m → ℝ) (X : Fin m → ℝ → ℝ) (τ : ℝ) :
    ∑ α ∈ aliveAt ρ τ, X α τ = ∑ α, (Iio (ρ α)).indicator (X α) τ := by
  unfold aliveAt
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun α _ => ?_
  by_cases h : τ < ρ α
  · simp [Set.indicator_apply, h]
  · simp [Set.indicator_apply, h]

/-- One bump: the step identity for `1[· < ρ] f` on `[t₁,t₂] ⊆ [0,T]`, with the jump `-f ρ` when `ρ ∈ (t₁,t₂]`. -/
theorem bump_step {T ρ t₁ t₂ : ℝ} (f f' : ℝ → ℝ) (hT : 0 ≤ T)
    (hf : AbsolutelyContinuousOnInterval f 0 T) (hd : ∀ᵐ t, t ∈ Ioo 0 T → HasDerivAt f (f' t) t)
    (hρ : ρ ∈ Icc 0 T) (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) (h12 : t₁ ≤ t₂) :
    (Iio ρ).indicator f t₂ - (Iio ρ).indicator f t₁ =
      (∫ t in t₁..t₂, (Iio ρ).indicator f' t) + (if t₁ < ρ ∧ ρ ≤ t₂ then -f ρ else 0) := by
  obtain ⟨-, hFTC⟩ := ac_ftc_subinterval hT hf hd
  have hI : ∫ t in t₁..t₂, (Iio ρ).indicator f' t = ∫ t in Ioc t₁ t₂ ∩ Iio ρ, f' t := by
    rw [intervalIntegral.integral_of_le h12, setIntegral_indicator measurableSet_Iio]
  rcases le_or_gt ρ t₁ with hr1 | hr1
  · -- `ρ ≤ t₁`: both endpoint values and the integral vanish
    have hE : Ioc t₁ t₂ ∩ Iio ρ = ∅ := by
      ext t
      simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_empty_iff_false, iff_false]
      intro h
      linarith [h.1.1, h.2]
    have hz1 : (Iio ρ).indicator f t₁ = 0 := by simp [Set.indicator_apply, not_lt.2 hr1]
    have hz2 : (Iio ρ).indicator f t₂ = 0 := by simp [Set.indicator_apply, not_lt.2 (le_trans hr1 h12)]
    rw [hz1, hz2, hI, hE]
    simp [not_lt.2 hr1]
  · rcases le_or_gt ρ t₂ with hr2 | hr2
    · -- `t₁ < ρ ≤ t₂`: the integral is over `(t₁, ρ)`, the endpoint value at `t₂` vanishes
      have hE : Ioc t₁ t₂ ∩ Iio ρ = Ioo t₁ ρ := by
        ext t
        simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩
          exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩
          exact ⟨⟨h1, by linarith⟩, h3⟩
      have hF := hFTC t₁ ρ ht₁.1 hr1.le hρ.2
      have hz1 : (Iio ρ).indicator f t₁ = f t₁ := by simp [Set.indicator_apply, hr1]
      have hz2 : (Iio ρ).indicator f t₂ = 0 := by simp [Set.indicator_apply, not_lt.2 hr2]
      have hc : t₁ < ρ ∧ ρ ≤ t₂ := ⟨hr1, hr2⟩
      rw [hz1, hz2, hI, hE, ← integral_Icc_eq_integral_Ioo, ← hF]
      simp only [hc, and_self, ↓reduceIte]
      ring
    · -- `t₂ < ρ`: the bump is active on all of `[t₁,t₂]`
      have hE : Ioc t₁ t₂ ∩ Iio ρ = Ioc t₁ t₂ :=
        Set.inter_eq_left.2 (fun t ht => mem_Iio.2 (lt_of_le_of_lt ht.2 hr2))
      have hF := hFTC t₁ t₂ ht₁.1 h12 ht₂.2
      have hz1 : (Iio ρ).indicator f t₁ = f t₁ := by simp [Set.indicator_apply, hr1]
      have hz2 : (Iio ρ).indicator f t₂ = f t₂ := by simp [Set.indicator_apply, hr2]
      have hc : ¬ (t₁ < ρ ∧ ρ ≤ t₂) := fun h => absurd h.2 (not_le.2 hr2)
      rw [hz1, hz2, hI, hE, ← integral_Icc_eq_integral_Ioc, ← hF]
      simp [hc]

/-- (RS28) The hypotheses of W1's abstract lemma for `K = scalarK (gatedSum ..)`: `|K| ≤ A` and the formula with jumps
`ΔK_α = -K_α(ρ_α)`, with `Kdsum` integrable on each `[t₁,t₂]`. -/
theorem K_total_jump_structure {n m : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a) (Tn : ℝ)
    (c : Fin m → Phase) (ρ : Fin m → ℝ) (β : Fin m → Phase → ℝ) {A Jc : ℝ} (hP : Packed p Tn c β A Jc)
    (hρ : ∀ α, ρ α ∈ Icc 0 p.T) {i j : Fin n} (hij : i ≠ j) :
    (∀ t ∈ Icc 0 p.T, |scalarK (gatedSum Tn c ρ β) a t i j| ≤ A) ∧
    (∀ t₁ ∈ Icc 0 p.T, ∀ t₂ ∈ Icc 0 p.T, t₁ ≤ t₂ →
      IntervalIntegrable (fun t => Kdsum p Tn c ρ β a t i j) volume t₁ t₂ ∧
      scalarK (gatedSum Tn c ρ β) a t₂ i j - scalarK (gatedSum Tn c ρ β) a t₁ i j =
        (∫ t in t₁..t₂, Kdsum p Tn c ρ β a t i j) +
          ∑ α, if t₁ < ρ α ∧ ρ α ≤ t₂ then -scalarK (bumpIn Tn (c α) (β α)) a (ρ α) i j else 0) := by
  have hT : 0 ≤ p.T := ha.valid.2.2.1
  have hsα : ∀ α, StressScore p A (bumpIn Tn (c α) (β α)) := fun α => by
    have h := hP.2.1 {α}
    rwa [subSum_singleton] at h
  have hval : ∀ τ, scalarK (gatedSum Tn c ρ β) a τ i j =
      ∑ α, (Iio (ρ α)).indicator (fun s => scalarK (bumpIn Tn (c α) (β α)) a s i j) τ := fun τ => by
    rw [scalarK_gated_alive a Tn c ρ β hP i j τ]
    exact alive_indicator_eq ρ (fun α s => scalarK (bumpIn Tn (c α) (β α)) a s i j) τ
  have hKd : ∀ τ, Kdsum p Tn c ρ β a τ i j =
      ∑ α, (Iio (ρ α)).indicator (fun s => scalarKDeriv p (bumpIn Tn (c α) (β α)) a s i j) τ :=
    fun τ => alive_indicator_eq ρ (fun α s => scalarKDeriv p (bumpIn Tn (c α) (β α)) a s i j) τ
  have hac : ∀ α, AbsolutelyContinuousOnInterval (fun s => scalarK (bumpIn Tn (c α) (β α)) a s i j) 0 p.T ∧
      ∀ᵐ s, s ∈ Ioo 0 p.T → HasDerivAt (fun s => scalarK (bumpIn Tn (c α) (β α)) a s i j)
        (scalarKDeriv p (bumpIn Tn (c α) (β α)) a s i j) s :=
    fun α => scalarK_ac_deriv a ha _ (hsα α) i j hij
  have hintα : ∀ α t₁ t₂, t₁ ∈ Icc 0 p.T → t₂ ∈ Icc 0 p.T → t₁ ≤ t₂ →
      IntervalIntegrable ((Iio (ρ α)).indicator
        (fun s => scalarKDeriv p (bumpIn Tn (c α) (β α)) a s i j)) volume t₁ t₂ := by
    intro α t₁ t₂ h₁ h₂ h12
    have hI := (ac_ftc_subinterval hT (hac α).1 (hac α).2).1
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le h12]
    exact (hI.mono_set (Icc_subset_Icc h₁.1 h₂.2)).indicator measurableSet_Iio
  refine ⟨?_, ?_⟩
  · intro t ht
    have hg : scalarK (gatedSum Tn c ρ β) a t i j = scalarK (subSum Tn c β (aliveAt ρ t)) a t i j := by
      unfold scalarK hessNN
      simp only [(gated_slice Tn c ρ β t).2]
    rw [hg]
    exact scalarK_abs_le hT (hP.2.1 (aliveAt ρ t)) a ht i j
  · intro t₁ ht₁ t₂ ht₂ h12
    have hKdfun : (fun t => Kdsum p Tn c ρ β a t i j) =
        fun t => ∑ α, (Iio (ρ α)).indicator (fun s => scalarKDeriv p (bumpIn Tn (c α) (β α)) a s i j) t :=
      funext fun τ => hKd τ
    have hKint : IntervalIntegrable (fun t => Kdsum p Tn c ρ β a t i j) volume t₁ t₂ := by
      rw [hKdfun]
      have hs := IntervalIntegrable.sum (Finset.univ : Finset (Fin m))
        (fun α _ => hintα α t₁ t₂ ht₁ ht₂ h12)
      have hfe : (∑ α : Fin m, (Iio (ρ α)).indicator
          (fun s => scalarKDeriv p (bumpIn Tn (c α) (β α)) a s i j)) =
          fun t => ∑ α, (Iio (ρ α)).indicator (fun s => scalarKDeriv p (bumpIn Tn (c α) (β α)) a s i j) t := by
        funext t
        simp [Finset.sum_apply]
      rw [← hfe]
      exact hs
    refine ⟨hKint, ?_⟩
    have hKdsum : ∫ t in t₁..t₂, Kdsum p Tn c ρ β a t i j =
        ∑ α, ∫ t in t₁..t₂, (Iio (ρ α)).indicator
          (fun s => scalarKDeriv p (bumpIn Tn (c α) (β α)) a s i j) t := by
      rw [hKdfun]
      exact intervalIntegral.integral_finsetSum (fun α _ => hintα α t₁ t₂ ht₁ ht₂ h12)
    rw [hval t₂, hval t₁, ← Finset.sum_sub_distrib, hKdsum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    exact bump_step (fun s => scalarK (bumpIn Tn (c α) (β α)) a s i j)
      (fun s => scalarKDeriv p (bumpIn Tn (c α) (β α)) a s i j) hT (hac α).1 (hac α).2 (hρ α) ht₁ ht₂ h12

end RepulsiveChaos.StressRest
end
