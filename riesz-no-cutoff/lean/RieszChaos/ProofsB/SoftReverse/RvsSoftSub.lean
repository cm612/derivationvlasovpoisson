module

public import RieszChaos.ProofsB.SoftReverse.RvsSoftCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set

namespace RieszChaos.ProofsB

/-- The first-`k`-marginal total-variation distance at size `N`, time `t`
(the quantity `tvDistPaper` of `eq:softTV`). -/
noncomputable def rvsDistK (S : (N : ℕ) → ℝ → Config N → Config N)
    (fin : Phase → ℝ) (fd : ℕ → ℝ → Phase → ℝ) (M : ℕ) (t : ℝ) (k : ℕ) (hk : k ≤ M) : ℝ :=
  tvDistPaper (marginalLaw (S M) fin t k hk) (productLaw (fd M) t k)

lemma rvsDistK_congr {S : (N : ℕ) → ℝ → Config N → Config N} {fin : Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} {M k k' : ℕ} {t : ℝ} (h : k = k') (hk : k ≤ M)
    (hk' : k' ≤ M) : rvsDistK S fin fd M t k hk = rvsDistK S fin fd M t k' hk' := by
  subst h
  rfl

/-- Finishing lemma: two sequences with the same limit `L` which agree eventually
have distance tending to zero. -/
lemma rvs_finish {D Dk M Mk : ℕ → ℝ} {L : ℝ} (hDk : Tendsto Dk atTop (𝓝 L))
    (hMk : Tendsto Mk atTop (𝓝 L))
    (hev : ∀ᶠ j in atTop, D j = Dk j ∧ M j = Mk j) :
    Tendsto (fun j => |D j - M j|) atTop (𝓝 0) := by
  have h := (hDk.sub hMk).abs
  rw [sub_self, abs_zero] at h
  refine h.congr' ?_
  filter_upwards [hev] with j hj
  rw [hj.1, hj.2]

/-- The core analytic reduction: along a fixed strictly increasing `φ` with
`φ j ≥ 3`, sizes `1 ≤ k j ≤ φ j` and times in `[0,T]`, the distance
`|D_j - softTVMainTerm|` tends to zero, provided the `z`-sequence
`(κ_j/φ_j)√(ℓβ)` has a limit in `[0,∞)` or tends to `∞`. -/
lemma rvs_core_sub {σ B : ℝ} {β : ℝ → ℝ} {T : ℝ} {fin : Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} {S : (N : ℕ) → ℝ → Config N → Config N}
    (φ k : ℕ → ℕ) (t : ℕ → ℝ) (hσ : 0 ≤ σ) (hB0 : 0 ≤ B)
    (hφ : StrictMono φ) (hφ3 : ∀ j, 3 ≤ φ j) (hk : ∀ j, k j ≤ φ j)
    (hk1 : ∀ j, 1 ≤ k j) (ht : ∀ j, t j ∈ softTimeInterval T)
    (hβ0 : ∀ j, 0 ≤ β (t j)) (hβB : ∀ j, β (t j) ≤ B)
    (hP : ∀ j, IsProbabilityMeasure (particleLaw (S (φ j)) fin (t j)))
    (hF : ∀ j, IsProbabilityMeasure (oneParticleMeasure (fd (φ j) (t j))))
    (hseq : RvsSeqStmt σ β T fin fd S)
    (hlim : (∃ a : ℝ, 0 ≤ a ∧ Tendsto (rvsZ σ β φ k t) atTop (𝓝 a)) ∨
      Tendsto (rvsZ σ β φ k t) atTop atTop) :
    Tendsto (fun j => |rvsDistK S fin fd (φ j) (t j) (k j) (hk j)
        - softTVMainTerm σ β (φ j) (k j) (t j)|) atTop (𝓝 0) := by
  have hκφ : ∀ j, rvsKap φ k j ≤ φ j := fun j => rvsKap_le φ k j (hφ3 j) (hk j)
  have hκ1 : ∀ j, 1 ≤ rvsKap φ k j := fun j => le_trans (hk1 j) (rvsKap_ge φ k j)
  have hκfl : ∀ j, (φ j : ℝ) / Real.log (φ j) ≤ (rvsKap φ k j : ℝ) :=
    fun j => rvsKap_ceil_ge φ k j
  obtain ⟨hA, hB⟩ := hseq φ hφ t (rvsKap φ k) hκφ ht hκ1 hκfl
  have hmono : ∀ j, rvsDistK S fin fd (φ j) (t j) (k j) (hk j)
      ≤ rvsDistK S fin fd (φ j) (t j) (rvsKap φ k j) (hκφ j) := by
    intro j
    haveI := hP j
    haveI := hF j
    exact rvs_marg_mono (S (φ j)) fin (fd (φ j)) (t j) (rvsKap_ge φ k j) (hκφ j)
  have hMx : ∀ j, softTVMainTerm σ β (φ j) (k j) (t j)
      = rvsG (((k j : ℝ) / (φ j : ℝ)) * Real.sqrt (softLogScale σ (φ j) * β (t j))) :=
    fun j => rvs_main_eq σ β (φ j) (k j) (t j)
  have hxnn : ∀ j, 0 ≤ ((k j : ℝ) / (φ j : ℝ)) * Real.sqrt (softLogScale σ (φ j) * β (t j)) :=
    fun j => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Real.sqrt_nonneg _)
  have hxz : ∀ j, ((k j : ℝ) / (φ j : ℝ)) * Real.sqrt (softLogScale σ (φ j) * β (t j))
      ≤ rvsZ σ β φ k t j := by
    intro j
    unfold rvsZ
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    gcongr
    exact_mod_cast rvsKap_ge φ k j
  have hc : Tendsto (fun j => 2 * Real.sqrt (σ * B / Real.log (φ j : ℝ))) atTop (𝓝 0) := by
    have hLtop : Tendsto (fun j => Real.log (φ j : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
    have hdiv : Tendsto (fun j => σ * B / Real.log (φ j : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hLtop
    have h1 := ((Real.continuous_sqrt.tendsto 0).comp hdiv).const_mul 2
    simpa using h1
  have hbound : ∀ j, rvsKap φ k j ≠ k j →
      rvsZ σ β φ k t j ≤ 2 * Real.sqrt (σ * B / Real.log (φ j)) :=
    fun j hne => rvsZ_le_of_ne j hσ hB0 (hφ3 j) (hβB j) hne
  rcases hlim with ⟨a, ha0, hzlim⟩ | hzinf
  · have hDκlim := hA a ha0 hzlim
    have hGlim : Tendsto (fun j => rvsG (rvsZ σ β φ k t j)) atTop (𝓝 (rvsG a)) :=
      (rvsG_continuous.tendsto a).comp hzlim
    rcases eq_or_lt_of_le ha0 with h0 | hpos
    · subst h0
      have hG0 : 2 * RieszChaos.Concentration.standardNormalCDF (0 / Real.sqrt 2) - 1 = 0 := by
        rw [zero_div, rvs_Phi_zero]
        norm_num
      have hG0' : rvsG 0 = 0 := by
        unfold rvsG
        exact hG0
      have hDκ0 : Tendsto (fun j => rvsDistK S fin fd (φ j) (t j) (rvsKap φ k j) (hκφ j))
          atTop (𝓝 0) := by
        have h := hDκlim
        rwa [hG0] at h
      have hD0 : Tendsto (fun j => rvsDistK S fin fd (φ j) (t j) (k j) (hk j)) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hDκ0
          (fun j => tvDistPaper_nonneg _ _) hmono
      have hx0 : Tendsto (fun j => ((k j : ℝ) / (φ j : ℝ)) *
          Real.sqrt (softLogScale σ (φ j) * β (t j))) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzlim hxnn hxz
      have hM0 : Tendsto (fun j => rvsG (((k j : ℝ) / (φ j : ℝ)) *
          Real.sqrt (softLogScale σ (φ j) * β (t j)))) atTop (𝓝 0) := by
        have h := (rvsG_continuous.tendsto 0).comp hx0
        rwa [hG0'] at h
      have key : Tendsto (fun j => |rvsDistK S fin fd (φ j) (t j) (k j) (hk j)
          - rvsG (((k j : ℝ) / (φ j : ℝ)) *
            Real.sqrt (softLogScale σ (φ j) * β (t j)))|) atTop (𝓝 0) := by
        simpa using (hD0.sub hM0).abs
      exact Tendsto.congr (fun j => by rw [hMx j]) key
    · have hc' : ∀ᶠ j in atTop, 2 * Real.sqrt (σ * B / Real.log (φ j : ℝ)) < a / 2 :=
        hc.eventually (gt_mem_nhds (half_pos hpos))
      have hz' : ∀ᶠ j in atTop, a / 2 < rvsZ σ β φ k t j :=
        hzlim.eventually (lt_mem_nhds (half_lt_self hpos))
      have heq : ∀ᶠ j in atTop, rvsKap φ k j = k j := by
        filter_upwards [hc', hz'] with j h1 h2
        by_contra hne
        have := hbound j hne
        linarith
      refine rvs_finish hDκlim hGlim ?_
      filter_upwards [heq] with j hj
      refine ⟨rvsDistK_congr hj.symm (hk j) (hκφ j), ?_⟩
      rw [hMx j]
      unfold rvsZ
      rw [hj]
  · have heq : ∀ᶠ j in atTop, rvsKap φ k j = k j := by
      have hc' : ∀ᶠ j in atTop, 2 * Real.sqrt (σ * B / Real.log (φ j : ℝ)) < 1 :=
        hc.eventually (gt_mem_nhds one_pos)
      have hz' : ∀ᶠ j in atTop, 1 < rvsZ σ β φ k t j := hzinf.eventually_gt_atTop 1
      filter_upwards [hc', hz'] with j h1 h2
      by_contra hne
      have := hbound j hne
      linarith
    have hDκlim := hB hzinf
    have hsq2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
    have hGtop : Tendsto rvsG atTop (𝓝 1) := by
      have h1 : Tendsto (fun y : ℝ => 2 * RieszChaos.Concentration.standardNormalCDF
          (y / Real.sqrt 2) - 1) atTop (𝓝 (2 * 1 - 1)) :=
        ((RieszChaos.Concentration.standardNormalCDF_tendsto_atTop.comp
          (tendsto_id.atTop_div_const hsq2)).const_mul 2).sub_const 1
      rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num] at h1
      exact h1
    have hGlim : Tendsto (fun j => rvsG (rvsZ σ β φ k t j)) atTop (𝓝 1) :=
      hGtop.comp hzinf
    refine rvs_finish hDκlim hGlim ?_
    filter_upwards [heq] with j hj
    refine ⟨rvsDistK_congr hj.symm (hk j) (hκφ j), ?_⟩
    rw [hMx j]
    unfold rvsZ
    rw [hj]

end RieszChaos.ProofsB
