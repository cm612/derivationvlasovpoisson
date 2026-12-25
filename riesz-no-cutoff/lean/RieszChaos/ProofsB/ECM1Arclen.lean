module
public import RieszChaos.ProofsB.ECM1Energy
public import RieszChaos.ProofsB.ECM1Geometric

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.M6

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-- **Arc length in a ball, single interval.**  On an interval where `‖X‖ ≤ 2σ`, the
total distance travelled is at most `C(L,T0)·σ`. -/
theorem m4_arclen_interval {X V G : ℝ → Pos} {T0 L σ : ℝ} (hL : 0 < L) (hσ : 0 < σ) (hT0 : 0 < T0)
    (hX : ∀ r ∈ Set.Icc 0 T0, HasDerivWithinAt X (V r) (Set.Icc 0 T0) r)
    (hV : ∀ r ∈ Set.Icc 0 T0, HasDerivWithinAt V (G r) (Set.Icc 0 T0) r)
    (hG : ∀ r ∈ Set.Icc 0 T0, ‖G r‖ ≤ L * ‖X r‖)
    {u w : ℝ} (hu : 0 ≤ u) (hw : w ≤ T0) (huw : u ≤ w)
    (hball : ∀ r ∈ Set.Icc u w, ‖X r‖ ≤ 2 * σ) :
    ∫ r in u..w, ‖V r‖ ≤ (max (12 * Real.sqrt L * T0) 16) * σ := by
  have huw0 : u ∈ Set.Icc 0 T0 := ⟨hu, le_trans huw hw⟩
  have hww0 : w ∈ Set.Icc 0 T0 := ⟨le_trans hu huw, hw⟩
  have hsub : Set.Icc u w ⊆ Set.Icc 0 T0 := fun r hr => ⟨le_trans hu hr.1, le_trans hr.2 hw⟩
  have hVc : ContinuousOn (fun r => ‖V r‖) (Set.Icc u w) := by
    have h1 : ContinuousOn V (Set.Icc u w) :=
      fun r hr => (hV r (hsub hr)).continuousWithinAt.mono hsub
    exact h1.norm
  obtain ⟨r0, hr0, hmax⟩ := isCompact_Icc.exists_isMaxOn (s := Set.Icc u w)
    ⟨u, le_rfl, huw⟩ hVc
  have hVc' : ContinuousOn (fun r => ‖V r‖) (Set.uIcc u w) := by
    rwa [Set.uIcc_of_le huw]
  have hVint : IntervalIntegrable (fun r => ‖V r‖) volume u w := hVc'.intervalIntegrable
  -- the integral is bounded by `M * (w - u)`
  have hMle : ∫ r in u..w, ‖V r‖ ≤ ‖V r0‖ * (w - u) := by
    have h1 : ∫ r in u..w, ‖V r‖ ≤ ∫ r in u..w, (‖V r0‖) := by
      refine intervalIntegral.integral_mono_on huw hVint intervalIntegrable_const ?_
      intro r hr
      exact hmax ⟨hr.1, hr.2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    calc ∫ r in u..w, ‖V r‖ ≤ (w - u) * ‖V r0‖ := h1
      _ = ‖V r0‖ * (w - u) := by ring
  by_cases hM : ‖V r0‖ ≤ 12 * Real.sqrt L * σ
  · refine hMle.trans ?_
    have h1 : ‖V r0‖ * (w - u) ≤ (12 * Real.sqrt L * σ) * T0 := by
      have hwu : w - u ≤ T0 := by linarith
      have hnn : 0 ≤ w - u := by linarith
      calc ‖V r0‖ * (w - u) ≤ (12 * Real.sqrt L * σ) * (w - u) :=
            mul_le_mul_of_nonneg_right hM hnn
        _ ≤ (12 * Real.sqrt L * σ) * T0 :=
            mul_le_mul_of_nonneg_left hwu (by positivity)
    have h2 : (12 * Real.sqrt L * σ) * T0 ≤ (max (12 * Real.sqrt L * T0) 16) * σ := by
      have heq : (12 * Real.sqrt L * σ) * T0 = (12 * Real.sqrt L * T0) * σ := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hσ.le
    exact h1.trans h2
  · push Not at hM
    -- high-speed case
    set M : ℝ := ‖V r0‖ with hMdef
    have hMpos : 0 < M := by
      have h1 : 12 * Real.sqrt L * σ < M := hM
      have h2 : 0 < 12 * Real.sqrt L * σ := by positivity
      linarith
    set K : ℝ := 2 * L * σ with hKdef
    have hKpos : 0 < K := by positivity
    have hGM : ∀ r ∈ Set.Icc u w, ‖G r‖ ≤ K := by
      intro r hr
      refine (hG r (hsub hr)).trans ?_
      have := hball r hr
      have hx0 : 0 ≤ ‖X r‖ := norm_nonneg _
      nlinarith [hL, hσ, hx0]
    -- `V` is `K`-Lipschitz on `[u,w]`
    have hLip : ∀ r ∈ Set.Icc u w, ‖V r - V r0‖ ≤ K * |r - r0| := by
      intro r hr
      rw [← Real.norm_eq_abs]
      exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := V) (f' := G) (s := Set.Icc u w) (x := r0) (y := r)
        (fun x hx => (hV x (hsub hx)).mono hsub) (fun x hx => hGM x hx)
        (convex_Icc u w) hr0 hr
    set hh : ℝ := M / (2 * K) with hhdef
    have hhpos : 0 < hh := by positivity
    -- the crossing bound on the set where `‖V‖ ≥ M/2`
    have hcross : ∀ (a' b' : ℝ), u ≤ a' → a' ≤ b' → b' ≤ w →
        (∀ r ∈ Set.Icc a' b', M / 2 ≤ ‖V r‖) → b' - a' ≤ 16 * σ / M := by
      intro a' b' ha' hab' hb' hfast
      have hsub' : Set.Icc a' b' ⊆ Set.Icc u w := Set.Icc_subset_Icc ha' hb'
      have hsub'' : Set.Icc a' b' ⊆ Set.Icc 0 T0 := fun r hr => hsub (hsub' hr)
      have h := m4_crossing_time_le (X := X) (V := V) (G := G) (a := a') (b := b')
        (A := 2 * σ) (v := M / 2) (M := K) hab' (by positivity) (by positivity) hKpos.le
        (fun r hr => (hX r (hsub'' hr)).mono hsub'')
        (fun r hr => (hV r (hsub'' hr)).mono hsub'')
        (fun r hr => hGM r (hsub' hr))
        (fun r hr => hball r (hsub' hr))
        hfast ?_
      · calc b' - a' ≤ 4 * (2 * σ) / (M / 2) := h
          _ = 16 * σ / M := by field_simp; ring
      · have h1 : 8 * (2 * σ) * K = 32 * L * σ ^ 2 := by rw [hKdef]; ring
        rw [h1]
        have hsq : (12 * Real.sqrt L * σ) ^ 2 = 144 * L * σ ^ 2 := by
          have hL2 : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL.le
          calc (12 * Real.sqrt L * σ) ^ 2 = 144 * σ ^ 2 * Real.sqrt L ^ 2 := by ring
            _ = 144 * σ ^ 2 * L := by rw [hL2]
            _ = 144 * L * σ ^ 2 := by ring
        have hM2 : 144 * L * σ ^ 2 < M ^ 2 := by
          rw [← hsq]
          exact pow_lt_pow_left₀ hM (by positivity) two_ne_zero
        have h2 : (M / 2) ^ 2 = M ^ 2 / 4 := by ring
        rw [h2]
        have hLσ2 : 0 < L * σ ^ 2 := mul_pos hL (by positivity)
        linarith [hM2, hLσ2]
    -- the two sides of `r0`
    have hstep1 : r0 - u < hh := by
      by_contra hge
      push Not at hge
      have hge' : r0 - u ≥ hh := hge
      -- then `[r0 - hh, r0]` lies in `[u,w]` and `‖V‖ ≥ M/2` there
      have hmem : ∀ r ∈ Set.Icc (r0 - hh) r0, r ∈ Set.Icc u w := by
        intro r hr
        refine ⟨by linarith [hr.1, hge'], le_trans hr.2 hr0.2⟩
      have hfast : ∀ r ∈ Set.Icc (r0 - hh) r0, M / 2 ≤ ‖V r‖ := by
        intro r hr
        have h1 : |r - r0| ≤ hh := by
          rw [abs_le]; constructor <;> linarith [hr.1, hr.2]
        have h2 := hLip r (hmem r hr)
        rw [abs_of_nonpos (by linarith [hr.2])] at h2
        have h3 : K * (r0 - r) ≤ M / 2 := by
          have : r0 - r ≤ hh := by linarith [hr.1]
          calc K * (r0 - r) ≤ K * hh := mul_le_mul_of_nonneg_left this hKpos.le
            _ = M / 2 := by rw [hhdef]; field_simp
        have hnorm2 : ‖V r0‖ - ‖V r‖ ≤ ‖V r - V r0‖ := by
          have h := norm_sub_norm_le (V r0) (V r)
          rwa [norm_sub_rev] at h
        linarith [h2, h3, hnorm2]
      have hcb := hcross (r0 - hh) r0 (by linarith [hge', hhpos]) (by linarith) (le_trans hr0.2 (le_refl w)) hfast
      have hlen : r0 - (r0 - hh) = hh := by ring
      rw [hlen] at hcb
      -- `hh ≤ 16σ/M` contradicts `M > 12√Lσ`
      have h1 : K * hh = M / 2 := by rw [hhdef]; field_simp
      have h2 : hh * M = M ^ 2 / (2 * K) := by rw [hhdef]; field_simp
      have h3 : hh * M ≤ 16 * σ := by
        have := mul_le_mul_of_nonneg_right hcb hMpos.le
        rw [div_mul_cancel₀ _ (ne_of_gt hMpos)] at this
        exact this
      have h4 : M ^ 2 / (2 * K) ≤ 16 * σ := by rwa [← h2]
      have h5 : M ^ 2 ≤ 32 * K * σ := by
        rw [div_le_iff₀ (by positivity)] at h4
        linarith [h4]
      rw [hKdef] at h5
      have hsq : (12 * Real.sqrt L * σ) ^ 2 = 144 * L * σ ^ 2 := by
        have hL2 : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL.le
        calc (12 * Real.sqrt L * σ) ^ 2 = 144 * σ ^ 2 * Real.sqrt L ^ 2 := by ring
          _ = 144 * σ ^ 2 * L := by rw [hL2]
          _ = 144 * L * σ ^ 2 := by ring
      have hthis : (12 * Real.sqrt L * σ) ^ 2 < M ^ 2 :=
        pow_lt_pow_left₀ hM (by positivity) two_ne_zero
      have hLσ2 : 0 < L * σ ^ 2 := mul_pos hL (by positivity)
      linarith [hthis, h5, hsq, hLσ2]
    have hstep2 : w - r0 < hh := by
      by_contra hge
      push Not at hge
      have hge' : w - r0 ≥ hh := hge
      have hmem : ∀ r ∈ Set.Icc r0 (r0 + hh), r ∈ Set.Icc u w := by
        intro r hr
        refine ⟨le_trans hr0.1 hr.1, by linarith [hr.2, hge']⟩
      have hfast : ∀ r ∈ Set.Icc r0 (r0 + hh), M / 2 ≤ ‖V r‖ := by
        intro r hr
        have h1 : |r - r0| ≤ hh := by
          rw [abs_le]; constructor <;> linarith [hr.1, hr.2]
        have h2 := hLip r (hmem r hr)
        rw [abs_of_nonneg (by linarith [hr.1])] at h2
        have h3 : K * (r - r0) ≤ M / 2 := by
          have : r - r0 ≤ hh := by linarith [hr.2]
          calc K * (r - r0) ≤ K * hh := mul_le_mul_of_nonneg_left this hKpos.le
            _ = M / 2 := by rw [hhdef]; field_simp
        have hnorm2 : ‖V r0‖ - ‖V r‖ ≤ ‖V r - V r0‖ := by
          have h := norm_sub_norm_le (V r0) (V r)
          rwa [norm_sub_rev] at h
        linarith [h2, h3, hnorm2]
      have hcb := hcross r0 (r0 + hh) hr0.1 (by linarith) (by linarith [hge', hhpos]) hfast
      have hlen : r0 + hh - r0 = hh := by ring
      rw [hlen] at hcb
      have h1 : hh * M = M ^ 2 / (2 * K) := by rw [hhdef]; field_simp
      have h3 : hh * M ≤ 16 * σ := by
        have := mul_le_mul_of_nonneg_right hcb hMpos.le
        rw [div_mul_cancel₀ _ (ne_of_gt hMpos)] at this
        exact this
      have h4 : M ^ 2 / (2 * K) ≤ 16 * σ := by rwa [← h1]
      have h5 : M ^ 2 ≤ 32 * K * σ := by
        rw [div_le_iff₀ (by positivity)] at h4
        linarith [h4]
      rw [hKdef] at h5
      have hsq : (12 * Real.sqrt L * σ) ^ 2 = 144 * L * σ ^ 2 := by
        have hL2 : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL.le
        calc (12 * Real.sqrt L * σ) ^ 2 = 144 * σ ^ 2 * Real.sqrt L ^ 2 := by ring
          _ = 144 * σ ^ 2 * L := by rw [hL2]
          _ = 144 * L * σ ^ 2 := by ring
      have hthis : (12 * Real.sqrt L * σ) ^ 2 < M ^ 2 :=
        pow_lt_pow_left₀ hM (by positivity) two_ne_zero
      have hLσ2 : 0 < L * σ ^ 2 := mul_pos hL (by positivity)
      linarith [hthis, h5, hsq, hLσ2]
    -- hence `[u,w]` is covered by the fast region, and the crossing bound applies
    have hfull : ∀ r ∈ Set.Icc u w, M / 2 ≤ ‖V r‖ := by
      intro r hr
      rcases le_total r r0 with hle | hle
      · have h1 : |r - r0| ≤ hh := by
          rw [abs_le]; constructor <;> linarith [hr.1, hstep1, hle]
        have h2 := hLip r hr
        rw [abs_of_nonpos (by linarith)] at h2
        have h3 : K * (r0 - r) ≤ M / 2 := by
          have : r0 - r ≤ hh := by linarith [hr.1, hstep1]
          calc K * (r0 - r) ≤ K * hh := mul_le_mul_of_nonneg_left this hKpos.le
            _ = M / 2 := by rw [hhdef]; field_simp
        have hnorm2 : ‖V r0‖ - ‖V r‖ ≤ ‖V r - V r0‖ := by
          have h := norm_sub_norm_le (V r0) (V r)
          rwa [norm_sub_rev] at h
        linarith [h2, h3, hnorm2]
      · have h1 : |r - r0| ≤ hh := by
          rw [abs_le]; constructor <;> linarith [hr.2, hstep2, hle]
        have h2 := hLip r hr
        rw [abs_of_nonneg (by linarith)] at h2
        have h3 : K * (r - r0) ≤ M / 2 := by
          have : r - r0 ≤ hh := by linarith [hr.2, hstep2]
          calc K * (r - r0) ≤ K * hh := mul_le_mul_of_nonneg_left this hKpos.le
            _ = M / 2 := by rw [hhdef]; field_simp
        have hnorm2 : ‖V r0‖ - ‖V r‖ ≤ ‖V r - V r0‖ := by
          have h := norm_sub_norm_le (V r0) (V r)
          rwa [norm_sub_rev] at h
        linarith [h2, h3, hnorm2]
    have hfin := hcross u w le_rfl huw le_rfl hfull
    -- `∫ ≤ M * (w - u) ≤ 16σ`
    have h2 : M * (w - u) ≤ 16 * σ := by
      have := mul_le_mul_of_nonneg_left hfin hMpos.le
      rw [mul_div_cancel₀ _ (ne_of_gt hMpos)] at this
      exact this
    refine hMle.trans (h2.trans ?_)
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hσ.le

/-- **Arc length in a ball.**  `∫ ‖V‖ 1_{‖X‖ ≤ σ} ≤ C(L,T₀) σ`. -/
theorem m4_arclen_ball {X V G : ℝ → Pos} {T0 L : ℝ} (hL : 0 < L) (hT0 : 0 < T0)
    (hX : ∀ r ∈ Set.Icc 0 T0, HasDerivWithinAt X (V r) (Set.Icc 0 T0) r)
    (hV : ∀ r ∈ Set.Icc 0 T0, HasDerivWithinAt V (G r) (Set.Icc 0 T0) r)
    (hG : ∀ r ∈ Set.Icc 0 T0, ‖G r‖ ≤ L * ‖X r‖)
    {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T0) (hst : s ≤ t) :
    ∀ σ : ℝ, 0 < σ →
      ∫ r in s..t, (‖V r‖ * (if ‖X r‖ ≤ σ then (1:ℝ) else 0)) ≤
        ((Nat.ceil (T0 * Real.sqrt (2 * L)) + 2 : ℕ) : ℝ) * max (12 * Real.sqrt L * T0) 16 * σ := by
  classical
  set N : ℕ := Nat.ceil (T0 * Real.sqrt (2 * L)) + 2 with hNdef
  have hNgt : (t - s) * Real.sqrt (2 * L) < (N : ℝ) := by
    have h1 : T0 * Real.sqrt (2 * L) ≤ (Nat.ceil (T0 * Real.sqrt (2 * L)) : ℝ) :=
      Nat.le_ceil _
    have h2 : (t - s) * Real.sqrt (2 * L) ≤ T0 * Real.sqrt (2 * L) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    have h3 : (N : ℝ) = (Nat.ceil (T0 * Real.sqrt (2 * L)) : ℝ) + 2 := by
      simp [hNdef]
    linarith
  have hNpos : 0 < N := by omega
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  intro σ hσ
  have hNe : ((Nat.ceil (T0 * Real.sqrt (2 * L)) + 2 : ℕ) : ℝ) = (N : ℝ) := by rw [hNdef]
  rw [hNe]
  have hsub0 : Set.Icc s t ⊆ Set.Icc 0 T0 := fun r hr => ⟨le_trans hs hr.1, le_trans hr.2 ht⟩
  have hXc : ContinuousOn X (Set.Icc s t) :=
    fun r hr => (hX r (hsub0 hr)).continuousWithinAt.mono hsub0
  have hVc : ContinuousOn (fun r => ‖V r‖) (Set.Icc s t) := by
    have h1 : ContinuousOn V (Set.Icc s t) :=
      fun r hr => (hV r (hsub0 hr)).continuousWithinAt.mono hsub0
    exact h1.norm
  -- partition
  set hh : ℝ := (t - s) / N with hhdef
  have hhh0 : 0 ≤ hh := by positivity
  have hNhh : (N : ℝ) * hh = t - s := by
    rw [hhdef]; field_simp
  have hstep_lt : hh < 1 / Real.sqrt (2 * L) := by
    have hsqrt : 0 < Real.sqrt (2 * L) := Real.sqrt_pos.mpr (by positivity)
    rw [lt_div_iff₀ hsqrt]
    have h1 : hh * Real.sqrt (2 * L) = (t - s) * Real.sqrt (2 * L) / N := by
      rw [hhdef]; ring
    rw [h1, div_lt_one hNposR]
    exact hNgt
  set a : ℕ → ℝ := fun i => s + i * hh with hadef
  have ha0 : a 0 = s := by simp [hadef]
  have haN : a N = t := by
    simp only [hadef]
    rw [hNhh]
    ring
  have ha_mono : Monotone a := by
    intro i j hij
    simp only [hadef]
    have hle : (i : ℝ) * hh ≤ (j : ℝ) * hh :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hhh0
    linarith
  -- integrability and boundedness of the summand
  set g : ℝ → ℝ := fun r => ‖V r‖ * (if ‖X r‖ ≤ σ then (1:ℝ) else 0) with hgdef
  obtain ⟨MV, hMV⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := fun r : ℝ => ‖V r‖) hVc
  have hMV0 : 0 ≤ MV := by
    have h1 := hMV s ⟨le_rfl, hst⟩
    simp only [norm_norm] at h1
    exact le_trans (norm_nonneg _) h1
  have hEclosed : IsClosed (Set.Icc s t ∩ {r : ℝ | ‖X r‖ ≤ σ}) := by
    refine ContinuousOn.preimage_isClosed_of_isClosed (f := fun r : ℝ => ‖X r‖) ?_ isClosed_Icc
      isClosed_Iic
    exact hXc.norm
  have hVasm' : AEStronglyMeasurable (fun r : ℝ => ‖V r‖) (volume.restrict (Set.Icc s t)) :=
    hVc.aestronglyMeasurable measurableSet_Icc
  have hEasm : AEStronglyMeasurable ((Set.Icc s t ∩ {r : ℝ | ‖X r‖ ≤ σ}).indicator
      (fun r : ℝ => ‖V r‖)) (volume.restrict (Set.Icc s t)) :=
    hVasm'.indicator hEclosed.measurableSet
  have hgeq : Set.EqOn g ((Set.Icc s t ∩ {r : ℝ | ‖X r‖ ≤ σ}).indicator (fun r : ℝ => ‖V r‖))
      (Set.Icc s t) := by
    intro r hr
    simp only [hgdef, Set.indicator, Set.mem_inter_iff, Set.mem_setOf_eq, hr, true_and]
    by_cases h : ‖X r‖ ≤ σ <;> simp [h]
  have hg_asm : AEStronglyMeasurable g (volume.restrict (Set.Icc s t)) :=
    hEasm.congr (ae_restrict_of_forall_mem measurableSet_Icc (fun x hx => (hgeq hx).symm))
  have hg_int : IntervalIntegrable g volume s t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
    refine Integrable.of_bound ?_ MV ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => ?_)
    · exact hg_asm.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Icc_self) le_rfl)
    · have hmem : r ∈ Set.Icc s t := ⟨le_of_lt hr.1, hr.2⟩
      have h1 : ‖V r‖ ≤ MV := by
        have := hMV r hmem
        simpa using this
      rw [hgdef]
      have h2 : |if ‖X r‖ ≤ σ then (1:ℝ) else 0| ≤ 1 := by
        split_ifs <;> norm_num
      calc ‖‖V r‖ * (if ‖X r‖ ≤ σ then (1:ℝ) else 0)‖
          = ‖V r‖ * |if ‖X r‖ ≤ σ then (1:ℝ) else 0| := by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]
        _ ≤ MV * 1 := mul_le_mul h1 h2 (abs_nonneg _) hMV0
        _ = MV := mul_one _
  -- block bounds
  have hblock : ∀ k < N, ∫ r in a k..a (k + 1), g r ≤ max (12 * Real.sqrt L * T0) 16 * σ := by
    intro k hk
    have hak : a k ≤ a (k + 1) := ha_mono (Nat.le_succ k)
    have hk_mem : a k ∈ Set.Icc s t := by
      refine ⟨?_, ?_⟩
      · rw [← ha0]; exact ha_mono (Nat.zero_le k)
      · exact le_trans (ha_mono (Nat.le_of_lt hk)) (le_of_eq haN)
    have hk1_mem : a (k + 1) ∈ Set.Icc s t := by
      refine ⟨?_, ?_⟩
      · exact le_trans (le_of_eq ha0.symm) (ha_mono (Nat.zero_le (k + 1)))
      · exact le_trans (ha_mono (Nat.succ_le_of_lt hk)) (le_of_eq haN)
    have hJsub : Set.Icc (a k) (a (k+1)) ⊆ Set.Icc s t := fun r hr =>
      ⟨le_trans hk_mem.1 hr.1, le_trans hr.2 hk1_mem.2⟩
    -- integrability on this block
    have hint : IntervalIntegrable g volume (a k) (a (k+1)) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hak]
      refine Integrable.of_bound ?_ MV ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => ?_)
      · exact hg_asm.mono_measure (Measure.restrict_mono
          (fun x (hx : x ∈ Set.Ioc (a k) (a (k+1))) => hJsub (⟨le_of_lt hx.1, hx.2⟩ : x ∈ Set.Icc (a k) (a (k+1)))) le_rfl)
      · have hmem : r ∈ Set.Icc s t := hJsub ⟨le_of_lt hr.1, hr.2⟩
        have h1 : ‖V r‖ ≤ MV := by simpa using hMV r hmem
        rw [hgdef]
        have h2 : |if ‖X r‖ ≤ σ then (1:ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
        calc ‖‖V r‖ * (if ‖X r‖ ≤ σ then (1:ℝ) else 0)‖
            = ‖V r‖ * |if ‖X r‖ ≤ σ then (1:ℝ) else 0| := by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]
          _ ≤ MV * 1 := mul_le_mul h1 h2 (abs_nonneg _) hMV0
          _ = MV := mul_one _
    by_cases hne : (Set.Icc (a k) (a (k+1)) ∩ {r : ℝ | ‖X r‖ ≤ σ}).Nonempty
    · -- nonempty: take the extreme points of the visit
      set Ek := Set.Icc (a k) (a (k+1)) ∩ {r : ℝ | ‖X r‖ ≤ σ} with hEk
      have hEkc : IsCompact Ek := by
        have hcl : IsClosed Ek := by
          refine ContinuousOn.preimage_isClosed_of_isClosed (f := fun r : ℝ => ‖X r‖) ?_
            isClosed_Icc isClosed_Iic
          exact (hVc.norm |> fun _ => (hXc.mono hJsub).norm)
        exact isCompact_Icc.of_isClosed_subset hcl Set.inter_subset_left
      obtain ⟨p, hp_mem, hp_min⟩ := hEkc.exists_isMinOn hne continuousOn_id
      obtain ⟨q, hq_mem, hq_max⟩ := hEkc.exists_isMaxOn hne continuousOn_id
      have hpq : p ≤ q := by
        have := hp_min hq_mem
        simpa using this
      have hpq_sub : Ek ⊆ Set.Icc p q := by
        intro r hr
        exact ⟨by simpa using hp_min hr, by simpa using hq_max hr⟩
      have hpX : ‖X p‖ ≤ σ := hp_mem.2
      have hqX : ‖X q‖ ≤ σ := hq_mem.2
      have hpJ : p ∈ Set.Icc s t := hJsub hp_mem.1
      have hqJ : q ∈ Set.Icc s t := hJsub hq_mem.1
      have hlen_lt : q - p < 2 / Real.sqrt (2 * L) := by
        have h1 : q - p ≤ a (k+1) - a k := by
          linarith [hp_mem.1.1, hp_mem.1.2, hq_mem.1.1, hq_mem.1.2]
        have h2 : a (k+1) - a k = hh := by simp only [hadef]; push_cast; ring
        rw [h2] at h1
        have h3 : 1 / Real.sqrt (2 * L) < 2 / Real.sqrt (2 * L) := by
          have hsqrt : 0 < Real.sqrt (2 * L) := Real.sqrt_pos.mpr (by positivity)
          apply div_lt_div_of_pos_right _ hsqrt
          norm_num
        linarith
      -- Sturm: `‖X‖ < 2σ` on the open interval
      have hpq_block : Set.Icc p q ⊆ Set.Icc (a k) (a (k+1)) :=
        fun r hr => ⟨le_trans hp_mem.1.1 hr.1, le_trans hr.2 hq_mem.1.2⟩
      have hlt : ∀ c ∈ Set.Ioo p q, ‖X c‖ < 2 * σ := by
        intro c hc
        by_contra hge
        push Not at hge
        have hsubpq : Set.Icc p q ⊆ Set.Icc 0 T0 := hpq_block.trans (hJsub.trans hsub0)
        have hsep := m4_sturm_sep (X := X) (V := V) (G := G) (a := p) (b := q) (c := c)
          (A := σ) hL hσ hpq hc.1.le hc.2.le
          (fun r hr => (hX r (hsubpq hr)).mono hsubpq)
          (fun r hr => (hV r (hsubpq hr)).mono hsubpq)
          (fun r hr => hG r (hsubpq hr))
          hpX hge hqX
        linarith
      -- hence `‖X‖ ≤ 2σ` on `[p,q]`
      have hball : ∀ r ∈ Set.Icc p q, ‖X r‖ ≤ 2 * σ := by
        intro r hr
        rcases eq_or_lt_of_le hr.1 with h | h
        · rw [← h]; exact hpX.trans (by linarith)
        · rcases eq_or_lt_of_le hr.2 with h2 | h2
          · rw [h2]; exact hqX.trans (by linarith)
          · exact le_of_lt (hlt r ⟨h, h2⟩)
      have harc := m4_arclen_interval (X := X) (V := V) (G := G) (T0 := T0) (L := L) (σ := σ)
        hL hσ hT0 hX hV hG (le_trans hs hpJ.1) (le_trans hqJ.2 ht) hpq hball
      -- compare the block integral with `∫_p^q ‖V‖`
      have hmaj_asm : AEStronglyMeasurable
          (fun r : ℝ => if r ∈ Set.Icc p q then ‖V r‖ else 0)
          (volume.restrict (Set.Icc (a k) (a (k+1)))) := by
        have hbas : AEStronglyMeasurable (fun r : ℝ => ‖V r‖)
            (volume.restrict (Set.Icc s t)) := hVc.aestronglyMeasurable measurableSet_Icc
        have hind : AEStronglyMeasurable
            ((Set.Icc p q).indicator (fun r : ℝ => ‖V r‖)) (volume.restrict (Set.Icc s t)) :=
          hbas.indicator measurableSet_Icc
        have heq : (fun r : ℝ => if r ∈ Set.Icc p q then ‖V r‖ else 0)
            = (Set.Icc p q).indicator (fun r : ℝ => ‖V r‖) := by
          funext r; by_cases h : r ∈ Set.Icc p q <;> simp [Set.indicator, h]
        rw [heq]
        exact hind.mono_measure (Measure.restrict_mono hJsub le_rfl)
      have hmaj_int : IntervalIntegrable
          (fun r : ℝ => if r ∈ Set.Icc p q then ‖V r‖ else 0) volume (a k) (a (k+1)) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hak]
        refine Integrable.of_bound ?_ MV (ae_of_all _ fun r => ?_)
        · exact hmaj_asm.mono_measure (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
        · by_cases h : r ∈ Set.Icc p q
          · rw [if_pos h]
            have h1 : ‖V r‖ ≤ MV := by
              have := hMV r (hJsub (hpq_block h))
              simpa using this
            rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
            exact h1
          · rw [if_neg h, norm_zero]
            exact hMV0
      have hmono : ∫ r in a k..a (k+1), g r ≤ ∫ r in p..q, ‖V r‖ := by
        have hle : ∫ r in a k..a (k+1), g r ≤
            ∫ r in a k..a (k+1), (fun r : ℝ => if r ∈ Set.Icc p q then ‖V r‖ else 0) r := by
          refine intervalIntegral.integral_mono_on hak hint hmaj_int (fun r hr => ?_)
          have hrJ : r ∈ Set.Icc s t := hJsub hr
          by_cases h : r ∈ Set.Icc p q
          · rw [if_pos h]
            exact mul_le_of_le_one_right (norm_nonneg _) (by split_ifs <;> norm_num)
          · have hXgt : ¬ ‖X r‖ ≤ σ := fun hle => h (hpq_sub ⟨hr, hle⟩)
            have hgr : g r = 0 := by
              rw [hgdef]; simp [hXgt]
            rw [hgr, if_neg h]
        have hpq_int : IntervalIntegrable
            (fun r : ℝ => if r ∈ Set.Icc p q then ‖V r‖ else 0) volume p q := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpq]
          refine Integrable.of_bound ?_ MV (ae_of_all _ fun r => ?_)
          · have hbas : AEStronglyMeasurable (fun r : ℝ => ‖V r‖)
                (volume.restrict (Set.Icc s t)) := hVc.aestronglyMeasurable measurableSet_Icc
            have hind : AEStronglyMeasurable
                ((Set.Icc p q).indicator (fun r : ℝ => ‖V r‖)) (volume.restrict (Set.Icc s t)) :=
              hbas.indicator measurableSet_Icc
            have heq : (fun r : ℝ => if r ∈ Set.Icc p q then ‖V r‖ else 0)
                = (Set.Icc p q).indicator (fun r : ℝ => ‖V r‖) := by
              funext r; by_cases h : r ∈ Set.Icc p q <;> simp [Set.indicator, h]
            rw [heq]
            refine hind.mono_measure (Measure.restrict_mono ?_ le_rfl)
            intro x hx
            exact hJsub ⟨le_trans hp_mem.1.1 (le_of_lt hx.1), le_trans hx.2 hq_mem.1.2⟩
          · by_cases h : r ∈ Set.Icc p q
            · rw [if_pos h]
              have h1 : ‖V r‖ ≤ MV := by
                have := hMV r (hJsub ⟨le_trans hp_mem.1.1 h.1, le_trans h.2 hq_mem.1.2⟩)
                simpa using this
              rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
              exact h1
            · rw [if_neg h, norm_zero]
              exact hMV0
        -- identification of the majorant integral with `∫_p^q ‖V‖`
        have hFint : ∀ {u v : ℝ}, u ∈ Set.Icc (a k) (a (k+1)) → v ∈ Set.Icc (a k) (a (k+1)) → u ≤ v →
            IntervalIntegrable (fun r : ℝ => ‖V r‖) volume u v := by
          intro u v hu hv huv
          have hcu : ContinuousOn (fun r : ℝ => ‖V r‖) (Set.Icc u v) :=
            hVc.mono (fun r hr => hJsub ⟨le_trans hu.1 hr.1, le_trans hr.2 hv.2⟩)
          rw [← Set.uIcc_of_le huv] at hcu
          exact hcu.intervalIntegrable
        have hae_p : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ p := by
          rw [ae_iff]
          simpa using (volume_singleton (a := p))
        set A : ℝ → ℝ := fun r => if r ≤ q then ‖V r‖ else 0 with hAdef
        set B : ℝ → ℝ := fun r => if r < p then ‖V r‖ else 0 with hBdef
        set C : ℝ → ℝ := fun r => if r ≤ p then ‖V r‖ else 0 with hCdef
        have hAB : (fun r : ℝ => if r ∈ Set.Icc p q then ‖V r‖ else 0)
            = fun r => A r - B r := by
          funext r
          simp only [hAdef, hBdef, Set.mem_Icc]
          by_cases h1 : r ≤ q <;> by_cases h2 : r < p <;> simp [h1, h2] <;> linarith
        have hint_ind : ∀ S : Set ℝ, MeasurableSet S →
            IntervalIntegrable (fun r : ℝ => if r ∈ S then ‖V r‖ else 0) volume (a k) (a (k+1)) := by
          intro S hS
          have hasm : AEStronglyMeasurable (fun r : ℝ => if r ∈ S then ‖V r‖ else 0)
              (volume.restrict (Set.Icc (a k) (a (k+1)))) := by
            have hbas : AEStronglyMeasurable (fun r : ℝ => ‖V r‖)
                (volume.restrict (Set.Icc s t)) := hVc.aestronglyMeasurable measurableSet_Icc
            have hind : AEStronglyMeasurable (S.indicator (fun r : ℝ => ‖V r‖))
                (volume.restrict (Set.Icc s t)) := hbas.indicator hS
            have heq : (fun r : ℝ => if r ∈ S then ‖V r‖ else 0)
                = S.indicator (fun r : ℝ => ‖V r‖) := by
              funext r; by_cases h : r ∈ S <;> simp [Set.indicator, h]
            rw [heq]
            exact hind.mono_measure (Measure.restrict_mono hJsub le_rfl)
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hak]
          refine Integrable.of_bound ?_ MV ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => ?_)
          · exact hasm.mono_measure (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
          · by_cases h : r ∈ S
            · rw [if_pos h, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
              have hmem := hMV r (hJsub ⟨le_of_lt hr.1, hr.2⟩)
              simpa using hmem
            · rw [if_neg h, norm_zero]; exact hMV0
        have hAint : IntervalIntegrable A volume (a k) (a (k+1)) := by
          have h := hint_ind (Set.Iic q) measurableSet_Iic
          have heq : A = fun r : ℝ => if r ∈ Set.Iic q then ‖V r‖ else 0 := by
            funext r; rw [hAdef]; simp [Set.mem_Iic]
          rw [heq]; exact h
        have hBint : IntervalIntegrable B volume (a k) (a (k+1)) := by
          have h := hint_ind (Set.Iio p) measurableSet_Iio
          have heq : B = fun r : ℝ => if r ∈ Set.Iio p then ‖V r‖ else 0 := by
            funext r; rw [hBdef]; simp [Set.mem_Iio]
          rw [heq]; exact h
        have hA_eq : ∫ r in a k..a (k+1), A r = ∫ r in a k..q, ‖V r‖ := by
          have h1 := intervalIntegral.integral_indicator (μ := volume)
            (f := fun r : ℝ => ‖V r‖) (a₁ := a k) (a₂ := q) (a₃ := a (k+1)) hq_mem.1
          have heq : A = Set.indicator {x : ℝ | x ≤ q} (fun r : ℝ => ‖V r‖) := by
            funext r; rw [hAdef]; simp [Set.indicator]
          rw [heq]; exact h1
        have hC_eq : ∫ r in a k..a (k+1), C r = ∫ r in a k..p, ‖V r‖ := by
          have h1 := intervalIntegral.integral_indicator (μ := volume)
            (f := fun r : ℝ => ‖V r‖) (a₁ := a k) (a₂ := p) (a₃ := a (k+1)) hp_mem.1
          have heq : C = Set.indicator {x : ℝ | x ≤ p} (fun r : ℝ => ‖V r‖) := by
            funext r; rw [hCdef]; simp [Set.indicator]
          rw [heq]; exact h1
        have hB_eqC : ∫ r in a k..a (k+1), B r = ∫ r in a k..a (k+1), C r := by
          refine intervalIntegral.integral_congr_ae (f := B) (g := C) ?_
          filter_upwards [hae_p] with r hrp _
          show (if r < p then ‖V r‖ else 0) = (if r ≤ p then ‖V r‖ else 0)
          by_cases h : r < p
          · rw [if_pos h, if_pos (le_of_lt h)]
          · have h2 : ¬ r ≤ p := by
              intro hle
              rcases lt_or_eq_of_le hle with hlt | heq
              · exact h hlt
              · exact hrp heq
            rw [if_neg h, if_neg h2]
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (f := fun r : ℝ => ‖V r‖) (μ := volume)
          (hFint (u := a k) (v := p) ⟨le_rfl, hak⟩ hp_mem.1 hp_mem.1.1)
          (hFint (u := p) (v := q) hp_mem.1 hq_mem.1 hpq)
        have hmaj_eq : ∫ r in a k..a (k+1),
              (fun r : ℝ => if r ∈ Set.Icc p q then ‖V r‖ else 0) r
            = ∫ r in p..q, ‖V r‖ := by
          calc ∫ r in a k..a (k+1), (fun r : ℝ => if r ∈ Set.Icc p q then ‖V r‖ else 0) r
              = ∫ r in a k..a (k+1), (A r - B r) := by rw [hAB]
            _ = (∫ r in a k..a (k+1), A r) - (∫ r in a k..a (k+1), B r) :=
                intervalIntegral.integral_sub hAint hBint
            _ = (∫ r in a k..q, ‖V r‖) - (∫ r in a k..p, ‖V r‖) := by
                rw [hA_eq, hB_eqC, hC_eq]
            _ = ∫ r in p..q, ‖V r‖ := by linarith [hadd]
        exact hle.trans hmaj_eq.le
      exact hmono.trans harc
    · -- empty visit: `g = 0` on the block
      have hzero : ∀ r ∈ Set.Icc (a k) (a (k+1)), g r = 0 := by
        intro r hr
        rw [hgdef]
        have : ¬ ‖X r‖ ≤ σ := by
          intro h
          exact hne ⟨r, hr, h⟩
        simp [this]
      have h0 : ∫ r in a k..a (k+1), g r = 0 := by
        have hcongr : ∫ r in a k..a (k+1), g r
            = ∫ r in a k..a (k+1), (fun _ : ℝ => (0:ℝ)) r := by
          refine intervalIntegral.integral_congr (fun r hr => ?_)
          rw [Set.uIcc_of_le hak] at hr
          exact hzero r hr
        rw [hcongr]
        simp
      rw [h0]
      positivity
  -- sum over the blocks
  have hsum : ∑ k ∈ Finset.range N, ∫ r in a k..a (k + 1), g r = ∫ r in s..t, g r := by
    have h1 := intervalIntegral.sum_integral_adjacent_intervals (f := g) (a := a) (n := N)
      (fun k hk => by
        have hak : a k ≤ a (k + 1) := ha_mono (Nat.le_succ k)
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hak]
        have haeI : ∀ᵐ r ∂(volume.restrict (Set.Ioc (a k) (a (k+1)))),
            r ∈ Set.Ioc (a k) (a (k+1)) := ae_restrict_mem measurableSet_Ioc
        refine Integrable.of_bound ?_ MV (haeI.mono fun r hr => ?_)
        · have hk_mem : a k ∈ Set.Icc s t := by
            refine ⟨?_, ?_⟩
            · rw [← ha0]; exact ha_mono (Nat.zero_le k)
            · exact le_trans (ha_mono (Nat.le_of_lt hk)) (le_of_eq haN)
          have hk1_mem : a (k + 1) ∈ Set.Icc s t := by
            refine ⟨?_, ?_⟩
            · exact le_trans (le_of_eq ha0.symm) (ha_mono (Nat.zero_le (k + 1)))
            · exact le_trans (ha_mono (Nat.succ_le_of_lt hk)) (le_of_eq haN)
          exact hg_asm.mono_measure (Measure.restrict_mono
            (fun x (hx : x ∈ Set.Ioc (a k) (a (k+1))) =>
              (⟨le_trans hk_mem.1 (le_of_lt hx.1), le_trans hx.2 hk1_mem.2⟩ : x ∈ Set.Icc s t)) le_rfl)
        · have hr1 : a 0 ≤ a k := ha_mono (Nat.zero_le k)
          have hr2 : a (k + 1) ≤ a N := ha_mono (Nat.succ_le_of_lt hk)
          have hmem : r ∈ Set.Icc s t := by
            rw [ha0] at hr1; rw [haN] at hr2
            exact ⟨le_trans hr1 (le_of_lt hr.1), le_trans hr.2 hr2⟩
          have h1 : ‖V r‖ ≤ MV := by simpa using hMV r hmem
          rw [hgdef]
          have h2 : |if ‖X r‖ ≤ σ then (1:ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
          calc ‖‖V r‖ * (if ‖X r‖ ≤ σ then (1:ℝ) else 0)‖
              = ‖V r‖ * |if ‖X r‖ ≤ σ then (1:ℝ) else 0| := by
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]
            _ ≤ MV * 1 := mul_le_mul h1 h2 (abs_nonneg _) hMV0
            _ = MV := mul_one _)
    rw [ha0, haN] at h1
    exact h1
  rw [← hsum]
  calc ∑ k ∈ Finset.range N, ∫ r in a k..a (k + 1), g r
      ≤ ∑ k ∈ Finset.range N, (max (12 * Real.sqrt L * T0) 16 * σ) := by
        apply Finset.sum_le_sum
        intro k hk
        exact hblock k (Finset.mem_range.mp hk)
    _ = (N : ℝ) * (max (12 * Real.sqrt L * T0) 16 * σ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (N : ℝ) * max (12 * Real.sqrt L * T0) 16 * σ := by ring

end RieszChaos.ProofsB.M6
