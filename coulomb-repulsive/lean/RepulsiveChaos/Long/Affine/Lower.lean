module
public import RepulsiveChaos.Long.Group.Observer

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Classical

/-- A predecessor time of a centre is the time of another centre with the same anchor. -/
theorem prev_centre_of {n : ℕ} (p : StressParams) (a : StressPaths n) (H s rho : ℝ)
    (fam : CentreFamily n) (hfam : fam.Valid p a H s rho) (q : Fin fam.count) (t : ℝ)
    (ht : (fam.centre q).previous = some t) :
    ∃ q'' : Fin fam.count, (fam.centre q'').time = t ∧
      (fam.centre q'').anchor = (fam.centre q).anchor := by
  obtain ⟨hltq, hretq, hlongq, hcleanq, -⟩ := hfam.2.1 q
  obtain ⟨m, -, seq, -, hsame, hfirst, -, hstep⟩ :=
    hfam.2.2 _ _ _ hltq hretq hlongq hcleanq
  obtain ⟨r0, hr0⟩ := (hsame q).1 ⟨rfl, rfl, rfl⟩
  have hr0ne : r0.val ≠ 0 := by
    intro h0
    have h1 := (hfirst r0 h0).2
    rw [hr0, ht] at h1
    simp at h1
  obtain ⟨r, hr⟩ : ∃ r : Fin m, r.val + 1 = r0.val :=
    ⟨⟨r0.val - 1, by have := r0.isLt; omega⟩, by show r0.val - 1 + 1 = r0.val; omega⟩
  obtain ⟨-, -, hprevEq⟩ := hstep r r0 hr.symm
  rw [hr0, ht] at hprevEq
  have htt : t = (fam.centre (seq r)).time := Option.some.inj hprevEq
  obtain ⟨hana, -, -⟩ := (hsame (seq r)).2 ⟨r, rfl⟩
  exact ⟨seq r, htt.symm, hana⟩

/-- (AF1) Each centre, and each recorded predecessor time, carries a probability observation law
supported on the filter. The ball hypothesis is `ObservationLower` written out. -/
theorem centre_normalization (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ H s rho,
    (StressData p a ∧ full.Valid p a ∧ speedScale p H ∧ s ∈ Icc 0 p.T ∧
      rho ∈ Icc (1/2:ℝ) 1 ∧ negativeTentBudget p a full H s rho) →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho →
    (∀ q, observations p a H s (fam.centre q).time (fam.centre q).anchor
        {y | scaledR a H y.1 (fam.centre q).anchor y.2 ≤ observationRadius p c} ≤
        ENNReal.ofReal obsKappa) →
    ∀ q : Fin fam.count,
      (IsProbabilityMeasure (normalizedObservation p a H s (fam.centre q).time c (fam.centre q).anchor) ∧
        normalizedObservation p a H s (fam.centre q).time c (fam.centre q).anchor
          (observationFilter p a H s (fam.centre q).time c (fam.centre q).anchor)ᶜ = 0) ∧
      ∀ t, (fam.centre q).previous = some t →
        IsProbabilityMeasure (normalizedObservation p a H s t c (fam.centre q).anchor) ∧
        normalizedObservation p a H s t c (fam.centre q).anchor
          (observationFilter p a H s t c (fam.centre q).anchor)ᶜ = 0 := by
  obtain ⟨N₀, hN⟩ := observation_normalization D Delta sigma B c hD hDelta hσ hσ' hB hc
  refine ⟨N₀, fun {n} p a hfix hN0 full H s rho hL fam hfam hball q => ?_⟩
  have hsd := hL.1
  have hspeed := hL.2.2.1
  have hs0 := hL.2.2.2.1
  have hrho := hL.2.2.2.2.1
  have hgen : ∀ q' : Fin fam.count, ∀ τ ∈ Icc (fam.centre q').passage.1 (fam.centre q').passage.2,
      observations p a H s τ (fam.centre q').anchor
        {y | scaledR a H y.1 (fam.centre q').anchor y.2 ≤ observationRadius p c} ≤
        ENNReal.ofReal obsKappa →
      IsProbabilityMeasure (normalizedObservation p a H s τ c (fam.centre q').anchor) ∧
      normalizedObservation p a H s τ c (fam.centre q').anchor
        (observationFilter p a H s τ c (fam.centre q').anchor)ᶜ = 0 := by
    intro q' τ hτ hb
    obtain ⟨hlt', hret', hlong', hclean', -⟩ := hfam.2.1 q'
    have := hN p a hfix hN0 hsd H s rho hspeed hs0 hrho _ _ _ hlt' hret' hlong' hclean' τ hτ hb
    exact ⟨this.2.1, this.2.2⟩
  have hmemq : (fam.centre q).time ∈ Icc (fam.centre q).passage.1 (fam.centre q).passage.2 := by
    obtain ⟨-, -, -, -, hm⟩ := hfam.2.1 q
    exact hm
  refine ⟨hgen q _ hmemq (hball q), ?_⟩
  intro t ht
  obtain ⟨q'', htime, hanc⟩ := prev_centre_of p a H s rho fam hfam q t ht
  obtain ⟨-, -, -, -, hm2⟩ := hfam.2.1 q''
  have hmem : t ∈ Icc (fam.centre q'').passage.1 (fam.centre q'').passage.2 := by
    rw [← htime]; exact hm2
  have hb : observations p a H s t (fam.centre q'').anchor
      {y | scaledR a H y.1 (fam.centre q'').anchor y.2 ≤ observationRadius p c} ≤
      ENNReal.ofReal obsKappa := by
    rw [← htime]; exact hball q''
  have hfin := hgen q'' t hmem hb
  rw [hanc] at hfin
  exact hfin

/-- (AF2) Tent-point times are interior. -/
theorem tentpoint_time_interior (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ H s rho,
    (StressData p a ∧ full.Valid p a ∧ speedScale p H ∧ s ∈ Icc 0 p.T ∧
      rho ∈ Icc (1/2:ℝ) 1 ∧ negativeTentBudget p a full H s rho) →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ∀ K ∈ groupKeys p a H s fam,
      ∀ z ∈ groupTentPoints p a H s fam K, z.2 ∈ groupInterior p a H s fam K := by
  obtain ⟨N₀, hi⟩ := group_inner_contains D Delta sigma B hD hDelta hσ hσ' hB
  refine ⟨N₀, fun {n} p a hfix hN full H s rho hL fam hfam K hK z hz => ?_⟩
  have hsub := hi p a hfix hN full H s rho hL fam hfam K hK
  obtain ⟨hsd, -, hspeed, hs0, -, -⟩ := hL
  obtain ⟨hb, -, -⟩ := group_tent_point_bounds p a hsd H s rho hspeed hs0 fam hfam K z hz
  have hU : 0 ≤ heightUnit K.scale := by unfold heightUnit; positivity
  apply hsub
  rw [Set.mem_Icc]
  have := abs_le.1 hb
  constructor <;> linarith [this.1, this.2]

/-- (AC1) The velocity weight is `e^{C0}`-Lipschitz in the log. -/
theorem velocityWeight_ratio {w w' : Pos} {C0 : ℝ} (h : ‖w - w'‖ ≤ C0) :
    velocityWeight w ≤ Real.exp C0 * velocityWeight w' := by
  unfold velocityWeight
  have hC0 : 0 ≤ C0 := le_trans (norm_nonneg _) h
  have hnw : ‖w'‖ ≤ ‖w‖ + C0 := by
    have := norm_sub_norm_le w' w
    rw [norm_sub_rev w' w] at this
    linarith
  have hA0 : ‖w‖ ≤ Real.sqrt (1 + ‖w‖^2) := by
    calc ‖w‖ = Real.sqrt (‖w‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (1 + ‖w‖^2) := Real.sqrt_le_sqrt (by linarith)
  have hA2 : (Real.sqrt (1 + ‖w‖^2))^2 = 1 + ‖w‖^2 := Real.sq_sqrt (by positivity)
  have hsq2 : ‖w'‖^2 ≤ (‖w‖ + C0)^2 := pow_le_pow_left₀ (norm_nonneg _) hnw 2
  have hAC : 0 ≤ Real.sqrt (1 + ‖w‖^2) + C0 := by
    have := Real.sqrt_nonneg (1 + ‖w‖^2); linarith
  have hB : Real.sqrt (1 + ‖w'‖^2) ≤ Real.sqrt (1 + ‖w‖^2) + C0 := by
    calc Real.sqrt (1 + ‖w'‖^2) ≤ Real.sqrt ((Real.sqrt (1 + ‖w‖^2) + C0)^2) :=
          Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_right hA0 hC0])
      _ = Real.sqrt (1 + ‖w‖^2) + C0 := Real.sqrt_sq hAC
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  linarith

/-- (AC2) `groupChi` (written as its defining supremum) is bounded by a constant times each
member's weight on the interior. `LongData` is written out. -/
theorem group_chi_le (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ H s rho,
    (StressData p a ∧ full.Valid p a ∧ speedScale p H ∧ s ∈ Icc 0 p.T ∧
      rho ∈ Icc (1/2:ℝ) 1 ∧ negativeTentBudget p a full H s rho) →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ∀ K ∈ groupKeys p a H s fam, ∀ b : Frame,
      ∀ i ∈ groupLabels p a H s fam K, ∀ u ∈ groupInterior p a H s fam K,
        sSup {y | ∃ t ∈ groupInterior p a H s fam K, ∃ i' ∈ groupLabels p a H s fam K,
          y = frameChi a H t b i'} ≤ C * frameChi a H u b i := by
  obtain ⟨C9, hC9, N9, h9⟩ := group_velocity_facts D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨C6, hC6, N6, h6⟩ := group_pair_comparison D Delta sigma B hD hDelta hσ hσ' hB
  refine ⟨Real.exp (2 * C9 + C6), Real.exp_pos _, max (max N9 N6) 2, ?_⟩
  intro n p a hfix hN full H s rho hL fam hfam K hK b i hi u hu
  obtain ⟨hsd, hfv, hspeed, hs0, hrho, hNTB⟩ := hL
  simp only [max_le_iff] at hN
  obtain ⟨⟨hN9, hN6⟩, hN2⟩ := hN
  have hN2r : (2:ℝ) ≤ p.N := by exact_mod_cast hN2
  have hlog1 : 1 ≤ logScale p.N := by
    unfold logScale
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_three]
  have hL1 : (1:ℝ) ≤ (logScale p.N)^2 := one_le_pow₀ hlog1
  have hbase := group_base_bounds p a hsd H s rho hspeed hs0 fam hfam K hK
  have hu' := hu
  unfold groupInterior at hu'
  obtain ⟨hu1, hu2⟩ := hu'
  have huB : u ∈ groupBase p a H s fam K := by
    rw [hbase.1]; exact ⟨by linarith, by linarith⟩
  have hdepu : 1 ≤ groupDepth p a H s fam K u := by
    show 1 ≤ min (u - groupLo p a H s fam K) (groupHi p a H s fam K - u)
    exact le_min (by linarith) (by linarith)
  apply csSup_le
  · exact ⟨frameChi a H u b i, u, hu, i, hi, rfl⟩
  rintro y ⟨t, ht, i', hi', rfl⟩
  have htB : t ∈ groupBase p a H s fam K := by
    have ht' := ht
    unfold groupInterior at ht'
    obtain ⟨t1, t2⟩ := ht'
    rw [hbase.1]; exact ⟨by linarith, by linarith⟩
  have hVt := h9 p a hfix hN9 hsd full hfv H s rho hspeed hs0 hrho hNTB fam hfam K hK i' hi' t ht
  have hVu := h9 p a hfix hN9 hsd full hfv H s rho hspeed hs0 hrho hNTB fam hfam K hK i' hi' u hu
  have hVtu : ‖scaledV a H t i' - scaledV a H u i'‖ ≤ 2 * C9 := by
    have e : scaledV a H t i' - scaledV a H u i' =
        (scaledV a H t i' - scaledV a H (longCellMid (heightUnit K.scale) K.cell) i') -
        (scaledV a H u i' - scaledV a H (longCellMid (heightUnit K.scale) K.cell) i') := by abel
    rw [e]
    have := norm_sub_le (scaledV a H t i' - scaledV a H (longCellMid (heightUnit K.scale) K.cell) i')
      (scaledV a H u i' - scaledV a H (longCellMid (heightUnit K.scale) K.cell) i')
    linarith
  have hpU := h6 p a hfix hN6 hsd full hfv H s rho hspeed hs0 hrho hNTB fam hfam K hK
    i' hi' i hi u huB
  have hWu : ‖scaledW a H u i' i‖ ≤ C6 := by
    have hn := norm_nonneg (scaledW a H u i' i)
    have hR := scaledR_nonneg a H u i' i
    linarith [le_mul_of_one_le_left hn hdepu]
  have hWu' : ‖scaledV a H u i' - scaledV a H u i‖ ≤ C6 := hWu
  have htri : ‖(scaledV a H t i' - frameVec b) - (scaledV a H u i - frameVec b)‖ ≤ 2 * C9 + C6 := by
    rw [sub_sub_sub_cancel_right]
    have e : scaledV a H t i' - scaledV a H u i =
        (scaledV a H t i' - scaledV a H u i') + (scaledV a H u i' - scaledV a H u i) := by abel
    rw [e]
    have := norm_add_le (scaledV a H t i' - scaledV a H u i') (scaledV a H u i' - scaledV a H u i)
    linarith
  unfold frameChi
  exact velocityWeight_ratio htri

end RepulsiveChaos
