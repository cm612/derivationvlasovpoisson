module

public import VPFPChaos.Tracking.S2.LocalFlow
public import VPFPChaos.Tracking.S2.Gronwall
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Global Carathéodory flow for S2

Starting from the local Picard solutions of `Tracking.S2.LocalFlow`, this file glues local
solutions over a uniform mesh to construct global Carathéodory solutions on `[0,T]`.  It also
proves uniqueness and Lipschitz continuous dependence on the initial phase, via the integral
Grönwall inequality of `Tracking.S2.Gronwall`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.S2

open CoulombCutoff MeasureTheory Set Metric Filter Topology
open scoped NNReal ENNReal

/-- Uniform Carathéodory bounds on `[0,T]`: measurable in time, continuous in phase,
`L`-Lipschitz in phase and of linear growth with base bound `M`. -/
structure trkS2_FieldBound (F : ℝ → Phase → Phase) (T L M : ℝ) : Prop where
  carath : trkS2_Carath F
  lip : ∀ r ∈ Icc (0 : ℝ) T, ∀ z z' : Phase, ‖F r z - F r z'‖ ≤ L * ‖z - z'‖
  base : ∀ r ∈ Icc (0 : ℝ) T, ‖F r 0‖ ≤ M
  L_nonneg : 0 ≤ L

/-- A function solves the integral equation `γ u = γ a + ∫ r in a..u, F r (γ r)` on `[a,b]`. -/
def trkS2_IsSolOn (F : ℝ → Phase → Phase) (a b : ℝ) (γ : ℝ → Phase) : Prop :=
  a ≤ b ∧ ContinuousOn γ (Icc a b) ∧
    IntervalIntegrable (fun r : ℝ => F r (γ r)) volume a b ∧
    ∀ u ∈ Icc a b, γ u = γ a + ∫ r in a..u, F r (γ r)

lemma trkS2_IsSolOn.continuousOn {F : ℝ → Phase → Phase} {a b : ℝ} {γ : ℝ → Phase}
    (h : trkS2_IsSolOn F a b γ) : ContinuousOn γ (Icc a b) := h.2.1

lemma trkS2_IsSolOn.integrable {F : ℝ → Phase → Phase} {a b : ℝ} {γ : ℝ → Phase}
    (h : trkS2_IsSolOn F a b γ) :
    IntervalIntegrable (fun r : ℝ => F r (γ r)) volume a b := h.2.2.1

lemma trkS2_IsSolOn.eq {F : ℝ → Phase → Phase} {a b : ℝ} {γ : ℝ → Phase}
    (h : trkS2_IsSolOn F a b γ) {u : ℝ} (hu : u ∈ Icc a b) :
    γ u = γ a + ∫ r in a..u, F r (γ r) := h.2.2.2 u hu

/-- A measurable function `γ` on `ℝ`, continuous on `[a,b]`, is bounded on `[a,b]`; hence the
composition `r ↦ F r (γ r)` is interval integrable for a field with uniform linear growth. -/
lemma trkS2_intervalIntegrable_comp {F : ℝ → Phase → Phase} {T L M a b : ℝ}
    (hFB : trkS2_FieldBound F T L M) (hab : a ≤ b) (hsub : Icc a b ⊆ Icc (0 : ℝ) T)
    {γ : ℝ → Phase} (hγcont : ContinuousOn γ (Icc a b)) (hγmeas : Measurable γ) :
    IntervalIntegrable (fun r : ℝ => F r (γ r)) volume a b := by
  have hmeas : Measurable (fun r : ℝ => F r (γ r)) := by
    have h := trkS2_Carath_uncurry_measurable hFB.carath
    exact h.comp (measurable_id.prodMk hγmeas)
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hγcont
  refine trkS2_intervalIntegrable_of_bound hab hmeas (C := M + L * max K 0) ?_
  intro r hr
  have h0 : ‖F r 0‖ ≤ M := hFB.base r (hsub hr)
  have hdiff : ‖F r (γ r) - F r 0‖ ≤ L * ‖γ r‖ := by
    simpa using hFB.lip r (hsub hr) (γ r) 0
  have hγ : ‖γ r‖ ≤ K := hK r hr
  have hmax : K ≤ max K 0 := le_max_left _ _
  calc ‖F r (γ r)‖ = ‖F r 0 + (F r (γ r) - F r 0)‖ := by abel_nf
    _ ≤ ‖F r 0‖ + ‖F r (γ r) - F r 0‖ := norm_add_le _ _
    _ ≤ M + L * ‖γ r‖ := add_le_add h0 hdiff
    _ ≤ M + L * max K 0 := by
        have hL : 0 ≤ L := hFB.L_nonneg
        have : L * ‖γ r‖ ≤ L * max K 0 :=
          mul_le_mul_of_nonneg_left (hγ.trans hmax) hL
        linarith

/-- Local existence on any subinterval of `[0,T]` whose length times the Lipschitz constant is
at most `1/2`. -/
lemma trkS2_exists_localSol {F : ℝ → Phase → Phase} {T L M a b : ℝ}
    (hFB : trkS2_FieldBound F T L M) (hab : a ≤ b) (hsub : Icc a b ⊆ Icc (0 : ℝ) T)
    (hsmall : L * (b - a) ≤ 1 / 2) (z : Phase) :
    ∃ γ : ℝ → Phase, trkS2_IsSolOn F a b γ ∧ γ a = z ∧ Measurable γ := by
  classical
  have hint : ∀ γ : C(Icc a b, Phase),
      IntervalIntegrable (fun r : ℝ => F r (trkS2_ext hab γ r)) volume a b := by
    intro γ
    have hcont : Continuous (trkS2_ext hab γ) := trkS2_ext_continuous hab γ
    exact trkS2_intervalIntegrable_comp hFB hab hsub hcont.continuousOn hcont.measurable
  have hlip : ∀ r ∈ Icc a b, ∀ z z' : Phase, ‖F r z - F r z'‖ ≤ L * ‖z - z'‖ :=
    fun r hr => hFB.lip r (hsub hr)
  set sol : C(Icc a b, Phase) :=
    trkS2_solMap F a b L hab hint hlip hFB.L_nonneg hsmall z with hsol
  have ha : trkS2_ext hab sol a = z := by
    rw [trkS2_ext_eq hab sol (show a ∈ Icc a b from ⟨le_rfl, hab⟩)]
    exact trkS2_solMap_at_left F a b L hab hint hlip hFB.L_nonneg hsmall z
  refine ⟨trkS2_ext hab sol, ?_, ?_, ?_⟩
  · refine ⟨hab, (trkS2_ext_continuous hab sol).continuousOn, ?_, ?_⟩
    · exact hint sol
    · intro u hu
      have heq := trkS2_solMap_eq F a b L hab hint hlip hFB.L_nonneg hsmall z ⟨u, hu⟩
      rw [trkS2_ext_eq hab sol hu, ha]
      exact heq
  · exact ha
  · exact (trkS2_ext_continuous hab sol).measurable

/-- Glue two solutions on adjacent intervals `[a,b]` and `[b,c]` whose endpoints agree. -/
lemma trkS2_glue {F : ℝ → Phase → Phase} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {γ₁ γ₂ : ℝ → Phase} (h₁ : trkS2_IsSolOn F a b γ₁) (h₂ : trkS2_IsSolOn F b c γ₂)
    (hjoin : γ₁ b = γ₂ b) (hmeas₁ : Measurable γ₁) (hmeas₂ : Measurable γ₂) :
    ∃ γ : ℝ → Phase, trkS2_IsSolOn F a c γ ∧ Measurable γ ∧
      γ a = γ₁ a ∧
      (∀ u ∈ Icc a b, γ u = γ₁ u) ∧ (∀ u ∈ Icc b c, γ u = γ₂ u) := by
  classical
  set γ : ℝ → Phase := fun u => if u ≤ b then γ₁ u else γ₂ u with hγdef
  have hγab : ∀ u ∈ Icc a b, γ u = γ₁ u := by
    intro u hu
    simp [hγdef, hu.2]
  have hγbc : ∀ u ∈ Icc b c, γ u = γ₂ u := by
    intro u hu
    by_cases hub : u ≤ b
    · have hub' : u = b := le_antisymm hub hu.1
      subst hub'
      simp [hγdef, hjoin]
    · simp [hγdef, hub]
  have hγmeas : Measurable γ := by
    have hset : MeasurableSet {u : ℝ | u ≤ b} := measurableSet_le measurable_id measurable_const
    exact Measurable.ite hset hmeas₁ hmeas₂
  have hcont_ab : ContinuousOn γ (Icc a b) :=
    h₁.continuousOn.congr (fun u hu => (hγab u hu))
  have hcont_bc : ContinuousOn γ (Icc b c) :=
    h₂.continuousOn.congr (fun u hu => (hγbc u hu))
  have hcont : ContinuousOn γ (Icc a c) := by
    have hunion := hcont_ab.union_of_isClosed hcont_bc isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc hab hbc] at hunion
  have hint_ab : IntervalIntegrable (fun r : ℝ => F r (γ₁ r)) volume a b := h₁.integrable
  have hint_bc : IntervalIntegrable (fun r : ℝ => F r (γ₂ r)) volume b c := h₂.integrable
  have hint_ab' : IntervalIntegrable (fun r : ℝ => F r (γ r)) volume a b := by
    refine hint_ab.congr_ae ?_
    rw [uIoc_of_le hab]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hrI : r ∈ Icc a b := ⟨hr.1.le, hr.2⟩
    change F r (γ₁ r) = F r (γ r)
    rw [← hγab r hrI]
  have hint_bc' : IntervalIntegrable (fun r : ℝ => F r (γ r)) volume b c := by
    refine hint_bc.congr_ae ?_
    rw [uIoc_of_le hbc]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hrI : r ∈ Icc b c := ⟨hr.1.le, hr.2⟩
    change F r (γ₂ r) = F r (γ r)
    rw [← hγbc r hrI]
  have hint_ac : IntervalIntegrable (fun r : ℝ => F r (γ r)) volume a c :=
    hint_ab'.trans hint_bc'
  have hγa : γ a = γ₁ a := hγab a ⟨le_rfl, hab⟩
  refine ⟨γ, ⟨hab.trans hbc, hcont, hint_ac, ?_⟩, hγmeas, hγa, hγab, hγbc⟩
  intro u hu
  rcases le_total u b with hub | hbu
  · have huab : u ∈ Icc a b := ⟨hu.1, hub⟩
    calc γ u = γ₁ u := hγab u huab
      _ = γ₁ a + ∫ r in a..u, F r (γ₁ r) := h₁.eq huab
      _ = γ a + ∫ r in a..u, F r (γ r) := by
          rw [hγa]
          congr 1
          refine intervalIntegral.integral_congr ?_
          intro r hr
          rw [uIcc_of_le hu.1] at hr
          change F r (γ₁ r) = F r (γ r)
          rw [← hγab r ⟨hr.1, hr.2.trans hub⟩]
  · have hubc : u ∈ Icc b c := ⟨hbu, hu.2⟩
    have hb_ab : b ∈ Icc a b := ⟨hab, le_rfl⟩
    have h₁b : γ₁ b = γ₁ a + ∫ r in a..b, F r (γ₁ r) := h₁.eq hb_ab
    have h₂u : γ₂ u = γ₂ b + ∫ r in b..u, F r (γ₂ r) := h₂.eq hubc
    have hsplit : ∫ r in a..u, F r (γ r) =
        (∫ r in a..b, F r (γ r)) + ∫ r in b..u, F r (γ r) := by
      have hi1 : IntervalIntegrable (fun r : ℝ => F r (γ r)) volume a b := hint_ab'
      have hi2 : IntervalIntegrable (fun r : ℝ => F r (γ r)) volume b u :=
        hint_bc'.mono_set (by
          rw [uIcc_of_le hbc, uIcc_of_le hbu]
          exact Icc_subset_Icc le_rfl hu.2)
      exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
    have hcong1 : ∫ r in a..b, F r (γ r) = ∫ r in a..b, F r (γ₁ r) := by
      refine intervalIntegral.integral_congr ?_
      intro r hr
      rw [uIcc_of_le hab] at hr
      change F r (γ r) = F r (γ₁ r)
      rw [hγab r hr]
    have hcong3 : ∫ r in b..u, F r (γ r) = ∫ r in b..u, F r (γ₂ r) := by
      refine intervalIntegral.integral_congr ?_
      intro r hr
      rw [uIcc_of_le hbu] at hr
      change F r (γ r) = F r (γ₂ r)
      rw [hγbc r ⟨hr.1, hr.2.trans hu.2⟩]
    calc γ u = γ₂ u := hγbc u hubc
      _ = γ₂ b + (∫ r in b..u, F r (γ₂ r)) := h₂u
      _ = γ₁ b + (∫ r in b..u, F r (γ₂ r)) := by rw [hjoin]
      _ = (γ₁ a + (∫ r in a..b, F r (γ₁ r))) + (∫ r in b..u, F r (γ₂ r)) := by rw [h₁b]
      _ = γ₁ a + ((∫ r in a..b, F r (γ₁ r)) + (∫ r in b..u, F r (γ₂ r))) := by
          abel
      _ = γ a + ((∫ r in a..b, F r (γ r)) + (∫ r in b..u, F r (γ r))) := by
          rw [hγa, hcong1, hcong3]
      _ = γ a + (∫ r in a..u, F r (γ r)) := by rw [hsplit]

/-- Mesh step adapted to the Lipschitz constant: `1 / (2 (L + 1))`. -/
noncomputable def trkS2_step (L : ℝ) : ℝ := 1 / (2 * (L + 1))

lemma trkS2_step_pos {L : ℝ} (hL : 0 ≤ L) : 0 < trkS2_step L := by
  unfold trkS2_step
  positivity

lemma trkS2_step_mul_le {L : ℝ} (hL : 0 ≤ L) : L * trkS2_step L ≤ 1 / 2 := by
  unfold trkS2_step
  have hpos : 0 < 2 * (L + 1) := by positivity
  rw [mul_one_div, div_le_iff₀ hpos]
  nlinarith

/-- Uniform mesh point `min T (s + k * step)`. -/
noncomputable def trkS2_grid (s T step : ℝ) (k : ℕ) : ℝ :=
  min T (s + (k : ℝ) * step)

lemma trkS2_grid_zero {s T step : ℝ} (hsT : s ≤ T) : trkS2_grid s T step 0 = s := by
  unfold trkS2_grid
  simp [min_eq_right hsT]

lemma trkS2_grid_le_T (s T step : ℝ) (k : ℕ) : trkS2_grid s T step k ≤ T :=
  min_le_left _ _

lemma trkS2_grid_ge_s {s T step : ℝ} (_hs : 0 ≤ s) (hsT : s ≤ T) (hstep : 0 ≤ step)
    (k : ℕ) : s ≤ trkS2_grid s T step k := by
  unfold trkS2_grid
  refine le_min hsT ?_
  have : 0 ≤ (k : ℝ) * step := mul_nonneg (Nat.cast_nonneg k) hstep
  linarith

lemma trkS2_grid_mono {s T step : ℝ} (hstep : 0 ≤ step) (k : ℕ) :
    trkS2_grid s T step k ≤ trkS2_grid s T step (k + 1) := by
  unfold trkS2_grid
  refine min_le_min le_rfl ?_
  push_cast
  nlinarith

lemma trkS2_grid_diff_le {s T step : ℝ} (hstep : 0 ≤ step) (k : ℕ) :
    trkS2_grid s T step (k + 1) - trkS2_grid s T step k ≤ step := by
  unfold trkS2_grid
  by_cases hT : T ≤ s + (k : ℝ) * step
  · have hT' : T ≤ s + ((k + 1 : ℕ) : ℝ) * step := by
      push_cast at hT ⊢
      nlinarith
    rw [min_eq_left hT', min_eq_left hT]
    linarith
  · have hk : s + (k : ℝ) * step < T := lt_of_not_ge hT
    rw [min_eq_right (le_of_lt hk)]
    have hle : min T (s + ((k + 1 : ℕ) : ℝ) * step) ≤ s + ((k + 1 : ℕ) : ℝ) * step :=
      min_le_right _ _
    push_cast at hle ⊢
    nlinarith

lemma trkS2_grid_mem {s T step : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) (hstep : 0 ≤ step)
    (k : ℕ) : trkS2_grid s T step k ∈ Icc (0 : ℝ) T :=
  ⟨hs.trans (trkS2_grid_ge_s hs hsT hstep k), trkS2_grid_le_T s T step k⟩

/-- Global existence of a Carathéodory solution on `[s,T]` for a field with uniform
Carathéodory bounds on `[0,T]`, by gluing local Picard solutions over a uniform mesh. -/
theorem trkS2_exists_globalSol {F : ℝ → Phase → Phase} {T L M s : ℝ}
    (hFB : trkS2_FieldBound F T L M) (hs : 0 ≤ s) (hsT : s ≤ T) (z : Phase) :
    ∃ γ : ℝ → Phase, trkS2_IsSolOn F s T γ ∧ γ s = z ∧ Measurable γ := by
  classical
  set step := trkS2_step L
  have hstep_pos : 0 < step := trkS2_step_pos hFB.L_nonneg
  have hstep_nonneg : 0 ≤ step := hstep_pos.le
  have hstep_small : L * step ≤ 1 / 2 := trkS2_step_mul_le hFB.L_nonneg
  let G : ℕ → ℝ := fun k => trkS2_grid s T step k
  have hG0 : G 0 = s := trkS2_grid_zero hsT
  have hGs : ∀ k, s ≤ G k := fun k => trkS2_grid_ge_s hs hsT hstep_nonneg k
  have hGT : ∀ k, G k ≤ T := fun k => trkS2_grid_le_T s T step k
  have hGmem : ∀ k, G k ∈ Icc (0 : ℝ) T :=
    fun k => trkS2_grid_mem hs hsT hstep_nonneg k
  have hGmono : ∀ k, G k ≤ G (k + 1) := fun k => trkS2_grid_mono hstep_nonneg k
  have hGdiff : ∀ k, G (k + 1) - G k ≤ step := fun k => trkS2_grid_diff_le hstep_nonneg k
  let P : ℕ → Type _ := fun k =>
    {γ : ℝ → Phase // trkS2_IsSolOn F s (G k) γ ∧ Measurable γ ∧ γ s = z}
  have base : P 0 := by
    refine ⟨fun _ => z, ?_, measurable_const, rfl⟩
    rw [hG0]
    refine ⟨le_rfl, continuousOn_const, ?_, ?_⟩
    · exact IntervalIntegrable.refl
    · intro u hu
      have hu' : u = s := le_antisymm hu.2 hu.1
      subst hu'
      simp
  have stepf : ∀ k, P k → P (k + 1) := by
    intro k hk
    set a := G k
    set b := G (k + 1)
    have hab : a ≤ b := hGmono k
    have hsub : Icc a b ⊆ Icc (0 : ℝ) T :=
      fun r hr => ⟨(hGmem k).1.trans hr.1, hr.2.trans (hGmem (k + 1)).2⟩
    have hsmall : L * (b - a) ≤ 1 / 2 := by
      have hba : b - a ≤ step := hGdiff k
      calc L * (b - a) ≤ L * step := mul_le_mul_of_nonneg_left hba hFB.L_nonneg
        _ ≤ 1 / 2 := hstep_small
    have hex := trkS2_exists_localSol hFB hab hsub hsmall (hk.1 a)
    let γ₂ : ℝ → Phase := Classical.choose hex
    have h₂spec := Classical.choose_spec hex
    have h₂ : trkS2_IsSolOn F a b γ₂ := h₂spec.1
    have h₂init : γ₂ a = hk.1 a := h₂spec.2.1
    have h₂meas : Measurable γ₂ := h₂spec.2.2
    have hjoin : hk.1 a = γ₂ a := h₂init.symm
    have hsa : s ≤ a := hGs k
    have hglue := trkS2_glue (a := s) (b := a) (c := b) hsa hab hk.2.1 h₂ hjoin hk.2.2.1 h₂meas
    let γ : ℝ → Phase := Classical.choose hglue
    have hγspec := Classical.choose_spec hglue
    exact ⟨γ, hγspec.1, hγspec.2.1, by
      have h0 : γ s = hk.1 s := hγspec.2.2.1
      exact h0.trans hk.2.2.2⟩
  let seq : (k : ℕ) → P k := fun k => Nat.rec (motive := P) base stepf k
  obtain ⟨n, hn⟩ := exists_nat_gt (T / step)
  have hTn : T < (n : ℝ) * step := by
    have h' := hn
    rw [div_lt_iff₀ hstep_pos] at h'
    simpa [mul_comm] using h'
  have hgn : T ≤ s + (n : ℝ) * step := by linarith
  have hGTn : G n = T := by
    unfold G trkS2_grid
    exact min_eq_left hgn
  refine ⟨(seq n).1, ?_, (seq n).2.2.2, (seq n).2.2.1⟩
  simpa [hGTn] using (seq n).2.1

/-- Lipschitz dependence of Carathéodory solutions on the initial phase, via Grönwall. -/
lemma trkS2_sol_lip {F : ℝ → Phase → Phase} {T L M s : ℝ}
    (hFB : trkS2_FieldBound F T L M) (hs : 0 ≤ s)
    {γ₁ γ₂ : ℝ → Phase} (h₁ : trkS2_IsSolOn F s T γ₁) (h₂ : trkS2_IsSolOn F s T γ₂)
    (z₁ z₂ : Phase) (hinit₁ : γ₁ s = z₁) (hinit₂ : γ₂ s = z₂) :
    ∀ u ∈ Icc s T, ‖γ₁ u - γ₂ u‖ ≤ ‖z₁ - z₂‖ * Real.exp (L * (T - s)) := by
  have hsT : s ≤ T := h₁.1
  have hle_u : ∀ t ∈ Icc s T,
      ‖γ₁ t - γ₂ t‖ ≤ ‖z₁ - z₂‖ + L * ∫ r in s..t, ‖γ₁ r - γ₂ r‖ := by
    intro t ht
    have hsub : uIcc s t ⊆ uIcc s T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hsT]
      exact Icc_subset_Icc le_rfl ht.2
    have hi1 : IntervalIntegrable (fun r => F r (γ₁ r)) volume s t := h₁.integrable.mono_set hsub
    have hi2 : IntervalIntegrable (fun r => F r (γ₂ r)) volume s t := h₂.integrable.mono_set hsub
    have hdiff : γ₁ t - γ₂ t =
        (z₁ - z₂) + ∫ r in s..t, (F r (γ₁ r) - F r (γ₂ r)) := by
      rw [h₁.eq ht, h₂.eq ht, hinit₁, hinit₂]
      rw [intervalIntegral.integral_sub hi1 hi2]
      abel
    have hsub' : Icc s t ⊆ Icc s T := fun r hr => ⟨hr.1, hr.2.trans ht.2⟩
    have hgcont : ContinuousOn (fun r => ‖γ₁ r - γ₂ r‖) (Icc s t) := by
      have h := (h₁.continuousOn.mono hsub').sub (h₂.continuousOn.mono hsub')
      exact h.norm
    have hgint : IntervalIntegrable (fun r => ‖γ₁ r - γ₂ r‖) volume s t :=
      hgcont.intervalIntegrable_of_Icc ht.1
    have hdiffint : IntervalIntegrable (fun r => F r (γ₁ r) - F r (γ₂ r)) volume s t :=
      hi1.sub hi2
    have hnormint : IntervalIntegrable (fun r => ‖F r (γ₁ r) - F r (γ₂ r)‖) volume s t :=
      hdiffint.norm
    have hLgint : IntervalIntegrable (fun r => L * ‖γ₁ r - γ₂ r‖) volume s t :=
      hgint.const_mul L
    have hmono : ∫ r in s..t, ‖F r (γ₁ r) - F r (γ₂ r)‖ ≤
        ∫ r in s..t, L * ‖γ₁ r - γ₂ r‖ := by
      refine intervalIntegral.integral_mono_on ht.1 hnormint hLgint ?_
      intro r hr
      have hrT : r ∈ Icc (0 : ℝ) T := ⟨hs.trans hr.1, hr.2.trans ht.2⟩
      exact hFB.lip r hrT (γ₁ r) (γ₂ r)
    calc ‖γ₁ t - γ₂ t‖
        = ‖(z₁ - z₂) + ∫ r in s..t, (F r (γ₁ r) - F r (γ₂ r))‖ := by rw [hdiff]
      _ ≤ ‖z₁ - z₂‖ + ‖∫ r in s..t, (F r (γ₁ r) - F r (γ₂ r))‖ := norm_add_le _ _
      _ ≤ ‖z₁ - z₂‖ + ∫ r in s..t, ‖F r (γ₁ r) - F r (γ₂ r)‖ := by
          have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
            (f := fun r => F r (γ₁ r) - F r (γ₂ r)) ht.1
          linarith [hnorm]
      _ ≤ ‖z₁ - z₂‖ + ∫ r in s..t, L * ‖γ₁ r - γ₂ r‖ := by linarith [hmono]
      _ = ‖z₁ - z₂‖ + L * ∫ r in s..t, ‖γ₁ r - γ₂ r‖ := by
          rw [intervalIntegral.integral_const_mul]
  have hu_cont : ContinuousOn (fun t : ℝ => ‖γ₁ t - γ₂ t‖) (Icc s T) := by
    exact (h₁.continuousOn.sub h₂.continuousOn).norm
  have hnn : ∀ t ∈ Icc s T, 0 ≤ ‖γ₁ t - γ₂ t‖ := fun _ _ => norm_nonneg _
  have hgw := trkS2_gronwall_integral (u := fun t => ‖γ₁ t - γ₂ t‖) (a := s) (b := T)
    (c := ‖z₁ - z₂‖) (L := L) hsT hu_cont hnn (norm_nonneg _) hFB.L_nonneg hle_u
  intro u hu
  have hle := hgw u hu
  have hexp : Real.exp (L * (u - s)) ≤ Real.exp (L * (T - s)) := by
    apply Real.exp_le_exp.mpr
    have hL := hFB.L_nonneg
    nlinarith [hu.2]
  exact hle.trans (mul_le_mul_of_nonneg_left hexp (norm_nonneg _))

/-- Uniqueness of Carathéodory solutions on `[s,T]` with the same initial phase. -/
lemma trkS2_sol_unique {F : ℝ → Phase → Phase} {T L M s : ℝ}
    (hFB : trkS2_FieldBound F T L M) (hs : 0 ≤ s)
    {γ₁ γ₂ : ℝ → Phase} (h₁ : trkS2_IsSolOn F s T γ₁) (h₂ : trkS2_IsSolOn F s T γ₂)
    (z : Phase) (hinit₁ : γ₁ s = z) (hinit₂ : γ₂ s = z) :
    ∀ u ∈ Icc s T, γ₁ u = γ₂ u := by
  intro u hu
  have h := trkS2_sol_lip hFB hs h₁ h₂ z z hinit₁ hinit₂ u hu
  rw [sub_self, norm_zero, zero_mul] at h
  exact eq_of_sub_eq_zero (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

end VPFPChaos.Tracking.S2
