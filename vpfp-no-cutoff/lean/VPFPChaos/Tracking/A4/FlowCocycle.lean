module

public import VPFPChaos.Tracking.A4.FlowAdapter

/-!
# A4 support: the fixed-noise cocycle identity of the A4 reference flow

For a flow satisfying `trkA4_Flow`, the endpoint maps compose:
`trkA4_end Φ p s t z = trkA4_end Φ p r t (trkA4_end Φ p s r z)` for `s ≤ r ≤ t`.
The proof glues the two reference trajectories at time `r` and uses the S2 uniqueness
theorem `trkS2_refFrom_unique`.  This is the deterministic fixed-noise backward identity
underlying the semigroup composition in block A4; no averaging or measurability of the
noise shift is needed at this step.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S2

/-- Transitivity of interval integrability for adjacent intervals. -/
lemma trkA4_intervalIntegrable_trans {F : Type*} [NormedAddCommGroup F]
    {f : ℝ → F} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : IntervalIntegrable f volume a b) (h2 : IntervalIntegrable f volume b c) :
    IntervalIntegrable f volume a c := by
  constructor
  · have hunion : Ioc a c = Ioc a b ∪ Ioc b c :=
      (Ioc_union_Ioc_eq_Ioc hab hbc).symm
    rw [hunion]
    exact h1.1.union h2.1
  · have hempty : Ioc c a = ∅ := by
      ext x
      simp only [mem_Ioc, Set.mem_empty_iff_false]
      constructor
      · intro hx
        linarith [hx.1, hx.2, hab, hbc]
      · intro hx
        exact hx.elim
    rw [hempty]
    exact integrableOn_empty

/-- The fixed-noise cocycle identity for the endpoint of an A4 flow. -/
theorem trkA4_end_cocycle {T C₀ ν : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν)
    {E : ℝ → Pos → Pos}
    (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bdd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀)
    (hE_lip : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖)
    {W : Measure C(ℝ≥0, Pos)}
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hΦ : trkA4_Flow ν T E W Φ)
    (p : C(ℝ≥0, Pos)) {s r t : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hrt : r ≤ t)
    (htT : t ≤ T) (z : Phase) :
    trkA4_end Φ p s t z =
      trkA4_end Φ p r t (trkA4_end Φ p s r z) := by
  classical
  have hEdata : trkS2_FieldData T C₀ E := trkA4_fieldData hT hE_meas hE_bdd hE_lip
  have hsT : s ≤ T := hsr.trans (hrt.trans htT)
  obtain ⟨L, M, hFB⟩ := trkS2_refField_fieldBound hT hν hEdata p hs hsT
  -- paths and their reference equations
  let γ : ℝ → Phase := Φ s t z p
  let η : ℝ → Phase := Φ s r z p
  let w : Phase := η r
  let ζ : ℝ → Phase := Φ r t w p
  have hγ : trkA4_IsRefFrom ν E s t z p γ :=
    hΦ.isRefFrom s t hs (hsr.trans hrt) htT z p
  have hη : trkA4_IsRefFrom ν E s r z p η :=
    hΦ.isRefFrom s r hs hsr (hrt.trans htT) z p
  -- the time-`r` endpoint is unique, hence agrees with `γ r`
  have hwr : w = γ r := by
    have h₁ : trkS2IsRefFrom ν E s r z p η := trkA4_toS2IsRefFrom hη
    have h₂ : trkS2IsRefFrom ν E s r z p γ :=
      trkA4_toS2IsRefFrom (trkA4_restrict_isRefFrom hγ hsr hrt)
    exact trkS2_refFrom_unique hFB hT hs hsr (hrt.trans htT) h₁ h₂ r ⟨hsr, le_rfl⟩
  have hζ : trkA4_IsRefFrom ν E r t w p ζ :=
    hΦ.isRefFrom r t (hs.trans hsr) hrt htT w p
  have hζstart : ζ r = w := hζ.start
  have hγr : γ r = w := hwr.symm
  -- the glued path
  let glued : ℝ → Phase := fun u => if u ≤ r then γ u else ζ u
  have hglue_sr : ∀ u ∈ Icc s r, glued u = γ u := by
    intro u hu
    simp [glued, hu.2]
  have hglue_rt : ∀ u ∈ Icc r t, glued u = ζ u := by
    intro u hu
    by_cases hur : u ≤ r
    · have hur' : u = r := le_antisymm hur hu.1
      subst hur'
      simp [glued, hγr, hζstart]
    · simp [glued, hur]
  have hcont_sr : ContinuousOn glued (Icc s r) :=
    hγ.continuousOn.congr_mono (fun u hu => hglue_sr u hu) (Icc_subset_Icc le_rfl hrt)
  have hcont_rt : ContinuousOn glued (Icc r t) :=
    hζ.continuousOn.congr_mono (fun u hu => hglue_rt u hu) subset_rfl
  have hcont : ContinuousOn glued (Icc s t) := by
    have hunion := hcont_sr.union_of_isClosed hcont_rt isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc hsr hrt] at hunion
  -- interval integrability of the field along the glued path
  have hint_sr_piece : IntervalIntegrable (fun u => E u (glued u).1) volume s r := by
    refine (hγ.integrable.mono_set ?_).congr_ae ?_
    · rw [uIcc_of_le (hsr.trans hrt), uIcc_of_le hsr]
      exact Icc_subset_Icc le_rfl hrt
    · rw [uIoc_of_le hsr]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have huI : u ∈ Icc s r := ⟨hu.1.le, hu.2⟩
      simp [hglue_sr u huI]
  have hint_rt_piece : IntervalIntegrable (fun u => E u (glued u).1) volume r t := by
    refine hζ.integrable.congr_ae ?_
    rw [uIoc_of_le hrt]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have huI : u ∈ Icc r t := ⟨hu.1.le, hu.2⟩
    simp [hglue_rt u huI]
  have hint_all : IntervalIntegrable (fun u => E u (glued u).1) volume s t :=
    trkA4_intervalIntegrable_trans hsr hrt hint_sr_piece hint_rt_piece
  -- helper: the same integrability restricted to `[s,u]`
  have hint_to : ∀ u ∈ Icc s t,
      IntervalIntegrable (fun x => E x (glued x).1) volume s u := by
    intro u hu
    have hsub : uIcc s u ⊆ uIcc s t := by
      rw [uIcc_of_le hu.1, uIcc_of_le (hsr.trans hrt)]
      exact Icc_subset_Icc le_rfl hu.2
    exact hint_all.mono_set hsub
  -- glue satisfies the position equation
  have hpos : ∀ u ∈ Icc s t, (glued u).1 = z.1 + ∫ x in s..u, (glued x).2 := by
    intro u hu
    by_cases hur : u ≤ r
    · have hug : glued u = γ u := hglue_sr u ⟨hu.1, hur⟩
      have hcongr : ∫ x in s..u, (glued x).2 = ∫ x in s..u, (γ x).2 := by
        refine intervalIntegral.integral_congr ?_
        intro x hx
        rw [uIcc_of_le hu.1] at hx
        exact congrArg Prod.snd (hglue_sr x ⟨hx.1, hx.2.trans hur⟩)
      rw [congrArg Prod.fst hug, hγ.position u ⟨hu.1, hu.2⟩, hcongr]
    · have hur' : r ≤ u := (not_le.mp hur).le
      have hug : glued u = ζ u := hglue_rt u ⟨hur', hu.2⟩
      have hint_sr : IntervalIntegrable (fun x => (glued x).2) volume s r := by
        have hc : ContinuousOn (fun x => (glued x).2) (Icc s r) :=
          continuous_snd.comp_continuousOn
            (hcont.mono (Icc_subset_Icc le_rfl hrt))
        exact hc.intervalIntegrable_of_Icc hsr
      have hint_ru : IntervalIntegrable (fun x => (glued x).2) volume r u := by
        have hc : ContinuousOn (fun x => (glued x).2) (Icc r u) :=
          continuous_snd.comp_continuousOn
            (hcont.mono (Icc_subset_Icc hsr hu.2))
        exact hc.intervalIntegrable_of_Icc hur'
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_sr hint_ru
      have hleft : ∫ x in s..r, (glued x).2 = ∫ x in s..r, (γ x).2 := by
        refine intervalIntegral.integral_congr ?_
        intro x hx
        rw [uIcc_of_le hsr] at hx
        exact congrArg Prod.snd (hglue_sr x hx)
      have hright : ∫ x in r..u, (glued x).2 = ∫ x in r..u, (ζ x).2 := by
        refine intervalIntegral.integral_congr ?_
        intro x hx
        rw [uIcc_of_le hur'] at hx
        exact congrArg Prod.snd (hglue_rt x ⟨hx.1, hx.2.trans hu.2⟩)
      calc (glued u).1 = (ζ u).1 := congrArg Prod.fst hug
        _ = w.1 + ∫ x in r..u, (ζ x).2 := hζ.position u ⟨hur', hu.2⟩
        _ = (γ r).1 + ∫ x in r..u, (ζ x).2 := by rw [hγr]
        _ = (z.1 + ∫ x in s..r, (γ x).2) + ∫ x in r..u, (ζ x).2 := by
              rw [hγ.position r ⟨hsr, hrt⟩]
        _ = z.1 + ((∫ x in s..r, (glued x).2) + (∫ x in r..u, (glued x).2)) := by
              rw [← hleft, ← hright]; abel
        _ = z.1 + ∫ x in s..u, (glued x).2 := by rw [← hsplit]
  -- glue satisfies the velocity equation
  have hvel : ∀ u ∈ Icc s t,
      (glued u).2 = z.2 + (∫ x in s..u, E x (glued x).1) +
        Real.sqrt (2 * ν) • (noiseAt p u - noiseAt p s) := by
    intro u hu
    by_cases hur : u ≤ r
    · have hug : glued u = γ u := hglue_sr u ⟨hu.1, hur⟩
      have hcongr : ∫ x in s..u, E x (glued x).1 = ∫ x in s..u, E x (γ x).1 := by
        refine intervalIntegral.integral_congr ?_
        intro x hx
        rw [uIcc_of_le hu.1] at hx
        have hxg : glued x = γ x := hglue_sr x ⟨hx.1, hx.2.trans hur⟩
        simp [hxg]
      rw [congrArg Prod.snd hug, hγ.velocity u ⟨hu.1, hu.2⟩, hcongr]
    · have hur' : r ≤ u := (not_le.mp hur).le
      have hug : glued u = ζ u := hglue_rt u ⟨hur', hu.2⟩
      have hint_sr : IntervalIntegrable (fun x => E x (glued x).1) volume s r :=
        hint_sr_piece
      have hint_ru : IntervalIntegrable (fun x => E x (glued x).1) volume r u := by
        refine (hζ.integrable.mono_set ?_).congr_ae ?_
        · rw [uIcc_of_le hrt, uIcc_of_le hur']
          exact Icc_subset_Icc le_rfl hu.2
        · rw [uIoc_of_le hur']
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          have hxI : x ∈ Icc r u := ⟨hx.1.le, hx.2⟩
          simp [hglue_rt x ⟨hxI.1, hxI.2.trans hu.2⟩]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_sr hint_ru
      have hleft : ∫ x in s..r, E x (glued x).1 = ∫ x in s..r, E x (γ x).1 := by
        refine intervalIntegral.integral_congr ?_
        intro x hx
        rw [uIcc_of_le hsr] at hx
        simp [hglue_sr x hx]
      have hright : ∫ x in r..u, E x (glued x).1 = ∫ x in r..u, E x (ζ x).1 := by
        refine intervalIntegral.integral_congr ?_
        intro x hx
        rw [uIcc_of_le hur'] at hx
        simp [hglue_rt x ⟨hx.1, hx.2.trans hu.2⟩]
      have hnoise : (Real.sqrt (2 * ν)) • (noiseAt p r - noiseAt p s) +
          (Real.sqrt (2 * ν)) • (noiseAt p u - noiseAt p r) =
          (Real.sqrt (2 * ν)) • (noiseAt p u - noiseAt p s) := by
        rw [← smul_add]
        congr 1
        abel
      calc (glued u).2 = (ζ u).2 := congrArg Prod.snd hug
        _ = w.2 + (∫ x in r..u, E x (ζ x).1) +
              Real.sqrt (2 * ν) • (noiseAt p u - noiseAt p r) :=
              hζ.velocity u ⟨hur', hu.2⟩
        _ = (γ r).2 + (∫ x in r..u, E x (ζ x).1) +
              Real.sqrt (2 * ν) • (noiseAt p u - noiseAt p r) := by rw [hγr]
        _ = (z.2 + (∫ x in s..r, E x (γ x).1) +
              Real.sqrt (2 * ν) • (noiseAt p r - noiseAt p s)) +
              (∫ x in r..u, E x (ζ x).1) +
              Real.sqrt (2 * ν) • (noiseAt p u - noiseAt p r) := by
              rw [hγ.velocity r ⟨hsr, hrt⟩]
        _ = z.2 + ((∫ x in s..r, E x (γ x).1) + (∫ x in r..u, E x (ζ x).1)) +
              ((Real.sqrt (2 * ν)) • (noiseAt p r - noiseAt p s) +
                (Real.sqrt (2 * ν)) • (noiseAt p u - noiseAt p r)) := by abel
        _ = z.2 + (∫ x in s..u, E x (glued x).1) +
              Real.sqrt (2 * ν) • (noiseAt p u - noiseAt p s) := by
              rw [← hleft, ← hright, ← hsplit, hnoise]
  have hglue : trkA4_IsRefFrom ν E s t z p glued :=
    ⟨hcont, hint_all, by simpa [glued, hsr] using hγ.start, hpos, hvel⟩
  -- uniqueness on `[s,t]` gives the endpoint equality
  have h₁ : trkS2IsRefFrom ν E s t z p glued := trkA4_toS2IsRefFrom hglue
  have h₂ : trkS2IsRefFrom ν E s t z p γ :=
    trkA4_toS2IsRefFrom hγ
  have hteq : glued t = γ t :=
    trkS2_refFrom_unique hFB hT hs (hsr.trans hrt) htT h₁ h₂ t ⟨hsr.trans hrt, le_rfl⟩
  -- `glued t = ζ t`, and `ζ t` is the iterated endpoint
  have hglue_t : glued t = ζ t := by
    by_cases htr : t ≤ r
    · have htr' : t = r := le_antisymm htr hrt
      subst htr'
      simp [glued, hζstart, hγr]
    · simp [glued, htr]
  calc trkA4_end Φ p s t z = γ t := rfl
    _ = ζ t := by rw [← hteq, hglue_t]
    _ = trkA4_end Φ p r t (trkA4_end Φ p s r z) := rfl

end VPFPChaos.Tracking.A4
