module

public import VPFPChaos.Endgame.DeltaGood
public import VPFPChaos.Infra.Girsanov.Main

/-!
# The comparison paths equal the true particles up to `τ_i` (ENDGAME FILE 3, `comp_eq_original`)

Helper identities for the stopped configuration `S.Z`, and the application of
`compPaths_eq_of_sol` with the drift `b = 1{u < τ_j} F_j(Z)`.
-/

@[expose] public section

namespace VPFPChaos.Endgame

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set VPFPChaos.Girsanov
open VPFPChaos VPFPChaos.Dynkin VPFPChaos.Hierarchy VPFPChaos.Stops
open scoped NNReal ENNReal

variable {I : Interaction} {α Mα Λ : ℝ} {T : ℝ≥0} {c : StopConsts} {Cρ Cℓ : ℝ}

/-- The stopped configuration at time `0` is the initial configuration. -/
theorem CompSetting.Z_zero (S : CompSetting I α Mα Λ T c Cρ Cℓ) (p : Sp S.N) :
    S.Z 0 p = p.1.1 := by
  unfold CompSetting.Z
  have hm : min ((0 : ℝ≥0) : ℝ≥0∞) (S.ζ p) = 0 := min_eq_left (by simp)
  rw [hm, ENNReal.toNNReal_zero]
  unfold solAt
  split_ifs with h
  · have hs := (solOf_spec I h).start
    simpa using hs
  · rfl

/-- For `0 < t ≤ ζ` there is a horizon `r > t` below the lifetime on which the stopped
configuration is the solution. -/
theorem CompSetting.exists_sol (S : CompSetting I α Mα Λ T c Cρ Cℓ) (p : Sp S.N) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) ≤ S.ζ p) (ht0 : 0 < t) :
    ∃ (r : ℝ≥0) (hr : (r : ℝ≥0∞) < lifetime I p.2 p.1.1), t < r ∧
      ∀ u : ℝ, 0 ≤ u → u ≤ (t : ℝ) → S.Z u.toNNReal p = solOf I hr u := by
  have hL : (t : ℝ≥0∞) < lifetime I p.2 p.1.1 := by
    rcases S.hstop.lt_life p with h0 | htop | hfin
    · exfalso
      rw [h0] at ht
      have : t = 0 := by
        have h2 : (t : ℝ≥0∞) = 0 := le_antisymm ht zero_le
        exact_mod_cast h2
      exact ht0.ne' this
    · have hLt : lifetime I p.2 p.1.1 = ⊤ := top_le_iff.mp (htop ▸ S.hstop.le_life p)
      rw [hLt]
      exact ENNReal.coe_lt_top
    · exact lt_of_le_of_lt ht hfin
  obtain ⟨r, htr, hrL⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hL
  have htr' : t < r := by exact_mod_cast htr
  refine ⟨r, hrL, htr', fun u hu0 hut => ?_⟩
  have hle : u.toNNReal ≤ t := by
    have h1 : u.toNNReal ≤ (t : ℝ).toNNReal := Real.toNNReal_le_toNNReal hut
    rwa [Real.toNNReal_coe] at h1
  have hz : (u.toNNReal : ℝ≥0∞) ≤ S.ζ p := (ENNReal.coe_le_coe.mpr hle).trans ht
  unfold CompSetting.Z
  rw [min_eq_left hz, ENNReal.toNNReal_coe]
  rw [solAt_eq_solOf I hrL (hle.trans htr'.le)]
  rw [Real.coe_toNNReal u hu0]

/-- Position identity of the stopped configuration. -/
theorem CompSetting.Z_position (S : CompSetting I α Mα Λ T c Cρ Cℓ) (p : Sp S.N) (i : Fin S.N)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ S.ζ p) :
    (S.Z t p i).1 = (S.Z 0 p i).1 + ∫ u in (0 : ℝ)..(t : ℝ), (S.Z u.toNNReal p i).2 := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with h0 | htpos
  · subst h0
    simp
  obtain ⟨r, hr, htr, hZu⟩ := S.exists_sol p ht htpos
  have hsol := solOf_spec I hr
  have hZt : S.Z t p = solOf I hr (t : ℝ) := by
    have := hZu (t : ℝ) t.2 le_rfl
    rw [Real.toNNReal_coe] at this
    exact this
  have hZ0 : S.Z 0 p = solOf I hr 0 := by
    have := hZu 0 le_rfl t.2
    simpa using this
  rw [hZt, hZ0]
  have hint : ∫ u in (0 : ℝ)..(t : ℝ), (S.Z u.toNNReal p i).2
      = ∫ u in (0 : ℝ)..(t : ℝ), (solOf I hr u i).2 := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ (t : ℝ))] at hu
    rw [hZu u hu.1 hu.2]
  rw [hint]
  have hpos := hsol.position i (t : ℝ) ⟨t.2, NNReal.coe_le_coe.mpr htr.le⟩
  rw [hpos]
  have hst : solOf I hr 0 = p.1.1 := by simpa using hsol.start
  rw [hst]

/-- Velocity identity of the stopped configuration (needs `w_i(0) = 0`). -/
theorem CompSetting.Z_velocity (S : CompSetting I α Mα Λ T c Cρ Cℓ) (p : Sp S.N) (i : Fin S.N)
    (hw : p.2 i 0 = 0) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ S.ζ p) :
    (S.Z t p i).2 = (S.Z 0 p i).2
      + (∫ u in (0 : ℝ)..(t : ℝ), force I S.N (S.Z u.toNNReal p) i)
      + Real.sqrt (2 * I.σ) • p.2 i t := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with h0 | htpos
  · subst h0
    simp [hw]
  obtain ⟨r, hr, htr, hZu⟩ := S.exists_sol p ht htpos
  have hsol := solOf_spec I hr
  have hZt : S.Z t p = solOf I hr (t : ℝ) := by
    have := hZu (t : ℝ) t.2 le_rfl
    rw [Real.toNNReal_coe] at this
    exact this
  have hZ0 : S.Z 0 p = solOf I hr 0 := by
    have := hZu 0 le_rfl t.2
    simpa using this
  have hint : ∫ u in (0 : ℝ)..(t : ℝ), force I S.N (S.Z u.toNNReal p) i
      = ∫ u in (0 : ℝ)..(t : ℝ), force I S.N (solOf I hr u) i := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ (t : ℝ))] at hu
    rw [hZu u hu.1 hu.2]
  have hvel := hsol.velocity i (t : ℝ) ⟨t.2, NNReal.coe_le_coe.mpr htr.le⟩
  have hnoise : noiseAt (p.2 i) (t : ℝ) = p.2 i t := by
    unfold noiseAt
    rw [Real.toNNReal_coe]
  have hst : solOf I hr 0 = p.1.1 := by simpa using hsol.start
  rw [hZt, hZ0, hint, hvel, hnoise, hst]

open Classical in
/-- The drift `b_j(u, q) = 1{u < τ_j(q)} F_j(Z(u, q))`: globally defined and bounded. -/
noncomputable def compDrift (S : CompSetting I α Mα Λ T c Cρ Cℓ) :
    ℝ≥0 → Sp S.N → Fin S.N → Pos :=
  fun u q j => if (u : ℝ≥0∞) < S.tau j q then force I S.N (S.Z u q) j else 0

/-- The drift is bounded (for fixed `N`). -/
theorem compDrift_bounded (S : CompSetting I α Mα Λ T c Cρ Cℓ) :
    ∃ Cb : ℝ, ∀ u q j, ‖compDrift S u q j‖ ≤ Cb := by
  obtain ⟨C, hC0, hK⟩ := kernel_bounds I
  have hbR : 0 < bR S.N := by
    unfold bR
    have hN : (0 : ℝ) < (S.N : ℝ) := by exact_mod_cast (by have := S.hN; omega : 0 < S.N)
    exact Real.rpow_pos_of_pos hN _
  refine ⟨C * bR S.N ^ (-2 : ℝ), fun u q j => ?_⟩
  unfold compDrift
  split_ifs with h
  · exact force_bound_active S hC0 (fun x hx => (hK x hx).1) h
  · simp only [norm_zero]
    exact mul_nonneg hC0 (Real.rpow_nonneg (by
      unfold bR
      have hN : (0 : ℝ) < (S.N : ℝ) := by exact_mod_cast (by have := S.hN; omega : 0 < S.N)
      exact (Real.rpow_pos_of_pos hN _).le) _)

/-- The drift is jointly measurable. -/
theorem compDrift_measurable (S : CompSetting I α Mα Λ T c Cρ Cℓ) :
    Measurable (fun q : ℝ≥0 × Sp S.N => compDrift S q.1 q.2) := by
  refine measurable_pi_iff.mpr fun j => ?_
  have hZjoint : Measurable (fun q : ℝ≥0 × Sp S.N => S.Z q.1 q.2) :=
    stopped_measurable (ζ := S.ζ) I S.hstop.le_life S.hstop.lt_life (fun t => S.hstop.adapted t)
  have hF := (force_measurable I j).comp hZjoint
  have hset : MeasurableSet {q : ℝ≥0 × Sp S.N | (q.1 : ℝ≥0∞) < S.tau j q.2} :=
    measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_fst)
      ((isStopTime_measurable (tau_isStopTime S j)).comp measurable_snd)
  have key : (fun q : ℝ≥0 × Sp S.N => compDrift S q.1 q.2 j) = fun q =>
      if (q.1 : ℝ≥0∞) < S.tau j q.2 then force I S.N (S.Z q.1 q.2) j else 0 := by
    funext q
    rfl
  show Measurable (fun q : ℝ≥0 × Sp S.N => compDrift S q.1 q.2 j)
  rw [key]
  exact Measurable.ite hset hF measurable_const

/-- The `δ` of the comparison is the drift form used by `compPaths_eq_of_sol`. -/
theorem delta_eq_drift (S : CompSetting I α Mα Λ T c Cρ Cℓ) :
    S.delta = fun u q j => if u ≤ T ∧ (u : ℝ≥0∞) < S.tau j q then
      (Real.sqrt (2 * I.σ))⁻¹ • (compDrift S u q j - canonicalField I S.f (u : ℝ) (S.Z u q j).1)
    else 0 := by
  funext u q j
  unfold CompSetting.delta
  by_cases h : u ≤ T ∧ (u : ℝ≥0∞) < S.tau j q
  · rw [if_pos h, if_pos h]
    unfold compDrift
    rw [if_pos h.2]
  · rw [if_neg h, if_neg h]

/-- `τ_i ≤ ζ`. -/
theorem CompSetting.tau_le_zeta (S : CompSetting I α Mα Λ T c Cρ Cℓ) (i : Fin S.N) (p : Sp S.N) :
    S.tau i p ≤ S.ζ p := by
  unfold CompSetting.tau
  exact min_le_left _ _

/-- The velocity identity with the drift `compDrift` (for `t ≤ τ_i`). -/
theorem CompSetting.Z_velocity_drift (S : CompSetting I α Mα Λ T c Cρ Cℓ) (p : Sp S.N) (i : Fin S.N)
    (hw : p.2 i 0 = 0) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ S.tau i p) :
    (S.Z t p i).2 = (S.Z 0 p i).2
      + (∫ u in (0 : ℝ)..(t : ℝ), compDrift S u.toNNReal p i)
      + Real.sqrt (2 * I.σ) • p.2 i t := by
  rw [S.Z_velocity p i hw (ht.trans (S.tau_le_zeta i p))]
  congr 2
  apply intervalIntegral.integral_congr_ae
  have hae : ∀ᵐ x : ℝ ∂(volume : Measure ℝ), x ≠ (t : ℝ) := by
    rw [ae_iff]
    simp
  filter_upwards [hae] with x hx hxI
  rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ (t : ℝ))] at hxI
  have hlt : x.toNNReal < t := by
    refine NNReal.coe_lt_coe.mp ?_
    rw [Real.coe_toNNReal _ hxI.1.le]
    exact lt_of_le_of_ne hxI.2 hx
  have hact : (x.toNNReal : ℝ≥0∞) < S.tau i p :=
    lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr hlt) ht
  unfold compDrift
  rw [if_pos hact]

/-- **The comparison paths equal the true particles up to `τ_i`** (blueprint `comp_eq_original`). -/
theorem comp_eq_original_thm (S : CompSetting I α Mα Λ T c Cρ Cℓ) :
    ∀ᵐ p ∂S.P, ∀ (i : Fin S.N) (s : Set.Icc (0 : ℝ) (T : ℝ)),
      (s.1.toNNReal : ℝ≥0∞) ≤ S.tau i p → S.compMap s p i = S.Z s.1.toNNReal p i := by
  have hW := S.hW.isProbabilityMeasure
  have hw : ∀ᵐ p ∂S.P, ∀ i : Fin S.N, p.2 i 0 = 0 := by
    have h1 : ∀ᵐ x ∂(Measure.pi fun _ : Fin S.N => S.W), ∀ i : Fin S.N, x i 0 = 0 :=
      ae_all_iff.mpr fun i =>
        ((Measure.quasiMeasurePreserving_eval (fun _ : Fin S.N => S.W) i).ae (wiener_ae_zero S.hW))
    exact (Measure.quasiMeasurePreserving_snd
      (μ := margin S.fIn S.N) (ν := Measure.pi fun _ : Fin S.N => S.W)).ae h1
  obtain ⟨Cb, hCb⟩ := compDrift_bounded S
  filter_upwards [hw] with p hp
  intro i s hs
  unfold CompSetting.compMap
  rw [delta_eq_drift S]
  have hpos : ∀ (i : Fin S.N) (t : ℝ≥0), (t : ℝ≥0∞) ≤ S.tau i p →
      (S.Z t p i).1 = (S.Z 0 p i).1 + ∫ u in (0 : ℝ)..(t : ℝ), (S.Z u.toNNReal p i).2 :=
    fun i t ht => S.Z_position p i (ht.trans (S.tau_le_zeta i p))
  have hvel : ∀ (i : Fin S.N) (t : ℝ≥0), (t : ℝ≥0∞) ≤ S.tau i p →
      (S.Z t p i).2 = (S.Z 0 p i).2 + (∫ u in (0 : ℝ)..(t : ℝ), compDrift S u.toNNReal p i)
        + Real.sqrt (2 * I.σ) • p.2 i t :=
    fun i t ht => S.Z_velocity_drift p i (hp i) ht
  have hZc : ∀ q : Sp S.N, Continuous fun t : ℝ≥0 => S.Z t q := fun q =>
    stopped_sol_continuous I q.2 q.1.1 (S.ζ q) (S.hstop.le_life q) (S.hstop.lt_life q)
  exact compPaths_eq_of_sol I S.hF (fun u : Config S.N × ℝ => u.1) S.tau S.Z (compDrift S) hZc
    (fun q => S.Z_zero q) (compDrift_measurable S) (fun u q j => hCb u q j) p hp hpos hvel i s hs

end VPFPChaos.Endgame
