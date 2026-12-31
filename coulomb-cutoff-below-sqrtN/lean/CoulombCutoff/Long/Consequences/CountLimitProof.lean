module

public import CoulombCutoff.Short.S5Consequences.CountLimit
public import CoulombCutoff.MainTheoremLong
public import CoulombCutoff.Long.S1Intro.VisitCorollary
public import CoulombCutoff.Infra.VP.Bounds
public import CoulombCutoff.Long.S6Visits.Sharpness

/-!
# Remark 6 (d): the collision count limit is proved (`encounterCountLimit_holds`)

Proof of `EncounterCountLimit` from Theorem 3 of rev3 (`visits_holds`, `VisitsStatement`) at
`β = 51/100`, with the cutoff kernel `maxCutoffKernel` (constant `C₀ = 4`, `sharp_maxCutoffKernel_four`)
and `ν = deltaBeta β / 2`, `D = 1`.
* `h₀`: the `h₀` of `visits_holds` for the bound `G` on `‖∇E‖` given by `vp_bounds` (uniform over
  the class `IsShortDatum c M B`, depending only on `ω, T, c, M, B`); so `h₀` depends only on
  `ω, T, c, M, B`.
* The event `{δ ≤ |C_I/(N²ε²) - collisionRate f I|}` (with `I = [a, b]`) is contained in the event of
  `VisitsStatement` for `N` large, since `C N^{-deltaBeta β + ν} → 0`; the latter has probability
  `≤ C N^{-1} → 0`. `encounterCount = pairEncounterCount` at `ε = shortCutoff N` is `rfl`.
Case `a = b` is included.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Filter Topology

/-- **Remark 6 (d)**: the collision count limit, proved from Theorem 3 (`visits_holds`). -/
theorem encounterCountLimit_holds : EncounterCountLimit := by
  intro ω hω T hT c hc M B
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  obtain ⟨c', -, G, hG⟩ := vp_bounds hω' hT.le c M B
  obtain ⟨h₀, hh₀, hV⟩ := visits_holds G
  refine ⟨h₀, hh₀, ?_⟩
  intro fin hfin f hf hf0 Φ hΦ a b ha hab hb hba δ hδ
  obtain ⟨n, hL⟩ := hfin.isLongDatum
  have hβ : (51 / 100 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) (14 / 25) := ⟨by norm_num, by norm_num⟩
  set x : ℝ := deltaBeta (51 / 100) / 2 with hx_def
  have hx : 0 < x := by
    have := deltaBeta_pos_of_mem hβ
    rw [hx_def]; linarith
  have hexp : -deltaBeta (51 / 100) + x = -x := by rw [hx_def]; ring
  obtain ⟨C, hC⟩ := hV ω hω T hT (51 / 100) hβ c hc 4 1 x one_pos hx fin n fin hL
  -- the gradient bound on `[0, T]` from `vp_bounds`
  have hgrad : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ y : Pos,
      ‖fderiv ℝ (selfField ω f t) y‖ ≤ G := by
    intro t ht y
    obtain ⟨-, -, -, -, -, -, hEk⟩ := hG fin f hfin hf hf0 t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 := hEk 1 (by norm_num) y
    rwa [norm_iteratedFDeriv_one] at h1
  have hdisp : (51 / 100 : ℝ) ≤ 67 / 120 ∨ DispersionHyp ω f T c := Or.inl (by norm_num)
  -- the kernels
  have hpos : ∀ N : ℕ, 2 ≤ N → 0 < shortCutoff N := fun N hN => by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact Real.rpow_pos_of_pos (by linarith) _
  have hK : ∀ N : ℕ, 2 ≤ N → IsCutoffKernel ω (cutoffScale (51 / 100) N) 4
      (maxCutoffKernel ω (shortCutoff N)) := fun N hN =>
    sharp_maxCutoffKernel_four ω (shortCutoff N) hω (hpos N hN)
  -- the rate of the small term
  have hsmall : Tendsto (fun N : ℕ => C * (N : ℝ) ^ (-x)) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop hx).comp tendsto_natCast_atTop_atTop
    simpa using h1.const_mul C
  have hev : ∀ᶠ N : ℕ in atTop, C * (N : ℝ) ^ (-x) < δ :=
    (tendsto_order.1 hsmall).2 δ hδ
  have hup : Tendsto (fun N : ℕ => ENNReal.ofReal (C * (N : ℝ) ^ (-(1 : ℝ)))) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop one_pos).comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun N : ℕ => C * (N : ℝ) ^ (-(1 : ℝ))) atTop (𝓝 0) := by
      simpa using h1.const_mul C
    simpa using ENNReal.tendsto_ofReal h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · exact Eventually.of_forall (fun N => zero_le)
  · filter_upwards [eventually_ge_atTop 2, hev] with N hN hsN
    refine (measure_mono ?_).trans (by
      have := hC f hf hf0 hdisp hgrad N hN (maxCutoffKernel ω (shortCutoff N)) (hK N hN)
        (Φ N) (hΦ N hN)
      rw [hexp] at this
      exact this)
    intro Z₀ hZ
    refine ⟨a, b, ha, hab, hb, hba, ?_⟩
    have hcount : encounterCount (Φ N) (Set.Icc a b) Z₀ =
        pairEncounterCount (Φ N) (cutoffScale (51 / 100) N) (Set.Icc a b) Z₀ := rfl
    have hZ' : δ ≤ |(pairEncounterCount (Φ N) (cutoffScale (51 / 100) N) (Set.Icc a b) Z₀ : ℝ) /
        ((N : ℝ) ^ 2 * cutoffScale (51 / 100) N ^ 2) - collisionRate f (Set.Icc a b)| := by
      rw [← hcount]; exact hZ
    exact lt_of_lt_of_le hsN hZ'

end CoulombCutoff
