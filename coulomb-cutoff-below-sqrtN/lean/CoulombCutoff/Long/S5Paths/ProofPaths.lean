module

public import CoulombCutoff.Long.S5Paths.Pathcount
public import CoulombCutoff.Long.S2Law.PropPaths
public import CoulombCutoff.Long.S5Paths.ProofPathsAux
public import CoulombCutoff.Long.S5Paths.SublevelAux
public import CoulombCutoff.Long.S5Paths.VisitAux

/-!
# rev3 §5.6-5.7: proof of Proposition `paths` and the extended range (node B.5.11)

* The extended range (rev3 L1942-2018, Q23), `67/120 < β ≤ 14/25` under `eq:disp`:
  `VisitTwiceStatement` (L1982-2004): for `z_i, z_k` with `D_1 = d(z_i, z_k) ≥ L^{-6.35}` and a
  representative path `e` with `|e| ≤ C_c ρ`, Lipschitz `C_c η`, the probability that a particle `j`
  visits both the tube of `i` of radius `ρ = Hη` and the tube of `k` translated by `e` of radius
  `ρ' = Hξ` (with `d(z_j, z_i) ≲ U`) is `≲ ρ(ρ')² U³ max(1, U/D_1)`;
  `NearLabelsStatement` (L1976-1978): up to the stops, outside probability `O(N^{-D})`, for every
  time `a ≤ ts` and every `i` at most `C L^{3.9}` labels `k` have `d(z_i, z_k) < L^{-6.35}`
  (inverse stability and a binomial estimate at time zero);
  `MultiplicityExtStatement` (L2006-2016): for `h < 3`, `l < Hξ`, the multiplicity with `N` times
  the joint probability in place of the second term of `eq:multiplicity`, for the third particles
  `k` with `D_1 ≥ L^{-6.35}`.
* `partner_of_estimates`: `eq:partner` (B.5.8) from the slow partners, the impulse below `V`, the
  third-particle conclusion, the far field and (extended range) the near-label count
  (L1752-1918, Gronwall L1915-1918, L1976-1980).
* `paths_of_pathcount` (L1920-1940 with the reduction of L1574-1669): Proposition `paths` from
  Lemma `group` (B.5.1), the far field (B.5.2), the time-zero components (B.5.3), the mid speeds
  (B.5.6) and `eq:pathcount` (B.5.7).  The pathcount statement is the one of `rangeOf β`, so it
  covers the extended range; the extended-range estimates enter through its proof
  (`pathcount_of_partner`, `partner_of_estimates`, `same_third_particle_bound`).
* `paths_of_section5`: the composition, `PathsStatement` from the statements of §5.

Differs from the paper: the visit estimate is stated for a fixed `j`-law at the start `a` of `J`
(the product structure and the union over `k`, `e` are in the proof), with both visits during
`J`; the retained test `d(z_j, z_k) ≍ W` (L1984) is not part of the event (the bound does not use
it); the near-label count is stated for every time `a ≤ ts` (its proof is one time-zero event); in
`MultiplicityExtStatement` the second term of `D_*` is `N ρ (ρ')² U³ max(1, U/D_1)` without the
constant of the joint probability (absorbed by `L^{0.005}`, as in `D_*`).

Decomposition (sub-lemmas, each with its informal proof and risk in its docstring):
* `visit_twice` from `visit_two_time` (two fixed times, `eq:disp`), `visit_close_time` (duration
  of a close approach, inverse stability) and the mesh `visit_twice_of_two_time` (proved from the dyadic sum and the sorried geometric
  cover `visit_mesh_cover`, `VisitMeshCoverStatement`); `visit_two_time_one/two` are proved
  (`VisitAux.lean`), `sublevel_measure_le` is proved (`SublevelAux.lean`);
* `near_labels` is proved (`near_labels_aux`, `ProofPathsAux.lean`);
* `multiplicity_ext_bound` from `visit_twice` by `multiplicity_ext_of_visit`;
* `partner_of_estimates` from `partner_impulse_of_estimates` (impulse `o(ξ)` on all but
  `O(ℳ log² N)` partners, `PartnerImpulseStatement`) and the Gronwall step `partner_of_impulse`;
* `paths_of_pathcount` from `paths_far_impulse` (impulse `o(η)` from outside the time-zero
  component, `PathsFarImpulseStatement`), the bootstrap `paths_stopped_of_impulse`
  (`PathsStoppedStatement`) and the stopping-time argument `paths_of_stopped` (proved).
`paths_far_impulse` uses `MidSpeedCountStatement` with initial phase distances up to
`C_c L^{-eSlow}` (widened from `L^{-eSlow}`, see `LowMid.lean`).

Main declarations: `VisitTwiceStatement`, `NearLabelsStatement`, `MultiplicityExtStatement`,
`paths_extended_range`, `partner_of_estimates`, `paths_of_pathcount`, `paths_of_section5`,
`PathsStoppedStatement`, `paths_of_stopped`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open Classical

/-- **Two-time visit estimate** (rev3 L1982-2004; B.5.11): `j` visits the tube of `i` of radius
`C_c ρ`, `ρ = Hη`, and the tube of `k` translated by the representative `e` (`|e| ≤ C_c ρ` on `J`,
Lipschitz `C_c η`) of radius `C_c ρ'`, `ρ' = Hξ`, with `d(z_j, z_i) ≤ C_c U`. -/
def VisitTwiceStatement : Prop :=
  PathDet fun N _ _ Cc C e U H a LJ =>
    e.β ∈ Set.Ioc (67 / 120 : ℝ) (14 / 25) →
    let r := rangeOf e.β
    ∀ zi zk : Phase, lScale N ^ (-(6.35 : ℝ)) ≤ phaseDist zi zk →
    ∀ ep : ℝ → Pos, (∀ s ∈ Set.Icc (0 : ℝ) LJ, ‖ep s‖ ≤ Cc * (H * etaScale e.β N)) →
      (∀ s s', ‖ep s - ep s'‖ ≤ Cc * etaScale e.β N * |s - s'|) →
      vlasovMeasure e.g a {zj | phaseDist zj zi ≤ Cc * U ∧
        (∃ s ∈ Set.Icc (0 : ℝ) LJ,
          ‖refPos e.φ a s zj - refPos e.φ a s zi‖ ≤ Cc * (H * etaScale e.β N)) ∧
        ∃ s ∈ Set.Icc (0 : ℝ) LJ,
          ‖refPos e.φ a s zj - refPos e.φ a s zk - ep s‖ ≤ Cc * (H * r.xi e.β N H U)} ≤
        ENNReal.ofReal (C * (H * etaScale e.β N) * (H * r.xi e.β N H U) ^ 2 * U ^ 3 *
          max 1 (U / phaseDist zi zk))

/-- **Two fixed visit times** (rev3 L1994-2001; B.5.11, sub-lemma of `visit_twice`): under the
reference law `g_a` at the start, for elapsed times `s₁, s₂ ∈ [0, L_J]`:
(1) `P(d(z, z_i) ≤ C_c U, x_{s₁}(z) ∈ B̄(p, ρ₁), x_{s₂}(z) ∈ B̄(q, ρ₂)) ≤ C (min(ρ₁, ρ₂) U)³`
(one visit, bounded phase density, Liouville; the velocity ball has radius `O(U)` by Lipschitz
stability); (2) for `s₁ ≠ s₂`, `P(x_{s₁}(z) ∈ B̄(p, ρ₁), x_{s₂}(z) ∈ B̄(q, ρ₂)) ≤
C (ρ₁ ρ₂ / |s₁ - s₂|)³` ("`eq:disp` gives the same bound on the volume in velocity for any time
separation": at the earlier time fix the position in a ball of radius `ρ_{earlier}`; by `eq:disp`
the velocities reaching the later ball lie in a ball of radius `2ρ_{later}/(c |s₁ - s₂|)`).
Risk: M (Liouville, Fubini in `(x, v)`, `DispersionHyp` from `PairSol.disp`). -/
def VisitTwoTimeStatement : Prop :=
  PathDet fun _ _ _ Cc C e U _ a LJ =>
    e.β ∈ Set.Ioc (67 / 120 : ℝ) (14 / 25) →
    ∀ zi : Phase, ∀ s₁ ∈ Set.Icc (0 : ℝ) LJ, ∀ s₂ ∈ Set.Icc (0 : ℝ) LJ, ∀ p q : Pos,
    ∀ ρ₁ ρ₂ : ℝ, 0 ≤ ρ₁ → 0 ≤ ρ₂ →
      vlasovMeasure e.g a {z | phaseDist z zi ≤ Cc * U ∧ ‖refPos e.φ a s₁ z - p‖ ≤ ρ₁ ∧
          ‖refPos e.φ a s₂ z - q‖ ≤ ρ₂} ≤
        ENNReal.ofReal (C * (min ρ₁ ρ₂ * U) ^ 3) ∧
      (s₁ ≠ s₂ → vlasovMeasure e.g a {z | ‖refPos e.φ a s₁ z - p‖ ≤ ρ₁ ∧
          ‖refPos e.φ a s₂ z - q‖ ≤ ρ₂} ≤
        ENNReal.ofReal (C * (ρ₁ * ρ₂ / |s₁ - s₂|) ^ 3))

/-- Clause (1) of `VisitTwoTimeStatement` (rev3 L1994-1996; B.5.11): one visit at two times with
the phase distance restriction.  Informal proof: `g_a ≤ C` (`referenceDensity_bounds`); the map
`y = φ_{a+s_k, a}(z)` preserves Lebesgue measure (`IsVlasovCharacteristic` Liouville, `Infra/VP/Transport`)
and is `K`-Lipschitz (`vacuum_flow_lipschitz`), so `d(z, z_i) ≤ C_c U` puts `y` in
`B(x_k(z_i), K C_c U) × ...` in the velocity, while `x_{s_k}(z) ∈ B(p, ρ_k)` puts the position in a
ball of radius `ρ_k`: volume `C (ρ_k U)³`, for `k = 1` and `k = 2`, hence `min`.  Risk: M. -/
def VisitTwoTimeOneStatement : Prop :=
  PathDet fun _ _ _ Cc C e U _ a LJ =>
    e.β ∈ Set.Ioc (67 / 120 : ℝ) (14 / 25) →
    ∀ zi : Phase, ∀ s₁ ∈ Set.Icc (0 : ℝ) LJ, ∀ s₂ ∈ Set.Icc (0 : ℝ) LJ, ∀ p q : Pos,
    ∀ ρ₁ ρ₂ : ℝ, 0 ≤ ρ₁ → 0 ≤ ρ₂ →
      vlasovMeasure e.g a {z | phaseDist z zi ≤ Cc * U ∧ ‖refPos e.φ a s₁ z - p‖ ≤ ρ₁ ∧
          ‖refPos e.φ a s₂ z - q‖ ≤ ρ₂} ≤
        ENNReal.ofReal (C * (min ρ₁ ρ₂ * U) ^ 3)

/-- Clause (2) of `VisitTwoTimeStatement` (rev3 L1996-2001; B.5.11): two visits at different
times, from `eq:disp`.  Informal proof: `s₁ < s₂` (the other case is symmetric, using the earlier of
the two times as the base).  Substitute `y = φ_{a+s₁,a}(z)` (Liouville), `g_a(z) = g_{a+s₁}(y)·` (the
reference density is bounded by `C`); `x_{s₁}` visit puts `y₁ ∈ B(p, ρ₁)`; for fixed `y₁` the later
position is `X_{a+s₂, a+s₁}(y₁, v)` and `eq:disp` (`DispersionHyp`, available since `β > 67/120`,
`a + s₁ ≥ 0`, `a + s₂ ≤ T`) gives `|v - v'| ≤ 2ρ₂/(c|s₂ - s₁|)` for two velocities reaching
`B(q, ρ₂)`: the velocity set has volume `C (ρ₂/|s₂ - s₁|)³`; Fubini over `y₁`.  Risk: M. -/
def VisitTwoTimeTwoStatement : Prop :=
  PathDet fun _ _ _ _ C e _ _ a LJ =>
    e.β ∈ Set.Ioc (67 / 120 : ℝ) (14 / 25) →
    ∀ s₁ ∈ Set.Icc (0 : ℝ) LJ, ∀ s₂ ∈ Set.Icc (0 : ℝ) LJ, ∀ p q : Pos,
    ∀ ρ₁ ρ₂ : ℝ, 0 ≤ ρ₁ → 0 ≤ ρ₂ → s₁ ≠ s₂ →
      vlasovMeasure e.g a {z | ‖refPos e.φ a s₁ z - p‖ ≤ ρ₁ ∧
          ‖refPos e.φ a s₂ z - q‖ ≤ ρ₂} ≤
        ENNReal.ofReal (C * (ρ₁ * ρ₂ / |s₁ - s₂|) ^ 3)

/-- A path scale has `0 ≤ U`, `0 ≤ a`, `a + L_J ≤ T`, `0 ≤ L_J` (for `T, Δ ≥ 0`). -/
theorem IsPathScale.window {r : PathRange} {N : ℕ} {T Δ U H a LJ : ℝ} (hT : 0 ≤ T) (hΔ : 0 ≤ Δ)
    (h : IsPathScale r N T Δ U H a LJ) : 0 ≤ U ∧ 0 ≤ a ∧ 0 ≤ LJ ∧ a + LJ ≤ T := by
  have hL : 0 ≤ lScale N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rcases h with ⟨rfl, rfl, rfl, ⟨k, rfl⟩, -⟩ | ⟨⟨k, rfl⟩, -, hH, ⟨q, p, ha, hp, -⟩, hLJ, -, haT⟩
  · exact ⟨by positivity, le_rfl, hT, by simp⟩
  · have hR : 0 ≤ r.Rsc N := Real.rpow_nonneg hL _
    have hU : 0 ≤ r.Rsc N * 2 ^ k := by positivity
    have hH0 : 0 ≤ H := by rw [hH]; exact div_nonneg hR (le_min hU zero_le_one)
    exact ⟨hU, by rw [ha]; positivity, hLJ, haT⟩

/-- rev3 L1994-1996 (B.5.11); see `VisitTwoTimeOneStatement`. -/
theorem visit_two_time_one : VisitTwoTimeOneStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP Δ Cc hΔ hCc
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hP.ω_mem
  obtain ⟨Gm, hGm0, hGm⟩ := visitAux_ref_le hP
  obtain ⟨K, hK0, hK⟩ := visitAux_lip hP.ω_mem hP.T_pos hP.datum
  set V : ℝ := (visitUnitVol * visitUnitVol).toReal with hV
  have hVfin : visitUnitVol * visitUnitVol ≠ ⊤ :=
    ENNReal.mul_ne_top visitUnitVol_lt_top.ne visitUnitVol_lt_top.ne
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨Gm * V * (K * Cc) ^ 3, fun f φ N Kε hS U H a LJ hsc => ?_⟩
  obtain ⟨hU, ha, hLJ, haT⟩ := IsPathScale.window hP.T_pos.le hΔ.le hsc
  intro hβ zi s₁ hs₁ s₂ hs₂ p q ρ₁ ρ₂ hρ₁ hρ₂
  have hg : ∀ z, referenceDensity ϕ Cg W fin φ N a z ≤ Gm := fun z =>
    hGm f φ N Kε hS a ⟨ha, by linarith⟩ z
  have hone : ∀ s ∈ Set.Icc (0 : ℝ) LJ, ∀ (p : Pos) (ρ : ℝ), 0 ≤ ρ →
      vlasovMeasure (referenceDensity ϕ Cg W fin φ N) a {z | phaseDist z zi ≤ Cc * U ∧
        ‖refPos φ a s z - p‖ ≤ ρ} ≤ ENNReal.ofReal (Gm * V * (K * Cc) ^ 3 * (ρ * U) ^ 3) := by
    intro s hs p ρ hρ
    refine (visitAux_vlasov_le hg _).trans ?_
    have hmp := IsVlasovCharacteristic.measurePreserving_of_classical hω' hS.sol hS.char (a + s) a
    have hv := visitAux_one hmp zi (Cc * U) ρ K p (by positivity) hρ hK0
      (fun z => hK f hS.sol hS.init φ hS.char a s ha hs.1 (by linarith [hs.2]) z zi)
    have hsub : {z : Phase | phaseDist z zi ≤ Cc * U ∧ ‖refPos φ a s z - p‖ ≤ ρ} ⊆
        {z : Phase | ‖z - zi‖ ≤ Cc * U ∧ ‖(φ (a + s) a z).1 - p‖ ≤ ρ} := by
      rintro z ⟨h1, h2⟩
      exact ⟨(vacuum_norm_sub_le_phaseDist z zi).trans h1, h2⟩
    calc ENNReal.ofReal Gm * volume {z : Phase | phaseDist z zi ≤ Cc * U ∧ ‖refPos φ a s z - p‖ ≤ ρ}
        ≤ ENNReal.ofReal Gm * volume {z : Phase | ‖z - zi‖ ≤ Cc * U ∧ ‖(φ (a + s) a z).1 - p‖ ≤ ρ} :=
          mul_le_mul_right (measure_mono hsub) _
      _ ≤ ENNReal.ofReal Gm * (ENNReal.ofReal (ρ ^ 3 * (K * (Cc * U)) ^ 3) *
            (visitUnitVol * visitUnitVol)) := mul_le_mul_right hv _
      _ = ENNReal.ofReal (Gm * V * (K * Cc) ^ 3 * (ρ * U) ^ 3) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hGm0, ← ENNReal.ofReal_toReal hVfin,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [hV]
          ring
  rcases le_total ρ₁ ρ₂ with h | h
  · rw [min_eq_left h]
    refine le_trans (measure_mono ?_) (hone s₁ hs₁ p ρ₁ hρ₁)
    exact fun z hz => ⟨hz.1, hz.2.1⟩
  · rw [min_eq_right h]
    refine le_trans (measure_mono ?_) (hone s₂ hs₂ q ρ₂ hρ₂)
    exact fun z hz => ⟨hz.1, hz.2.2⟩

/-- rev3 L1996-2001 (B.5.11); see `VisitTwoTimeTwoStatement`. -/
theorem visit_two_time_two : VisitTwoTimeTwoStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP Δ Cc hΔ hCc
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hP.ω_mem
  obtain ⟨Gm, hGm0, hGm⟩ := visitAux_ref_le hP
  set V : ℝ := (visitUnitVol * visitUnitVol).toReal with hV
  have hVfin : visitUnitVol * visitUnitVol ≠ ⊤ :=
    ENNReal.mul_ne_top visitUnitVol_lt_top.ne visitUnitVol_lt_top.ne
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hc := hP.c_pos
  refine ⟨Gm * V * 8 / c ^ 3, fun f φ N Kε hS U H a LJ hsc => ?_⟩
  obtain ⟨hU, ha, hLJ, haT⟩ := IsPathScale.window hP.T_pos.le hΔ.le hsc
  intro hβ
  have hdisp : DispersionHyp ω f T c := by
    rcases hS.disp with h | h
    · exact absurd h (not_le.2 hβ.1)
    · exact h
  have hg : ∀ z, referenceDensity ϕ Cg W fin φ N a z ≤ Gm := fun z =>
    hGm f φ N Kε hS a ⟨ha, by linarith⟩ z
  have key : ∀ s₁ ∈ Set.Icc (0 : ℝ) LJ, ∀ s₂ ∈ Set.Icc (0 : ℝ) LJ, s₁ < s₂ → ∀ p q : Pos,
      ∀ ρ₁ ρ₂ : ℝ, 0 ≤ ρ₁ → 0 ≤ ρ₂ →
      vlasovMeasure (referenceDensity ϕ Cg W fin φ N) a {z | ‖refPos φ a s₁ z - p‖ ≤ ρ₁ ∧
          ‖refPos φ a s₂ z - q‖ ≤ ρ₂} ≤
        ENNReal.ofReal (Gm * V * 8 / c ^ 3 * (ρ₁ * ρ₂ / |s₁ - s₂|) ^ 3) := by
    intro s₁ hs₁ s₂ hs₂ hlt p q ρ₁ ρ₂ hρ₁ hρ₂
    have hκ : 0 < c * (s₂ - s₁) := mul_pos hc (by linarith)
    have hmp := IsVlasovCharacteristic.measurePreserving_of_classical hω' hS.sol hS.char
      (a + s₁) a
    have hΘ : Continuous (φ (a + s₂) (a + s₁)) :=
      (IsVlasovCharacteristic.continuous hω' hS.sol hS.char).comp
        (by fun_prop : Continuous fun y : Phase => (a + s₂, a + s₁, y))
    have hd := visitAux_two hmp hΘ hκ
      (fun x v v' => by
        have h := hdisp φ hS.char (a + s₁) (a + s₂) (by linarith [hs₁.1]) (by linarith)
          (by linarith [hs₂.2]) x v v'
        rwa [add_sub_add_left_eq_sub] at h) p q hρ₁ hρ₂
    have hset : {z : Phase | ‖refPos φ a s₁ z - p‖ ≤ ρ₁ ∧ ‖refPos φ a s₂ z - q‖ ≤ ρ₂} =
        {z : Phase | ‖(φ (a + s₁) a z).1 - p‖ ≤ ρ₁ ∧
          ‖(φ (a + s₂) (a + s₁) (φ (a + s₁) a z)).1 - q‖ ≤ ρ₂} := by
      ext z
      simp only [Set.mem_ofPred_eq, refPos, IsVlasovCharacteristic.comp hω' hS.sol hS.char]
    rw [hset]
    refine (visitAux_vlasov_le hg _).trans ?_
    calc ENNReal.ofReal Gm * volume {z : Phase | ‖(φ (a + s₁) a z).1 - p‖ ≤ ρ₁ ∧
          ‖(φ (a + s₂) (a + s₁) (φ (a + s₁) a z)).1 - q‖ ≤ ρ₂}
        ≤ ENNReal.ofReal Gm * (ENNReal.ofReal (ρ₁ ^ 3 * (2 * ρ₂ / (c * (s₂ - s₁))) ^ 3) *
            (visitUnitVol * visitUnitVol)) := mul_le_mul_right hd _
      _ = ENNReal.ofReal (Gm * V * 8 / c ^ 3 * (ρ₁ * ρ₂ / |s₁ - s₂|) ^ 3) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hGm0, ← ENNReal.ofReal_toReal hVfin,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [abs_sub_comm, abs_of_pos (by linarith : 0 < s₂ - s₁), hV]
          field_simp
          ring
  intro s₁ hs₁ s₂ hs₂ p q ρ₁ ρ₂ hρ₁ hρ₂ hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact key s₁ hs₁ s₂ hs₂ h p q ρ₁ ρ₂ hρ₁ hρ₂
  · have := key s₂ hs₂ s₁ hs₁ h q p ρ₂ ρ₁ hρ₂ hρ₁
    have e : {z : Phase | ‖refPos φ a s₂ z - q‖ ≤ ρ₂ ∧ ‖refPos φ a s₁ z - p‖ ≤ ρ₁} =
        {z : Phase | ‖refPos φ a s₁ z - p‖ ≤ ρ₁ ∧ ‖refPos φ a s₂ z - q‖ ≤ ρ₂} := by
      ext z; exact and_comm
    rw [e] at this
    rw [abs_sub_comm s₁ s₂, mul_comm ρ₁ ρ₂]
    exact this

/-- rev3 L1994-2001 (B.5.11): `visit_two_time` from the two clauses. -/
theorem visit_two_time_of (h1 : VisitTwoTimeOneStatement) (h2 : VisitTwoTimeTwoStatement) :
    VisitTwoTimeStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Δ Cc hΔ hCc
  obtain ⟨C₁, H₁⟩ := h1 ω T β c C₀ κ χ W n fin ϕ Cg hD Δ Cc hΔ hCc
  obtain ⟨C₂, H₂⟩ := h2 ω T β c C₀ κ χ W n fin ϕ Cg hD Δ Cc hΔ hCc
  refine ⟨max C₁ C₂, fun f φ N Kε hsol U H a LJ hsc => ?_⟩
  have hU := (IsPathScale.window hD.T_pos.le hΔ.le hsc).1
  intro hβ zi s₁ hs₁ s₂ hs₂ p q ρ₁ ρ₂ hρ₁ hρ₂
  refine ⟨(H₁ f φ N Kε hsol U H a LJ hsc hβ zi s₁ hs₁ s₂ hs₂ p q ρ₁ ρ₂ hρ₁ hρ₂).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (pow_nonneg (mul_nonneg (le_min hρ₁ hρ₂) hU) _))), fun hne => ?_⟩
  exact (H₂ f φ N Kε hsol U H a LJ hsc hβ s₁ hs₁ s₂ hs₂ p q ρ₁ ρ₂ hρ₁ hρ₂ hne).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (pow_nonneg (div_nonneg (mul_nonneg hρ₁ hρ₂) (abs_nonneg _)) _)))

/-- rev3 L1994-2001 (B.5.11). Route: see `VisitTwoTimeStatement`; the two clauses are
`visit_two_time_one`, `visit_two_time_two`. -/
theorem visit_two_time : VisitTwoTimeStatement :=
  visit_two_time_of visit_two_time_one visit_two_time_two

/-- **Duration of a close approach of two reference paths** (rev3 L1990-1993; B.5.11, sub-lemma of
`visit_twice`): for marks `z_i ≠ z_k` with `D_1 = d(z_i, z_k)`, the elapsed times `s ∈ [0, L_J]` at
which `|x_s(z_i) - x_s(z_k)| ≤ r` have total length `≤ C r / D_1`.  Informal proof: if
`r ≥ c' D_1` the whole interval (`L_J ≤ T`) suffices; otherwise inverse stability gives
`d(φ z_i, φ z_k) ≥ D_1 / L_T`, so while the positions are within `r` the relative speed is
`≥ D_1/(2 L_T)` and varies slowly (`|∇E| ≤ C`); projection on the relative velocity bounds each
pass by `C r / D_1`, and passes are separated by a time `≥ c(T, ‖∇E‖)` (the relative velocity must
turn), so there are `O(1 + T)` of them.  Risk: M. -/
def VisitCloseTimeStatement : Prop :=
  PathDet fun _ _ _ _ C e _ _ a LJ =>
    ∀ zi zk : Phase, 0 < phaseDist zi zk → ∀ r : ℝ, 0 ≤ r →
      MeasureTheory.volume {s ∈ Set.Icc (0 : ℝ) LJ |
          ‖refPos e.φ a s zi - refPos e.φ a s zk‖ ≤ r} ≤
        ENNReal.ofReal (C * r / phaseDist zi zk)

/-- **Inverse stability along the reference flow** (rev3 L1991-1992; B.5.11): `d(z_i, z_k) ≤ C
d(φ_{a+s,a} z_i, φ_{a+s,a} z_k)` for `s ∈ [0, L_J]` (the inverse `φ_{a,a+s}` is Lipschitz). -/
def VisitInverseStabilityStatement : Prop :=
  PathDet fun _ _ _ _ C e _ _ a LJ =>
    ∀ zi zk : Phase, ∀ s ∈ Set.Icc (0 : ℝ) LJ,
      phaseDist zi zk ≤ C * phaseDist (e.φ (a + s) a zi) (e.φ (a + s) a zk)

/-- rev3 L1991-1992 (B.5.11): group law `φ_{a,a+s} ∘ φ_{a+s,a} = id` and `vacuum_flow_lipschitz`. -/
theorem visit_inverse_stability : VisitInverseStabilityStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP Δ Cc hΔ hCc
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hP.ω_mem
  obtain ⟨Cφ, α, hCφ⟩ := vp_bounds_long ω hP.ω_mem T hP.T_pos W n fin hP.datum
  refine ⟨2 * max Cφ 1, fun f φ N Kε hS U H a LJ hsc zi zk s hs => ?_⟩
  obtain ⟨-, ha, -, haT⟩ := IsPathScale.window hP.T_pos.le hΔ.le hsc
  have hBd := hCφ f hS.sol hS.init φ hS.char
  have h1 : a ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith, by linarith [hs.1, hs.2]⟩
  have h2 : a + s ∈ Set.Icc (-1 : ℝ) (T + 1) :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hinv : ∀ z, φ a (a + s) (φ (a + s) a z) = z := fun z => by
    rw [IsVlasovCharacteristic.comp hω' hS.sol hS.char, hS.char.self]
  have hL := vacuum_flow_lipschitz hBd h1 h2 (φ (a + s) a zi) (φ (a + s) a zk)
  rw [hinv, hinv] at hL
  have hn : ‖zi - zk‖ ≤ max Cφ 1 * phaseDist (φ (a + s) a zi) (φ (a + s) a zk) :=
    hL.trans (mul_le_mul (le_max_left _ _) (vacuum_norm_sub_le_phaseDist _ _) (norm_nonneg _)
      (le_trans (by positivity) (le_max_right _ _)))
  have hpd : phaseDist zi zk ≤ 2 * ‖zi - zk‖ := by
    rw [phaseDist, Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
    have := le_max_left ‖zi.1 - zk.1‖ ‖zi.2 - zk.2‖
    have := le_max_right ‖zi.1 - zk.1‖ ‖zi.2 - zk.2‖
    linarith
  calc phaseDist zi zk ≤ 2 * ‖zi - zk‖ := hpd
    _ ≤ 2 * (max Cφ 1 * phaseDist (φ (a + s) a zi) (φ (a + s) a zk)) := by linarith
    _ = _ := by ring

/-- **Sublevel sets of a path with an ODE** (rev3 L1992-1993; B.5.11, analysis sub-lemma of
`visit_close_time`): let `y` be a `C²` curve in `ℝ³` on `[0, L]`, `L ≤ T`, with `y' = v`,
`v' = A`, `|A| ≤ Λ |y|` and speed `|v| ≥ w` whenever `|y| ≤ c w`.  Then
`|{s ∈ [0, L] : |y(s)| ≤ r}| ≤ C r / w`, `C = C(Λ, T, c)`.  Informal proof: for `r ≥ c' w`
(`c' = min(c, 1/(8Λ c) ...)`) use `L ≤ T ≤ (T/c') r / w`.  Otherwise at a time `s₀` with `|y(s₀)| ≤ r`
the direction `e = v(s₀)/|v(s₀)|` satisfies `d/ds (y·e) ≥ w/2` on the pass (the speed stays `≥ w/2`
since `|A| ≤ Λ c' w` and the pass is short), so each connected pass of `{|y| ≤ r}` has length `≤ 4r/w`;
two consecutive passes are separated by a time `≥ τ(Λ, c) > 0` (the velocity must turn by `≥ w`
while `|A| ≤ Λ |y|` and `|y| ≤ c w` only on the passes; outside, Gronwall on `(y, v/w)`), so there
are `≤ 1 + T/τ` passes.  Risk: M (real analysis, no flow input). -/
theorem sublevel_measure_le (Λ T c : ℝ) (hΛ : 0 ≤ Λ) (hT : 0 ≤ T) (hc : 0 < c) :
    ∃ C : ℝ, ∀ L : ℝ, 0 ≤ L → L ≤ T → ∀ y v A : ℝ → Pos, ∀ w r : ℝ, 0 < w → 0 ≤ r →
      (∀ s ∈ Set.Icc (0 : ℝ) L, HasDerivAt y (v s) s ∧ HasDerivAt v (A s) s) →
      (∀ s ∈ Set.Icc (0 : ℝ) L, ‖A s‖ ≤ Λ * ‖y s‖) →
      (∀ s ∈ Set.Icc (0 : ℝ) L, ‖y s‖ ≤ c * w → w ≤ ‖v s‖) →
      MeasureTheory.volume {s ∈ Set.Icc (0 : ℝ) L | ‖y s‖ ≤ r} ≤ ENNReal.ofReal (C * r / w) := by
  exact sublevelAux_main Λ T c hΛ hT hc

/-- rev3 L1990-1993 (B.5.11). Route: see `VisitCloseTimeStatement`: `visit_inverse_stability`
gives the relative speed `≥ D_1/(2C)` while the positions are within `D_1/(2C)`, the relative
acceleration is `≤ ‖∇E‖ |Δx|` (`vp_bounds_long`), and `sublevel_measure_le` with `w = D_1/(2C)`,
`c = 1`. -/
theorem visit_close_time : VisitCloseTimeStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP Δ Cc hΔ hCc
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hP.ω_mem
  obtain ⟨Cφ, α, hCφ⟩ := vp_bounds_long ω hP.ω_mem T hP.T_pos W n fin hP.datum
  obtain ⟨Ci, hCi⟩ := visit_inverse_stability ω T β c C₀ κ χ W n fin ϕ Cg hP Δ Cc hΔ hCc
  obtain ⟨Cs, hCs⟩ := sublevel_measure_le (max Cφ 0) T 1 (le_max_right _ _) hP.T_pos.le one_pos
  refine ⟨Cs * (2 * max Ci 1), fun f φ N Kε hS U H a LJ hsc zi zk hD r hr => ?_⟩
  obtain ⟨-, ha, hLJ, haT⟩ := IsPathScale.window hP.T_pos.le hΔ.le hsc
  have hBd := hCφ f hS.sol hS.init φ hS.char
  have hK : 0 < max Ci 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set K := max Ci 1 with hKdef
  set D1 := phaseDist zi zk with hD1
  have hw : 0 < D1 / (2 * K) := by positivity
  have hxd : ∀ z : Phase, ∀ s : ℝ, HasDerivAt (fun s => refPos φ a s z) (refVel φ a s z) s := by
    intro z s
    have h := (hS.char.deriv a z (a + s)).comp_const_add a s
    have h2 := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt s h
    simpa [refPos, refVel, Function.comp_def] using h2
  have hvd : ∀ z : Phase, ∀ s : ℝ, HasDerivAt (fun s => refVel φ a s z)
      (selfField ω f (a + s) (refPos φ a s z)) s := by
    intro z s
    have h := (hS.char.deriv a z (a + s)).comp_const_add a s
    have h2 := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt s h
    simpa [refPos, refVel, Function.comp_def] using h2
  have hE : ∀ s ∈ Set.Icc (0 : ℝ) LJ, ∀ x x' : Pos,
      ‖selfField ω f (a + s) x - selfField ω f (a + s) x'‖ ≤ max Cφ 0 * ‖x - x'‖ := by
    intro s hs x x'
    have hs' : a + s ∈ Set.Icc (-1 : ℝ) (T + 1) :=
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hd := (hBd.field_contDiff _ hs').differentiable (by norm_num)
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := selfField ω f (a + s)) (s := Set.univ) (x := x') (y := x)
      (fun x _ => hd x) (fun x _ => (hBd.fderiv_field_le _ hs' x)) convex_univ
      (Set.mem_univ _) (Set.mem_univ _)
    calc _ ≤ Cφ * ‖x - x'‖ := this
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have hmeas := hCs LJ hLJ (by linarith) (fun s => refPos φ a s zi - refPos φ a s zk)
    (fun s => refVel φ a s zi - refVel φ a s zk)
    (fun s => selfField ω f (a + s) (refPos φ a s zi) -
      selfField ω f (a + s) (refPos φ a s zk)) (D1 / (2 * K)) r hw hr
    (fun s _ => ⟨(hxd zi s).sub (hxd zk s), (hvd zi s).sub (hvd zk s)⟩)
    (fun s hs => hE s hs _ _)
    (fun s hs hy => by
      have hst := hCi f φ N Kε hS U H a LJ hsc zi zk s hs
      have hpd : 0 ≤ phaseDist (φ (a + s) a zi) (φ (a + s) a zk) :=
        add_nonneg (norm_nonneg _) (norm_nonneg _)
      have h1 : D1 ≤ K * (‖refPos φ a s zi - refPos φ a s zk‖ +
          ‖refVel φ a s zi - refVel φ a s zk‖) :=
        hst.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpd)
      have h2 : ‖refPos φ a s zi - refPos φ a s zk‖ * K ≤ D1 / 2 := by
        rw [one_mul, le_div_iff₀ (by positivity)] at hy
        rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]; nlinarith
      rw [div_le_iff₀ (by positivity)]
      nlinarith)
  refine hmeas.trans (le_of_eq ?_)
  congr 1
  field_simp

/-- **The mesh cover of the two visit times** (rev3 L1985-2004; B.5.11, sub-lemma of
`visit_twice_of_two_time`, deterministic).  Let `ρ = Hη`, `ρ' = Hξ`, `D_1 = d(z_i, z_k)`,
`M = max(1, U/D_1)`, `K = max C 1`.  The statement: there are a level bound `L_max` and finite sets
`P ℓ` of "mesh pairs" `(s₁, s₂, p, q)` (visit times in `[0, L_J]` and centres), `ℓ` the dyadic level
`σ_ℓ = 2^ℓ ρ/U`, with `#P ℓ ≤ K 4^ℓ (ρ/ρ') M`, `|s₁ - s₂| ≥ 2^{ℓ-1} ρ/U` for `ℓ ≥ 1`, such that
every `z_j` of the event of `visit_twice` lies in some
`{d(z, z_i) ≤ C_c U, |x_{s₁}(z) - p| ≤ Kρ, |x_{s₂}(z) - q| ≤ Kρ'}`, `(s₁, s₂, p, q) ∈ P ℓ`.
Informal proof (precise covering): `h_1 = ρ/U`, `h_2 = ρ'/max(U, D_1)` (`h_2 ≤ h_1` as `ρ' ≤ ρ`,
i.e. `θ ≥ 0`, `scale_exponents`: `θ ≥ 1.13 - 1.5 z_* ≥ 0.005`), cells `I_m = [m h_1, (m+1) h_1]`,
`I'_n = [n h_2, (n+1) h_2]` of `[0, L_J]`, centres `p = x_{m h_1}(z_i)`, `q = x_{n h_2}(z_k) + e(n h_2)`.
A visit `z_j` has times `t ∈ I_m`, `t' ∈ I'_n` of the two events.  The relative velocity of the
reference paths of marks at phase distance `ε` is `≤ K_Φ ε` (`vp_bounds_long`, Lipschitz flow), so
`|x_t(z_j) - x_t(z_i)| ≤ C_c ρ` gives `|x_{m h_1}(z_j) - p| ≤ (C_c + K_Φ C_c) ρ`, and
`|x_{t'}(z_j) - x_{t'}(z_k) - e(t')| ≤ C_c ρ'` gives the same at `n h_2` with radius `C ρ'` (relative
speed of `j, k` is `≤ K_Φ (C_c U + D_1) ≤ C max(U, D_1)`, `|e'| ≤ C_c η ≤ C_c D_1` since
`η ≤ L^{-9.24} ≤ L^{-6.35} ≤ D_1`).  Level: `ℓ = 0` if `|t - t'| ≤ 4ρ/U`, otherwise `ℓ ≥ 1` with
`2^{ℓ+1} ρ/U < |t - t'| ≤ 2^{ℓ+2} ρ/U`, so `|m h_1 - n h_2| ≥ 2^ℓ ρ/U` (margin `2 h_1`).
The set `P ℓ` is the set of `(m, n)` with `|m h_1 - n h_2| ≤ 2^{ℓ+2} ρ/U + 2 h_1` such that cell
`I'_n` meets `{s ∈ [0, L_J] : |x_s(z_i) - x_s(z_k)| ≤ r_ℓ}`, `r_ℓ = C σ_ℓ U`: indeed
`|x_{t'}(z_i) - x_{t'}(z_k)| ≤ |x_{t'}(z_i) - x_{t'}(z_j)| + |x_{t'}(z_j) - x_{t'}(z_k) - e(t')| +
|e(t')| ≤ C ρ + C σ_ℓ U + C ρ' + C ρ ≤ r_ℓ` (use `σ_ℓ U ≥ ρ`).  Counting `n`: such a cell is
contained in `{|x_s(z_i) - x_s(z_k)| ≤ r_ℓ + K_Φ D_1 h_2 ≤ r_ℓ + C ρ'}`, the cells are disjoint, so
`#n ≤ visit_close_time(r_ℓ + C ρ')/(D_1 h_2) ≤ C (σ_ℓ U/ρ') M`; for fixed `n` the number of `m` is
`≤ C (σ_ℓ U/ρ + 1) ≤ C 2^ℓ`.  Hence `#P ℓ ≤ C 2^ℓ 2^ℓ (ρ/ρ') M`.  Risk: M (bookkeeping; uses
`visit_close_time`, `vp_bounds_long`, `scale_exponents`). -/
def VisitMeshCoverStatement : Prop :=
  PathDet fun N _ _ Cc C e U H a LJ =>
    e.β ∈ Set.Ioc (67 / 120 : ℝ) (14 / 25) →
    let r := rangeOf e.β
    ∀ zi zk : Phase, lScale N ^ (-(6.35 : ℝ)) ≤ phaseDist zi zk →
    ∀ ep : ℝ → Pos, (∀ s ∈ Set.Icc (0 : ℝ) LJ, ‖ep s‖ ≤ Cc * (H * etaScale e.β N)) →
      (∀ s s', ‖ep s - ep s'‖ ≤ Cc * etaScale e.β N * |s - s'|) →
      ∃ Lmax : ℕ, ∃ P : ℕ → Finset (ℝ × ℝ × Pos × Pos),
        (∀ ℓ : ℕ, ((P ℓ).card : ℝ) ≤ max C 1 * 4 ^ ℓ *
          ((H * etaScale e.β N) / (H * r.xi e.β N H U)) * max 1 (U / phaseDist zi zk)) ∧
        (∀ ℓ : ℕ, ∀ x ∈ P ℓ, x.1 ∈ Set.Icc (0 : ℝ) LJ ∧ x.2.1 ∈ Set.Icc (0 : ℝ) LJ ∧
          (1 ≤ ℓ → 2 ^ (ℓ - 1) * ((H * etaScale e.β N) / U) ≤ |x.1 - x.2.1|)) ∧
        {zj | phaseDist zj zi ≤ Cc * U ∧
          (∃ s ∈ Set.Icc (0 : ℝ) LJ,
            ‖refPos e.φ a s zj - refPos e.φ a s zi‖ ≤ Cc * (H * etaScale e.β N)) ∧
          ∃ s ∈ Set.Icc (0 : ℝ) LJ,
            ‖refPos e.φ a s zj - refPos e.φ a s zk - ep s‖ ≤ Cc * (H * r.xi e.β N H U)} ⊆
          ⋃ ℓ ∈ Finset.range Lmax, ⋃ x ∈ P ℓ,
            {z | phaseDist z zi ≤ Cc * U ∧
              ‖refPos e.φ a x.1 z - x.2.2.1‖ ≤ max C 1 * (H * etaScale e.β N) ∧
              ‖refPos e.φ a x.2.1 z - x.2.2.2‖ ≤ max C 1 * (H * r.xi e.β N H U)}

/-- rev3 L1985-2004 (B.5.11); see `VisitMeshCoverStatement`. -/
theorem visit_mesh_cover (hc : VisitCloseTimeStatement) : VisitMeshCoverStatement := by
  sorry

/-- **The mesh of the two visit times** (rev3 L1985-2004; B.5.11): `visit_twice` from the fixed-time
estimates.  Informal proof: mesh the visit time `t` of the tube of `i` with step `ρ/U` (relative
speed of `j` and `i` is `≤ L_T C_c U`) and the visit time `t'` of the translated tube of `k` with
step `ρ'/max(U, D_1)`; for dyadic `σ ≍ max(ρ/U, |t - t'|)` the reference positions of `i, k` at `t'`
are within `C σ U` (`|e| ≤ C_c ρ`), so `visit_close_time` (with `r = CσU`) leaves
`C (σU/ρ') max(1, U/D_1)` choices of `t'` and `C σU/ρ` choices of `t` per `t'`;
`visit_two_time` (enlarged balls) gives `C (ρρ')³/σ³` per pair (clause (1) when `|t - t'| ≤ ρ/U`).
The sum over dyadic `σ ≥ ρ/U` is dominated by `σ = ρ/U`: `C ρ (ρ')² U³ max(1, U/D_1)`.
Risk: M (mesh bookkeeping; uses only the flow bounds of `vp_bounds_long` besides the two
sub-lemmas). -/
theorem visit_twice_of_two_time (h2 : VisitTwoTimeStatement) (hc : VisitCloseTimeStatement) :
    VisitTwiceStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Δ Cc hΔ hCc
  obtain ⟨C₂, H₂⟩ := h2 ω T β c C₀ κ χ W n fin ϕ Cg hD Δ Cc hΔ hCc
  obtain ⟨C₁, H₁⟩ := visit_mesh_cover hc ω T β c C₀ κ χ W n fin ϕ Cg hD Δ Cc hΔ hCc
  set K : ℝ := max C₁ 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  set C₂' : ℝ := max C₂ 0 with hC₂'
  have hC₂0 : 0 ≤ C₂' := le_max_right _ _
  refine ⟨16 * K ^ 7 * C₂', fun f φ N Kε hS U H a LJ hsc => ?_⟩
  intro hβ r zi zk hzik ep hep hLip
  obtain ⟨Lmax, P, hcard, hP, hsub⟩ := H₁ f φ N Kε hS U H a LJ hsc hβ zi zk hzik ep hep hLip
  have hN2 := hS.two_le
  have hβ' : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25) := ⟨hD.β_mem.1, hD.β_mem.2⟩
  have hr : rangeOf β = extRange := by
    have : ¬ β ≤ 67 / 120 := not_le.2 hβ.1
    simp [rangeOf, this]
  obtain ⟨hH0, hU0, -⟩ := scale_exponents (r := rangeOf β) (Or.inr hr) hN2 hsc
  have hη0 : 0 < etaScale β N := by
    unfold etaScale cutoffScale
    have : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    exact Real.rpow_pos_of_pos (by positivity) _
  have hξ0 : 0 < (rangeOf β).xi β N H U :=
    mul_pos hη0 (Real.rpow_pos_of_pos (by have := one_lt_lScale hN2; linarith) _)
  set η := etaScale β N with hη
  set ξ := (rangeOf β).xi β N H U with hξ
  set D₁ := phaseDist zi zk with hD₁
  have hD₁0 : 0 < D₁ := by
    refine lt_of_lt_of_le (Real.rpow_pos_of_pos (by have := one_lt_lScale hN2; linarith) _) hzik
  set M : ℝ := max 1 (U / D₁) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hρ0 : 0 < H * η := mul_pos hH0 hη0
  have hρ'0 : 0 < H * ξ := mul_pos hH0 hξ0
  -- the two-time bounds for every member of the mesh
  have hb : ∀ ℓ : ℕ, ∀ x ∈ P ℓ, vlasovMeasure (referenceDensity ϕ Cg W fin φ N) a
      {z | phaseDist z zi ≤ Cc * U ∧ ‖refPos φ a x.1 z - x.2.2.1‖ ≤ K * (H * η) ∧
        ‖refPos φ a x.2.1 z - x.2.2.2‖ ≤ K * (H * ξ)} ≤
      ENNReal.ofReal (8 * C₂' * (K ^ 2 * (H * ξ) * U) ^ 3 / 8 ^ ℓ) := by
    intro ℓ x hx
    obtain ⟨hx1, hx2, hx3⟩ := hP ℓ x hx
    have h12 := H₂ f φ N Kε hS U H a LJ hsc hβ zi x.1 hx1 x.2.1 hx2 x.2.2.1 x.2.2.2
      (K * (H * η)) (K * (H * ξ)) (by positivity) (by positivity)
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · refine h12.1.trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : min (K * (H * η)) (K * (H * ξ)) * U ≤ K * (H * ξ) * U :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hU0.le
      have h2 : 0 ≤ min (K * (H * η)) (K * (H * ξ)) * U :=
        mul_nonneg (le_min (by positivity) (by positivity)) hU0.le
      have h3 : (min (K * (H * η)) (K * (H * ξ)) * U) ^ 3 ≤ (K * (H * ξ) * U) ^ 3 :=
        pow_le_pow_left₀ h2 h1 3
      have h4 : (K * (H * ξ) * U) ^ 3 ≤ (K ^ 2 * (H * ξ) * U) ^ 3 := by
        apply pow_le_pow_left₀ (by positivity)
        have : K ≤ K ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ H * ξ)) hU0.le
        linarith
      have h5 : 0 ≤ (K ^ 2 * (H * ξ) * U) ^ 3 := by positivity
      calc C₂ * (min (K * (H * η)) (K * (H * ξ)) * U) ^ 3 ≤ C₂' * (K ^ 2 * (H * ξ) * U) ^ 3 :=
            mul_le_mul (le_max_left _ _) (h3.trans h4) (by positivity) hC₂0
        _ ≤ 8 * C₂' * (K ^ 2 * (H * ξ) * U) ^ 3 / 8 ^ 0 := by
            rw [pow_zero, div_one]; nlinarith [mul_nonneg hC₂0 h5]
    · obtain ⟨j, rfl⟩ : ∃ j, ℓ = j + 1 := ⟨ℓ - 1, by omega⟩
      have hd := hx3 (by omega)
      simp only [Nat.add_sub_cancel] at hd
      have hdpos : 0 < 2 ^ j * ((H * η) / U) := by positivity
      have hne : x.1 ≠ x.2.1 := by
        intro h
        rw [h, sub_self, abs_zero] at hd
        linarith
      refine le_trans (measure_mono ?_) ((h12.2 hne).trans (ENNReal.ofReal_le_ofReal ?_))
      · exact fun z hz => ⟨hz.2.1, hz.2.2⟩
      · have hq : K * (H * η) * (K * (H * ξ)) / |x.1 - x.2.1| ≤ K ^ 2 * (H * ξ) * U / 2 ^ j := by
          rw [div_le_div_iff₀ (lt_of_lt_of_le hdpos hd) (by positivity)]
          have : K * (H * η) * (K * (H * ξ)) * 2 ^ j = K ^ 2 * (H * ξ) * U * (2 ^ j * ((H * η) / U)) := by
            field_simp
          rw [this]
          exact mul_le_mul_of_nonneg_left hd (by positivity)
        have hq0 : 0 ≤ K * (H * η) * (K * (H * ξ)) / |x.1 - x.2.1| := by positivity
        have hc3 := pow_le_pow_left₀ hq0 hq 3
        have : (K ^ 2 * (H * ξ) * U / 2 ^ j) ^ 3 = (K ^ 2 * (H * ξ) * U) ^ 3 / 8 ^ j := by
          rw [div_pow, ← pow_mul, mul_comm j 3, pow_mul]; norm_num
        rw [this] at hc3
        calc C₂ * (K * (H * η) * (K * (H * ξ)) / |x.1 - x.2.1|) ^ 3
            ≤ C₂' * ((K ^ 2 * (H * ξ) * U) ^ 3 / 8 ^ j) :=
              mul_le_mul (le_max_left _ _) hc3 (by positivity) hC₂0
          _ = 8 * C₂' * (K ^ 2 * (H * ξ) * U) ^ 3 / 8 ^ (j + 1) := by
              rw [pow_succ]; field_simp; ring
  -- the union bound
  refine le_trans (measure_mono hsub) ?_
  refine le_trans (measure_biUnion_finset_le _ _) ?_
  have hlevel : ∀ ℓ ∈ Finset.range Lmax, vlasovMeasure (referenceDensity ϕ Cg W fin φ N) a
      (⋃ x ∈ P ℓ, {z | phaseDist z zi ≤ Cc * U ∧ ‖refPos φ a x.1 z - x.2.2.1‖ ≤ K * (H * η) ∧
        ‖refPos φ a x.2.1 z - x.2.2.2‖ ≤ K * (H * ξ)}) ≤
      ENNReal.ofReal (((P ℓ).card : ℝ) * (8 * C₂' * (K ^ 2 * (H * ξ) * U) ^ 3 / 8 ^ ℓ)) := by
    intro ℓ _
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun x hx => hb ℓ x hx).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  refine (Finset.sum_le_sum hlevel).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ℓ _ => by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hterm : ∀ ℓ : ℕ, ((P ℓ).card : ℝ) * (8 * C₂' * (K ^ 2 * (H * ξ) * U) ^ 3 / 8 ^ ℓ) ≤
      (8 * K ^ 7 * C₂') * ((H * η) * (H * ξ) ^ 2 * U ^ 3 * M) * (1 / 2) ^ ℓ := by
    intro ℓ
    have hc := hcard ℓ
    have hq : 0 ≤ 8 * C₂' * (K ^ 2 * (H * ξ) * U) ^ 3 / 8 ^ ℓ := by positivity
    calc ((P ℓ).card : ℝ) * (8 * C₂' * (K ^ 2 * (H * ξ) * U) ^ 3 / 8 ^ ℓ)
        ≤ (K * 4 ^ ℓ * ((H * η) / (H * ξ)) * M) * (8 * C₂' * (K ^ 2 * (H * ξ) * U) ^ 3 / 8 ^ ℓ) :=
          mul_le_mul_of_nonneg_right hc hq
      _ = (8 * K ^ 7 * C₂') * ((H * η) * (H * ξ) ^ 2 * U ^ 3 * M) * (1 / 2) ^ ℓ := by
          have e : (1 / 2 : ℝ) ^ ℓ = 4 ^ ℓ / 8 ^ ℓ := by
            rw [← div_pow]; norm_num
          rw [e]
          field_simp
  have hA : 0 ≤ (8 * K ^ 7 * C₂') * ((H * η) * (H * ξ) ^ 2 * U ^ 3 * M) := by positivity
  calc ∑ ℓ ∈ Finset.range Lmax, ((P ℓ).card : ℝ) * (8 * C₂' * (K ^ 2 * (H * ξ) * U) ^ 3 / 8 ^ ℓ)
      ≤ ∑ ℓ ∈ Finset.range Lmax, (8 * K ^ 7 * C₂') * ((H * η) * (H * ξ) ^ 2 * U ^ 3 * M) *
          (1 / 2) ^ ℓ := Finset.sum_le_sum fun ℓ _ => hterm ℓ
    _ = (8 * K ^ 7 * C₂') * ((H * η) * (H * ξ) ^ 2 * U ^ 3 * M) *
          ∑ ℓ ∈ Finset.range Lmax, (1 / 2 : ℝ) ^ ℓ := by rw [← Finset.mul_sum]
    _ ≤ (8 * K ^ 7 * C₂') * ((H * η) * (H * ξ) ^ 2 * U ^ 3 * M) * 2 :=
          mul_le_mul_of_nonneg_left (sum_geometric_two_le _) hA
    _ = _ := by ring


/-- rev3 L1982-2004 (B.5.11). Route: mesh of the two visit times (`visit_twice_of_two_time`),
inverse stability (`visit_close_time`), the two-time estimate with `eq:disp`
(`visit_two_time`). -/
theorem visit_twice : VisitTwiceStatement :=
  visit_twice_of_two_time visit_two_time visit_close_time

/-- **Number of nearby labels** (rev3 L1976-1978; B.5.11): in the extended range, up to the stops,
outside probability `O(N^{-D})`, at every time `a ≤ ts` every `i` has at most `C L^{3.9}` labels
`k ≠ i` with `d(Z_i(a), Z_k(a)) < L^{-6.35}` (`L^{3.9} = N L^{-6·6.35}`,
`near_labels_exponent`).  The bad event involves the constant `C` (`PathProbC`). -/
def NearLabelsStatement : Prop :=
  PathProbC fun N pd _ _ _ _ C ts Z₀ =>
    67 / 120 < pd.β ∧ ∃ a ∈ Set.Icc (0 : ℝ) ts, ∃ i : Fin N,
      C * lScale N ^ (3.9 : ℝ) <
        (((Finset.univ.erase i).filter (fun k =>
          phaseDist (pd.Φ a Z₀ i) (pd.Φ a Z₀ k) < lScale N ^ (-(6.35 : ℝ)))).card : ℝ)

/-- rev3 L1976-1978 (B.5.11). Route: inverse stability up to the stops (`d(z_i(0), z_k(0)) ≲
L^{-6.35}`), bounded phase density, binomial tail at time zero. -/
theorem near_labels : NearLabelsStatement :=
  near_labels_aux

/-- **Multiplicity in the extended range** (rev3 L2006-2016; B.5.11): for `67/120 < β`, `h < 3`,
`ε ≤ l < Hξ`, `l ≤ b`, `W ≥ V`, after omitting `≤ C_c ℳ` possible partners (one set for all
centres and smaller intervals), for every `k` with `D_1 = d(z_i, z_k) ≥ L^{-6.35}` the number of
remaining possible partners meeting `k` on a smaller interval before their individual stops is
`≤ L^{0.005}(F + N ρ (ρ')² U³ max(1, U/D_1))`, `ρ = Hη`, `ρ' = Hξ`. -/
def MultiplicityExtStatement : Prop :=
  PathProb fun N pd _ _ Δ Cc ts Z₀ =>
    let r := rangeOf pd.β
    67 / 120 < pd.β ∧ ∃ U H a LJ : ℝ, IsPathScale r N pd.T Δ U H a LJ ∧ a ≤ ts ∧
    hExpo N H < 3 ∧ ∃ i : Fin N, ∃ w l : ℝ, r.Vcut N H U ≤ lScale N ^ (-w) ∧
      cutoffScale pd.β N ≤ l ∧ l ≤ r.bsc N ∧ l < H * r.xi pd.β N H U ∧
      ¬ ∃ 𝒪 : Finset (Fin N), (𝒪.card : ℝ) ≤ Cc * r.Mcal N H U ∧
        ∀ q : ℕ, (q : ℝ) * r.Ksc N H U w ≤ LJ → ∀ k : Fin N,
          lScale N ^ (-(6.35 : ℝ)) ≤ phaseDist (pd.Φ a Z₀ i) (pd.Φ a Z₀ k) →
          (meetCount pd Z₀ a (r.xi pd.β N H U) k (pd.partners Z₀ Cc U H a LJ i \ 𝒪)
            (q * r.Ksc N H U w) (min ((q + 1) * r.Ksc N H U w) (min LJ (ts - a)))
            l (lScale N ^ (-w)) : ℝ) ≤
          lScale N ^ (0.005 : ℝ) * (r.Fnet pd.β N H U w +
            N * (H * etaScale pd.β N) * (H * r.xi pd.β N H U) ^ 2 * U ^ 3 *
              max 1 (U / phaseDist (pd.Φ a Z₀ i) (pd.Φ a Z₀ k)))

/-- **The deletion argument with the joint visit probability** (rev3 L2006-2016; B.5.11): the
multiplicity in the extended range from `visit_twice`.  Informal proof (as `multiplicity_bound`,
L1854-1868): before the individual stop `|e_j| ≤ Hξ`, and `e_k` (initial value `0`, Lipschitz
`O(η)`, `|e_k| ≤ C H η = Cρ` on `J` up to the stops) has a net at precision `Hξ` on each smaller
interval of `exp(O(F log N))` representatives `e`; an encounter of `j` with `k` within `l < Hξ`
gives `|x_s(z_j) - x_s(z_k) - e(s)| ≤ C_c ρ'`, and `j` is a possible partner of `i`, so for fixed
`i, k, e` the event of `j` is that of `VisitTwiceStatement` (probability
`p ≤ C ρ (ρ')² U³ max(1, U/D_1)`).  Condition on `z_i` (product law at the start; transfer at
local starts, `ℳ ≥ 𝒫`), remove disjoint groups of `m = ⌈D_ext⌉` neighbours of a centre satisfying a
test (`D_ext = L^{0.005}(F + N ρ(ρ')²U³max(1,U/D_1))`): each group has probability
`≤ (e N p/m)^m ≤ (e C L^{-0.005})^m`, and the choice of centre, interval and representative costs
`exp(O(F log N)) ≤ exp(o(m log N))`; more than `C_c ℳ` removed labels has probability
`e^{-c ℳ log N}`.  Risk: H (the same machinery as `multiplicity_bound`: Lemma `delete`, nets of
representatives, transfer of laws). -/
theorem multiplicity_ext_of_visit (hv : VisitTwiceStatement) : MultiplicityExtStatement := by
  sorry

/-- rev3 L2006-2016 (B.5.11). Route: `visit_twice`, deletion argument of `multiplicity_bound`
(`multiplicity_ext_of_visit`). -/
theorem multiplicity_ext_bound : MultiplicityExtStatement :=
  multiplicity_ext_of_visit visit_twice

/-- The extended range (rev3 L1942-2018; B.5.11, Q23): the three estimates above. -/
theorem paths_extended_range :
    VisitTwiceStatement ∧ NearLabelsStatement ∧ MultiplicityExtStatement :=
  ⟨visit_twice, near_labels, multiplicity_ext_bound⟩

/-- Absolute impulse of `G/N`, `G = χ(2|·|/b) K_ε = K_ε - farKernelLong`, received by `i` on
`[t₀, t₁]` from the labels `j ∈ P`, `j ≠ i` (rev3 L1586-1589, L1773, L1920-1924). -/
noncomputable def gImpulseFrom {N : ℕ} (χ : ℝ → ℝ) (Kε : Pos → Pos) (b : ℝ)
    (Φ : ℝ → Config N → Config N) (Z₀ : Config N) (i : Fin N) (P : Finset (Fin N))
    (t₀ t₁ : ℝ) : ℝ :=
  ∫ t in t₀..t₁, ∑ j ∈ P.erase i, (N : ℝ)⁻¹ *
    ‖Kε ((Φ t Z₀ i).1 - (Φ t Z₀ j).1) - farKernelLong χ Kε b ((Φ t Z₀ i).1 - (Φ t Z₀ j).1)‖

/-- **The impulse on a possible partner is `o(ξ)`** (rev3 L1790-1798, L1884-1912, L1976-1980;
B.5.8, sub-lemma of `partner_of_estimates`): up to the stops, outside probability `O(N^{-D})`, for
every scale and `i`, all but `C ℳ log² N` possible partners `j` receive, on every `[a, a + s]`
reached before their individual stop, an absolute impulse of `G/N` at most `L^{-δ/8} ξ`.
The bad event involves `C` (`PathProbC`). -/
def PartnerImpulseStatement : Prop :=
  PathProbC fun N pd _ _ Δ Cc C ts Z₀ =>
    ∃ U H a LJ : ℝ, IsPathScale (rangeOf pd.β) N pd.T Δ U H a LJ ∧ a ≤ ts ∧ ∃ i : Fin N,
      C * (rangeOf pd.β).Mcal N H U * Real.log N ^ 2 <
        (((pd.partners Z₀ Cc U H a LJ i).filter (fun j =>
          ∃ s ∈ Set.Icc (0 : ℝ) (min LJ (ts - a)),
            pd.BeforeIndivStop Z₀ a ((rangeOf pd.β).xi pd.β N H U) j s ∧
            lScale N ^ (-(deltaPath / 8)) * (rangeOf pd.β).xi pd.β N H U <
              gImpulseFrom pd.χ pd.Kε ((rangeOf pd.β).bsc N) pd.Φ Z₀ j Finset.univ a
                (a + s))).card : ℝ)

/-- rev3 L1752-1918, L1976-1980 (B.5.8). Informal proof: omit the very slow partners
(`SlowPartnersStatement`, `≤ C_c ℳ`), the partners with impulse `> C_c L^{-δ/4} ξ` below the speed
`V` (`ImpulseBelowVStatement`, pointwise in time), and for each of the `O(log² N)` tests `(l, W)`
(dyadic `l ∈ [ε, b]`, dyadic `W ∈ [V, N²]`) the omitted set and the `< n ≤ ℳ + 1` remaining bad
partners of `ThirdParticleConclusionStatement`.  For the others, each time of `[0, s]` with relative
speed `≥ V` to `k` and `|X_j - X_k| ∈ [l, 2l]` (or `≤ ε`) is in an encounter of the test
`(2l, W)` before the individual stop; contacts are sustained approaches (`contact_speed_stable`,
`W ≥ V ≫ C_s η`), so `impulse_of_speed` (shells, ball) bounds the impulse per encounter by
`C/(N l W)` and per test by `C L^{-0.005} ξ`; speeds `≥ N²` cost `O(η²/N)` (`faster_contacts`).
In the extended range the `≤ C L^{3.9} + 1` labels `k` near `i` (`NearLabelsStatement`) meet `j`
at speed `≳ U/C_c` and cost `C L^{3.9} η²/U ≤ C L^{-0.19} ξ` (clause 3 of `impulse_of_speed`).
Sum: `(C_c L^{-δ/4} + C L^{-0.005} log² N + C L^{-0.19}) ξ ≤ L^{-δ/8} ξ` for large `N`.
Risk: H. -/
theorem partner_impulse_of_estimates (hs : SlowPartnersStatement) (hb : ImpulseBelowVStatement)
    (ht : ThirdParticleConclusionStatement) (hn : NearLabelsStatement) :
    PartnerImpulseStatement := by
  sorry

/-- **Deterministic Gronwall step of `eq:partner`** (rev3 L1913-1918; B.5.8): the statement of
`partner_gronwall_det`.  For a datum, `B, C_s, Δ, C_c`, far-field time constants `c', C', C_F`,
there is `N₀` such that for `N ≥ N₀`, every particle flow, `t_s ≤ T` up to the stops, if the time
set where some label has far-field error `> C_F L^{-eFar}` has length `≤ C' e^{-c'𝒫}`, then at every
path scale with `a ≤ t_s`, a label `j` whose error `|e_j(s)|` exceeds `C_c H ξ` at some
`s ∈ [0, min(L_J, t_s - a)]` has, at some `s` of that interval reached before its individual stop,
absolute impulse of `G/N` on `[a, a+s]` more than `L^{-δ/8} ξ`. -/
def PartnerGronwallStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ B Cs Δ Cc : ℝ, 0 < B → 0 < Cs → 0 < Δ → 1 ≤ Cc →
  ∀ c' C' CF : ℝ, 0 < c' → ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → N₀ ≤ N → ∀ Φ : ℝ → Config N → Config N,
    IsParticleFlow Kε Φ → ∀ Z₀ : Config N, ∀ ts ∈ Set.Icc (0 : ℝ) T,
    (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N).BeforeStop
      B Cs ts Z₀ →
    (volume {t ∈ Set.Icc (0 : ℝ) ts | ∃ i,
        CF * lScale N ^ (-(rangeOf β).eFar) <
          farError ω f χ Kε ((rangeOf β).bsc N) t (Φ t Z₀) i}).toReal ≤
      C' * Real.exp (-(c' * (rangeOf β).Pcal N)) →
    ∀ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ → a ≤ ts → ∀ j : Fin N,
      (∃ s ∈ Set.Icc (0 : ℝ) (min LJ (ts - a)),
        Cc * H * (rangeOf β).xi β N H U <
          ‖(⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ :
            PathData N).errPos Z₀ a s j‖) →
      ∃ s ∈ Set.Icc (0 : ℝ) (min LJ (ts - a)),
        (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ :
          PathData N).BeforeIndivStop Z₀ a ((rangeOf β).xi β N H U) j s ∧
        lScale N ^ (-(deltaPath / 8)) * (rangeOf β).xi β N H U <
          gImpulseFrom χ Kε ((rangeOf β).bsc N) Φ Z₀ j Finset.univ a (a + s)

/-- rev3 L1913-1918 (B.5.8). Informal proof: write `e = e_j`, `ė(s) = ∫_0^s (F_j(r) - E_r(x_r(z_j))) dr`
(`ė(0) = 0` since the reference path starts at the actual mark; `F_j` the particle field).  Split
`F_j = E_{a+r}(X_j(r)) + [N⁻¹ ∑_{k≠j} (K_ε - G)(X_j - X_k) - E] + N⁻¹ ∑_{k≠j} G(X_j - X_k)`.
The last part integrates to `≤ gImpulseFrom ≤ L^{-δ/8} ξ` as long as `s` is before the individual
stop (hypothesis of the contrapositive); the bracket is `≤ C_F L^{-eFar}` off the exceptional times
and `≤ C/b² + C_E` (`FarFieldKernelStatement`, `vp_bounds_long`) on them, so it integrates to
`≤ C L_J L^{-eFar} + (C/b² + C_E) C' e^{-c'𝒫}`; and
`|E(X_j(r)) - E(x_r(z_j))| ≤ ‖∇E‖_∞ |e(r)|`.  With `|e(r)| ≤ ∫_0^r |ė|`, Gronwall gives
`|ė(s)| ≤ e^{‖∇E‖ T} (L^{-δ/8} ξ + o(ξ)) < ξ`, using `L^{-eFar}`, `e^{-c'𝒫} ≪ ξ`
(`far_field_xi_std/ext`, `N ≥ N₀`).  So the stop is never reached on `[0, min(L_J, t_s - a)]` unless
the impulse is large, and `|e(s)| ≤ L_J sup|ė| ≤ C_c H ξ` (`L_J ≤ H`).  If `|e|` exceeds
`C_c H ξ` the first time `s` at which `|ė|` reaches `ξ` (or the time of exceedance) is reached before
the stop, and the impulse bound fails there.  Risk: M-H (calculus: product of Gronwall and the
exceptional-time integral; the exponent arithmetic is in `Exponents.lean`). -/
theorem partner_gronwall_det (hfk : FarFieldKernelStatement) : PartnerGronwallStatement := by
  sorry

/-- **Gronwall up to the individual stop** (rev3 L1913-1918; B.5.8): `eq:partner` from the impulse
bound and the far field.  Informal proof: for `j` outside the exceptions of
`PartnerImpulseStatement`, `\dot e_j(s) = ∫_0^s (F_j - E(x_r(z_j)))`, with
`F_j = E(X_j) + (far-field error) + (G/N part)`; the far-field error integrates to
`≤ C L_J L^{-eFar} + (C/b² + C) C' e^{-c'𝒫} = o(ξ)` (`FarFieldTimesStatement`,
`FarFieldKernelStatement`, `far_field_xi_std/ext`) and `|E(X_j) - E(x_r)| ≤ ‖∇E‖ |e_j(r)|`
(`vp_bounds_long`).  Gronwall gives `|\dot e_j| = o(ξ)` before the individual stop, so by continuity
the stop is not reached on `[0, min(L_J, ts - a)]`, and `|e_j(s)| ≤ L_J · o(ξ) ≤ C_c H ξ`
(`L_J ≤ H` locally, `L_J = T`, `H = 1` globally).  Risk: M. -/
theorem partner_of_impulse (hi : PartnerImpulseStatement) (hff : FarFieldTimesStatement)
    (hfk : FarFieldKernelStatement) : PartnerStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD B Cs Δ Cc D hB hCs hΔ hCc hDp
  obtain ⟨C₁, hC₁⟩ := hi ω T β c C₀ κ χ W n fin ϕ Cg hD B Cs Δ Cc D hB hCs hΔ hCc hDp
  obtain ⟨c', C', CF, hc', hF⟩ := hff ω T β c C₀ κ χ W n fin ϕ Cg hD B Cs D hB hCs hDp
  obtain ⟨N₀, hN₀⟩ := partner_gronwall_det hfk ω T β c C₀ κ χ W n fin ϕ Cg hD B Cs Δ Cc hB hCs
    hΔ hCc c' C' CF hc'
  refine ⟨max C₁ 0 + max CF 0 + ((N₀ : ℝ) + 1) ^ D, ?_⟩
  intro f φ N Kε hsol Φ hΦ
  have hN2 : 2 ≤ N := hsol.two_le
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNr : (0 : ℝ) < (N : ℝ) ^ (-D) := Real.rpow_pos_of_pos hNpos _
  have hN0D : (0 : ℝ) ≤ ((N₀ : ℝ) + 1) ^ D := Real.rpow_nonneg (by positivity) _
  by_cases hN : N₀ ≤ N
  · have h1 := hC₁ f φ N Kε hsol Φ hΦ
    have h2 := hF f φ N Kε hsol Φ hΦ
    set pd : PathData N := ⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ with hpd
    refine le_trans (measure_mono (t := {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T,
          pd.BeforeStop B Cs ts Z₀ ∧
          ∃ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ ∧ a ≤ ts ∧ ∃ i : Fin N,
            C₁ * (rangeOf β).Mcal N H U * Real.log N ^ 2 <
              (((pd.partners Z₀ Cc U H a LJ i).filter (fun j =>
                ∃ s ∈ Set.Icc (0 : ℝ) (min LJ (ts - a)),
                  pd.BeforeIndivStop Z₀ a ((rangeOf β).xi β N H U) j s ∧
                  lScale N ^ (-(deltaPath / 8)) * (rangeOf β).xi β N H U <
                    gImpulseFrom χ Kε ((rangeOf β).bsc N) Φ Z₀ j Finset.univ a
                      (a + s))).card : ℝ)} ∪
        {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T, pd.BeforeStop B Cs ts Z₀ ∧
          C' * Real.exp (-(c' * (rangeOf β).Pcal N)) <
            (volume {t ∈ Set.Icc (0 : ℝ) ts | ∃ i,
              CF * lScale N ^ (-(rangeOf β).eFar) <
                farError ω f χ Kε ((rangeOf β).bsc N) t (Φ t Z₀) i}).toReal}) ?_)
      ((measure_union_le _ _).trans ?_)
    · rintro Z₀ ⟨ts, hts, hbs, U, H, a, LJ, hsc, hat, i, hcard⟩
      by_cases hfar : C' * Real.exp (-(c' * (rangeOf β).Pcal N)) <
          (volume {t ∈ Set.Icc (0 : ℝ) ts | ∃ i,
            CF * lScale N ^ (-(rangeOf β).eFar) <
              farError ω f χ Kε ((rangeOf β).bsc N) t (Φ t Z₀) i}).toReal
      · exact Or.inr ⟨ts, hts, hbs, hfar⟩
      · refine Or.inl ⟨ts, hts, hbs, U, H, a, LJ, hsc, hat, i, lt_of_le_of_lt ?_
          (lt_of_lt_of_le hcard ?_)⟩
        · have hM : 0 ≤ (rangeOf β).Mcal N H U * Real.log N ^ 2 := by
            refine mul_nonneg ?_ (by positivity)
            unfold PathRange.Mcal
            refine mul_nonneg (mul_nonneg ?_ ?_) (le_trans zero_le_one (le_max_right _ _))
            · exact Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _
            · exact Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _
          have hC : C₁ ≤ max C₁ 0 + max CF 0 + ((N₀ : ℝ) + 1) ^ D := by
            have := le_max_left C₁ 0
            have := le_max_right CF 0
            linarith
          nlinarith
        · refine Nat.cast_le.2 (Finset.card_le_card fun j hj => ?_)
          rw [Finset.mem_filter] at hj ⊢
          refine ⟨hj.1, ?_⟩
          exact hN₀ f φ N Kε hsol hN Φ hΦ Z₀ ts hts hbs (not_lt.1 hfar) U H a LJ hsc hat j hj.2
    · have h1' : _ ≤ ENNReal.ofReal (max C₁ 0 * (N : ℝ) ^ (-D)) :=
        h1.trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hNr.le))
      have h2' : _ ≤ ENNReal.ofReal (max CF 0 * (N : ℝ) ^ (-D)) :=
        h2.trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hNr.le))
      refine (add_le_add h1' h2').trans ?_
      rw [← ENNReal.ofReal_add (mul_nonneg (le_max_right _ _) hNr.le)
        (mul_nonneg (le_max_right _ _) hNr.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith
  · have : IsProbabilityMeasure (initialMeasure fin) := nearAux_isProb hD.datum
    have : IsProbabilityMeasure (initialLaw fin N) := by unfold initialLaw; infer_instance
    refine (prob_le_one).trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlt : (N : ℝ) ≤ (N₀ : ℝ) + 1 := by
      have : N < N₀ := not_le.1 hN
      have : (N : ℝ) ≤ N₀ := by exact_mod_cast this.le
      linarith
    have hge : 1 ≤ ((N₀ : ℝ) + 1) ^ D * (N : ℝ) ^ (-D) := by
      have h := Real.rpow_le_rpow hNpos.le hlt hDp.le
      have e : ((N₀ : ℝ) + 1) ^ D * (N : ℝ) ^ (-D) = ((N₀ : ℝ) + 1) ^ D / (N : ℝ) ^ D := by
        rw [Real.rpow_neg hNpos.le]; ring
      rw [e, le_div_iff₀ (Real.rpow_pos_of_pos hNpos _)]
      linarith
    have h0 : 0 ≤ (max C₁ 0 + max CF 0) * (N : ℝ) ^ (-D) :=
      mul_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _)) hNr.le
    nlinarith

/-- **`eq:partner` from the estimates of §§5.4-5.5, 5.7** (rev3 L1752-1918, L1976-1980; B.5.8):
the very slow partners (`SlowPartnersStatement`), the impulse below `V`
(`ImpulseBelowVStatement`), the third-particle conclusion for each test with the shell estimate
(`ThirdParticleConclusionStatement`, `impulse_of_speed`), the integrated far field
(`FarFieldTimesStatement`, `FarFieldKernelStatement`, `far_field_xi_std/ext`), Gronwall up to the
individual stop, and in the extended range the nearby labels (`NearLabelsStatement`,
`near_cost_ext`) give `PartnerStatement`. -/
theorem partner_of_estimates (hs : SlowPartnersStatement) (hb : ImpulseBelowVStatement)
    (ht : ThirdParticleConclusionStatement) (hn : NearLabelsStatement)
    (hff : FarFieldTimesStatement) (hfk : FarFieldKernelStatement) : PartnerStatement :=
  partner_of_impulse (partner_impulse_of_estimates hs hb ht hn) hff hfk

/-- **The impulse from outside the time-zero component is `o(η)`** (rev3 L1613-1641, L1656-1669,
L1688-1696; B.5.11, sub-lemma of `paths_of_pathcount`): up to the stops, outside probability
`O(N^{-D})`, every `i` receives on `[0, ts]` an absolute impulse of `G/N` at most `L^{-δ/8} η`
from the labels `j` outside its component of `initialGraph Z₀ N^{-1/5}`.  Informal proof: such `j`
have `d(Z_i(0), Z_j(0)) > N^{-1/5}`, so every contact (`|X_i - X_j| ≤ b`) is at speed
`w ≳ N^{-1/5} ≫ C_s η` and is a sustained approach (`contact_speed_stable` on sub-intervals of a
small length `Δ'`, `O(1 + T/Δ')` contacts per pair).  Contacts at speed `≥ N²`:
`faster_contacts`.  Speed in `[U, 2U]`, `L^{-eSlow} ≤ U ≤ N²`: the shell bounds of
`impulse_of_speed` and `eq:pathcount` (`PathCountStatement`, global or local `J`, dyadic `l ∈ [ε, b]`)
give `C L^{-δ} H η` per `(J, U, l)`, `O(L^{-δ} η log² N)` in total.  Speed `< L^{-eSlow}`: the
initial phase distance is in `[L^δ η, C_c L^{-eSlow}]` and the reference paths approach within
`C_c η`, so the mid-speed counts (`MidSpeedCountStatement`) and clause 3 of
`impulse_of_speed` give `C Σ_W (η²/W)(N η² W⁴ + log N) = O(η (L^{-0.015} + L^{-δ} log N))`
(`low_mid_sum`/`_ext`, `N η³ ≤ L^{14.175}`).  Risk: H. -/
def PathsFarImpulseStatement : Prop :=
  PathProb fun N pd _ _ _ _ ts Z₀ =>
    ∃ i : Fin N, lScale N ^ (-(deltaPath / 8)) * etaScale pd.β N <
      gImpulseFrom pd.χ pd.Kε ((rangeOf pd.β).bsc N) pd.Φ Z₀ i
        (Finset.univ.filter fun j =>
          ¬ (initialGraph Z₀ ((N : ℝ) ^ (-(1 / 5 : ℝ)))).Reachable i j) 0 ts

/-- rev3 L1613-1669, L1688-1696 (B.5.11). Route: see `PathsFarImpulseStatement`. -/
theorem paths_far_impulse (hpc : PathCountStatement) (hm : MidSpeedCountStatement) :
    PathsFarImpulseStatement := by
  sorry

/-- **Proposition `paths` within the stops** (B.5.11, sub-lemma of `paths_of_pathcount`): there is
a stop level `C_s` such that, outside probability `O(N^{-D})`, at no time `ts` up to which
`λ ≤ Bp` and all errors are `≤ C_s η` does some error exceed `C_s η / 2`.  This is the content
of the bootstrap of rev3 L1610-1626, L1920-1940 (`η_a = C_* 2^a η ≤ C_s η / 2` on every interval
`a`); the continuity argument is `paths_of_stopped`. -/
def PathsStoppedStatement : Prop :=
  ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25), ∀ c : ℝ, 0 < c →
  ∀ C₀ : ℝ, ∀ κ ∈ Set.Ioo (0 : ℝ) (1 / 100000), ∀ B D : ℝ, 0 < B → 0 < D →
  ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin →
  ∀ ϕ : Phase → ℝ, IsMollifier ϕ → ∀ Cg : ℝ, MollifierConstant ϕ Cg W fin → ∃ Cs C : ℝ, 0 < Cs ∧
    ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      (β ≤ 67 / 120 ∨ DispersionHyp ω f T c) →
      ∀ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f φ →
      ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
      ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
        initialLaw fin N {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T,
            (∀ t ∈ Set.Icc (0 : ℝ) ts,
              logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin t Z₀ ≤ B * pLong β κ N ∧
              ∀ i, phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ Cs * etaScale β N) ∧
            ∃ i, Cs / 2 * etaScale β N < phaseDist (Φ ts Z₀ i) (φ ts 0 (Z₀ i))} ≤
          ENNReal.ofReal (C * (N : ℝ) ^ (-D))

/-- The error `t ↦ d(Z_i(t), φ_{t,0}(Z_i(0)))` is continuous. -/
theorem pathsAux_continuous_dist {ω : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : IsVlasovCharacteristic ω f φ) {N : ℕ} {Kε : Pos → Pos} {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ) (Z₀ : Config N) (i : Fin N) :
    Continuous fun s => phaseDist (Φ s Z₀ i) (φ s 0 (Z₀ i)) := by
  have h1 : Continuous fun s => Φ s Z₀ :=
    continuous_iff_continuousAt.2 fun t => (hΦ.deriv Z₀ t).continuousAt
  have h2 : Continuous fun s => φ s 0 (Z₀ i) :=
    continuous_iff_continuousAt.2 fun t => (hφ.deriv 0 (Z₀ i) t).continuousAt
  have h3 : Continuous fun s => Φ s Z₀ i := (continuous_apply i).comp h1
  unfold phaseDist
  fun_prop

/-- **The stopping-time argument** (rev3 L1610-1612, "continuity and induction exclude the stop";
B.5.11): `PathsStatement` from `PathsStoppedStatement` with `C = max(C, C_s)`.  If
`λ < Bp` on `[0, t)` and some error exceeds `C_s η` at `t`, the first time `τ` at which some error
reaches `C_s η` satisfies `0 < τ < t` (errors vanish at `0` and are continuous), all errors are
`≤ C_s η` on `[0, τ]` and one equals `C_s η > C_s η / 2` at `τ`. -/
theorem paths_of_stopped (h : PathsStoppedStatement) : PathsStatement := by
  intro ω hω T hT β hβ c hc C₀ κ hκ B D hB hD W n fin hdat ϕ hϕ Cg hCg
  obtain ⟨Cs, C, hCs, hmain⟩ := h ω hω T hT β hβ c hc C₀ κ hκ B D hB hD W n fin hdat ϕ hϕ Cg hCg
  refine ⟨max C Cs, fun f hf hf0 hdisp φ hφ N hN Kε hK Φ hΦ => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hη : 0 < etaScale β N := by
    unfold etaScale cutoffScale
    exact Real.rpow_pos_of_pos (mul_pos hN0 (Real.rpow_pos_of_pos hN0 _)) _
  set η := etaScale β N with hηdef
  set d : Config N → Fin N → ℝ → ℝ := fun Z₀ i s => phaseDist (Φ s Z₀ i) (φ s 0 (Z₀ i))
    with hddef
  have hcont : ∀ Z₀ i, Continuous (d Z₀ i) := fun Z₀ i => pathsAux_continuous_dist hφ hΦ Z₀ i
  have hd0 : ∀ Z₀ i, d Z₀ i 0 = 0 := fun Z₀ i => by
    simp [hddef, hΦ.zero, hφ.self, phaseDist]
  have hsub : {Z₀ : Config N | ∃ t ∈ Set.Icc (0 : ℝ) T,
      (∀ s ∈ Set.Ico (0 : ℝ) t,
        logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin s Z₀ < B * pLong β κ N) ∧
      ∃ i, max C Cs * η < phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i))} ⊆
      {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T,
        (∀ t ∈ Set.Icc (0 : ℝ) ts,
          logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin t Z₀ ≤ B * pLong β κ N ∧
          ∀ i, phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ Cs * η) ∧
        ∃ i, Cs / 2 * η < phaseDist (Φ ts Z₀ i) (φ ts 0 (Z₀ i))} := by
    rintro Z₀ ⟨t, ht, hlog, i₀, hi₀⟩
    have hi₀' : Cs * η < d Z₀ i₀ t :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right _ _) hη.le) hi₀
    set S : Set ℝ := Set.Icc 0 t ∩ ⋃ i, {s | Cs * η ≤ d Z₀ i s} with hSdef
    have hSc : IsClosed S :=
      isClosed_Icc.inter (isClosed_iUnion_of_finite fun i =>
        isClosed_le continuous_const (hcont Z₀ i))
    have htS : t ∈ S := ⟨⟨ht.1, le_rfl⟩, Set.mem_iUnion.2 ⟨i₀, hi₀'.le⟩⟩
    have hSne : S.Nonempty := ⟨t, htS⟩
    have hSbdd : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
    set τ := sInf S with hτdef
    have hτS : τ ∈ S := hSc.csInf_mem hSne hSbdd
    have hτle : τ ≤ t := csInf_le hSbdd htS
    have hbelow : ∀ s ∈ Set.Ico 0 τ, ∀ i, d Z₀ i s < Cs * η := by
      intro s hs i
      by_contra hcon
      have : s ∈ S := ⟨⟨hs.1, hs.2.le.trans hτle⟩, Set.mem_iUnion.2 ⟨i, not_lt.1 hcon⟩⟩
      exact absurd (csInf_le hSbdd this) (not_le.2 hs.2)
    have hτpos : 0 < τ := by
      rcases (Set.mem_iUnion.1 hτS.2) with ⟨i, hi⟩
      by_contra hcon
      have hτ0 : τ = 0 := le_antisymm (not_lt.1 hcon) hτS.1.1
      have : Cs * η ≤ d Z₀ i 0 := by rw [← hτ0]; exact hi
      rw [hd0] at this
      exact absurd this (not_le.2 (mul_pos hCs hη))
    -- the bound at `τ` by continuity from the left
    have hatτ : ∀ i, d Z₀ i τ ≤ Cs * η := by
      intro i
      have hcl : τ ∈ closure (Set.Ico 0 τ) := by
        rw [closure_Ico hτpos.ne]; exact ⟨hτpos.le, le_rfl⟩
      have hclosed : IsClosed {s | d Z₀ i s ≤ Cs * η} := isClosed_le (hcont Z₀ i) continuous_const
      exact hclosed.closure_subset_iff.2 (fun s hs => (hbelow s hs i).le) hcl
    have hτlt : τ < t := by
      refine lt_of_le_of_ne hτle fun hτt => ?_
      have := hatτ i₀
      rw [hτt] at this
      linarith
    refine ⟨τ, ⟨hτS.1.1, hτle.trans ht.2⟩, fun s hs => ⟨(hlog s ⟨hs.1, lt_of_le_of_lt hs.2 hτlt⟩).le,
      fun i => ?_⟩, ?_⟩
    · rcases lt_or_eq_of_le hs.2 with h | h
      · exact (hbelow s ⟨hs.1, h⟩ i).le
      · rw [h]; exact hatτ i
    · rcases (Set.mem_iUnion.1 hτS.2) with ⟨i, hi⟩
      refine ⟨i, lt_of_lt_of_le ?_ hi⟩
      nlinarith [mul_pos hCs hη]
  calc initialLaw fin N _ ≤ initialLaw fin N _ := measure_mono hsub
    _ ≤ ENNReal.ofReal (C * (N : ℝ) ^ (-D)) :=
        hmain f hf hf0 hdisp φ hφ N hN Kε hK Φ hΦ
    _ ≤ ENNReal.ofReal (max C Cs * (N : ℝ) ^ (-D)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_pos_of_pos hN0 _).le)

/-- **The bootstrap on intervals of length `Δ`** (rev3 L1610-1626, L1920-1940; B.5.11).
Informal proof: fix `m_D` (`InitialComponentsStatement`), `C'_{m_D}` (`GroupMotionStatement` for
`r ≤ m_D`, force constant from `IsCutoffKernel`), then `Δ` small (`contact_speed_stable`) and `C_*`
large with `(1 + C'_{m_D})(Δ + 1/C_*) < 1/4`, `C_s = 2 C_* 2^{⌈T/Δ⌉}`; apply the probabilistic
statements with `(B, C_s, Δ)`.  On interval `a` (error `< η_a/2` at its start,
`η_a = C_* 2^a η`) form groups by joining initial marks within `200 L_T η_a` (inside components of
`initialGraph Z₀ N^{-1/5}`, so `≤ m_D` members).  External accelerations of a group: far field
(`FarFieldTimesStatement`, `FarFieldKernelStatement`: `O(Δ L^{-eFar}) = o(η)` integrated), the
`G/N` impulse from outside the component (`PathsFarImpulseStatement`, `o(η)`) and from the other
groups of the component (`≤ m_D`, speed `≥ 100 η_a`, clause 4 of `impulse_of_speed`:
`C_{m_D} η²/η_a`).  Lemma `group` bounds the velocity error increase by
`C'_{m_D}(Δ η_a + η) + o(η)`, the position error increases by `≤ Δ η_a`, so the error stays
`< 3η_a/4 + o(η) < η_a` on interval `a` and is `< η_{a+1}/2` at its end; hence `≤ C_s η / 2`
up to `ts`.  Risk: H. -/
theorem paths_stopped_of_impulse (hg : GroupMotionStatement) (hff : FarFieldTimesStatement)
    (hfk : FarFieldKernelStatement) (hc : InitialComponentsStatement)
    (hfi : PathsFarImpulseStatement) : PathsStoppedStatement := by
  sorry

/-- **Proposition `paths` from `eq:pathcount`** (rev3 L1920-1940 and the reduction L1574-1669;
B.5.11): Lemma `group`, the far field, the time-zero components, the mid speeds and the pathcount
estimate (for `rangeOf β`, both ranges) give `PathsStatement`. -/
theorem paths_of_pathcount (hg : GroupMotionStatement) (hff : FarFieldTimesStatement)
    (hfk : FarFieldKernelStatement) (hc : InitialComponentsStatement)
    (hm : MidSpeedCountStatement) (hpc : PathCountStatement) : PathsStatement :=
  paths_of_stopped (paths_stopped_of_impulse hg hff hfk hc
    (paths_far_impulse hpc hm))

/-- **Proposition 6 from the statements of §5** (B.5.11): the composition of
`partner_of_estimates`, `pathcount_of_partner` and `paths_of_pathcount`. -/
theorem paths_of_section5 : PathsStatement :=
  paths_of_pathcount group_motion far_field_times far_field_kernel initial_components_small
    mid_speed_count
    (pathcount_of_partner
      (partner_of_estimates slow_partners_excluded impulse_below_V same_third_particle_bound
        near_labels far_field_times far_field_kernel)
      pathtube_bound)

end CoulombCutoff
