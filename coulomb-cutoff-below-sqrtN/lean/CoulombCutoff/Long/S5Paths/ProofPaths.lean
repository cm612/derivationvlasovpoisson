module

public import CoulombCutoff.Long.S5Paths.PathcountCore
public import CoulombCutoff.Long.S2Law.PropPaths
public import CoulombCutoff.Long.S5Paths.ProofPathsAux
public import CoulombCutoff.Long.S5Paths.SublevelAux
public import CoulombCutoff.Long.S5Paths.VisitAux
public import CoulombCutoff.Long.S5Paths.GronwallAux
public import CoulombCutoff.Long.S5Paths.SecondTransferAux
public import CoulombCutoff.Long.S5Paths.MultiplicityExtAux
public import CoulombCutoff.Long.S5Paths.ThirdDetAux
public import CoulombCutoff.Long.S5Paths.ProofPathsLeafAux
public import CoulombCutoff.Long.S5Paths.ProofPathsLeafProb
public import CoulombCutoff.Long.S5Paths.SlowDomAssembly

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
  of a close approach, inverse stability) and the mesh `visit_twice_of_two_time` (proved from the dyadic sum and the geometric
  cover `visit_mesh_cover`, `VisitMeshCoverStatement`, proved from `leafAux_mesh_cover` of
  `ProofPathsLeafAux.lean`); `visit_two_time_one/two` are proved
  (`VisitAux.lean`), `sublevel_measure_le` is proved (`SublevelAux.lean`);
* `near_labels` is proved (`near_labels_aux`, `ProofPathsAux.lean`);
* `multiplicity_ext_bound` from `visit_twice` by `multiplicity_ext_of_visit`;
* `partner_of_estimates` from `partner_impulse_of_estimates` (impulse `o(ξ)` on all but
  `O(ℳ log² N)` partners, `PartnerImpulseStatement`) and the Gronwall step `partner_of_impulse`;
* `paths_of_pathcount` from `paths_far_impulse` (impulse `o(η)` from outside the time-zero
  component, `PathsFarImpulseStatement`), the bootstrap `paths_stopped_of_impulse`
  (`PathsStoppedStatement`) and the stopping-time argument `paths_of_stopped` (proved).
The three probabilistic leaves `partner_impulse_of_estimates`, `paths_far_impulse`,
`paths_stopped_of_impulse` are proved here by union bounds from deterministic cores in
`ProofPathsLeafProb.lean` (`partner_impulse_det` from the leaves `partner_excluded`,
`partner_impulse_one`; the leaves `paths_far_impulse_det`, `paths_bootstrap_det`).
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

/-- rev3 L1985-2004 (B.5.11); see `VisitMeshCoverStatement`.  Lean proof: the deterministic core
`leafAux_mesh_cover` (`ProofPathsLeafAux.lean`) with `K_Φ` of `visitAux_lip`, the relative
positions `leafAux_relpos_lip`, `visit_close_time`, `ξ ≤ η` (`θ ≥ 0.005`) and
`η ≤ L^{-9.24} ≤ L^{-6.35} ≤ D_1`; `C = meshK0`. -/
theorem visit_mesh_cover (hc : VisitCloseTimeStatement) : VisitMeshCoverStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP Δ Cc hΔ hCc
  obtain ⟨KΦ, hKΦ, hKΦl⟩ := visitAux_lip hP.ω_mem hP.T_pos hP.datum
  obtain ⟨Kc, hKc⟩ := hc ω T β c C₀ κ χ W n fin ϕ Cg hP Δ Cc hΔ hCc
  refine ⟨meshK0 KΦ (max Kc 0) Cc, fun f φ N Kε hS U H a LJ hsc => ?_⟩
  intro hβ
  dsimp only
  intro zi zk hzik ep hep hLip
  obtain ⟨-, ha, hLJ, haT⟩ := IsPathScale.window hP.T_pos.le hΔ.le hsc
  have hN2 := hS.two_le
  have hr : rangeOf β = extRange := by
    have : ¬ β ≤ 67 / 120 := not_le.2 hβ.1
    simp [rangeOf, this]
  obtain ⟨hH0, hU0, h0, -, -, z1, -, -⟩ := scale_exponents (r := rangeOf β) (Or.inr hr) hN2 hsc
  have hL : 1 < lScale N := one_lt_lScale hN2
  have hη0 : 0 < etaScale β N := by
    rw [etaScale_eq β (by omega)]; exact Real.rpow_pos_of_pos (by linarith) _
  have hθ : 0 ≤ (rangeOf β).theta N H U := by
    unfold PathRange.theta
    rw [hr] at z1 ⊢
    norm_num [extRange] at z1 ⊢
    linarith
  have hξη : (rangeOf β).xi β N H U ≤ etaScale β N := by
    unfold PathRange.xi
    exact mul_le_of_le_one_right hη0.le
      (Real.rpow_le_one_of_one_le_of_nonpos hL.le (by linarith))
  have hξ0 : 0 < (rangeOf β).xi β N H U := mul_pos hη0 (Real.rpow_pos_of_pos (by linarith) _)
  have hηL : etaScale β N ≤ lScale N ^ (-(6.35 : ℝ)) := by
    rw [etaScale_eq β (by omega)]
    apply Real.rpow_le_rpow_of_exponent_le hL.le
    unfold QExp; linarith [hP.β_mem.2]
  have hD1 : 0 < phaseDist zi zk :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hzik
  have hder : ∀ z : Phase, ∀ s : ℝ, HasDerivAt (fun s => refPos φ a s z) (refVel φ a s z) s := by
    intro z s
    have h := (hS.char.deriv a z (a + s)).comp_const_add a s
    have h2 := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt s h
    simpa [refPos, refVel, Function.comp_def] using h2
  have hlip : ∀ s ∈ Set.Icc (0 : ℝ) LJ, ∀ z z' : Phase,
      ‖φ (a + s) a z - φ (a + s) a z'‖ ≤ KΦ * ‖z - z'‖ := fun s hs z z' =>
    hKΦl f hS.sol hS.init φ hS.char a s ha hs.1 (by linarith [hs.2]) z z'
  have hclose : ∀ r : ℝ, 0 ≤ r → volume {s ∈ Set.Icc (0 : ℝ) LJ |
      ‖refPos φ a s zi - refPos φ a s zk‖ ≤ r} ≤
        ENNReal.ofReal (max Kc 0 * r / phaseDist zi zk) := fun r hr =>
    (hKc f φ N Kε hS U H a LJ hsc zi zk hD1 r hr).trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hr) hD1.le))
  exact leafAux_mesh_cover zi zk ep hKΦ (le_max_right _ _) hCc hU0 (mul_pos hH0 hξ0)
    (mul_le_mul_of_nonneg_left hξη hH0.le) hη0.le hD1 (hηL.trans hzik) hLJ (le_max_left _ _)
    (fun z z' s hs s' hs' => leafAux_relpos_lip hder hlip hKΦ z z' hs hs') hclose hep hLip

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
representatives, transfer of laws).
Lean proof (as `multiplicity_of_parts`): `mult_ext_det` (deterministic, proved) turns every
encounter counted by `meetCount` into a pass of `visitTest` for the path `e = e_k`; the leaf
`mult_ext_net hv` (`MultiplicityExtAux.lean`, risk H) bounds these passes. -/
theorem multiplicity_ext_of_visit (hv : VisitTwiceStatement) : MultiplicityExtStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc D hB hCs hΔ hCc hD
  obtain ⟨Cc', hCc', hdet⟩ := mult_ext_det ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc hB hCs hΔ hCc
  obtain ⟨C, hC⟩ := mult_ext_net hv ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc Cc' D hB hCs hΔ hCc
    hCc' hD
  refine ⟨C, fun f φ N Kε hS Φ hΦ => le_trans (measure_mono ?_) (hC f φ N Kε hS Φ hΦ)⟩
  rintro Z₀ ⟨ts, hts, hbs, hβ, U, H, a, LJ, hsc, hats, hh, i, w, l, hVW, hεl, hlb, hlξ, hno⟩
  refine ⟨ts, hts, hbs, hβ, U, H, a, LJ, hsc, hats, hh, i, w, l, hVW, hεl, hlb, hlξ, ?_⟩
  rintro ⟨𝒪, h𝒪, hgood⟩
  refine hno ⟨𝒪, h𝒪, fun q hq k hk => ?_⟩
  obtain ⟨e, he0, hel, hmeet⟩ := hdet f φ N Kε hS Φ hΦ Z₀ ts hts hbs U H a LJ hsc hats i w l hεl
    hlξ q hq k
  refine le_trans ?_ (hgood q hq k hk e he0 hel)
  unfold meetCount
  refine Nat.cast_le.2 (Finset.card_le_card (fun j hj => ?_))
  obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
  have hjk : j ≠ k := Finset.ne_of_mem_erase hj1
  have hjP := Finset.mem_of_mem_erase hj1
  exact Finset.mem_filter.2 ⟨hj1, hmeet j (Finset.mem_sdiff.1 hjP).1 hjk hj2⟩

/-- rev3 L2006-2016 (B.5.11). Route: `visit_twice`, deletion argument of `multiplicity_bound`
(`multiplicity_ext_of_visit`). -/
theorem multiplicity_ext_bound : MultiplicityExtStatement :=
  multiplicity_ext_of_visit visit_twice

/-- The extended range (rev3 L1942-2018; B.5.11, Q23): the three estimates above. -/
theorem paths_extended_range :
    VisitTwiceStatement ∧ NearLabelsStatement ∧ MultiplicityExtStatement :=
  ⟨visit_twice, near_labels, multiplicity_ext_bound⟩

/-! ### Reduction of the third-particle conclusion (B.5.10, rev3 L1806-1918; extended L1976-2016)

`ThirdParticleConclusionStatement` is composed here (not in `ThirdParticle.lean`, because the
extended-range multiplicity `MultiplicityExtStatement` is defined above) from
* `MultiplicityStatement` (`multiplicity_bound`) and, for `67/120 < β`, `h < 3`, `l < Hξ`,
  `MultiplicityExtStatement` (`multiplicity_ext_bound`): one omitted set `𝒪` of `≤ C_c ℳ` possible
  partners for all centres `k` and smaller intervals (the two cases use *one* of them each, so
  the budget `C_c ℳ` is not doubled);
* `SecondTransferGridStatement` (`second_transfer_grid`, `SecondTransferAux.lean`): the second
  estimate at the product law of the start `a + qK` of each smaller interval, with a positive
  constant and a prescribed truncation level, transferred to the actual law (`transfer_g`, `λ ≤ B p`
  up to the stops, `𝒫 ≫ p`), union over the `O(N²)` starts, the grid tests `W = V 2^m`,
  `l = min(ε 2^j, b)` (`m, j ≤ N`) and the `N^{O(1)}` intervals; it is used at the two levels
  `C_c' D_*` and `C_c' extSecondLevel` (orchestrator restatement, DEVLOG 2026-12-18);
* `ThirdParticleDetStatement` (`third_particle_det`): the deterministic pigeonhole of L1884-1918
  (choice of `I` among the remaining partners, multiplicity truncation, `third_particle_cost_std`,
  `ext_final`, ...).
-/

/-- The multiplicity good event of `MultiplicityStatement` (`eq:multiplicity`, rev3 L1854-1868) at a
fixed scale, centre `i` and test `(w, l)`: some `𝒪` of `≤ C_c ℳ` possible partners omitted, and for
every `q`, `k` the multiplicity of the others is `≤ D_*`. -/
def stdMultGood {N : ℕ} (pd : PathData N) (Cc ts : ℝ) (Z₀ : Config N) (U H a LJ : ℝ) (i : Fin N)
    (w l : ℝ) : Prop :=
  ∃ 𝒪 : Finset (Fin N), (𝒪.card : ℝ) ≤ Cc * (rangeOf pd.β).Mcal N H U ∧
    ∀ q : ℕ, (q : ℝ) * (rangeOf pd.β).Ksc N H U w ≤ LJ → ∀ k : Fin N,
      (meetCount pd Z₀ a ((rangeOf pd.β).xi pd.β N H U) k (pd.partners Z₀ Cc U H a LJ i \ 𝒪)
        (q * (rangeOf pd.β).Ksc N H U w)
        (min ((q + 1) * (rangeOf pd.β).Ksc N H U w) (min LJ (ts - a)))
        l (lScale N ^ (-w)) : ℝ) ≤ (rangeOf pd.β).Dstar pd.β N H U w l

/-- The multiplicity good event of `MultiplicityExtStatement` (rev3 L2006-2016) at a fixed scale,
centre `i` and test `(w, l)`. -/
def extMultGood {N : ℕ} (pd : PathData N) (Cc ts : ℝ) (Z₀ : Config N) (U H a LJ : ℝ) (i : Fin N)
    (w l : ℝ) : Prop :=
  ∃ 𝒪 : Finset (Fin N), (𝒪.card : ℝ) ≤ Cc * (rangeOf pd.β).Mcal N H U ∧
    ∀ q : ℕ, (q : ℝ) * (rangeOf pd.β).Ksc N H U w ≤ LJ → ∀ k : Fin N,
      lScale N ^ (-(6.35 : ℝ)) ≤ phaseDist (pd.Φ a Z₀ i) (pd.Φ a Z₀ k) →
      (meetCount pd Z₀ a ((rangeOf pd.β).xi pd.β N H U) k (pd.partners Z₀ Cc U H a LJ i \ 𝒪)
        (q * (rangeOf pd.β).Ksc N H U w)
        (min ((q + 1) * (rangeOf pd.β).Ksc N H U w) (min LJ (ts - a)))
        l (lScale N ^ (-w)) : ℝ) ≤
      lScale N ^ (0.005 : ℝ) * ((rangeOf pd.β).Fnet pd.β N H U w +
        N * (H * etaScale pd.β N) * (H * (rangeOf pd.β).xi pd.β N H U) ^ 2 * U ^ 3 *
          max 1 (U / phaseDist (pd.Φ a Z₀ i) (pd.Φ a Z₀ k)))

/-- The conclusion of `ThirdParticleConclusionStatement` at a fixed scale, centre `i` and test
`(w, l)`: after omitting `≤ C_c ℳ` possible partners, fewer than `n` remaining partners have more
than `L^{-0.005} N l W ξ` encounters (with the counted third particles). -/
def thirdGood {N : ℕ} (pd : PathData N) (Cc ts : ℝ) (Z₀ : Config N) (U H a LJ : ℝ) (i : Fin N)
    (w l : ℝ) : Prop :=
  ∃ 𝒪 : Finset (Fin N), (𝒪.card : ℝ) ≤ Cc * (rangeOf pd.β).Mcal N H U ∧
    (((pd.partners Z₀ Cc U H a LJ i \ 𝒪).filter (fun j =>
      lScale N ^ (-(0.005 : ℝ)) * N * l * lScale N ^ (-w) * (rangeOf pd.β).xi pd.β N H U <
        (indivEncounterCount pd Z₀ a ((rangeOf pd.β).xi pd.β N H U) j (pd.countedThird Z₀ a i)
          (min LJ (ts - a)) l (lScale N ^ (-w)) : ℝ))).card : ℝ) <
      (rangeOf pd.β).nSet N H U

/-- The truncation level of the second estimate in the extended range (rev3 L2006-2016):
`L^{0.005}(F + L^{2.29-z_*} min(1, U/W))`, `W = L^{-w}`.  For a counted centre `k` with a nonzero
count, the multiplicity bound of `extMultGood` is `≤ C` times this level (`D_1 ≳ U`: absorbed by
`F`; `D_1 ≪ U`: `W ≍ U` by stability and `N ρ(ρ')²U³ U/D_1 ≤ C L^{2.29-z_*}`, `joint_term_ext`). -/
noncomputable def extSecondLevel (β : ℝ) (N : ℕ) (H U w : ℝ) : ℝ :=
  lScale N ^ (0.005 : ℝ) * ((rangeOf β).Fnet β N H U w +
    lScale N ^ (2.29 - (rangeOf β).zStar N H U) * min 1 (U / lScale N ^ (-w)))

/-- **The deterministic core of the third-particle estimate** (rev3 L1884-1918, L1976-2016; B.5.10):
for the datum, `B, C_s, Δ, C_c` there is `C_c' ≥ 1` (the comparison constant of the second
estimate: stability from the new start turns an actual encounter into a reference approach within
`C_c'(l + Kη)` at phase distance `≤ C_c' W`; and the factor of the truncation levels) such that for
every constant `C₂` and `N ≥ N₀(C₂)`: up to the stops, if the multiplicity is good at every test
(`stdMultGood`, or `extMultGood` for `67/120 < β`, `h < 3`, `l < Hξ`) and no start `a + qK ≤ ts`
of a grid test (`W = V 2^m`, `l = min(ε 2^j, b)`, `m, j ≤ N`) is in the exceptional set of the
second estimate at the levels `C_c' D_*` and `C_c' extSecondLevel` (`secondBadSetLvl`), then
`thirdGood` at the test `(w, l)`.  Orchestrator restatement (DEVLOG 2026-12-18): the second
estimate was assumed at the real test `(w, l)` and level `D_*` only, which does not give the
conclusion in the extended range (the paper changes the level there, L2006-2016) and cannot be
transferred by a union bound (the start `a + qK(w)` moves with `w`). -/
def ThirdParticleDetStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ B Cs Δ Cc : ℝ, 0 < B → 0 < Cs → 0 < Δ → 1 ≤ Cc →
  ∃ Cc₂ : ℝ, 1 ≤ Cc₂ ∧ ∀ C₂ : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → N₀ ≤ N → ∀ Φ : ℝ → Config N → Config N,
    IsParticleFlow Kε Φ → ∀ Z₀ : Config N, ∀ ts ∈ Set.Icc (0 : ℝ) T,
    (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N).BeforeStop
      B Cs ts Z₀ →
    ∀ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ → a ≤ ts → ∀ i : Fin N, ∀ w l : ℝ,
      (rangeOf β).Vcut N H U ≤ lScale N ^ (-w) → cutoffScale β N ≤ l → l ≤ (rangeOf β).bsc N →
    (∀ w' l' : ℝ, (rangeOf β).Vcut N H U ≤ lScale N ^ (-w') → cutoffScale β N ≤ l' →
      l' ≤ (rangeOf β).bsc N →
      ¬ (67 / 120 < β ∧ hExpo N H < 3 ∧ l' < H * (rangeOf β).xi β N H U) →
      stdMultGood (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N)
        Cc ts Z₀ U H a LJ i w' l') →
    (∀ w' l' : ℝ, (rangeOf β).Vcut N H U ≤ lScale N ^ (-w') → cutoffScale β N ≤ l' →
      l' ≤ (rangeOf β).bsc N →
      (67 / 120 < β ∧ hExpo N H < 3 ∧ l' < H * (rangeOf β).xi β N H U) →
      extMultGood (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N)
        Cc ts Z₀ U H a LJ i w' l') →
    (∀ m j q : ℕ, m ≤ N → j ≤ N → cutoffScale β N ≤ lGrid β N j →
      (q : ℝ) * (rangeOf β).Ksc N H U (wGrid β N H U m) ≤ LJ →
      a + q * (rangeOf β).Ksc N H U (wGrid β N H U m) ≤ ts →
      Φ (a + q * (rangeOf β).Ksc N H U (wGrid β N H U m)) Z₀ ∉
          secondBadSetLvl β N φ Cc₂ C₂ U H a (wGrid β N H U m) (lGrid β N j)
            (Cc₂ * (rangeOf β).Dstar β N H U (wGrid β N H U m) (lGrid β N j)) q ∧
        Φ (a + q * (rangeOf β).Ksc N H U (wGrid β N H U m)) Z₀ ∉
          secondBadSetLvl β N φ Cc₂ C₂ U H a (wGrid β N H U m) (lGrid β N j)
            (Cc₂ * extSecondLevel β N H U (wGrid β N H U m)) q) →
    thirdGood (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N)
      Cc ts Z₀ U H a LJ i w l

/-- rev3 L1884-1918, L1976-2016 (B.5.10), deterministic.  Composed from the leaves in
`ThirdDetAux.lean` (`third_restart`, `third_grid`, `third_ext_level`, `third_cost_large`,
`third_cost_std`, `third_cost_ext`) and the counting lemmas `thirdAux_pair_count`,
`thirdAux_pigeonhole`; for `W > V 2^N` nobody is bad (`third_cost_large`).  Informal proof: let
`𝒪` be the omitted set of the multiplicity good event.  Suppose `≥ n` remaining possible partners `j` have
more than `L^{-0.005} N l W ξ` counted encounters (`indivEncounterCount`) before their individual
stops; choose `I` among them with `|I| = n`.  Before its individual stop `|ė_j| < ξ` so
`|e_j| ≤ H ξ` (`≤ L_J ξ`), and `|e_k| ≤ C_c H η` up to the stops (`BeforeStop`, Lipschitz flow);
an encounter of `j` with `k` within `l` at relative speed in `[W, 2W]` in the smaller interval `q`
therefore has, at the start `a + qK`, `d(z_j, z_k) ≤ C_c' W` and reference positions within
`C_c'(l + Kη)` at some time of the interval (stability, `K W ≤ ...`).  By the multiplicity good
event, the number of `j ∈ I` meeting a fixed `k` on interval `q` is `≤ D_*`, so the truncation
`min(D_*, ·)` does not change the count; the pairs `(j, k)`, `k ∈ I`, cost `≤ n D_*` per interval.
Summing over the `O_T(H/K)` intervals and using that `Z(a + qK) ∉ secondBadSetLvl` for all `I`, the
number of ordered pairs is `≤ C₂ (n N H W min(W³,1)(l + Kη)² + 𝒫 D_* H/K) + n D_* H/K`.  Dividing
by `n N l W ξ`, the exponent inequalities (`pathK_std/ext`, `n_over_P_std/ext`, `Hb_over_xi`,
`third_particle_cost_std`: `L^{-0.025}`; `ext_other_term`, `ext_trivial_mult`, `ext_final`,
`near_labels_exponent`) give `≤ C L^{-0.025} · L^{-0.005} < 1` for `N ≥ N₀(C₂)`, so fewer than `n`
partners remain bad, contradiction.  `Cc₂ = max(6 C_e, C_st)`.
Restated (orchestrator, DEVLOG 2026-12-18) after the STATEMENT_ISSUE of the first attempt: with
the level `D_*` the Bernstein term `C₂ 𝒫 D_* H/K` costs, after division by `n N l W ξ`,
`≳ L^{0.01+z_*} H³ ξ U³/l` (about `L^{1.1}` at `H = 1`, `U = R`, `l = ε`) in the case
`67/120 < β`, `h < 3`, `l < Hξ`; the paper (L2006-2016) uses there the level of the new
multiplicity bound, `≤ C L^{0.005}(F + L^{2.29-z_*} min(1, U/W))` for counted `k` with a nonzero
count, which costs `L^{-0.09}` (`ext_final`).  The second estimate is now assumed at the grid
tests: pass from `(w, l)` to `W̄ = V 2^m ∈ [W, 2W]` (`K̄ ∈ [2^{-3/2} K, K]`) and
`l̄ ∈ [l, 2l]`, restarting the reference paths at the start of each smaller interval of the grid
(error `O(K̄ η)`); `thirdGood` is trivial when `W > V 2^{N-1}`. -/
theorem third_particle_det : ThirdParticleDetStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc hB hCs hΔ hCc
  obtain ⟨Cst, hCst1, hrs⟩ := third_restart ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ hB hCs hΔ
  obtain ⟨Ce, hCe1, Ne, hext⟩ :=
    third_ext_level ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc hB hCs hΔ hCc
  obtain ⟨NL, hLarge⟩ := third_cost_large β hP.β_mem
  obtain ⟨Cc₂, hCc₂⟩ : ∃ Cc₂ : ℝ, Cc₂ = max (6 * Ce) Cst := ⟨_, rfl⟩
  have hCc₂e : 6 * Ce ≤ Cc₂ := hCc₂ ▸ le_max_left _ _
  have hCc₂s : Cst ≤ Cc₂ := hCc₂ ▸ le_max_right _ _
  have hCc₂1 : 1 ≤ Cc₂ := hCst1.trans hCc₂s
  refine ⟨Cc₂, hCc₂1, fun C₂ => ?_⟩
  obtain ⟨Ns, hcs⟩ := third_cost_std β T hP.β_mem hP.T_pos (max C₂ 0) Cc₂ (le_max_right _ _)
    (by linarith)
  obtain ⟨Nx, hcx⟩ := third_cost_ext β T hP.β_mem hP.T_pos (max C₂ 0) Cc₂ Ce (le_max_right _ _)
    (by linarith) (by linarith)
  refine ⟨max (max Ne NL) (max Ns Nx), ?_⟩
  intro f φ N Kε hS hN Φ hΦ Z₀ ts hts hbs U H a LJ hsc hat i w l hV hε hb hstdm hextm hsec
  set pd : PathData N := ⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩
    with hpd
  have hN2 : 2 ≤ N := hS.two_le
  have hNe : Ne ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNL : NL ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNs : Ns ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNx : Nx ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hrr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  obtain ⟨hH0, hU0, -, -, -, -, -, -⟩ := scale_exponents hrr hN2 hsc
  obtain ⟨hbη, hηW, hξ0, -⟩ := multAux_scales hP.β_mem hN2 hsc hV
  obtain ⟨ha0, haLJ⟩ := secAux_scale_basic hsc hH0 hΔ hP.T_pos
  have hLJH := multAux_LJ_le hsc hH0
  have hLJ0 : 0 ≤ LJ := by
    rcases hsc with ⟨-, -, hLJ, -, -⟩ | ⟨-, -, -, -, h, -, -⟩
    · rw [hLJ]; exact hP.T_pos.le
    · exact h
  have hts' := hts.2
  set ξ := (rangeOf β).xi β N H U with hξ
  set η := etaScale β N with hη
  have hη0 : 0 ≤ η := thirdAux_eta_nonneg β N
  set S := min LJ (ts - a) with hSdef
  have hS0 : 0 ≤ S := le_min hLJ0 (by linarith)
  have hSle : S ≤ max T 1 * H := (min_le_left _ _).trans hLJH
  have hε0 : 0 < cutoffScale β N := by unfold cutoffScale; positivity
  have hl0 : 0 ≤ l := hε0.le.trans hε
  have hn0 : 0 < (rangeOf β).nSet N H U := Nat.ceil_pos.2 (thirdAux_lpow_pos (by omega) _)
  have hW0 : 0 < lScale N ^ (-w) := thirdAux_lpow_pos (by omega) _
  have hM0 : 0 ≤ Cc * (rangeOf β).Mcal N H U := by
    unfold PathRange.Mcal PathRange.Pcal
    exact mul_nonneg (by linarith) (mul_nonneg (mul_nonneg (thirdAux_lpow_nonneg N _)
      (thirdAux_lpow_nonneg N _)) (le_max_of_le_right zero_le_one))
  by_cases hWl : (rangeOf β).Vcut N H U * 2 ^ N < lScale N ^ (-w)
  · -- large relative speeds: nobody is bad
    refine ⟨∅, by simpa using hM0, ?_⟩
    have hthr := hLarge N hNL T Δ U H a LJ hsc w l hWl hε
    have hemp : (pd.partners Z₀ Cc U H a LJ i \ ∅).filter (fun j =>
        lScale N ^ (-(0.005 : ℝ)) * N * l * lScale N ^ (-w) * ξ <
          (indivEncounterCount pd Z₀ a ξ j (pd.countedThird Z₀ a i) (min LJ (ts - a)) l
            (lScale N ^ (-w)) : ℝ)) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun j _ hlt => ?_
      have h1 : indivEncounterCount pd Z₀ a ξ j (pd.countedThird Z₀ a i) (min LJ (ts - a)) l
          (lScale N ^ (-w)) ≤ N - 1 := by
        unfold indivEncounterCount
        refine (Finset.card_filter_le _ _).trans ?_
        refine (Finset.card_le_card (Finset.erase_subset_erase j
          (Finset.subset_univ (pd.countedThird Z₀ a i)))).trans ?_
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      have h2 : (indivEncounterCount pd Z₀ a ξ j (pd.countedThird Z₀ a i) (min LJ (ts - a)) l
          (lScale N ^ (-w)) : ℝ) ≤ (N : ℝ) - 1 := by
        have : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [← this]; exact_mod_cast h1
      linarith
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    exact_mod_cast hn0
  · -- the grid test
    have hWN : lScale N ^ (-w) ≤ (rangeOf β).Vcut N H U * 2 ^ N := le_of_not_gt hWl
    obtain ⟨m, jg, hm, hj, hW1, hW2, hK1, hK2, hl1, hl2⟩ :=
      third_grid β hP.β_mem N hN2 T Δ U H a LJ hsc w l hV hWN hε hb
    set w' := wGrid β N H U m with hw'
    set l' := lGrid β N jg with hl'
    set K := (rangeOf β).Ksc N H U w with hK
    set K' := (rangeOf β).Ksc N H U w' with hK'
    have hK0 : 0 < K := (secAux_scale_KW hP.β_mem hN2 hsc hV).1
    have hK'0 : 0 < K' := (secAux_scale_KW hP.β_mem hN2 hsc (hV.trans hW1)).1
    have hεl' : cutoffScale β N ≤ l' := hε.trans hl1
    have hl'0 : 0 ≤ l' := hl0.trans hl1
    set KK := pd.countedThird Z₀ a i with hKK
    -- the encounter predicate and the test of the second estimate
    have hA : ∀ (q : ℕ) (k j : Fin N), (∃ s ∈ Set.Icc ((q : ℝ) * K') (min (((q : ℝ) + 1) * K') S),
        pd.BeforeIndivStop Z₀ a ξ j s ∧ ‖(Φ (a + s) Z₀ j).1 - (Φ (a + s) Z₀ k).1‖ ≤ l ∧
          ‖(Φ (a + s) Z₀ j).2 - (Φ (a + s) Z₀ k).2‖ ∈
            Set.Icc (lScale N ^ (-w)) (2 * lScale N ^ (-w))) →
        (phaseDist (Φ (a + q * K') Z₀ j) (Φ (a + q * K') Z₀ k) ≤ Cc₂ * lScale N ^ (-w') ∧
          ∃ s ∈ Set.Icc (0 : ℝ) K',
            ‖refPos φ (a + q * K') s (Φ (a + q * K') Z₀ j) -
                refPos φ (a + q * K') s (Φ (a + q * K') Z₀ k)‖ ≤ Cc₂ * (l' + K' * η)) := by
      rintro q k j ⟨s, hs, -, hxl, hvW⟩
      have hσ0 : 0 ≤ (q : ℝ) * K' := mul_nonneg (Nat.cast_nonneg _) hK'0.le
      have hsS : s ≤ S := hs.2.trans (min_le_right _ _)
      have hsts : a + s ≤ ts := by
        have := hsS.trans (min_le_right _ _); linarith
      obtain ⟨hd, hr⟩ := hrs f φ N Kε hS Φ hΦ Z₀ ts hts hbs U H a LJ hsc hat w l hV hb j k
        (q * K') s hσ0 hs.1 hsts hxl hvW.2
      have hsq : s - q * K' ≤ K' := by
        have := hs.2.trans (min_le_left _ _); linarith
      refine ⟨hd.trans ?_, s - q * K', ⟨by linarith [hs.1], hsq⟩, hr.trans ?_⟩
      · exact mul_le_mul hCc₂s hW1 hW0.le (by linarith)
      · have h1 : l ≤ Cc₂ * l' := by nlinarith
        have h2 : Cst * η * (s - q * K') ≤ Cc₂ * (K' * η) := by
          have h3 : 0 ≤ s - q * K' := by linarith [hs.1]
          calc Cst * η * (s - q * K') ≤ Cc₂ * η * K' := by
                refine mul_le_mul (mul_le_mul_of_nonneg_right hCc₂s hη0) hsq h3 ?_
                exact mul_nonneg (by linarith) hη0
            _ = Cc₂ * (K' * η) := by ring
        nlinarith
    -- the generic bound on the pair count
    have key : ∀ (Bnd lev : ℝ) (𝒪 : Finset (Fin N)), 0 ≤ Bnd → 2 * Bnd ≤ Cc₂ * lev → 0 ≤ lev →
        (∀ q : ℕ, (q : ℝ) * K ≤ S → ∀ k ∈ KK,
          (((((pd.partners Z₀ Cc U H a LJ i) \ 𝒪).erase k).filter (fun j =>
            pd.MeetsBeforeStop Z₀ a ξ j k (q * K) (min ((q + 1) * K) S) l
              (lScale N ^ (-w)))).card : ℝ) ≤ Bnd) →
        (∀ q : ℕ, (q : ℝ) * K' ≤ LJ → a + q * K' ≤ ts →
          Φ (a + q * K') Z₀ ∉ secondBadSetLvl β N φ Cc₂ C₂ U H a w' l' (Cc₂ * lev) q) →
        ∀ I ⊆ (pd.partners Z₀ Cc U H a LJ i) \ 𝒪, I.card = (rangeOf β).nSet N H U →
          ∑ j ∈ I, (indivEncounterCount pd Z₀ a ξ j KK S l (lScale N ^ (-w)) : ℝ) ≤
            (max T 1 * H / K + 1) * ((rangeOf β).nSet N H U * Bnd) +
              (max T 1 * H / K' + 1) * (max C₂ 0 * ((rangeOf β).nSet N H U * N * K' *
                lScale N ^ (-w') * min ((lScale N ^ (-w')) ^ 3) 1 * (l' + K' * η) ^ 2 +
                (rangeOf β).Pcal N * (Cc₂ * lev))) := by
      intro Bnd lev 𝒪 hB0 hBl hl0' hin hnot I hI hcard
      have hX0 : 0 ≤ (rangeOf β).nSet N H U * N * K' * lScale N ^ (-w') *
          min ((lScale N ^ (-w')) ^ 3) 1 * (l' + K' * η) ^ 2 +
          (rangeOf β).Pcal N * (Cc₂ * lev) := by
        have hW'0 : 0 ≤ lScale N ^ (-w') := thirdAux_lpow_nonneg N _
        have hP0 : 0 ≤ (rangeOf β).Pcal N := thirdAux_lpow_nonneg N _
        have := Nat.cast_nonneg (α := ℝ) N
        have := Nat.cast_nonneg (α := ℝ) ((rangeOf β).nSet N H U)
        have hmn : 0 ≤ min ((lScale N ^ (-w')) ^ 3) 1 := le_min (pow_nonneg hW'0 3) zero_le_one
        have : 0 ≤ Cc₂ * lev := mul_nonneg (by linarith) hl0'
        positivity
      have hcore := thirdAux_pair_count I KK
        (fun j k s => pd.BeforeIndivStop Z₀ a ξ j s ∧
          ‖(Φ (a + s) Z₀ j).1 - (Φ (a + s) Z₀ k).1‖ ≤ l ∧
          ‖(Φ (a + s) Z₀ j).2 - (Φ (a + s) Z₀ k).2‖ ∈
            Set.Icc (lScale N ^ (-w)) (2 * lScale N ^ (-w)))
        (fun q k j => phaseDist (Φ (a + q * K') Z₀ j) (Φ (a + q * K') Z₀ k) ≤
            Cc₂ * lScale N ^ (-w') ∧
          ∃ s ∈ Set.Icc (0 : ℝ) K',
            ‖refPos φ (a + q * K') s (Φ (a + q * K') Z₀ j) -
                refPos φ (a + q * K') s (Φ (a + q * K') Z₀ k)‖ ≤ Cc₂ * (l' + K' * η))
        (lev := Cc₂ * lev)
        (X := max C₂ 0 * ((rangeOf β).nSet N H U * N * K' *
                lScale N ^ (-w') * min ((lScale N ^ (-w')) ^ 3) 1 * (l' + K' * η) ^ 2 +
                (rangeOf β).Pcal N * (Cc₂ * lev)))
        hS0 hK0 hK'0 hK1 hB0 ?_ hA ?_ hBl
      · rw [hcard] at hcore
        refine hcore.trans (add_le_add ?_ ?_)
        · refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg _) hB0)
          have := div_le_div_of_nonneg_right hSle hK0.le
          linarith
        · refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (le_max_right _ _) hX0)
          have := div_le_div_of_nonneg_right hSle hK'0.le
          linarith
      · intro q hq k hk
        refine le_trans ?_ (hin q hq k hk)
        exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
          (Finset.erase_subset_erase k hI))
      · intro q hq
        have hqLJ : (q : ℝ) * K' ≤ LJ := hq.trans (min_le_left _ _)
        have hqts : a + q * K' ≤ ts := by have := hq.trans (min_le_right _ _); linarith
        have hn := hnot q hqLJ hqts
        by_contra hcon
        refine hn ⟨I, hcard, ?_⟩
        have hle : C₂ * ((rangeOf β).nSet N H U * N * K' *
                lScale N ^ (-w') * min ((lScale N ^ (-w')) ^ 3) 1 * (l' + K' * η) ^ 2 +
                (rangeOf β).Pcal N * (Cc₂ * lev)) ≤ max C₂ 0 * ((rangeOf β).nSet N H U * N * K' *
                lScale N ^ (-w') * min ((lScale N ^ (-w')) ^ 3) 1 * (l' + K' * η) ^ 2 +
                (rangeOf β).Pcal N * (Cc₂ * lev)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hX0
        refine lt_of_le_of_lt hle ?_
        convert not_le.1 hcon
    by_cases hsp : 67 / 120 < β ∧ hExpo N H < 3 ∧ l < H * ξ
    · -- extended range, special case: level `extSecondLevel`
      obtain ⟨𝒪, h𝒪, hmult⟩ := hextm w l hV hε hb hsp
      refine ⟨𝒪, h𝒪, ?_⟩
      have hE0 := thirdAux_extLevel_pos (rangeOf β) β (N := N) (by omega) hH0.le hU0.le w
        (2.29 - (rangeOf β).zStar N H U)
      have hE'0 := thirdAux_extLevel_pos (rangeOf β) β (N := N) (by omega) hH0.le hU0.le w'
        (2.29 - (rangeOf β).zStar N H U)
      have hEle := thirdAux_extLevel_le (rangeOf β) β (N := N) (by omega)
        (2.29 - (rangeOf β).zStar N H U) hH0.le hU0.le hW2 hK2
      refine thirdAux_pigeonhole _ _ _ hn0 fun I hI hcard => ?_
      have hkey := key (Ce * extSecondLevel β N H U w) (extSecondLevel β N H U w') 𝒪
        (mul_nonneg (by linarith) hE0.le) ?_ hE'0.le ?_ ?_ I
        (hI.trans (Finset.filter_subset _ _)) hcard
      · refine hkey.trans (le_of_lt ?_)
        exact hcx N hNx Δ U H a LJ hsc w l w' l' hV hε hb hW1 hW2 hK1 hK2 hl1 hl2 hsp.1
          hsp.2.1 hsp.2.2
      · have hCe0 : (0 : ℝ) ≤ Ce := by linarith
        calc 2 * (Ce * extSecondLevel β N H U w) ≤ 2 * (Ce * (3 * extSecondLevel β N H U w')) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEle hCe0) (by norm_num)
          _ = (6 * Ce) * extSecondLevel β N H U w' := by ring
          _ ≤ Cc₂ * extSecondLevel β N H U w' := mul_le_mul_of_nonneg_right hCc₂e hE'0.le
      · intro q hq k hk
        have hkK : lScale N ^ (-(6.35 : ℝ)) ≤ phaseDist (Φ a Z₀ i) (Φ a Z₀ k) := by
          have hb' : ¬ pd.β ≤ 67 / 120 := not_le.2 hsp.1
          have hk' := hk
          simp only [hKK, PathData.countedThird, hb', ↓reduceIte, Finset.mem_filter,
            Finset.mem_univ, true_and] at hk'
          exact hk'
        have hqLJ : (q : ℝ) * K ≤ LJ := hq.trans (min_le_left _ _)
        have hmc := hmult q hqLJ k hkK
        by_cases hne : (((pd.partners Z₀ Cc U H a LJ i) \ 𝒪).erase k).filter (fun j =>
            pd.MeetsBeforeStop Z₀ a ξ j k (q * K) (min ((q + 1) * K) S) l
              (lScale N ^ (-w))) = ∅
        · rw [hne, Finset.card_empty, Nat.cast_zero]
          exact mul_nonneg (by linarith) hE0.le
        · obtain ⟨j, hjm⟩ := Finset.ne_empty_iff_nonempty.1 hne
          obtain ⟨hjP, s, hs, -, -, hvW⟩ := Finset.mem_filter.1 hjm
          have hjp : j ∈ pd.partners Z₀ Cc U H a LJ i :=
            (Finset.mem_sdiff.1 (Finset.mem_of_mem_erase hjP)).1
          have hs0 : 0 ≤ s := le_trans (mul_nonneg (Nat.cast_nonneg _) hK0.le) hs.1
          have hsts : a + s ≤ ts := by
            have := (hs.2.trans (min_le_right _ _)).trans (min_le_right _ _); linarith
          have hbd := hext f φ N Kε hS hNe Φ hΦ Z₀ ts hts hbs U H a LJ hsc hat hsp.1 hsp.2.1 w
            hV i j k hjp hkK s hs0 hsts hvW.1
          refine le_trans ?_ (le_trans hmc hbd)
          exact le_rfl
      · intro q hqLJ hqts
        exact (hsec m jg q hm hj hεl' hqLJ hqts).2
    · -- level `D_*`
      obtain ⟨𝒪, h𝒪, hmult⟩ := hstdm w l hV hε hb hsp
      refine ⟨𝒪, h𝒪, ?_⟩
      have hD0 := thirdAux_Dstar_pos (rangeOf β) β (N := N) (by omega) hH0.le hU0.le w l
      have hD'0 := thirdAux_Dstar_pos (rangeOf β) β (N := N) (by omega) hH0.le hU0.le w' l'
      have hDle := thirdAux_Dstar_le (rangeOf β) β N hH0.le hU0.le hl0 hl1 hW1 hK2
      refine thirdAux_pigeonhole _ _ _ hn0 fun I hI hcard => ?_
      have hkey := key ((rangeOf β).Dstar β N H U w l) ((rangeOf β).Dstar β N H U w' l') 𝒪
        hD0.le ?_ hD'0.le ?_ ?_ I (hI.trans (Finset.filter_subset _ _)) hcard
      · refine hkey.trans (le_of_lt ?_)
        exact hcs N hNs Δ U H a LJ hsc w l w' l' hV hε hb hW1 hW2 hK1 hK2 hl1 hl2 hsp
      · have h6 : (6 : ℝ) ≤ Cc₂ := by linarith
        calc 2 * (rangeOf β).Dstar β N H U w l ≤ 2 * (3 * (rangeOf β).Dstar β N H U w' l') :=
              mul_le_mul_of_nonneg_left hDle (by norm_num)
          _ = 6 * (rangeOf β).Dstar β N H U w' l' := by ring
          _ ≤ Cc₂ * (rangeOf β).Dstar β N H U w' l' := mul_le_mul_of_nonneg_right h6 hD'0.le
      · intro q hq k _
        exact hmult q (hq.trans (min_le_left _ _)) k
      · intro q hqLJ hqts
        exact (hsec m jg q hm hj hεl' hqLJ hqts).1

/-- **The third-particle conclusion from its estimates** (rev3 L1806-1918, L1976-2016; B.5.10): the
union of the bad events of the multiplicity (`MultiplicityStatement` / `MultiplicityExtStatement`)
and of the second estimate at the actual law on the grid tests at the two levels
(`SecondTransferGridStatement`, applied with `lev = C_c' D_*` and `lev = C_c' extSecondLevel`) has
probability `≤ C N^{-D}`; outside it `ThirdParticleDetStatement` gives the conclusion. -/
theorem third_particle_of_estimates (hm : MultiplicityStatement) (hme : MultiplicityExtStatement)
    (hs : SecondTransferGridStatement) (hd : ThirdParticleDetStatement) :
    ThirdParticleConclusionStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc D hB hCs hΔ hCc hDp
  obtain ⟨C₁, h1⟩ := hm ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc D hB hCs hΔ hCc hDp
  obtain ⟨C₂, h2⟩ := hme ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc D hB hCs hΔ hCc hDp
  obtain ⟨Cc₂, hCc₂, hdet⟩ := hd ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc hB hCs hΔ hCc
  have hCc₂0 : 0 < Cc₂ := by linarith
  have hlev1 : ∀ N : ℕ, ∀ H U w l : ℝ, 2 ≤ N → 0 < H → 0 < U →
      0 < Cc₂ * (rangeOf β).Dstar β N H U w l := fun N H U w l hN hH hU =>
    mul_pos hCc₂0 (thirdAux_Dstar_pos _ β (by omega) hH.le hU.le w l)
  have hlev2 : ∀ N : ℕ, ∀ H U w (_ : ℝ), 2 ≤ N → 0 < H → 0 < U →
      0 < Cc₂ * extSecondLevel β N H U w := fun N H U w _ hN hH hU =>
    mul_pos hCc₂0 (thirdAux_extLevel_pos _ β (by omega) hH.le hU.le w _)
  obtain ⟨C₃, C₄, h3⟩ := hs ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc₂ D hB hCs hΔ hCc₂ hDp
    (fun N H U w l => Cc₂ * (rangeOf β).Dstar β N H U w l) hlev1
  obtain ⟨C₅, C₆, h5⟩ := hs ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc₂ D hB hCs hΔ hCc₂ hDp
    (fun N H U w _ => Cc₂ * extSecondLevel β N H U w) hlev2
  obtain ⟨N₀, hN₀⟩ := hdet (max C₃ C₅)
  refine ⟨max C₁ 0 + max C₂ 0 + max C₄ 0 + max C₆ 0 + ((N₀ : ℝ) + 1) ^ D, ?_⟩
  intro f φ N Kε hsol Φ hΦ
  have hN2 : 2 ≤ N := hsol.two_le
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNr : (0 : ℝ) < (N : ℝ) ^ (-D) := Real.rpow_pos_of_pos hNpos _
  have hN0D : (0 : ℝ) ≤ ((N₀ : ℝ) + 1) ^ D := Real.rpow_nonneg (by positivity) _
  have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  by_cases hN : N₀ ≤ N
  · have hA := h1 f φ N Kε hsol Φ hΦ
    have hE := h2 f φ N Kε hsol Φ hΦ
    have hS := h3 f φ N Kε hsol Φ hΦ
    have hX := h5 f φ N Kε hsol Φ hΦ
    have hA' := hA.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left C₁ (0 : ℝ)) hNr.le))
    have hE' := hE.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left C₂ (0 : ℝ)) hNr.le))
    have hS' := hS.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left C₄ (0 : ℝ)) hNr.le))
    have hX' := hX.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left C₆ (0 : ℝ)) hNr.le))
    set pd : PathData N := ⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩
      with hpd
    refine le_trans (measure_mono (t :=
      {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T, pd.BeforeStop B Cs ts Z₀ ∧
        ∃ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ ∧ a ≤ ts ∧ ∃ i : Fin N,
        ∃ w l : ℝ, (rangeOf β).Vcut N H U ≤ lScale N ^ (-w) ∧ cutoffScale β N ≤ l ∧
          l ≤ (rangeOf β).bsc N ∧ ¬ stdMultGood pd Cc ts Z₀ U H a LJ i w l} ∪
      {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T, pd.BeforeStop B Cs ts Z₀ ∧ 67 / 120 < β ∧
        ∃ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ ∧ a ≤ ts ∧ hExpo N H < 3 ∧
        ∃ i : Fin N, ∃ w l : ℝ, (rangeOf β).Vcut N H U ≤ lScale N ^ (-w) ∧
          cutoffScale β N ≤ l ∧ l ≤ (rangeOf β).bsc N ∧ l < H * (rangeOf β).xi β N H U ∧
          ¬ extMultGood pd Cc ts Z₀ U H a LJ i w l} ∪
      {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T, pd.BeforeStop B Cs ts Z₀ ∧
          ∃ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ ∧ a ≤ ts ∧
          ∃ m j q : ℕ, m ≤ N ∧ j ≤ N ∧ cutoffScale β N ≤ lGrid β N j ∧
            (q : ℝ) * (rangeOf β).Ksc N H U (wGrid β N H U m) ≤ LJ ∧
            a + q * (rangeOf β).Ksc N H U (wGrid β N H U m) ≤ ts ∧
            Φ (a + q * (rangeOf β).Ksc N H U (wGrid β N H U m)) Z₀ ∈
              secondBadSetLvl β N φ Cc₂ C₃ U H a (wGrid β N H U m) (lGrid β N j)
                (Cc₂ * (rangeOf β).Dstar β N H U (wGrid β N H U m) (lGrid β N j)) q} ∪
      {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T, pd.BeforeStop B Cs ts Z₀ ∧
          ∃ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ ∧ a ≤ ts ∧
          ∃ m j q : ℕ, m ≤ N ∧ j ≤ N ∧ cutoffScale β N ≤ lGrid β N j ∧
            (q : ℝ) * (rangeOf β).Ksc N H U (wGrid β N H U m) ≤ LJ ∧
            a + q * (rangeOf β).Ksc N H U (wGrid β N H U m) ≤ ts ∧
            Φ (a + q * (rangeOf β).Ksc N H U (wGrid β N H U m)) Z₀ ∈
              secondBadSetLvl β N φ Cc₂ C₅ U H a (wGrid β N H U m) (lGrid β N j)
                (Cc₂ * extSecondLevel β N H U (wGrid β N H U m)) q}) ?_)
      ((measure_union_le _ _).trans (add_le_add_left
        ((measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)) _) |>.trans ?_)
    · rintro Z₀ ⟨ts, hts, hbs, U, H, a, LJ, hsc, hat, i, w, l, hV, hε, hb, hnot⟩
      by_contra hcon
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hcon
      obtain ⟨⟨⟨hcA, hcE⟩, hcS⟩, hcX⟩ := hcon
      obtain ⟨hH0, hU0, -, -, -, -, -, -⟩ := scale_exponents hr hN2 hsc
      refine hnot (hN₀ f φ N Kε hsol hN Φ hΦ Z₀ ts hts hbs U H a LJ hsc hat i w l hV hε hb ?_ ?_ ?_)
      · intro w' l' hV' hε' hb' hne
        by_contra hno
        exact hcA ⟨ts, hts, hbs, U, H, a, LJ, hsc, hat, i, w', l', hV', hε', hb', hno⟩
      · intro w' l' hV' hε' hb' hext
        by_contra hno
        exact hcE ⟨ts, hts, hbs, hext.1, U, H, a, LJ, hsc, hat, hext.2.1, i, w', l', hV', hε', hb',
          hext.2.2, hno⟩
      · intro m j q hm hj hεj hq hq2
        refine ⟨fun hmem => hcS ⟨ts, hts, hbs, U, H, a, LJ, hsc, hat, m, j, q, hm, hj, hεj, hq, hq2,
          secondBadSetLvl_anti β N φ Cc₂ U H a _ _ q (hlev1 N H U _ _ hN2 hH0 hU0).le
            (le_max_left C₃ C₅) hmem⟩,
          fun hmem => hcX ⟨ts, hts, hbs, U, H, a, LJ, hsc, hat, m, j, q, hm, hj, hεj, hq, hq2,
          secondBadSetLvl_anti β N φ Cc₂ U H a _ _ q (hlev2 N H U _ 0 hN2 hH0 hU0).le
            (le_max_right C₃ C₅) hmem⟩⟩
    · refine (add_le_add (add_le_add (add_le_add hA' hE') hS') hX').trans ?_
      rw [← ENNReal.ofReal_add (mul_nonneg (le_max_right _ _) hNr.le)
        (mul_nonneg (le_max_right _ _) hNr.le),
        ← ENNReal.ofReal_add (by positivity) (mul_nonneg (le_max_right _ _) hNr.le),
        ← ENNReal.ofReal_add (by positivity) (mul_nonneg (le_max_right _ _) hNr.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [le_max_right C₁ 0, le_max_right C₂ 0, le_max_right C₄ 0, le_max_right C₆ 0]
  · have : IsProbabilityMeasure (initialMeasure fin) := nearAux_isProb hP.datum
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
    nlinarith [le_max_right C₁ 0, le_max_right C₂ 0, le_max_right C₄ 0, le_max_right C₆ 0,
      mul_nonneg (le_max_right C₁ 0) hNr.le, mul_nonneg (le_max_right C₂ 0) hNr.le,
      mul_nonneg (le_max_right C₄ 0) hNr.le, mul_nonneg (le_max_right C₆ 0) hNr.le]

/-- **Same third particle** (rev3 L1806-1918; B.5.10): composed from `multiplicity_bound`,
`multiplicity_ext_bound`, `second_transfer_grid` and `third_particle_det`.  Stated
here rather than in `ThirdParticle.lean` (where `ThirdParticleConclusionStatement` is defined)
because `MultiplicityExtStatement` is defined in this file (orchestrator move, DEVLOG
2026-12-18). -/
theorem same_third_particle_bound : ThirdParticleConclusionStatement :=
  third_particle_of_estimates multiplicity_bound multiplicity_ext_bound second_transfer_grid
    third_particle_det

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
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD B Cs Δ Cc D hB hCs hΔ hCc hDp
  obtain ⟨C₁, h₁⟩ := hs ω T β c C₀ κ χ W n fin ϕ Cg hD B Cs Δ Cc D hB hCs hΔ hCc hDp
  obtain ⟨C₂, h₂⟩ := hb ω T β c C₀ κ χ W n fin ϕ Cg hD B Cs Δ Cc D hB hCs hΔ hCc hDp
  obtain ⟨C₃, h₃⟩ := ht ω T β c C₀ κ χ W n fin ϕ Cg hD B Cs Δ Cc D hB hCs hΔ hCc hDp
  obtain ⟨C₄, h₄⟩ := hn ω T β c C₀ κ χ W n fin ϕ Cg hD B Cs Δ Cc D hB hCs hΔ hCc hDp
  obtain ⟨C', N₀, hdet⟩ := partner_impulse_det ω T β c C₀ κ χ W n fin ϕ Cg hD B Cs Δ Cc hB hCs
    hΔ hCc C₄
  refine ⟨max C' 0 + (max C₁ 0 + max C₂ 0 + max C₃ 0 + max C₄ 0) + ((N₀ : ℝ) + 1) ^ D,
    fun f φ N Kε hsol Φ hΦ => ?_⟩
  have hN2 : 2 ≤ N := hsol.two_le
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNr : (0 : ℝ) < (N : ℝ) ^ (-D) := Real.rpow_pos_of_pos hNpos _
  have hN0D : (0 : ℝ) ≤ ((N₀ : ℝ) + 1) ^ D := Real.rpow_nonneg (by positivity) _
  have hK0 : 0 ≤ max C₁ 0 + max C₂ 0 + max C₃ 0 + max C₄ 0 := by
    have := le_max_right C₁ 0; have := le_max_right C₂ 0; have := le_max_right C₃ 0
    have := le_max_right C₄ 0; linarith
  by_cases hN : N₀ ≤ N
  · refine (leafProb_union4 _ hNr.le (h₁ f φ N Kε hsol Φ hΦ) (h₂ f φ N Kε hsol Φ hΦ)
      (h₃ f φ N Kε hsol Φ hΦ) (h₄ f φ N Kε hsol Φ hΦ) ?_).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (by linarith [le_max_right C' 0]) hNr.le))
    rintro Z₀ ⟨ts, hts, hbs, U, H, a, LJ, hsc, hat, i, hcard⟩
    by_contra hcon
    have hle := hdet f φ N Kε hsol hN Φ hΦ Z₀ ts hts hbs
      (fun U H a LJ hsc hat i hev =>
        hcon (Or.inl (Or.inl (Or.inl ⟨ts, hts, hbs, U, H, a, LJ, hsc, hat, i, hev⟩))))
      (fun U H a LJ hsc hat i hev =>
        hcon (Or.inl (Or.inl (Or.inr ⟨ts, hts, hbs, U, H, a, LJ, hsc, hat, i, hev⟩))))
      (fun U H a LJ hsc hat i w l hV hε hb => by
        by_contra hno
        exact hcon (Or.inl (Or.inr ⟨ts, hts, hbs, U, H, a, LJ, hsc, hat, i, w, l, hV, hε, hb,
          hno⟩)))
      (fun hβ a ha i => by
        by_contra hno
        exact hcon (Or.inr ⟨ts, hts, hbs, hβ, a, ha, i, not_le.1 hno⟩))
      U H a LJ hsc hat i
    have hlt := hcard.trans_le hle
    have hM : 0 ≤ (rangeOf β).Mcal N H U * Real.log N ^ 2 := by
      refine mul_nonneg ?_ (by positivity)
      unfold PathRange.Mcal
      refine mul_nonneg (mul_nonneg ?_ ?_) (le_trans zero_le_one (le_max_right _ _))
      · exact Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _
      · exact Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _
    have hC : C' ≤ max C' 0 + (max C₁ 0 + max C₂ 0 + max C₃ 0 + max C₄ 0) +
        ((N₀ : ℝ) + 1) ^ D := by linarith [le_max_left C' 0]
    have := mul_le_mul_of_nonneg_right hC hM
    simp only [mul_assoc] at hlt this
    linarith
  · have : IsProbabilityMeasure (initialMeasure fin) := nearAux_isProb hD.datum
    have : IsProbabilityMeasure (initialLaw fin N) := by unfold initialLaw; infer_instance
    exact leafProb_small_N _ _ hDp hN (by omega) (by linarith [le_max_right C' 0])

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

/-- **Deterministic core of the Gronwall step** (rev3 L1913-1918; B.5.8): along the flow, with
`P(s) = ∫_a^{a+s} (F_j - E(X_j))` (the force minus the field at the particle; `\dot e' = F_j - E(x_s)`),
`‖P‖ ≤ (impulse of G/N) + (far-field error integral)` and the Lipschitz part `E(X_j) - E(x_s)`;
the two-stage Gronwall lemma gives `‖e(s)‖ ≤ A s e^{(1+ℓ)s}`, `‖\dot e(s)‖ ≤ A + A s e^{(1+ℓ)s}`
with `A = G + max(F_x,0) m + C_far X` when the impulse is `≤ G` on `[0, m]`, the time set of
far-field error `> F_x` has measure `≤ X`, and the far-field error is `≤ C_far`. -/
theorem gronwall_core {N : ℕ} (ω : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (Kε : Pos → Pos) (χ : ℝ → ℝ) (b : ℝ) (Φ : ℝ → Config N → Config N) (Z₀ : Config N)
    (j : Fin N) (a ts ℓ Fx Cfar X : ℝ)
    (hΦ : IsParticleFlow Kε Φ) (hφ : IsVlasovCharacteristic ω f φ)
    (hKc : Continuous Kε) (hχ : Continuous χ)
    (hEc : Continuous (fun p : ℝ × Pos => selfField ω f p.1 p.2))
    (hℓ : 0 ≤ ℓ)
    (hlip : ∀ t ∈ Set.Icc (0 : ℝ) ts, ∀ x y, ‖selfField ω f t x - selfField ω f t y‖ ≤ ℓ * ‖x - y‖)
    (hCfar0 : 0 ≤ Cfar)
    (hCfar : ∀ t ∈ Set.Icc (0 : ℝ) ts, farError ω f χ Kε b t (Φ t Z₀) j ≤ Cfar)
    (ha : 0 ≤ a) (m : ℝ) (hm : 0 ≤ m) (ham : a + m ≤ ts)
    (hX : (volume {t ∈ Set.Icc (0 : ℝ) ts | ∃ i, Fx < farError ω f χ Kε b t (Φ t Z₀) i}).toReal
      ≤ X) (G : ℝ)
    (hG : ∀ s ∈ Set.Icc (0 : ℝ) m,
      gImpulseFrom χ Kε b Φ Z₀ j Finset.univ a (a + s) ≤ G) :
    ∀ s ∈ Set.Icc (0 : ℝ) m,
      ‖(Φ (a + s) Z₀ j).1 - refPos φ a s (Φ a Z₀ j)‖ ≤
        (G + max Fx 0 * m + Cfar * X) * s * Real.exp ((1 + ℓ) * s) ∧
      ‖(Φ (a + s) Z₀ j).2 - refVel φ a s (Φ a Z₀ j)‖ ≤
        (G + max Fx 0 * m + Cfar * X) +
          (G + max Fx 0 * m + Cfar * X) * s * Real.exp ((1 + ℓ) * s) := by
  -- continuity in time of the flow
  have hΦc : ∀ k : Fin N, Continuous fun t => Φ t Z₀ k := by
    intro k
    refine continuous_iff_continuousAt.2 fun t => ?_
    exact (hasDerivAt_pi.1 (hΦ.deriv Z₀ t) k).continuousAt
  have hx1 : ∀ k : Fin N, Continuous fun t => (Φ t Z₀ k).1 := fun k =>
    continuous_fst.comp (hΦc k)
  have hxd : ∀ k l : Fin N, Continuous fun t => (Φ t Z₀ k).1 - (Φ t Z₀ l).1 := fun k l =>
    (hx1 k).sub (hx1 l)
  have hfarK : Continuous (farKernelLong χ Kε b) := by
    unfold farKernelLong
    exact hKc.sub ((hχ.comp ((continuous_const.mul continuous_norm).div_const b)).smul hKc)
  have hEX : ∀ k : Fin N, Continuous fun t => selfField ω f t (Φ t Z₀ k).1 := fun k =>
    hEc.comp (continuous_id.prodMk (hx1 k))
  have hfe : ∀ i : Fin N, Continuous fun t => farError ω f χ Kε b t (Φ t Z₀) i := by
    intro i
    unfold farError
    refine continuous_norm.comp ?_
    refine Continuous.sub ?_ (hEX i)
    have hs : Continuous fun t => ∑ k ∈ Finset.univ.erase i,
        farKernelLong χ Kε b ((Φ t Z₀ i).1 - (Φ t Z₀ k).1) :=
      continuous_finsetSum _ fun k _ => hfarK.comp (hxd i k)
    exact hs.const_smul ((N : ℝ)⁻¹)
  -- the force minus the field at the particle
  set pa : ℝ → Pos := fun t => particleForce Kε (Φ t Z₀) j - selfField ω f t (Φ t Z₀ j).1 with hpa
  have hpac : Continuous pa := by
    refine Continuous.sub ?_ (hEX j)
    unfold particleForce
    have hs : Continuous fun t => ∑ k ∈ Finset.univ.erase j,
        Kε ((Φ t Z₀ j).1 - (Φ t Z₀ k).1) :=
      continuous_finsetSum _ fun k _ => hKc.comp (hxd j k)
    exact hs.const_smul ((N : ℝ)⁻¹)
  set P : ℝ → Pos := fun s => ∫ t in a..a + s, pa t with hP
  have hP' : ∀ s, HasDerivAt P (pa (a + s)) s := by
    intro s
    have h1 := intervalIntegral.integral_hasDerivAt_right (a := a) (f := pa) (b := a + s)
      (hpac.intervalIntegrable _ _) (hpac.stronglyMeasurableAtFilter _ _) hpac.continuousAt
    exact h1.comp_const_add a s
  -- derivative helpers
  have dfst : ∀ {g : ℝ → Phase} {g' : Phase} {t : ℝ}, HasDerivAt g g' t →
      HasDerivAt (fun s => (g s).1) g'.1 t := fun h =>
    (hasFDerivAt_fst (𝕜 := ℝ) (E := Pos) (F := Pos)).comp_hasDerivAt _ h
  have dsnd : ∀ {g : ℝ → Phase} {g' : Phase} {t : ℝ}, HasDerivAt g g' t →
      HasDerivAt (fun s => (g s).2) g'.2 t := fun h =>
    (hasFDerivAt_snd (𝕜 := ℝ) (E := Pos) (F := Pos)).comp_hasDerivAt _ h
  set z : Phase := Φ a Z₀ j with hz
  have hΦj : ∀ t, HasDerivAt (fun s => Φ s Z₀ j) (particleField Kε (Φ t Z₀) j) t :=
    fun t => hasDerivAt_pi.1 (hΦ.deriv Z₀ t) j
  have hΦ1 : ∀ s, HasDerivAt (fun s => (Φ (a + s) Z₀ j).1) (Φ (a + s) Z₀ j).2 s := fun s =>
    dfst ((hΦj (a + s)).comp_const_add a s)
  have hΦ2 : ∀ s, HasDerivAt (fun s => (Φ (a + s) Z₀ j).2) (particleForce Kε (Φ (a + s) Z₀) j) s :=
    fun s => dsnd ((hΦj (a + s)).comp_const_add a s)
  have hφ1 : ∀ s, HasDerivAt (fun s => (φ (a + s) a z).1) (φ (a + s) a z).2 s := fun s =>
    dfst ((hφ.deriv a z (a + s)).comp_const_add a s)
  have hφ2 : ∀ s, HasDerivAt (fun s => (φ (a + s) a z).2)
      (selfField ω f (a + s) (φ (a + s) a z).1) s := fun s =>
    dsnd ((hφ.deriv a z (a + s)).comp_const_add a s)
  -- the integrand of the impulse and the pointwise bound
  set gint : ℝ → ℝ := fun t => ∑ k ∈ Finset.univ.erase j, (N : ℝ)⁻¹ *
    ‖Kε ((Φ t Z₀ j).1 - (Φ t Z₀ k).1) - farKernelLong χ Kε b ((Φ t Z₀ j).1 - (Φ t Z₀ k).1)‖
    with hgint
  have hgintc : Continuous gint := by
    refine continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_norm.comp ?_)
    exact (hKc.comp (hxd j k)).sub (hfarK.comp (hxd j k))
  have hpa_le : ∀ t, ‖pa t‖ ≤ gint t + farError ω f χ Kε b t (Φ t Z₀) j := by
    intro t
    have heq : pa t = (N : ℝ)⁻¹ • ∑ k ∈ Finset.univ.erase j,
        (Kε ((Φ t Z₀ j).1 - (Φ t Z₀ k).1) - farKernelLong χ Kε b ((Φ t Z₀ j).1 - (Φ t Z₀ k).1)) +
        ((N : ℝ)⁻¹ • ∑ k ∈ Finset.univ.erase j,
          farKernelLong χ Kε b ((Φ t Z₀ j).1 - (Φ t Z₀ k).1) - selfField ω f t (Φ t Z₀ j).1) := by
      simp only [hpa, particleForce, Finset.sum_sub_distrib, smul_sub]
      abel
    rw [heq]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), hgint]
    simp only [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  -- the exceptional set of times
  set exc : Set ℝ := {t ∈ Set.Icc (0 : ℝ) ts | ∃ i, Fx < farError ω f χ Kε b t (Φ t Z₀) i}
    with hexc
  have hmeas : MeasurableSet exc := by
    have : exc = Set.Icc (0 : ℝ) ts ∩ ⋃ i : Fin N, {t | Fx < farError ω f χ Kε b t (Φ t Z₀) i} := by
      ext t; simp [hexc, Set.mem_iUnion]
    rw [this]
    exact measurableSet_Icc.inter (MeasurableSet.iUnion fun i =>
      measurableSet_lt measurable_const (hfe i).measurable)
  have hfin : volume exc ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_Icc_lt_top (a := (0 : ℝ)) (b := ts)).ne
      (measure_mono fun t ht => ht.1)
  set ind : ℝ → ℝ := exc.indicator (fun _ => (1 : ℝ)) with hind
  have hfj : ∀ t ∈ Set.Icc (0 : ℝ) ts, farError ω f χ Kε b t (Φ t Z₀) j ≤
      max Fx 0 + Cfar * ind t := by
    intro t ht
    by_cases hte : t ∈ exc
    · have : ind t = 1 := by simp [hind, hte]
      rw [this]
      have := hCfar t ht
      have := le_max_right Fx 0
      linarith
    · have : ind t = 0 := by simp [hind, hte]
      rw [this]
      have h1 : farError ω f χ Kε b t (Φ t Z₀) j ≤ Fx := by
        by_contra hlt
        exact hte ⟨ht, j, not_le.1 hlt⟩
      have := le_max_left Fx 0
      linarith
  have hPbound : ∀ s ∈ Set.Icc (0 : ℝ) m,
      ‖P s‖ ≤ gImpulseFrom χ Kε b Φ Z₀ j Finset.univ a (a + s) + max Fx 0 * s + Cfar * X := by
    intro s hs
    have has : a ≤ a + s := by linarith [hs.1]
    have hsub : Set.Icc a (a + s) ⊆ Set.Icc (0 : ℝ) ts := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2, hs.2]⟩
    have hindI : IntervalIntegrable ind volume a (a + s) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le has]
      exact (integrable_const (1 : ℝ)).indicator hmeas
    have hind_int : ∫ t in a..a + s, ind t ≤ X := by
      rw [intervalIntegral.integral_of_le has, hind, integral_indicator_const _ hmeas]
      simp only [smul_eq_mul, mul_one]
      refine le_trans ?_ hX
      simp only [measureReal_def]
      exact ENNReal.toReal_mono hfin (Measure.le_iff'.1 Measure.restrict_le_self exc)
    calc ‖P s‖ ≤ ∫ t in a..a + s, ‖pa t‖ := intervalIntegral.norm_integral_le_integral_norm has
      _ ≤ ∫ t in a..a + s, (gint t + (max Fx 0 + Cfar * ind t)) := by
          refine intervalIntegral.integral_mono_on has
            (hpac.norm.intervalIntegrable _ _) ?_ fun t ht => ?_
          · exact (hgintc.intervalIntegrable _ _).add
              ((intervalIntegrable_const).add (hindI.const_mul Cfar))
          · exact (hpa_le t).trans (by linarith [hfj t (hsub ht)])
      _ = gImpulseFrom χ Kε b Φ Z₀ j Finset.univ a (a + s) + (max Fx 0 * s + Cfar * ∫ t in a..a + s, ind t) := by
          rw [intervalIntegral.integral_add (hgintc.intervalIntegrable _ _)
            ((intervalIntegrable_const).add (hindI.const_mul Cfar)),
            intervalIntegral.integral_add intervalIntegrable_const (hindI.const_mul Cfar)]
          simp [gImpulseFrom, hgint]
          ring
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hind_int hCfar0
          linarith
  have hself : φ a a (Φ a Z₀ j) = Φ a Z₀ j := hφ.self a (Φ a Z₀ j)
  have key := gronwall_two_stage
    (fun s => (Φ (a + s) Z₀ j).1 - refPos φ a s z)
    (fun s => (Φ (a + s) Z₀ j).2 - refVel φ a s z)
    P (fun s => pa (a + s))
    (fun s => selfField ω f (a + s) (Φ (a + s) Z₀ j).1 -
      selfField ω f (a + s) (refPos φ a s z))
    ℓ (G + max Fx 0 * m + Cfar * X) m hℓ hm
    (by simp [refPos, hself, hz]) (by simp [refVel, hself, hz]) (by simp [hP])
    (fun s _ => (hΦ1 s).sub (hφ1 s))
    (fun s _ => by
      have h := (hΦ2 s).sub (hφ2 s)
      refine h.congr_deriv ?_
      simp only [hpa, refPos]
      abel)
    (fun s _ => hP' s)
    (fun s hs => by
      have := hlip (a + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ (Φ (a + s) Z₀ j).1
        (refPos φ a s z)
      simpa [refPos] using this)
    (fun s hs => by
      refine (hPbound s hs).trans ?_
      have h1 := hG s hs
      have h2 : max Fx 0 * s ≤ max Fx 0 * m :=
        mul_le_mul_of_nonneg_left hs.2 (le_max_right _ _)
      linarith)
  exact key

/-- Facts on a solution used in the Gronwall step: `E_t` is `max(C_E,0)`-Lipschitz (from
`vp_bounds_long`), `K_ε` is continuous (Lipschitz), and the far-field error of a label is at most
`|C_K|/b² + |C_E|` (`FarFieldKernelStatement`, `vp_bounds_long`). -/
theorem partner_solution_facts {ω T β c C₀ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hsol : PairSol ω T β c C₀ fin f φ N Kε) {CE α CK : ℝ} (hB' : VPBoundsLong ω W n f φ T CE α)
    (hKb : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, ‖farKernelLong χ Kε ((rangeOf β).bsc N) x‖ ≤
      CK / (rangeOf β).bsc N ^ 2)
    (Φ : ℝ → Config N → Config N) (Z₀ : Config N) {ts : ℝ} (hts : ts ∈ Set.Icc (0 : ℝ) T) :
    (∀ t ∈ Set.Icc (0 : ℝ) ts, ∀ x y, ‖selfField ω f t x - selfField ω f t y‖ ≤
      max CE 0 * ‖x - y‖) ∧ Continuous Kε ∧
    ∀ j : Fin N, ∀ t ∈ Set.Icc (0 : ℝ) ts,
      farError ω f χ Kε ((rangeOf β).bsc N) t (Φ t Z₀) j ≤
        |CK| / (rangeOf β).bsc N ^ 2 + |CE| := by
  have hN2 := hsol.two_le
  have hL : 1 < lScale N := one_lt_lScale hN2
  have hL0 : 0 < lScale N := by linarith
  have hT' : ∀ t ∈ Set.Icc (0 : ℝ) ts, t ∈ Set.Icc (-1 : ℝ) (T + 1) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2, hts.2]⟩
  set b := (rangeOf β).bsc N with hbdef
  refine ⟨?_, ?_, ?_⟩
  · intro t ht x y
    have hLip : LipschitzWith (max CE 0).toNNReal (selfField ω f t) := by
      refine lipschitzWith_of_nnNorm_fderiv_le (hsol.sol.field_differentiable t) fun x => ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right _ _)]
      exact (hB'.fderiv_field_le t (hT' t ht) x).trans (le_max_left _ _)
    have := hLip.dist_le_mul x y
    simpa [dist_eq_norm, Real.coe_toNNReal _ (le_max_right CE (0 : ℝ))] using this
  · have hk := hsol.kernel
    refine (LipschitzWith.of_dist_le_mul
      (K := (C₀ * ((cutoffScale β N) ^ 3)⁻¹).toNNReal) ?_).continuous
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    exact (hk.lipschitz x y).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))
  · intro j t ht
    have htT : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1, ht.2.trans hts.2⟩
    have hk := hKb t htT
    have hb0 : 0 < b := by
      rw [hbdef]; unfold PathRange.bsc; exact Real.rpow_pos_of_pos hL0 _
    unfold farError
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hsum : ‖∑ k ∈ Finset.univ.erase j,
          farKernelLong χ Kε b ((Φ t Z₀ j).1 - (Φ t Z₀ k).1)‖ ≤ (N : ℝ) * (|CK| / b ^ 2) := by
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ (|CK| / b ^ 2) fun k _ => ?_).trans ?_
        · exact (hk _).trans (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))
        · rw [nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : (Finset.univ.erase j).card ≤ N := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
          exact_mod_cast this
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      calc (N : ℝ)⁻¹ * ‖∑ k ∈ Finset.univ.erase j,
          farKernelLong χ Kε b ((Φ t Z₀ j).1 - (Φ t Z₀ k).1)‖
            ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (|CK| / b ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = |CK| / b ^ 2 := by field_simp
    · exact (hB'.field_le t (hT' t ht) _).trans (le_abs_self _)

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
exceptional-time integral; the exponent arithmetic is in `Exponents.lean`).

Lean: proved.  Route: `gronwall_core` (two-stage Gronwall, `GronwallAux.gronwall_two_stage`) on
`[0, m']` whenever the impulse is `≤ L^{-δ/8} ξ` there; the first time `|ė| = ξ` by
`GronwallAux.stop_argument`; the numerics (`xi_scale_facts`, `partner_asymptotics`,
`gronwall_numeric`) with the constant `Λ = (1 + max(T,1)) e^{(1+‖∇E‖)T}`; the far-field measure
bound is the printed hypothesis.  Differs from the paper: `L_J ≤ max(T,1) H` is used (global scales
have `H = 1`, `L_J = T`) and the factor is absorbed in `N₀`. -/
theorem partner_gronwall_det (hfk : FarFieldKernelStatement) : PartnerGronwallStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD B Cs Δ Cc hB hCs hΔ hCc c' C' CF hc'
  obtain ⟨CE, α, hCE⟩ := vp_bounds_long ω hD.ω_mem T hD.T_pos W n fin hD.datum
  obtain ⟨CK, NK, hK⟩ := hfk ω T β c C₀ κ χ W n fin ϕ Cg hD 1 one_pos
  set Tm : ℝ := max T 1 with hTm
  have hTm1 : 1 ≤ Tm := le_max_right _ _
  have hTmT : T ≤ Tm := le_max_left _ _
  set ℓ : ℝ := max CE 0 with hℓdef
  have hℓ : 0 ≤ ℓ := le_max_right _ _
  set Λ : ℝ := (1 + Tm) * Real.exp ((1 + ℓ) * T) with hΛ
  have hΛ1 : 1 ≤ Λ := by
    have : 1 ≤ Real.exp ((1 + ℓ) * T) :=
      Real.one_le_exp (mul_nonneg (by linarith) hD.T_pos.le)
    rw [hΛ]; nlinarith
  have hΛ0 : 0 < Λ := by linarith
  set M₁ : ℝ := max CF 0 * Tm with hM₁
  set M₃ : ℝ := (|CK| + |CE|) * max C' 0 with hM₃
  obtain ⟨N₁, hN₁⟩ := partner_asymptotics c' M₁ M₃ (1 / (6 * Λ)) hc' (by positivity)
  refine ⟨max N₁ NK, ?_⟩
  intro f φ N Kε hsol hN Φ hΦ Z₀ ts hts hbs hfar U H a LJ hsc hat j hex
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hNK : NK ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨hN2, hd1, hd2, hd3⟩ := hN₁ N hN1
  have hL : 1 < lScale N := one_lt_lScale hN2
  have hL0 : 0 < lScale N := by linarith
  have hβ := hD.β_mem
  obtain ⟨hH, hξ, -, -⟩ := xi_scale_facts hβ hN2 hsc
  set ξ := (rangeOf β).xi β N H U with hξdef
  set b := (rangeOf β).bsc N with hbdef
  have hB' := hCE f hsol.sol hsol.init φ hsol.char
  obtain ⟨hlip, hKc, hCfarj'⟩ := partner_solution_facts hsol hB'
    (fun t ht => (hK f φ N Kε .score hsol.toObs hNK t ht).1) Φ Z₀ hts
  have hχc : Continuous χ := hD.profile.contDiff.continuous
  set Cfar : ℝ := |CK| / b ^ 2 + |CE| with hCfar
  have hCfar0 : 0 ≤ Cfar := by positivity
  have hCfarj := hCfarj' j
  -- the scale
  have hpath : 0 ≤ a ∧ 0 ≤ LJ ∧ LJ ≤ Tm * H := by
    rcases hsc with ⟨rfl, rfl, rfl, -, -⟩ | ⟨-, -, rfl, ⟨q, p, rfl, -, -⟩, h0, h1, -⟩
    · refine ⟨le_rfl, hD.T_pos.le, ?_⟩
      nlinarith
    · refine ⟨by positivity, h0, h1.trans ?_⟩
      nlinarith
  obtain ⟨ha0, hLJ0, hLJH⟩ := hpath
  set m : ℝ := min LJ (ts - a) with hm
  have hm0 : 0 ≤ m := le_min hLJ0 (by linarith)
  have hmH : m ≤ Tm * H := (min_le_left _ _).trans hLJH
  have hmT : m ≤ T := by
    have := min_le_right LJ (ts - a); linarith [hts.2]
  have ham : a + m ≤ ts := by have := min_le_right LJ (ts - a); linarith
  -- the constants
  set Fx : ℝ := CF * lScale N ^ (-(rangeOf β).eFar) with hFx
  set X : ℝ := max C' 0 * Real.exp (-(c' * (rangeOf β).Pcal N)) with hX
  set G : ℝ := lScale N ^ (-(deltaPath / 8)) * ξ with hG
  have hG0 : 0 ≤ G := by rw [hG]; exact mul_nonneg (Real.rpow_nonneg hL0.le _) hξ.le
  have hX0 : 0 ≤ X := by rw [hX]; exact mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  have hAΛ : ∀ m' : ℝ, 0 ≤ m' → m' ≤ Tm * H → (G + max Fx 0 * m' + Cfar * X) * Λ ≤ ξ / 2 :=
    gronwall_numeric hβ hN2 hsc c' C' CF CK CE Tm Λ hΛ0 hd1 hd2 hd3 hc' (by linarith)
  have hX' : (volume {t ∈ Set.Icc (0 : ℝ) ts | ∃ i, Fx < farError ω f χ Kε b t (Φ t Z₀) i}).toReal
      ≤ X := hfar.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hfinal : ∀ m' ∈ Set.Icc (0 : ℝ) m,
      (∀ s ∈ Set.Icc (0 : ℝ) m', gImpulseFrom χ Kε b Φ Z₀ j Finset.univ a (a + s) ≤ G) →
      ∀ s ∈ Set.Icc (0 : ℝ) m',
        ‖(Φ (a + s) Z₀ j).1 - refPos φ a s (Φ a Z₀ j)‖ ≤ H * ξ / 2 ∧
        ‖(Φ (a + s) Z₀ j).2 - refVel φ a s (Φ a Z₀ j)‖ ≤ ξ / 2 := by
    intro m' hm' himp s hs
    have hc := gronwall_core ω f φ Kε χ b Φ Z₀ j a ts ℓ Fx Cfar X hΦ hsol.char hKc hχc
      hsol.sol.field_continuous hℓ hlip hCfar0 hCfarj ha0 m' hm'.1 (by linarith [hm'.2]) hX' G
      himp s hs
    have hA0 : 0 ≤ G + max Fx 0 * m' + Cfar * X :=
      add_nonneg (add_nonneg hG0 (mul_nonneg (le_max_right _ _) hm'.1)) (mul_nonneg hCfar0 hX0)
    have hAL := hAΛ m' hm'.1 (hm'.2.trans hmH)
    exact gronwall_bounds hA0 hD.T_pos hℓ hTmT hH hs.1 (hs.2.trans (hm'.2.trans hmT))
      (hs.2.trans (hm'.2.trans hmH)) hAL hc.1 hc.2
  -- continuity of the velocity error
  have hΦc : Continuous fun t => Φ t Z₀ j := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    exact (hasDerivAt_pi.1 (hΦ.deriv Z₀ t) j).continuousAt
  have hφc : Continuous fun t => φ t a (Φ a Z₀ j) :=
    continuous_iff_continuousAt.2 fun t => (hsol.char.deriv a _ t).continuousAt
  have hvc : Continuous fun s => ‖(Φ (a + s) Z₀ j).2 - refVel φ a s (Φ a Z₀ j)‖ := by
    refine continuous_norm.comp (Continuous.sub ?_ ?_)
    · exact continuous_snd.comp (hΦc.comp (continuous_const.add continuous_id))
    · exact continuous_snd.comp (hφc.comp (continuous_const.add continuous_id))
  have hself : φ a a (Φ a Z₀ j) = Φ a Z₀ j := hsol.char.self a _
  by_contra hcon
  push Not at hcon
  obtain ⟨hs1, hs2⟩ := stop_argument
    (fun s => ‖(Φ (a + s) Z₀ j).2 - refVel φ a s (Φ a Z₀ j)‖)
    (fun s => ‖(Φ (a + s) Z₀ j).1 - refPos φ a s (Φ a Z₀ j)‖)
    (fun s => gImpulseFrom χ Kε b Φ Z₀ j Finset.univ a (a + s)) m ξ G (H * ξ / 2) hξ hm0
    hvc.continuousOn (by simpa [refVel, hself] using hξ)
    (fun s hs hb => hcon s hs hb)
    (fun m' hm' h => fun s hs => hfinal m' hm' h s hs)
  obtain ⟨s, hs, hlt⟩ := hex
  have := hs2 s hs
  have hlt' : Cc * H * ξ < ‖(Φ (a + s) Z₀ j).1 - refPos φ a s (Φ a Z₀ j)‖ := hlt
  nlinarith [mul_pos hH hξ]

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
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD B Cs Δ Cc D hB hCs hΔ hCc hDp
  obtain ⟨Cm, hCm, hdet⟩ := paths_far_impulse_det ω T β c C₀ κ χ W n fin ϕ Cg hD B Cs Δ hB hCs hΔ
  obtain ⟨C₁, h₁⟩ := hpc ω T β c C₀ κ χ W n fin ϕ Cg hD B Cs Δ Cc D hB hCs hΔ hCc hDp
  obtain ⟨CD, h₂⟩ := hm ω T β c C₀ κ χ W n fin ϕ Cg hD D Cm hDp hCm
  obtain ⟨N₀, hN₀⟩ := hdet CD
  refine ⟨max C₁ 0 + max CD 0 + ((N₀ : ℝ) + 1) ^ D, fun f φ N Kε hsol Φ hΦ => ?_⟩
  have hN2 : 2 ≤ N := hsol.two_le
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNr : (0 : ℝ) < (N : ℝ) ^ (-D) := Real.rpow_pos_of_pos hNpos _
  have hN0D : (0 : ℝ) ≤ ((N₀ : ℝ) + 1) ^ D := Real.rpow_nonneg (by positivity) _
  by_cases hN : N₀ ≤ N
  · refine (leafProb_union2 _ hNr.le (h₁ f φ N Kε hsol Φ hΦ) (h₂ f φ N Kε hsol) ?_).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hNr.le))
    rintro Z₀ ⟨ts, hts, hbs, i, hi⟩
    by_contra hcon
    refine (not_lt.2 (hN₀ f φ N Kε hsol hN Φ hΦ Z₀ ts hts hbs ?_ ?_ i)) hi
    · intro U H a LJ hsc hat j l hε hb
      by_contra hno
      exact hcon (Or.inl ⟨ts, hts, hbs, U, H, a, LJ, hsc, hat, j, l, hε, hb, not_le.1 hno⟩)
    · intro j k hk
      by_contra hno
      exact hcon (Or.inr ⟨j, k, hk, not_le.1 hno⟩)
  · have : IsProbabilityMeasure (initialMeasure fin) := nearAux_isProb hD.datum
    have : IsProbabilityMeasure (initialLaw fin N) := by unfold initialLaw; infer_instance
    exact leafProb_small_N _ _ hDp hN (by omega)
      (by linarith [le_max_right C₁ 0, le_max_right CD 0])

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
  intro ω hω T hT β hβ c hc' C₀ κ hκ B D hB hD W n fin hdat ϕ hϕ Cg hCg
  obtain ⟨χ, hχ⟩ := exists_cutoffProfile
  have hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg := ⟨hω, hT, hβ, hc', hκ, hχ, hdat, hϕ, hCg⟩
  obtain ⟨mD, Cm, hm⟩ := hc W n fin hdat D hD
  obtain ⟨Cs, hCs, hdet⟩ := paths_bootstrap_det hg hfk ω T β c C₀ κ χ W n fin ϕ Cg hP B hB mD
  obtain ⟨c', C', CF, hc'', hF⟩ := hff ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs D hB hCs hD
  obtain ⟨Cf, hFI⟩ := hfi ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs 1 1 D hB hCs one_pos le_rfl hD
  obtain ⟨N₀, hN₀⟩ := hdet c' C' CF hc''
  refine ⟨Cs, max Cm 0 + max CF 0 + max Cf 0 + ((N₀ : ℝ) + 1) ^ D, hCs,
    fun f hf hf0 hdisp φ hφ N hN Kε hK Φ hΦ => ?_⟩
  have hsol : PairSol ω T β c C₀ fin f φ N Kε := ⟨hf, hf0, hdisp, hφ, hN, hK⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNr : (0 : ℝ) < (N : ℝ) ^ (-D) := Real.rpow_pos_of_pos hNpos _
  have hN0D : (0 : ℝ) ≤ ((N₀ : ℝ) + 1) ^ D := Real.rpow_nonneg (by positivity) _
  by_cases hN0 : N₀ ≤ N
  · refine (leafProb_union3 _ hNr.le (hm N hN) (hF f φ N Kε hsol Φ hΦ)
      (hFI f φ N Kε hsol Φ hΦ) ?_).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hNr.le))
    rintro Z₀ ⟨ts, hts, hbs, i, hi⟩
    by_contra hcon
    refine (not_lt.2 (hN₀ f φ N Kε hsol hN0 Φ hΦ Z₀ ts hts hbs ?_ ?_ ?_ i)) hi
    · intro j
      by_contra hno
      exact hcon (Or.inl (Or.inl ⟨j, not_le.1 hno⟩))
    · by_contra hno
      exact hcon (Or.inl (Or.inr ⟨ts, hts, hbs, not_le.1 hno⟩))
    · intro j
      by_contra hno
      exact hcon (Or.inr ⟨ts, hts, hbs, j, not_le.1 hno⟩)
  · have : IsProbabilityMeasure (initialMeasure fin) := nearAux_isProb hdat
    have : IsProbabilityMeasure (initialLaw fin N) := by unfold initialLaw; infer_instance
    exact leafProb_small_N _ _ hD hN0 (by omega)
      (by linarith [le_max_right Cm 0, le_max_right CF 0, le_max_right Cf 0])

/-- **Proposition `paths` from `eq:pathcount`** (rev3 L1920-1940 and the reduction L1574-1669;
B.5.11): Lemma `group`, the far field, the time-zero components, the mid speeds and the pathcount
estimate (for `rangeOf β`, both ranges) give `PathsStatement`. -/
theorem paths_of_pathcount (hg : GroupMotionStatement) (hff : FarFieldTimesStatement)
    (hfk : FarFieldKernelStatement) (hc : InitialComponentsStatement)
    (hm : MidSpeedCountStatement) (hpc : PathCountStatement) : PathsStatement :=
  paths_of_stopped (paths_stopped_of_impulse hg hff hfk hc
    (paths_far_impulse hpc hm))

/-- rev3 `eq:partner` (B.5.8), assembled using the two-radius slow-impulse proof. -/
theorem partner_bound : PartnerStatement :=
  partner_of_estimates slow_partners_excluded impulse_below_V same_third_particle_bound
    near_labels far_field_times far_field_kernel

/-- rev3 `eq:pathcount` (B.5.7), using the checked partner bound. -/
theorem pathcount_bound : PathCountStatement :=
  pathcount_of_partner partner_bound pathtube_bound

/-- **Proposition 6 from the statements of §5** (B.5.11): the composition of
`partner_of_estimates`, `pathcount_of_partner` and `paths_of_pathcount`. -/
theorem paths_of_section5 : PathsStatement :=
  paths_of_pathcount group_motion far_field_times far_field_kernel initial_components_small
    mid_speed_count pathcount_bound

end CoulombCutoff
