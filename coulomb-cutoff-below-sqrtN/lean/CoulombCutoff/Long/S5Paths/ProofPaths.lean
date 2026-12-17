module

public import CoulombCutoff.Long.S5Paths.Pathcount
public import CoulombCutoff.Long.S2Law.PropPaths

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

Main declarations: `VisitTwiceStatement`, `NearLabelsStatement`, `MultiplicityExtStatement`,
`paths_extended_range`, `partner_of_estimates`, `paths_of_pathcount`, `paths_of_section5`.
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

/-- rev3 L1982-2004 (B.5.11). Route: mesh of the two visit times, inverse stability, the two-time
estimate of `eq:two` with `eq:disp`. -/
theorem visit_twice : VisitTwiceStatement := by
  sorry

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
theorem near_labels : NearLabelsStatement := by
  sorry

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

/-- rev3 L2006-2016 (B.5.11). Route: `visit_twice`, deletion argument of `multiplicity_bound`. -/
theorem multiplicity_ext_bound : MultiplicityExtStatement := by
  sorry

/-- The extended range (rev3 L1942-2018; B.5.11, Q23): the three estimates above. -/
theorem paths_extended_range :
    VisitTwiceStatement ∧ NearLabelsStatement ∧ MultiplicityExtStatement :=
  ⟨visit_twice, near_labels, multiplicity_ext_bound⟩

/-- **`eq:partner` from the estimates of §§5.4-5.5, 5.7** (rev3 L1752-1918, L1976-1980; B.5.8):
the very slow partners (`SlowPartnersStatement`), the impulse below `V`
(`ImpulseBelowVStatement`), the third-particle conclusion for each test with the shell estimate
(`ThirdParticleConclusionStatement`, `impulse_of_speed`), the integrated far field
(`FarFieldTimesStatement`, `FarFieldKernelStatement`, `far_field_xi_std/ext`), Gronwall up to the
individual stop, and in the extended range the nearby labels (`NearLabelsStatement`,
`near_cost_ext`) give `PartnerStatement`. -/
theorem partner_of_estimates (hs : SlowPartnersStatement) (hb : ImpulseBelowVStatement)
    (ht : ThirdParticleConclusionStatement) (hn : NearLabelsStatement)
    (hff : FarFieldTimesStatement) (hfk : FarFieldKernelStatement) : PartnerStatement := by
  sorry

/-- **Proposition `paths` from `eq:pathcount`** (rev3 L1920-1940 and the reduction L1574-1669;
B.5.11): Lemma `group`, the far field, the time-zero components, the mid speeds and the pathcount
estimate (for `rangeOf β`, both ranges) give `PathsStatement`. -/
theorem paths_of_pathcount (hg : GroupMotionStatement) (hff : FarFieldTimesStatement)
    (hfk : FarFieldKernelStatement) (hc : InitialComponentsStatement)
    (hm : MidSpeedCountStatement) (hpc : PathCountStatement) : PathsStatement := by
  sorry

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
