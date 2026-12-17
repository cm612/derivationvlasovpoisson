module

public import CoulombCutoff.Long.S5Paths.Pathcount
public import CoulombCutoff.Long.S2Law.PropPaths

/-!
# rev3 §5.6-5.7: proof of Proposition `paths` and the extended range (node B.5.11)

* `paths_of_pathcount`: `eq:pathcount` (B.5.7) implies Proposition `paths` for `β ≤ 67/120`
  (rev3 L1752-1800, "end of the proof": shells, summation over `J` and dyadic `U`, Gronwall for
  `E`, then the pathcount impulse `O(L^{-δ} η log² N) = o(η)` and the far field of B.5.2).
  The pathcount statement is the one of `rangeOf β`; for `β > 67/120` the extended statement below
  is also needed, so the implication is stated for `β ≤ 67/120` only (the hypothesis
  `hext` supplies the extended-range estimate).
* `paths_extended_range` (rev3 L1942-2018, Q23): the two-time visit estimate for
  `67/120 < β ≤ 14/25`: for `z_i, z_k` with `D_1 = d(z_i, z_k) ≥ L^{-6.35}`, the probability that
  a particle `j` visits both the tube of `i` of radius `ρ = Hη` at speed `U` and the tube of `k`
  of radius `ρ' = Hξ` is `≲ ρ(ρ')² U³ max(1, U/D_1)`; and the number of labels `k` within
  `d ≤ L^{-6.35}` of a given point is `≤ C L^{3.9}`.

Differs from the paper: the visit estimate is stated for a fixed `j`-law at a fixed starting time
(the product structure and the union over `k` are in the proof); the count of nearby labels is
stated as the bound `N μ_a(B(z, L^{-6.35})) ≤ C L^{3.9}`, its expectation (the actual count is
then concentrated by the Bernstein argument of B.5.10).

Main declarations: `paths_of_pathcount`, `VisitTwiceStatement`, `NearLabelsStatement`,
`paths_extended_range`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Two-time visit estimate** (rev3 L1960-1985; B.5.11). -/
def VisitTwiceStatement : Prop :=
  PathDet fun N _ _ Cc C e U H a LJ =>
    e.β ∈ Set.Ioc (67 / 120 : ℝ) (14 / 25) →
    let r := rangeOf e.β
    ∀ zi zk : Phase, lScale N ^ (-(6.35 : ℝ)) ≤ phaseDist zi zk →
      vlasovMeasure e.g a {zj | phaseDist zj zi ≤ Cc * U ∧
        (∃ s ∈ Set.Icc (0 : ℝ) LJ,
          ‖refPos e.φ a s zj - refPos e.φ a s zi‖ ≤ Cc * H * etaScale e.β N) ∧
        ∃ s ∈ Set.Icc (0 : ℝ) LJ,
          ‖refPos e.φ a s zj - refPos e.φ a s zk‖ ≤ Cc * H * r.xi e.β N H U} ≤
        ENNReal.ofReal (C * (H * etaScale e.β N) * (H * r.xi e.β N H U) ^ 2 * U ^ 3 *
          max 1 (U / phaseDist zi zk))

/-- rev3 L1960-1985 (B.5.11). Route: `eq:pathtube` twice with the Lipschitz bound. -/
theorem visit_twice : VisitTwiceStatement := by
  sorry

/-- **Number of nearby labels** (rev3 L1986-1992; B.5.11). -/
def NearLabelsStatement : Prop :=
  PathDet fun N _ _ _ C e _ _ a _ =>
    e.β ∈ Set.Ioc (67 / 120 : ℝ) (14 / 25) →
    ∀ z : Phase, (N : ℝ) * (vlasovMeasure e.g a
      {z' | phaseDist z' z ≤ lScale N ^ (-(6.35 : ℝ))}).toReal ≤ C * lScale N ^ (3.9 : ℝ)

/-- rev3 L1986-1992 (B.5.11). Route: bounded density, `N = L^{42}`. -/
theorem near_labels : NearLabelsStatement := by
  sorry

/-- The extended range (rev3 L1942-2018; B.5.11, Q23): both estimates above. -/
theorem paths_extended_range : VisitTwiceStatement ∧ NearLabelsStatement :=
  ⟨visit_twice, near_labels⟩

/-- **Proposition `paths`, deduction from `eq:pathcount`** (rev3 L1752-1800; B.5.11): the
pathcount estimate (B.5.7), the partner estimate (B.5.8), the far field of §5.1 and the
extended-range estimates (needed only for `β > 67/120`) give `PathsStatement`. -/
theorem paths_of_pathcount (hpc : PathCountStatement) (hp : PartnerStatement)
    (hext : VisitTwiceStatement ∧ NearLabelsStatement) : PathsStatement := by
  sorry

end CoulombCutoff
