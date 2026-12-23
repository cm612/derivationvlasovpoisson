module

public import VPFPChaos.Endgame.Setting
public import VPFPChaos.Endgame.Arith
public import VPFPChaos.Stops.AngularDefs
public import VPFPChaos.Setting.MainStatement
public import VPFPChaos.Setting.SecondaryStatements

/-! # Interfaces of Section ENDGAME

The statements of `stop_exists` (STOPS), `labels_bound`, `comp_block_tv`, `switch_cost` (sections E3 to E5) and of the three parts of the main
theorem which are used by the later parts, as propositions. They are hypotheses of intermediate theorems only (as in
`Stops/TotalStatement.lean`) and disappear in the final ones. The bodies are those of the blueprint. -/

@[expose] public section

namespace VPFPChaos.Endgame

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set
open VPFPChaos VPFPChaos.Dynkin VPFPChaos.Hierarchy VPFPChaos.Stops VPFPChaos.Girsanov
open scoped NNReal ENNReal

/-- The statement of `stop_exists` (without the hypothesis `AngularStatement`). -/
def StopExistsStatement (I : Interaction) (α Mα Λ : ℝ) : Prop :=
    ∃ (T : ℝ≥0) (c : StopConsts), 0 < T ∧ T ≤ 1 ∧ c.Ok I T ∧ ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn →
      ∀ W : Measure C(ℝ≥0, Pos), IsWienerMeasure W → ∀ N : ℕ, 3 ≤ N → ∃ ζ : Sp N → ℝ≥0∞,
        IsGoodStop I T N fIn W c ζ

section comparison
variable (I : Interaction) (α Mα Λ : ℝ) (T : ℝ≥0) (c : StopConsts) (Cρ Cℓ : ℝ)

/-- The statement of `labels_bound` (`eq:labels`). -/
def LabelsBoundStatement : Prop := ∃ (C : ℝ) (N0 : ℕ), ∀ S : CompSetting I α Mα Λ T c Cρ Cℓ, N0 ≤ S.N → ∀ t : ℝ≥0, t ≤ T →
    ∫⁻ p, (S.mAct t p : ℝ≥0∞) ∂S.P ≤ ENNReal.ofReal (C * (S.N : ℝ) ^ 2 * bR S.N ^ (d0 - 1))

/-- The statement of `comp_block_tv`. -/
def CompBlockStatement : Prop := ∃ (C : ℝ) (N0 : ℕ), ∀ S : CompSetting I α Mα Λ T c Cρ Cℓ, N0 ≤ S.N → ∀ (k : ℕ) (hk : k ≤ S.N), 1 ≤ k →
    tvDist (firstMarginal hk (S.P.map (fun p => fun i => compPaths I T (canonicalField I S.f) (fun u : Config S.N × ℝ => u.1) S.delta p i)))
        (Measure.pi fun _ : Fin k => onePathLaw I T S.fIn (canonicalField I S.f) S.W)
      ≤ C * Real.sqrt ((k : ℝ) / (S.N : ℝ) ^ (8 / 25 : ℝ))

/-- The statement of `switch_cost`. -/
def SwitchCostStatement : Prop := ∃ (C : ℝ) (N0 : ℕ), ∀ S : CompSetting I α Mα Λ T c Cρ Cℓ, N0 ≤ S.N → ∀ (k : ℕ) (hk : k ≤ S.N),
    tvDist (firstMarginal hk (S.P.map (fun p => pathMap I T p.1.1 p.2)))
        ((firstMarginal hk (S.P.map (fun p => fun i => compPaths I T (canonicalField I S.f) (fun u : Config S.N × ℝ => u.1) S.delta p i))).map
          (fun Z : Fin k → C(Set.Icc (0 : ℝ) (T : ℝ), Phase) => fun i => (Sum.inl (Z i) : CemPath T)))
      ≤ 2 * ((S.P {p | S.ζ p ≤ (T : ℝ≥0∞)}).toReal + k * (∫⁻ p, (S.mAct T p : ℝ≥0∞) ∂S.P).toReal / S.N)

end comparison

section parts
variable (I : Interaction) (α Mα Λ : ℝ)

/-- The statement of `iid_bound_part`: below a threshold `T_0`, for every `T` a constant `C` (which may depend on `T`). -/
def IidBoundStatement : Prop :=
    ∃ T0 : ℝ≥0, 0 < T0 ∧ ∀ T : ℝ≥0, 0 < T → T ≤ T0 → ∃ C : ℝ, 0 < C ∧ ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn →
      IIDBoundPart I T C fIn ∧ (I.ε = 1 → RepulsiveIIDBoundPart I T C fIn)

/-- The statement of `entropy_case_part`. -/
def EntropyCaseStatement : Prop :=
    ∃ T0 : ℝ≥0, 0 < T0 ∧ ∀ T : ℝ≥0, 0 < T → T ≤ T0 → ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn → EntropyCasePart I T fIn

/-- The statement of `path_bound_part` (companion note). -/
def PathBoundStatement : Prop :=
    ∃ T0 : ℝ≥0, 0 < T0 ∧ ∀ T : ℝ≥0, 0 < T → T ≤ T0 → ∃ C : ℝ, 0 < C ∧ ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn →
      PathBoundPart I T C fIn

end parts

end VPFPChaos.Endgame
