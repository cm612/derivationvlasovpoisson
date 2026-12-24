module

public import VPFPChaos.Endgame.EntropyRange
public import VPFPChaos.Endgame.Statements
public import VPFPChaos.Endgame.IidBound
public import VPFPChaos.Setting.MainStatement
public import VPFPChaos.Setting.SecondaryStatements

/-! # Assembly of the frozen statements (section E9)

`VPFPMainStatement`, `RepulsiveIIDBoundClaim` and `OccupationClaim` from the parts, which are hypotheses in the form of the
`...Statement` propositions: for each `(I, α, M_α, Λ)` take the minimum of the `T_0` of the parts (every part holds for all
`T ≤ T_0`) and, for the parts with a constant, the maximum of the constants (the statements are monotone in `C`). -/

@[expose] public section

namespace VPFPChaos.Endgame

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set
open VPFPChaos
open scoped NNReal ENNReal

section parts
variable (I : Interaction) (α Mα Λ : ℝ)

/-- The statement of `limit_equation_part` (the `T_0 ≤ 1` of the proof is not needed). -/
def LimitEquationStatement : Prop :=
    ∃ T0 : ℝ≥0, 0 < T0 ∧ ∀ T : ℝ≥0, 0 < T → T ≤ T0 → ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn →
      LimitEquationPart I T fIn

/-- The statement of `forward_part`. -/
def ForwardStatement : Prop :=
    ∃ T0 : ℝ≥0, 0 < T0 ∧ ∀ T : ℝ≥0, 0 < T → T ≤ T0 → ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn →
      ForwardPart I T fIn

/-- The statement of `occupation_part`. -/
def OccupationStatement : Prop :=
    ∃ T0 : ℝ≥0, 0 < T0 ∧ ∀ T : ℝ≥0, 0 < T → T ≤ T0 → ∃ C : ℝ, 0 < C ∧ ∀ fIn : Phase → ℝ,
      IsInitialDensity I.geom α Mα Λ fIn → OccupationPart I T C fIn

end parts

/-! ## Monotonicity in the constant -/

/-- `PathBoundPart` is monotone in `C`. -/
theorem PathBoundPart.mono {I : Interaction} {T : ℝ≥0} {C C' : ℝ} {fIn : Phase → ℝ} (h : PathBoundPart I T C fIn)
    (hC : C ≤ C') : PathBoundPart I T C' fIn := by
  intro f E hsol W hW N hN k hk hk1
  exact (h f E hsol W hW N hN k hk hk1).trans
    (mul_le_mul_of_nonneg_right hC (add_nonneg (failureRate_nonneg I hN) (Real.sqrt_nonneg _)))

/-- `OccupationPart` is monotone in `C`. -/
theorem OccupationPart.mono {I : Interaction} {T : ℝ≥0} {C C' : ℝ} {fIn : Phase → ℝ} (h : OccupationPart I T C fIn)
    (hC : C ≤ C') : OccupationPart I T C' fIn := by
  intro W hW N hN
  obtain ⟨ζ, hm, hle, hprob, hocc⟩ := h W hW N hN
  refine ⟨ζ, hm, hle, hprob.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hC (failureRate_nonneg I hN))), fun i j hij => (hocc i j hij).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (Nat.cast_nonneg _) _)))⟩

/-! ## The three assemblies -/

section assembly
variable (I : Interaction) (α Mα Λ : ℝ)

/-- **The main theorem for given parameters**: the minimum of the `T_0` of the five parts, and the constant of the i.i.d. bound. -/
theorem main_statement_at (h1 : LimitEquationStatement I α Mα Λ) (h2 : IidBoundStatement I α Mα Λ)
    (h3 : EntropyCaseStatement I α Mα Λ) (h4 : EmpiricalStatement I α Mα Λ) (h5 : ForwardStatement I α Mα Λ) :
    ∃ (T : ℝ≥0) (C : ℝ), 0 < T ∧ 0 < C ∧ ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn →
      LimitEquationPart I T fIn ∧ IIDBoundPart I T C fIn ∧ EntropyCasePart I T fIn ∧
        EmpiricalPart I T fIn ∧ ForwardPart I T fIn := by
  obtain ⟨T1, hT1, hh1⟩ := h1
  obtain ⟨T2, hT2, hh2⟩ := h2
  obtain ⟨T3, hT3, hh3⟩ := h3
  obtain ⟨T4, hT4, hh4⟩ := h4
  obtain ⟨T5, hT5, hh5⟩ := h5
  set T : ℝ≥0 := min T1 (min T2 (min T3 (min T4 T5))) with hTdef
  have hTpos : 0 < T := lt_min hT1 (lt_min hT2 (lt_min hT3 (lt_min hT4 hT5)))
  have hT1' : T ≤ T1 := min_le_left _ _
  have hT2' : T ≤ T2 := (min_le_right _ _).trans (min_le_left _ _)
  have hT3' : T ≤ T3 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hT4' : T ≤ T4 := (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hT5' : T ≤ T5 := (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨C, hC, hall⟩ := hh2 T hTpos hT2'
  exact ⟨T, C, hTpos, hC, fun fIn hfIn => ⟨hh1 T hTpos hT1' fIn hfIn, (hall fIn hfIn).1, hh3 T hTpos hT3' fIn hfIn,
    hh4 T hTpos hT4' fIn hfIn, hh5 T hTpos hT5' fIn hfIn⟩⟩

/-- **`VPFPMainStatement`** from the five parts (for every interaction and every `α > 0`, `M_α`, `Λ`). -/
theorem main_statement_of (h1 : ∀ (I : Interaction) (α Mα Λ : ℝ), 0 < α → LimitEquationStatement I α Mα Λ)
    (h2 : ∀ (I : Interaction) (α Mα Λ : ℝ), 0 < α → IidBoundStatement I α Mα Λ)
    (h3 : ∀ (I : Interaction) (α Mα Λ : ℝ), 0 < α → EntropyCaseStatement I α Mα Λ)
    (h4 : ∀ (I : Interaction) (α Mα Λ : ℝ), 0 < α → EmpiricalStatement I α Mα Λ)
    (h5 : ∀ (I : Interaction) (α Mα Λ : ℝ), 0 < α → ForwardStatement I α Mα Λ) : VPFPMainStatement :=
  fun I α Mα Λ hα => main_statement_at I α Mα Λ (h1 I α Mα Λ hα) (h2 I α Mα Λ hα) (h3 I α Mα Λ hα)
    (h4 I α Mα Λ hα) (h5 I α Mα Λ hα)

/-- **`RepulsiveIIDBoundClaim`**: the second conjunct of the i.i.d. bound, with the same `T_0` and `C`. -/
theorem repulsive_claim_of (h2 : ∀ (I : Interaction) (α Mα Λ : ℝ), 0 < α → IidBoundStatement I α Mα Λ) :
    RepulsiveIIDBoundClaim := by
  intro I α Mα Λ hα hε
  obtain ⟨T0, hT0, hh⟩ := h2 I α Mα Λ hα
  obtain ⟨C, hC, hall⟩ := hh T0 hT0 le_rfl
  exact ⟨T0, C, hT0, hC, fun fIn hfIn => (hall fIn hfIn).2 hε⟩

/-- **`OccupationClaim` for given parameters**: the minimum of the three `T_0`, the maximum of the two constants. -/
theorem occupation_claim_at (h1 : PathBoundStatement I α Mα Λ) (h2 : OccupationStatement I α Mα Λ)
    (h3 : EntropyRangeStatement I α Mα Λ) :
    ∃ (T : ℝ≥0) (C : ℝ), 0 < T ∧ 0 < C ∧ ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn →
      PathBoundPart I T C fIn ∧ OccupationPart I T C fIn ∧ EntropyRangePart I T fIn := by
  obtain ⟨T1, hT1, hh1⟩ := h1
  obtain ⟨T2, hT2, hh2⟩ := h2
  obtain ⟨T3, hT3, hh3⟩ := h3
  set T : ℝ≥0 := min T1 (min T2 T3) with hTdef
  have hTpos : 0 < T := lt_min hT1 (lt_min hT2 hT3)
  have hT1' : T ≤ T1 := min_le_left _ _
  have hT2' : T ≤ T2 := (min_le_right _ _).trans (min_le_left _ _)
  have hT3' : T ≤ T3 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨C1, hC1, hall1⟩ := hh1 T hTpos hT1'
  obtain ⟨C2, hC2, hall2⟩ := hh2 T hTpos hT2'
  exact ⟨T, max C1 C2, hTpos, lt_max_of_lt_left hC1, fun fIn hfIn =>
    ⟨PathBoundPart.mono (hall1 fIn hfIn) (le_max_left _ _), OccupationPart.mono (hall2 fIn hfIn) (le_max_right _ _),
      hh3 T hTpos hT3' fIn hfIn⟩⟩

/-- **`OccupationClaim`** from `path_bound_part`, `occupation_part`, `entropy_range_part`. -/
theorem occupation_claim_of (h1 : ∀ (I : Interaction) (α Mα Λ : ℝ), 0 < α → PathBoundStatement I α Mα Λ)
    (h2 : ∀ (I : Interaction) (α Mα Λ : ℝ), 0 < α → OccupationStatement I α Mα Λ)
    (h3 : ∀ (I : Interaction) (α Mα Λ : ℝ), 0 < α → EntropyRangeStatement I α Mα Λ) : OccupationClaim :=
  fun I α Mα Λ hα => occupation_claim_at I α Mα Λ (h1 I α Mα Λ hα) (h2 I α Mα Λ hα) (h3 I α Mα Λ hα)

end assembly

end VPFPChaos.Endgame
