module

public import RieszChaos.ProofsB.Cut.CutMicroRows
public import RieszChaos.ProofsB.S11.OneRow.OneRowGood
public import RieszChaos.ProofsB.S11Defs
public import RieszChaos.ProofsB.S11.GoodComplement.Crude7

/-!
# General-D transport-cost inputs for the crude-majorant job (m4)

Definitions used by the general-D crude deterministic majorant and the
bad-part moment package for `cut_LT`.  The symbol `a`, the law `F`, the
profile `g` and its clamped flow are kept separate.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.CutBIII

open RieszChaos
open RieszChaos.ProofsB.S11

/-- Polynomial-in-`z`, polynomial-in-`N` bound on a family of symbols
`a N : t ↦ a N t`.  It covers both a bounded Lipschitz score symbol (`exp = 0`)
and a symbol with uniform polynomial jet bounds (`UniformPolynomialSymbolBounds`).
-/
structure CutSymbolGrowth (T : ℝ) (a : ℕ → ℝ → Phase → Pos) where
  exp : ℕ
  differentiable : ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T,
    Differentiable ℝ (a N t)
  bound : ∃ C K : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖a N t z‖ ≤ C * (N : ℝ) ^ K * japaneseBracket z ^ exp ∧
      ‖fderiv ℝ (a N t) z‖ ≤ C * (N : ℝ) ^ K * japaneseBracket z ^ exp

/-- Uniform weighted decay (all polynomial orders) and probability-law data
for a family of densities `F N s` on phase space, uniform in `N` and
`s ∈ [0,T]`. -/
structure CutLawDecay (T : ℝ) (F : ℕ → ℝ → Phase → ℝ) : Prop where
  measurable : ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Set.Icc (0 : ℝ) T, Measurable (F N s)
  probability : ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Set.Icc (0 : ℝ) T,
    IsProbabilityMeasure (vlasovMeasure (F N) s)
  decay : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
    ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ z : Phase,
      japaneseBracket z ^ k * ‖F N s z‖ ≤ C

/-- The polynomial weight multiplying the crude majorant when the symbol
has polynomial growth of degree `exp` in the phase variable. -/
noncomputable def cutCrudeWeight (exp : ℕ) {N : ℕ} (Z : Config N) : ℝ :=
  1 + ∑ l : Fin N, japaneseBracket (Z l) ^ exp

lemma cutCrudeWeight_nonneg (exp : ℕ) {N : ℕ} (Z : Config N) :
    0 ≤ cutCrudeWeight exp Z := by
  unfold cutCrudeWeight
  have h : 0 ≤ ∑ l : Fin N, japaneseBracket (Z l) ^ exp :=
    Finset.sum_nonneg fun l _ => pow_nonneg (by linarith [RieszChaos.Proofs.pr_jb_one_le (Z l)]) _
  linarith

lemma one_le_cutCrudeWeight (exp : ℕ) {N : ℕ} (Z : Config N) :
    1 ≤ cutCrudeWeight exp Z := by
  unfold cutCrudeWeight
  have h : 0 ≤ ∑ l : Fin N, japaneseBracket (Z l) ^ exp :=
    Finset.sum_nonneg fun l _ => pow_nonneg (by linarith [RieszChaos.Proofs.pr_jb_one_le (Z l)]) _
  linarith

lemma measurable_cutCrudeWeight (exp : ℕ) {N : ℕ} :
    Measurable (fun Z : Config N => cutCrudeWeight exp Z) := by
  unfold cutCrudeWeight
  have hjb : ∀ l : Fin N, Measurable (fun Z : Config N => japaneseBracket (Z l)) := by
    intro l
    have hcont : Continuous (fun z : Phase => japaneseBracket z) := by
      unfold japaneseBracket phaseNormSq
      fun_prop
    exact hcont.measurable.comp (measurable_pi_apply l)
  refine measurable_const.add (Finset.measurable_sum _ fun l _ => ?_)
  exact (hjb l).pow_const exp

/-- Explicit analytic input (m2/m3/m5): a uniform polynomial bound on the
base-time derivative term `derivWithin` of the tested paths, in terms of the
configuration majorant `crudeH`.  This is the only new flow-analytic estimate
needed by the general-D deterministic crude bound beyond the closed S5
coordinate-Lipschitz estimates. -/
def CutTsDerivativeBound (α T : ℝ) (g : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T g) (n : ℕ) : Prop :=
  ∃ C K : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ (i j : Fin N), i ≠ j → ∀ (start : Fin N) (t : ℕ),
        ∀ r ∈ Set.Icc (0 : ℝ) (signH row N), ∀ Z : Config N,
          ‖derivWithin (fun σ : ℝ => testedPath α χ row flow.Φ n σ N i j start t r Z)
              (profileTimeInterval T) s‖ ≤
            C * (N : ℝ) ^ K * (1 + crudeH α Z)

/-- The bad part of the general-D `eq:transcost` integrand, split along the
one-row good event `PredictionGoodRow 1` of the profile `g`. -/
noncomputable def cut_transcostBadPart (D : CutTrial) (n N : ℕ) (s : ℝ) : ℝ :=
  (1 / (N : ℝ)) *
    ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
      ∫ u in (0 : ℝ)..(signH D.row N),
        ∫ Z : Config N,
          (1 - goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z) *
            ((1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
              |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|)
          ∂(productLaw (D.F N) s N)

/-- The good part of the general-D `eq:transcost` integrand. -/
noncomputable def cut_transcostGoodPart (D : CutTrial) (n N : ℕ) (s : ℝ) : ℝ :=
  (1 / (N : ℝ)) *
    ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
      ∫ u in (0 : ℝ)..(signH D.row N),
        ∫ Z : Config N,
          goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z *
            ((1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
              |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|)
          ∂(productLaw (D.F N) s N)

end RieszChaos.ProofsB.CutBIII
