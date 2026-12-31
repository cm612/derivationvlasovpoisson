module

public import RieszChaos.ProofsB.CutBIII.TrialBadMain
public import RieszChaos.ProofsB.CutBIII.TrialCrudeMain
public import RieszChaos.ProofsB.CutBIII.SymbolGrowth
public import RieszChaos.ProofsB.CutBIII.Mix
public import RieszChaos.ProofsB.CutBIII.PB.Measurability
public import RieszChaos.ProofsB.CutBIII.TailBound

/-!
# The m4 bad-part and m5 tail bounds for an arbitrary `CutTrial`

`m4_bad_bound_of_cutTrial` is conditional exactly on the named B-I
hypothesis `mix_good_row` (recorded here as `MixGoodRow`); the m5 tail bound
`m5_tail_bound_of_cutTrial` in `TailBound.lean` is unconditional in `D` and
`K`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.CutBIII

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11
open RieszChaos.ProofsB.CutAssembly

/-- The named B-I hypothesis `mix_good_row` for a trial `D`: for every
`A > 0`, eventually in `N`, the one-row bad event has probability at most
`N^{-A}` uniformly in `s ∈ [0,T]`. -/
def MixGoodRow (D : CutTrial) : Prop :=
  ∀ A : ℝ, 0 < A → ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
    (productLaw (D.F N) s N).real
      {Z : Config N | ¬ PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N Z} ≤
      (N : ℝ) ^ (-A)

lemma badProb_of_mixGoodRow (D : CutTrial) (hmix : MixGoodRow D) :
    ∀ r : ℝ, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
      (productLaw (D.F N) s N).real
        {Z : Config N | ¬ PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N Z} ≤
        (N : ℝ) ^ (-r) := by
  intro r
  let A : ℝ := max r 1
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [hmix A hApos, eventually_ge_atTop (1 : ℕ)] with N hN hN1
  intro s hs
  have hle := hN s hs
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hAr : r ≤ A := le_max_left _ _
  have hexp : (N : ℝ) ^ (-A) ≤ (N : ℝ) ^ (-r) :=
    Real.rpow_le_rpow_of_exponent_le hNge1 (neg_le_neg hAr)
  exact hle.trans hexp

lemma cutBadPart_eq_cut_badPart (D : CutTrial) (n : ℕ) (s : ℝ) (N : ℕ) :
    CutAssembly.cutBadPart D n s N =
      cut_badPart D.α D.T D.g D.F D.a D.χ D.row D.flow n s N := by
  rw [← cut_transcostBadPart_eq D n N s]
  rfl

theorem cut_badPart_starBound_of_badProb_trial (D : CutTrial) (n : ℕ)
    (hBadProb : ∀ r : ℝ, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
      (productLaw (D.F N) s N).real
        {Z : Config N | ¬ PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N Z} ≤
        (N : ℝ) ^ (-r)) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) D.T,
        cut_badPart D.α D.T D.g D.F D.a D.χ D.row D.flow n s N ≤
          C * (N : ℝ) ^ η * transcostBound D.row N := by
  have hSym : CutSymbolGrowth D.T D.a := cutSymbolGrowth_of_cutTrial D
  have hDecay : CutLawDecay D.T D.F := cutLawDecay_of_cutTrial D
  have hgood := PB.m1_good_meas_of_trial D
  have hCrude := cut_LT_crude_poly_uniform_trial D n hSym
  exact cut_badPart_starBound_of_crude_trial (n := n) (flow := D.flow)
    hgood D.hχ D.hα D.hrow D.hd hSym.exp hCrude hDecay hBadProb

/-- **m4 bad-part bound** for an arbitrary `CutTrial`, conditional exactly on
the named B-I hypothesis `mix_good_row`. -/
theorem m4_bad_bound_of_cutTrial (D : CutTrial) (K : ℕ → ℝ) (hmix : MixGoodRow D) :
    ∀ᶠ n : ℕ in atTop, ∀ η : ℝ, 0 < η →
      ∃ c : ℝ, 0 ≤ c ∧ ∃ k : ℕ,
        ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
          CutAssembly.cutBadPart D n s N ≤
            c * (K N + 1) ^ k * (N : ℝ) ^ η * transcostBound D.row N := by
  refine Filter.Eventually.of_forall fun n => ?_
  intro η hη
  obtain ⟨C, hC0, hN⟩ :=
    cut_badPart_starBound_of_badProb_trial D n
      (badProb_of_mixGoodRow D hmix) η hη
  refine ⟨C, hC0, 0, ?_⟩
  filter_upwards [hN] with N hN
  intro s hs
  have h := hN s hs
  rw [cutBadPart_eq_cut_badPart]
  simpa [pow_zero, one_mul] using h

end RieszChaos.ProofsB.CutBIII
