module

public import RieszChaos.ProofsB.CutBIII.BadMain

/-!
# Exact `StarBound` form of the bad-part estimate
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

lemma cut_badPart_nonneg (α T : ℝ) (g : ℝ → Phase → ℝ)
    (F : ℕ → ℝ → Phase → ℝ) (a : ℕ → ℝ → Phase → Pos) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T g)
    (n : ℕ) (s : ℝ) (N : ℕ) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hN : 1 ≤ N) :
    0 ≤ cut_badPart α T g F a χ row flow n s N := by
  unfold cut_badPart
  refine mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg N)) ?_
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  have hH0 : 0 ≤ signH row N := (signH_pos'' row hN).le
  refine intervalIntegral.integral_nonneg hH0 fun u hu => ?_
  refine integral_nonneg fun Z => ?_
  have hcut := oneMinus_cut_mem_Icc (χ := χ) hχ row hN hu.1 i j Z
  have hg0 : 0 ≤ 1 - goodIndRow α T g χ row flow s N Z := by
    have hg := goodIndRow_mem_Icc (α := α) (T := T) (f := g) (χ := χ)
      (row := row) (flow := flow) (s := s) (N := N) Z
    linarith [hg.2]
  exact mul_nonneg hg0 (mul_nonneg hcut.1 (abs_nonneg _))

lemma cut_transcostBound_nonneg (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) : 0 ≤ transcostBound row N := by
  unfold transcostBound
  have hR0 : 0 ≤ signRstar row N := (lengthScale_pos (row.Rstar : ℝ) hN).le
  have hH0 : 0 ≤ signH row N := (signH_pos'' row hN).le
  have hm0 : 0 ≤ signm row N := (signm_pos row hN).le
  have hB0 : 0 ≤ signB row N := (signB_pos' row hN).le
  have hBp0 : 0 ≤ signBPrime row N := (signBPrime_pos' row hN).le
  have hd0 : 0 ≤ (row.d : ℝ) := row_d_nonneg hrow
  have h1 : 0 ≤ signH row N ^ (row.d : ℝ) := Real.rpow_nonneg hH0 _
  have h2 : 0 ≤ (N : ℝ) * signm row N ^ 2 *
      signB row N ^ (1 + (row.d : ℝ)) := by positivity
  have h3 : 0 ≤ signH row N ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) := by positivity
  have h4 : 0 ≤ signH row N ^ 4 * signB row N ^ (1 + (row.d : ℝ)) := by positivity
  have h5 : 0 ≤ (N : ℝ)⁻¹ := by positivity
  have hbr : 0 ≤ signH row N ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) +
      signH row N ^ 4 * signB row N ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹ := by linarith
  have h6 : 0 ≤ (N : ℝ) * signH row N ^ 2 * (signH row N ^ 2 *
      signBPrime row N ^ (1 + (row.d : ℝ)) +
      signH row N ^ 4 * signB row N ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by positivity
  exact mul_nonneg (Real.rpow_nonneg hR0 _) (by linarith)

/-- Exact `StarBound` corollary in the shape of the frozen bad-part target. -/
theorem cut_transcostBadPart_starBound
    (D : CutTrial) (n : ℕ)
    (hbase : BaseProfile D.α D.T D.g)
    (hSym : CutSymbolGrowth D.T D.a)
    (hTs : CutTsDerivativeBound D.α D.T D.g D.χ D.row D.flow n)
    (hDecay : CutLawDecay D.T D.F)
    (hBadProb : ∀ r : ℝ, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
      (productLaw (D.F N) s N).real
        {Z : Config N | ¬ PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N Z} ≤
        (N : ℝ) ^ (-r))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) D.T) :
    StarBound (fun N : ℕ => cut_transcostBadPart D n N s)
      (fun N : ℕ => transcostBound D.row N) := by
  intro η hη
  obtain ⟨C, hC0, hN⟩ :=
    cut_transcostBadPart_starBound_of_badProb D n hbase hSym hTs hDecay hBadProb η hη
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hN, eventually_ge_atTop (1 : ℕ)] with N hN hN1
  have hA0 := cut_badPart_nonneg D.α D.T D.g D.F D.a D.χ D.row D.flow n s N D.hχ D.hrow hN1
  have hA0' : 0 ≤ cut_transcostBadPart D n N s := by
    rw [cut_transcostBadPart_eq]
    exact hA0
  have hB0 := cut_transcostBound_nonneg D.row D.hrow hN1
  rw [Real.norm_eq_abs, abs_of_nonneg hA0', Real.norm_eq_abs, abs_of_nonneg hB0]
  exact hN s hs

end RieszChaos.ProofsB.CutBIII
