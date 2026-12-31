module

public import RieszChaos.ProofsB.CutM1.DerivTs
public import RieszChaos.ProofsB.CutM1.ProfileCore
public import RieszChaos.ProofsB.CutM1.SymbolGrowth

/-!
# Base-time derivative bound for the tested paths of an arbitrary trial
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.CutM1

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11

/-- Uniform polynomial-in-`N` (here with constants depending only on fixed
`n,N` and the trial scales) bound on the base-time derivative of the tested
paths. -/
theorem m1_derivWithin_testedPath_bound_trial
    (D : CutTrial) (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (hN2 : 2 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (i j : Fin N), i ≠ j → ∀ (start : Fin N) (u : ℝ),
        u ∈ Set.Icc (0 : ℝ) (signH D.row N) → ∀ Z : Config N,
          ∀ s ∈ Set.Icc (0 : ℝ) D.T,
            ‖derivWithin
              (fun σ => testedPath D.α D.χ D.row D.flow.Φ n σ N i j start n u Z)
              (profileTimeInterval D.T) s‖ ≤
              C * (1 + ∑ l : Fin N, ‖velocity (Z l)‖) := by
  obtain ⟨hT, hfield, ⟨CE, hCE0, hCEbound⟩, ⟨M, hM0, hM⟩⟩ :=
    profileCore_of_trial D
  let H : ℝ := signH D.row N
  let Lq : ℝ := qLipConst D.α D.row D.χ D.hχ N
  let K0 : ℝ := (1 + M) * (1 + CE)
  let Cstep : ℝ := 2 * Lq * H
  let C : ℝ := KTsSeq K0 Cstep (KBgSeq K0 Cstep n) n
  have hHpos : 0 < H := signH_pos'' D.row hN
  have hHle : H ≤ 1 := signH_le_one'' D.row D.hrow hN
  have hHlt : H < 1 := signH_lt_one_of_two_le D.row D.hrow hN2
  have hLq0 : 0 ≤ Lq := (predictionQ_lipschitz_lval_const D.hα D.hχ D.hrow hN).1
  have hK00 : 0 ≤ K0 := by dsimp [K0]; positivity
  have hCstep0 : 0 ≤ Cstep := by dsimp [Cstep]; positivity
  have hBgn0 : 0 ≤ KBgSeq K0 Cstep n := KBgSeq_nonneg hK00 hCstep0 n
  have hC0 : 0 ≤ C := KTsSeq_nonneg hK00 hCstep0 hBgn0 n
  refine ⟨C, hC0, fun i j _ start u hu Z s hs => ?_⟩
  have hsGap : s ∈ m1Gap D.T H := by
    refine ⟨hs.1, ?_⟩
    have hhalf : (1 - H) / 2 ≥ 0 := by linarith
    dsimp [H]; linarith [hs.2]
  have hts := m1_deriv_bounds_tested_S (α := D.α) (T := D.T) (f := D.g)
    (Φ := D.flow.Φ) D.hT D.flow.characteristic D.hα D.hχ D.hrow hN hN2 n i j Z
    hCE0 hCEbound hM0 hM hfield
  -- specialize the lets of the theorem
  have hts' := hts start n u hu s hsGap
  have hsP : s ∈ profileTimeInterval D.T :=
    m1Gap_subset_profile hHpos.le hHle hsGap
  have huniqP : UniqueDiffWithinAt ℝ (profileTimeInterval D.T) s := by
    have hpos : (0 : ℝ) < D.T + 1 := by linarith
    exact (uniqueDiffOn_Icc (a := (0 : ℝ)) (b := D.T + 1) hpos) s
      ⟨hs.1, by linarith [hs.2]⟩
  have hmem : m1Gap D.T H ∈ 𝓝[profileTimeInterval D.T] s :=
    m1Gap_mem_nhdsWithin D.hT hHpos.le hHlt hs
  have hderP := hts'.1.mono_of_mem_nhdsWithin hmem
  have hderiv_eq : derivWithin
      (fun σ => testedPath D.α D.χ D.row D.flow.Φ n σ N i j start n u Z)
      (profileTimeInterval D.T) s =
      derivWithin
        (fun σ => testedPath D.α D.χ D.row D.flow.Φ n σ N i j start n u Z)
        (m1Gap D.T H) s := by
    rw [hderP.derivWithin huniqP]
  rw [hderiv_eq]
  simpa [C, KTsSeq, KBgSeq] using hts'.2

end RieszChaos.ProofsB.CutM1
