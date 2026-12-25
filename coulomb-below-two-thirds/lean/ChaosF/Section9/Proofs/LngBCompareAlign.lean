module

public import ChaosF.Section9.Proofs.LngBCompareBlocks
public import ChaosF.Section9.Proofs.LngAReadyLen
public import ChaosF.Section9.Proofs.OmiInnerPair
public import ChaosF.Gen.EnvVel

/-! # The old score work in long-block time coordinates -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block)
open S9 Set MeasureTheory

lemma lngB_compare_cont {N : ℕ} (hN : 2 ≤ N) {pad Cf cf : ℝ} {E : Env}
    (hE : E.Good pad Cf cf) {Z : ℝ → Config N} (hz : E.Solution Z)
    (A : Finset (Fin N)) :
    ContinuousOn (fun u => charge N * pairSum A (pairS E.s (E.K N) u) (Z u)) (Icc 0 E.T) := by
  refine continuousOn_const.mul ?_
  unfold pairSum
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j hj => ?_
  exact omi_inner_cont hN E hE Z hz i j (Finset.mem_filter.mp hj).2.ne

theorem lngB_compare_align {N : ℕ} (hN : 2 ≤ N) {pad Cf cf : ℝ} {r : RunConst}
    {E : Env} {R : Run N} {Z : ℝ → Config N} {te : ℝ} {g : ℕ} {D : Block N}
    (ho : Over pad Cf cf r E R Z te g D) :
    (∑ l ∈ (Finset.range (nSteps (blockLen E.T N) te)).filter (fun l => l / longN E.T N = g),
      R.scoreWork E Z te l) =
      ∫ u in (0 : ℝ)..D.tf, charge N *
        pairSum (oldU R E Z te D u) (pairS E.s (E.K N) (D.t₀ + u)) (D.γ u) := by
  have hd := (lngA_ready_len ho.good.data.T_pos hN).1
  have hm : 0 < longN E.T N :=
    Nat.one_le_ceil_iff.mpr (div_pos (powScale_pos _ (by omega)) hd)
  let f := fun (l : ℕ) (u : ℝ) =>
    charge N * pairSum (R.U E Z te l) (pairS E.s (E.K N) u) (Z u)
  have hf : ∀ l, ContinuousOn (f l) (Icc 0 te) := fun l =>
    (lngB_compare_cont hN ho.good ho.sol (R.U E Z te l)).mono (Icc_subset_Icc le_rfl ho.te_mem.2)
  simp only [ChaosF.Run.scoreWork_eq_vel]
  have ha := lngB_compare_blocks _ _ _ g hd hm ho.te_mem.1 ho.idx f hf
  refine ha.trans ?_
  let a := startOf (longLen E.T N) g
  let b := endOf (longLen E.T N) te g
  rw [ho.eq]
  change (∫ u in a..b, f ⌊u / blockLen E.T N⌋₊ u) =
    ∫ u in (0 : ℝ)..(b - a), f ⌊(a + u) / blockLen E.T N⌋₊ (a + u)
  have h := intervalIntegral.integral_comp_add_left
    (a := (0 : ℝ)) (b := b - a) (fun u => f ⌊u / blockLen E.T N⌋₊ u) a
  rw [add_zero, show a + (b - a) = b by ring] at h
  exact h.symm

end ChaosF.Proofs
