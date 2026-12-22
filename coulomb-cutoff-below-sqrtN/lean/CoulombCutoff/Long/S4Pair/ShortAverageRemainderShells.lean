module

public import CoulombCutoff.Long.S4Pair.ShortAverageGoodCharge
public import CoulombCutoff.Long.S4Pair.ActivePairGAux

/-! Split the actual stopped remainder into centred shell costs without
asserting additivity of totalized derivatives at nondifferentiable points. -/

@[expose] public section

namespace CoulombCutoff

open Filter
open scoped Topology

/-- Sum the anchored increments first, then bound the totalized derivative.
No per-shell differentiability hypothesis is needed. -/
theorem shortAvg_norm_gradient_shell_sum {ι : Type*} (I : Finset ι)
    (P : Pos → ℝ) (Pₖ : ι → Pos → ℝ) (x : Pos) (A : ι → ℝ)
    (hP : ∀ y, P y = ∑ k ∈ I, Pₖ k y) (hA : ∀ k ∈ I, 0 ≤ A k)
    (h : ∀ k ∈ I, ∀ᶠ y in 𝓝 x, ‖Pₖ k y - Pₖ k x‖ ≤ A k * ‖y - x‖) :
    ‖gradient P x‖ ≤ ∑ k ∈ I, A k := by
  apply norm_gradient_le_of_lip (Finset.sum_nonneg hA)
  filter_upwards [(Filter.eventually_all_finset I).mpr h] with y hy
  rw [hP y, hP x, ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum hy)

/-- For the exact score remainder, every shell majorant contributes the
undifferentiated primitive plus the position and velocity increments
weighted by the actual acceleration factors. -/
theorem shortAvg_Rlong_le_shell_sum (e : PairEnv) {N : ℕ} {Cb t : ℝ} (hCb : 0 ≤ Cb)
    (Z : Config N) (ev : Fin N → Pos) (G : Finset (Fin N))
    (BX BV BB : ℕ → Fin N → Fin N → ℝ)
    (hlin : ∀ z z' : Phase,
      e.primP N (mLong e.β e.κ N) t z z' =
        ∑ k ∈ Finset.range (shellCountLong e.β e.κ N + 1),
          e.ctx.primPQ (e.shellKernelLong N k) N (mLong e.β e.κ N) t z z' ∧
      e.primB N (mLong e.β e.κ N) t z z' =
        ∑ k ∈ Finset.range (shellCountLong e.β e.κ N + 1),
          e.ctx.primBQ (e.shellKernelLong N k) N (mLong e.β e.κ N) t z z')
    (hcap : ∀ k ∈ Finset.range (shellCountLong e.β e.κ N + 1), ∀ i j : Fin N, i ≠ j →
      let P := fun z : Phase => e.ctx.primPQ (e.shellKernelLong N k) N (mLong e.β e.κ N) t z (Z j)
      0 ≤ BX k i j ∧ 0 ≤ BV k i j ∧
      |e.ctx.primBQ (e.shellKernelLong N k) N (mLong e.β e.κ N) t (Z i) (Z j)| ≤ BB k i j ∧
      (∀ᶠ x in 𝓝 (Z i).1, ‖P (x, (Z i).2) - P (Z i)‖ ≤ BX k i j * ‖x - (Z i).1‖) ∧
      (∀ᶠ v in 𝓝 (Z i).2, ‖P ((Z i).1, v) - P (Z i)‖ ≤ BV k i j * ‖v - (Z i).2‖)) :
    e.Rlong Cb N t Z ev G ≤ ∑ i, ∑ j ∈ Finset.univ.erase i,
      if i ∈ G ∧ j ∈ G then 0 else ∑ k ∈ Finset.range (shellCountLong e.β e.κ N + 1),
        (BB k i j + BX k i j * e.Bi Cb N t Z i + BV k i j * ‖ev i‖) := by
  classical
  let I := Finset.range (shellCountLong e.β e.κ N + 1)
  let l := mLong e.β e.κ N
  unfold PairEnv.Rlong
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
  have hij : i ≠ j := (Finset.mem_erase.1 hj).1.symm
  by_cases hG : i ∈ G ∧ j ∈ G
  · simp [hG]
  simp only [if_neg hG]
  have hb : |e.primB N l t (Z i) (Z j)| ≤ ∑ k ∈ I, BB k i j := by
    rw [(hlin (Z i) (Z j)).2, ← Real.norm_eq_abs]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => by
      simpa only [Real.norm_eq_abs] using (hcap k hk i j hij).2.2.1)
  have hx : ‖e.hP N l t (Z i) (Z j)‖ ≤ ∑ k ∈ I, BX k i j := by
    unfold PairEnv.hP gradX
    exact shortAvg_norm_gradient_shell_sum I _ _ _ _ (fun x => (hlin (x, (Z i).2) (Z j)).1)
      (fun k hk => (hcap k hk i j hij).1) (fun k hk => (hcap k hk i j hij).2.2.2.1)
  have hv : ‖e.gP N l t (Z i) (Z j)‖ ≤ ∑ k ∈ I, BV k i j := by
    unfold PairEnv.gP gradV
    exact shortAvg_norm_gradient_shell_sum I _ _ _ _ (fun v => (hlin ((Z i).1, v) (Z j)).1)
      (fun k hk => (hcap k hk i j hij).2.1) (fun k hk => (hcap k hk i j hij).2.2.2.2)
  have hBio : 0 ≤ e.Bi Cb N t Z i := by
    have hε : 0 ≤ cutoffScale e.β N := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hm : 0 ≤ mLong e.β e.κ N := Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _
    unfold PairEnv.Bi AvgCtx.bRow
    refine Finset.sum_nonneg fun k _ => ?_
    unfold AvgCtx.bPair
    refine mul_nonneg (div_nonneg hCb (Nat.cast_nonneg _)) ?_
    refine intervalIntegral.integral_nonneg hm fun s _ => ?_
    split_ifs
    · exact Real.rpow_nonneg (add_nonneg hε (norm_nonneg _)) _
    · exact le_refl _
  calc
    _ ≤ (∑ k ∈ I, BB k i j) + (∑ k ∈ I, BX k i j) * e.Bi Cb N t Z i +
        (∑ k ∈ I, BV k i j) * ‖ev i‖ :=
      add_le_add (add_le_add hb (mul_le_mul_of_nonneg_right hx hBio))
        (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
    _ = _ := by simp only [I, Finset.sum_add_distrib, Finset.sum_mul]

end CoulombCutoff
