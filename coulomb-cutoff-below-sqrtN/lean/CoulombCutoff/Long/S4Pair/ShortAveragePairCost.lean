module

public import CoulombCutoff.Long.S4Pair.RowgShell

/-! # Charging the short remainder to nonnegative shell envelopes -/

@[expose] public section

namespace CoulombCutoff

/-- Sum anchored increments before taking the gradients of the full primitive.
This works for totalized gradients without assuming individual shell differentiability. -/
theorem shortAvg_pairCost_le_shells {ι : Type*} (F : Finset ι) {x v : Pos}
    {B : ℝ} {e : Pos} {ρ : ℝ} (hρ : 0 < ρ) (hB : 0 ≤ B)
    (P : Pos → Pos → ℝ) (Pₖ : ι → Pos → Pos → ℝ)
    (b : ℝ) (bₖ Aₖ Xₖ Vₖ : ι → ℝ)
    (hP : ∀ x' v', P x' v' = ∑ k ∈ F, Pₖ k x' v')
    (hb : b = ∑ k ∈ F, bₖ k)
    (hAb : ∀ k ∈ F, |bₖ k| ≤ Aₖ k)
    (hX : ∀ k ∈ F, 0 ≤ Xₖ k) (hV : ∀ k ∈ F, 0 ≤ Vₖ k)
    (hx : ∀ k ∈ F, ∀ x', ‖x'-x‖ < ρ →
      |Pₖ k x' v - Pₖ k x v| ≤ Xₖ k * ‖x'-x‖)
    (hv : ∀ k ∈ F, ∀ v', ‖v'-v‖ < ρ →
      |Pₖ k x v' - Pₖ k x v| ≤ Vₖ k * ‖v'-v‖) :
    |b| + ‖gradient (fun x' => P x' v) x‖ * B +
      ‖gradient (P x) v‖ * ‖e‖ ≤
      ∑ k ∈ F, (Aₖ k + Xₖ k * B + Vₖ k * ‖e‖) := by
  have hbs : |b| ≤ ∑ k ∈ F, Aₖ k := by
    rw [hb]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hAb)
  have hxs : ‖gradient (fun x' => P x' v) x‖ ≤ ∑ k ∈ F, Xₖ k := by
    refine norm_gradient_le_of_lip (Finset.sum_nonneg hX) ?_
    filter_upwards [Metric.ball_mem_nhds x hρ] with x' hxx
    rw [Metric.mem_ball, dist_eq_norm] at hxx
    rw [Real.norm_eq_abs, hP x' v, hP x v, ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k hk => hx k hk x' hxx)
  have hvs : ‖gradient (P x) v‖ ≤ ∑ k ∈ F, Vₖ k := by
    refine norm_gradient_le_of_lip (Finset.sum_nonneg hV) ?_
    filter_upwards [Metric.ball_mem_nhds v hρ] with v' hvv
    rw [Metric.mem_ball, dist_eq_norm] at hvv
    rw [Real.norm_eq_abs, hP x v', hP x v, ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k hk => hv k hk v' hvv)
  calc
    _ ≤ (∑ k ∈ F, Aₖ k) + (∑ k ∈ F, Xₖ k) * B + (∑ k ∈ F, Vₖ k) * ‖e‖ :=
      add_le_add (add_le_add hbs (mul_le_mul_of_nonneg_right hxs hB))
        (mul_le_mul_of_nonneg_right hvs (norm_nonneg _))
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_mul]

/-- At each time, only directed pairs with an omitted endpoint are charged.
The sum-of-shells majorant can then be split by shell size and speed. -/
theorem shortAvg_Rlong_le_shells {N : ℕ} (e : PairEnv) (Cb t : ℝ)
    (Z : Config N) (ev : Fin N → Pos) (G : Finset (Fin N)) {ι : Type*} (F : Finset ι)
    (a x v : ι → Fin N → Fin N → ℝ) (l : ℝ) (hl : l = mLong e.β e.κ N)
    (P : ι → Phase → Phase → ℝ) (B : ι → Phase → Phase → ℝ)
    (hBi : ∀ i, 0 ≤ e.Bi Cb N t Z i) {ρ : ℝ} (hρ : 0 < ρ)
    (hp : ∀ z z', e.primP N l t z z' = ∑ k ∈ F, P k z z')
    (hb : ∀ z z', e.primB N l t z z' = ∑ k ∈ F, B k z z')
    (hA : ∀ i j k, k ∈ F → |B k (Z i) (Z j)| ≤ a k i j)
    (hX : ∀ i j k, k ∈ F → 0 ≤ x k i j) (hV : ∀ i j k, k ∈ F → 0 ≤ v k i j)
    (hx : ∀ i j k, k ∈ F → ∀ y, ‖y - (Z i).1‖ < ρ →
      |P k (y,(Z i).2) (Z j) - P k (Z i) (Z j)| ≤ x k i j * ‖y-(Z i).1‖)
    (hv : ∀ i j k, k ∈ F → ∀ w, ‖w - (Z i).2‖ < ρ →
      |P k ((Z i).1,w) (Z j) - P k (Z i) (Z j)| ≤ v k i j * ‖w-(Z i).2‖) :
    e.Rlong Cb N t Z ev G ≤ ∑ i, ∑ j ∈ Finset.univ.erase i,
      if i ∈ G ∧ j ∈ G then 0 else
        ∑ k ∈ F, (a k i j + x k i j * e.Bi Cb N t Z i + v k i j * ‖ev i‖) := by
  classical
  subst l
  unfold PairEnv.Rlong
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split_ifs
  · exact le_rfl
  · exact shortAvg_pairCost_le_shells F (x := (Z i).1) (v := (Z i).2) (e := ev i) hρ (hBi i)
      (fun x v => e.primP N (mLong e.β e.κ N) t (x,v) (Z j))
      (fun k x v => P k (x,v) (Z j))
      (e.primB N (mLong e.β e.κ N) t (Z i) (Z j))
      (fun k => B k (Z i) (Z j)) (fun k => a k i j) (fun k => x k i j) (fun k => v k i j)
      (fun _ _ => hp _ _) (hb _ _) (hA i j) (hX i j) (hV i j)
      (hx i j) (hv i j)

end CoulombCutoff
