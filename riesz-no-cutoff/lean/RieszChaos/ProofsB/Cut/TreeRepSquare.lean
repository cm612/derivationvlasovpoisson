module

public import RieszChaos.ProofsB.Cut.TreeShellMeas

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory

/-- A shell duration bound reduces the square of an actual impulse
to one offset on each shell. -/
theorem cut_tree_rep_square (D : CutTrial) (n N : ℕ) (s : ℝ)
    (hN : 1 ≤ N) (hs : s ∈ Icc 0 D.T)
    (i j : Fin N) (hij : i ≠ j) (Z : Config N) (A : ℝ) :
    let I := Finset.range (Nat.log 2 N + 2)
    let r := fun k : ℕ => signRstar D.row N / (2:ℝ)^k
    let h := signH D.row N
    (∀ k ∈ I, (∫ u in (0:ℝ)..h, cut_tree_shell_raw D n N s i j (r k) u Z) ≤
      A * (r k)^(-1+(D.row.d:ℝ))) →
    (∫ u in (0:ℝ)..h, |cut_raw D n N s i j u Z|)^2 ≤
      (I.card:ℝ) * ∑ k ∈ I, A * (r k)^(-1+(D.row.d:ℝ)) *
        (∫ u in (0:ℝ)..h, cut_tree_shell_raw D n N s i j (r k) u Z) := by
  intro I r h hcap
  let Y := fun u => ‖cut_tree_position D n N s i j u Z‖
  let F := fun u => |cut_raw D n N s i j u Z|
  let K := fun k => ∫ u in (0:ℝ)..h, cut_tree_shell_raw D n N s i j (r k) u Z
  have hh := (signH_pos D.row hN).le
  have hc := (cut_triple_raw_continuousOn D n N hN s hs i j hij Z
    (cut_triple_symbol_continuous D N hN)).abs
  have hF : IntervalIntegrable F volume 0 h := ContinuousOn.intervalIntegrable (by
    rw [uIcc_of_le hh]; exact hc)
  have hY : Measurable Y := by
    have hp (a : Fin N) : Measurable (fun u => predictedPath D.α D.χ D.row D.flow.Φ n s N i j a u Z) :=
      (cut_meas_predictedPath (α := D.α) D.hχ D.row D.flow.measurable n N i j a).comp
        (measurable_id.prodMk (measurable_const (a := (s,Z))))
    exact ((measurable_fst.comp (hp i)).sub (measurable_fst.comp (hp j))).norm
  have hK (k : ℕ) : IntervalIntegrable
      (cut_tree_shell_raw D n N s i j (r k) · Z) volume 0 h := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh]
    let S := {u | r k ≤ Y u ∧ Y u ≤ 2*r k}
    have hS : MeasurableSet S := (measurableSet_le measurable_const hY).inter
      (measurableSet_le hY measurable_const)
    have heq : (fun u => cut_tree_shell_raw D n N s i j (r k) u Z) = S.indicator F := by
      funext u
      by_cases H : u ∈ S
      · exact (ite_eq_left H).trans (indicator_of_mem H F).symm
      · exact (ite_eq_right H).trans (indicator_of_notMem H F).symm
    rw [heq]
    exact hF.1.indicator hS
  have hsup (u : ℝ) (_ : u ∈ Ioc 0 h) (hu : F u ≠ 0) :
      signA D.row N ≤ Y u ∧ Y u ≤ 2*signRstar D.row N := by
    have H' := cut_repeat_active_support (a := fun t => D.a N (flowClamp D.T t))
      D.hχ D.hrow D.flow n s hN i j u Z (fun he => hu (by simp [F,cut_raw,he]))
    exact ⟨H'.1,H'.2.1⟩
  have hcover := cut_repeat_shell_cover (signA_pos D.row hN) hh
    (cut_repeat_shell_scale D.row D.hrow hN) Y F (fun _ => abs_nonneg _) hsup hF
    (fun k _ => hK k)
  have hcap (k : ℕ) (hk : k ∈ I) : 0 ≤ K k ∧ K k ≤ A*(r k)^(-1+(D.row.d:ℝ)) :=
    ⟨intervalIntegral.integral_nonneg hh (fun u _ => by
      unfold cut_tree_shell_raw
      split <;> positivity), hcap k hk⟩
  calc
    _ ≤ (∑ k ∈ I, K k)^2 := pow_le_pow_left₀ hcover.1 hcover.2 2
    _ ≤ (I.card:ℝ) * ∑ k ∈ I, (K k)^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := by
      gcongr with k hk
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hcap k hk).2 (hcap k hk).1

end RieszChaos.ProofsB
