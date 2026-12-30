module

public import RieszChaos.ProofsB.Cut.RepShellCover
public import RieszChaos.ProofsB.Cut.CutRepeatShell
public import RieszChaos.ProofsB.Cut.TrpMixture
public import RieszChaos.ProofsB.Cut.TrialTransfer
public import RieszChaos.ProofsB.Cut.ChartLaw

@[expose] public section

namespace RieszChaos.ProofsB

open Filter MeasureTheory Set

/-- Interaction amplitude restricted to one spatial shell. -/
noncomputable def cut_tree_shell_raw (D : CutTrial) (n N : ℕ) (s : ℝ)
    (i j : Fin N) (r u : ℝ) (Z : Config N) : ℝ :=
  if r ≤ ‖cut_tree_position D n N s i j u Z‖ ∧
      ‖cut_tree_position D n N s i j u Z‖ ≤ 2*r then
    |cut_raw D n N s i j u Z| else 0

/-- Reduce the squared impulse to a sum of unsquared shell impulses.
The joint chart can thus retain a single offset from the repeated edge. -/
theorem cut_tree_shell_pointwise (D : CutTrial) (hD : cut_is_score D) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ i j : Fin N, i ≠ j → ∀ Z ∈ cut_chart_good D s N,
    let I := Finset.range (Nat.log 2 N + 2)
    let r := fun k : ℕ => signRstar D.row N / (2:ℝ)^k
    let h := signH D.row N
    (∫ u in (0:ℝ)..h, |cut_raw D n N s i j u Z|)^2 ≤
      (I.card:ℝ) * ∑ k ∈ I, A * (r k)^(-1+(D.row.d:ℝ)) *
        (∫ u in (0:ℝ)..h, cut_tree_shell_raw D n N s i j (r k) u Z) := by
  let hf := hD.1.toBaseProfile
  obtain ⟨L,hL,hLip⟩ := hf.score_boundedLipschitz.lipschitz
  refine ⟨24*L,by positivity,?_⟩
  filter_upwards [cut_repeat_active_shell_cap D.hα hf D.frame D.hχ D.hrow D.hd,
    eventually_ge_atTop (1:ℕ)] with N H hN
  intro s hs n hn i j hij Z hg I r h
  let Y := fun u => ‖cut_tree_position D n N s i j u Z‖
  let F := fun u => |cut_raw D n N s i j u Z|
  let K := fun k => ∫ u in (0:ℝ)..h, cut_tree_shell_raw D n N s i j (r k) u Z
  have hh := (signH_pos D.row hN).le
  have hR := signRstar_pos D.row hN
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
  have hcap (k : ℕ) : 0 ≤ K k ∧ K k ≤ 24*L*(r k)^(-1+(D.row.d:ℝ)) := by
    refine ⟨intervalIntegral.integral_nonneg hh (fun u _ => by
      unfold cut_tree_shell_raw
      split <;> positivity),?_⟩
    have hr : 0 < r k := by dsimp [r]; positivity
    have hr' : r k ≤ signRstar D.row N :=
      div_le_self hR.le (one_le_pow₀ (by norm_num))
    exact H s hs n hn i j Z hij hg (fun t => D.a N (flowClamp D.T t)) L (r k)
      hL hr hr' (fun u _ z z' => by rw [hD.2.2]; exact hLip _ (flowClamp_mem D.hT _) z z')
  calc
    _ ≤ (∑ k ∈ I, K k)^2 := pow_le_pow_left₀ hcover.1 hcover.2 2
    _ ≤ (I.card:ℝ) * ∑ k ∈ I, (K k)^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := by
      gcongr with k hk
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hcap k).2 (hcap k).1

end RieszChaos.ProofsB
