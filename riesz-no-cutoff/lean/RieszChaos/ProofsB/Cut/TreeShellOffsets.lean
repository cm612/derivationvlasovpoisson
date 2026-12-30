module

public import RieszChaos.ProofsB.Cut.TreeMixedShells
public import RieszChaos.ProofsB.Cut.TreeWeightedOffsets

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter
open scoped ENNReal

/-- Visit factors have no offset. A selected prediction integrates either
its full impulse or the single shell assigned to a repeated seed. -/
noncomputable def cut_tree_integrated_factor (D : CutTrial) (n N : ℕ) (s : ℝ)
    (i j : Fin N) (p : Bool) (r : Option ℝ) (Z : Config N) : ℝ≥0∞ :=
  if p then ENNReal.ofReal (∫ u in (0:ℝ)..signH D.row N,
    r.elim |cut_raw D n N s i j u Z| (fun R => cut_tree_shell_raw D n N s i j R u Z))
  else ENNReal.ofReal (switchS D.row N (Z i) (Z j))

/-- One integrates just the offsets belonging to prediction edges. -/
theorem cut_tree_shell_offsets (D : CutTrial) (n N : ℕ) (s : ℝ)
    (hN : 1 ≤ N) (hs : s ∈ Icc 0 D.T)
    {ι : Type} [Fintype ι] (i j : ι → Fin N) (hij : ∀ a, i a ≠ j a)
    (p : ι → Bool) (r : ι → Option ℝ)
    (μ : Measure (Config N)) [SFinite μ] (C : ℝ≥0∞) :
    let τ := {a : ι // p a = true}
    let h := signH D.row N
    let U := fun (u : τ → ℝ) a => if ha : p a = true then some (u ⟨a,ha⟩) else none
    (∀ u : τ → ℝ, (∀ a, u a ∈ Icc 0 h) →
      (∫⁻ Z, ∏ a, cut_tree_shell_factor D n N s (i a) (j a) (U u a) (r a) Z ∂μ) ≤ C) →
    (∫⁻ Z, ∏ a, cut_tree_integrated_factor D n N s (i a) (j a) (p a) (r a) Z ∂μ) ≤
      C * ENNReal.ofReal h ^ Fintype.card τ := by
  classical
  intro τ h U H
  let π := {a : ι // ¬p a = true}
  let W := fun Z : Config N => ∏ a : π, ENNReal.ofReal (switchS D.row N (Z (i a)) (Z (j a)))
  have hW : Measurable W := Finset.measurable_fun_prod _ fun a _ => by
    exact cut_forest_actual_meas D n N hN s (i a) (j a) none
  let L := fun (a : τ) u Z => (r a).elim |cut_raw D n N s (i a) (j a) u Z|
    (fun R => cut_tree_shell_raw D n N s (i a) (j a) R u Z)
  let F := fun a u Z => ENNReal.ofReal (L a u Z)
  have hnn (a : τ) (u : ℝ) (Z : Config N) : 0 ≤ L a u Z := by
    unfold L
    cases r a
    · exact abs_nonneg _
    · dsimp only [Option.elim]
      unfold cut_tree_shell_raw
      split <;> positivity
  have hL (a : τ) : Measurable (Function.uncurry (L a)) := by
    have H' := cut_triple_raw_measurable D n N s hN
      (cut_triple_symbol_continuous D N hN).measurable (i a) (j a)
    unfold L
    cases r a
    · exact (H'.comp measurable_swap).abs
    · exact cut_tree_shell_raw_meas D n N s (i a) (j a) _ hN
  have hF (a : τ) : Measurable (Function.uncurry (F a)) := (hL a).ennreal_ofReal
  have hh : 0 ≤ h := (signH_pos D.row hN).le
  have hI (a : τ) (Z : Config N) : IntegrableOn (fun u => L a u Z) (Ioc 0 h) := by
    have hc := (cut_triple_raw_continuousOn D n N hN s hs (i a) (j a) (hij a) Z
      (cut_triple_symbol_continuous D N hN)).abs
    have hi : IntervalIntegrable (fun t => |cut_raw D n N s (i a) (j a) t Z|) volume 0 h :=
      ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hh])
    refine hi.1.mono' ((hL a).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    rw [Real.norm_of_nonneg (hnn a u Z)]
    unfold L
    cases r a
    · rfl
    · dsimp only [Option.elim]
      unfold cut_tree_shell_raw
      split <;> simp
  have hfixed (u : τ → ℝ) (Z : Config N) : (∏ a, cut_tree_shell_factor D n N s
      (i a) (j a) (U u a) (r a) Z) = (∏ a : τ, F a (u a) Z) * W Z := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun a => p a = true)]
    congr 1
    · apply Finset.prod_congr rfl
      intro a _
      simp only [U,dite_eq_left a.property,F,L]
      cases r a <;> rfl
    · apply Finset.prod_congr rfl
      intro a _
      simp only [U,dite_eq_right a.property]
      cases r a <;> rfl
  have hint (Z : Config N) :
      (∏ a, cut_tree_integrated_factor D n N s (i a) (j a) (p a) (r a) Z) =
      (∏ a : τ, ∫⁻ u in Ioc 0 h, F a u Z) * W Z := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun a => p a = true)]
    congr 1
    · apply Finset.prod_congr rfl
      intro a _
      simp only [cut_tree_integrated_factor,a.property,ite_true]
      change ENNReal.ofReal (∫ u in (0:ℝ)..h,L a u Z) = _
      rw [intervalIntegral.integral_of_le hh,
        ofReal_integral_eq_lintegral_ofReal (hI a Z) (ae_of_all _ fun u => hnn a u Z)]
    · apply Finset.prod_congr rfl
      intro a _
      simp only [cut_tree_integrated_factor,ite_eq_right a.property]
  simp_rw [hint]
  exact cut_tree_weighted_offsets μ hh F hF W hW
    (fun u hu => by simpa only [hfixed] using H u (fun a => Ioc_subset_Icc_self (hu a)))

end RieszChaos.ProofsB
