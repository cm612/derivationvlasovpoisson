module

public import RieszChaos.ProofsB.Cut.TrpTriangle

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter

noncomputable def cut_triple_abs_visit (D : CutTrial) (n N : ℕ) (s : ℝ) (i j : Fin N)
    (Z : Config N) :=
  ∫ t in (0 : ℝ)..signH D.row N, |cut_raw D n N s i j t Z|

theorem cut_triple_piece_measurable (D : CutTrial) (n N : ℕ) (hN : 1 ≤ N) (s : ℝ)
    (hmh : 20 * signm D.row N ≤ signH D.row N)
    (a : CutTripleIndex N) (β : ℝ → ℝ) (hβ : Measurable β)
    (Θ : Phase → Phase → ℝ) (hΘ : Measurable (Function.uncurry Θ)) :
    Measurable (cut_triple_piece D n N s β Θ a) := by
  have hraw := cut_triple_raw_measurable D n N s hN
    (cut_triple_symbol_continuous D N hN).measurable a.i a.j
  have hm : Measurable (fun Z : Config N => (Z a.i, Z a.k)) :=
    (measurable_pi_apply a.i).prodMk (measurable_pi_apply a.k)
  have hΘ' : Measurable (fun Z : Config N => Θ (Z a.i) (Z a.k)) := by
    simpa only [Function.comp_def, Function.uncurry_def] using hΘ.comp hm
  have hG := ((hβ.comp (measurable_snd : Measurable (fun p : Config N × ℝ => p.2))).mul
    (hraw.mul (hΘ'.comp measurable_fst))).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc (20 * signm D.row N) (signH D.row N)))
  have he : cut_triple_piece D n N s β Θ a = fun Z =>
      ∫ t in Ioc (20 * signm D.row N) (signH D.row N),
        β t * (cut_raw D n N s a.i a.j t Z * Θ (Z a.i) (Z a.k)) := by
    funext Z
    unfold cut_triple_piece cut_triple_value
    rw [intervalIntegral.integral_of_le hmh]
  rw [he]
  exact hG.measurable

/-- Turn a repeated pair into the square of its absolute visit, retaining its
incident switches in the dominating integrand. -/
theorem cut_triple_repeated_majorant (D : CutTrial) (n N : ℕ) (hN : 1 ≤ N)
    (s : ℝ) (hs : s ∈ Icc 0 D.T) (hmh : 20 * signm D.row N ≤ signH D.row N)
    (a b : CutTripleIndex N) (hp : cut_triple_same_prediction a b)
    (β : ℝ → ℝ) (hβ : Measurable β) (hβb : ∀ t, |β t| ≤ 1)
    (Θ : Phase → Phase → ℝ) (hΘ : Measurable (Function.uncurry Θ))
    (hΘb : ∀ z w, |Θ z w| ≤ switchS D.row N z w)
    (hE : Integrable (fun Z => (cut_triple_abs_visit D n N s a.i a.j Z)^2) (productLaw (D.F N) s N)) :
    let μ := productLaw (D.F N) s N
    let X := fun Z => cut_triple_piece D n N s β Θ a Z * cut_triple_piece D n N s β Θ b Z
    let Y := fun Z => (cut_triple_abs_visit D n N s a.i a.j Z)^2 *
      switchS D.row N (Z a.i) (Z a.k) * switchS D.row N (Z b.i) (Z b.k)
    Integrable X μ ∧ Integrable Y μ ∧ |∫ Z, X Z ∂μ| ≤ ∫ Z, Y Z ∂μ := by
  intro μ X Y
  have hpiece (c : CutTripleIndex N) (Z : Config N) :
      |cut_triple_piece D n N s β Θ c Z| ≤
        cut_triple_abs_visit D n N s c.i c.j Z * switchS D.row N (Z c.i) (Z c.k) := by
    let R := fun t => cut_raw D n N s c.i c.j t Z
    have hh : 0 ≤ signH D.row N := (lengthScale_pos D.row.h hN).le
    have hsct : IntegrableOn (fun t => |R t|) (Ioc 0 (signH D.row N)) :=
      (ContinuousOn.intervalIntegrable (by
        simpa only [uIcc_of_le hh] using
          (cut_triple_raw_continuousOn D n N hN s hs _ _ c.hij Z
            (cut_triple_symbol_continuous D N hN)).abs)).1
    have hsub : Ioc (20 * signm D.row N) (signH D.row N) ⊆ Ioc 0 (signH D.row N) :=
      Ioc_subset_Ioc_left (mul_nonneg (by norm_num) (lengthScale_pos D.row.m hN).le)
    let S := switchS D.row N (Z c.i) (Z c.k)
    have hS := (cut_triple_switch_le_one D.row N (Z c.i) (Z c.k)).1
    rw [cut_triple_piece, intervalIntegral.integral_of_le hmh, cut_triple_abs_visit,
      intervalIntegral.integral_of_le hh, ← integral_mul_const]
    refine abs_integral_le_integral_abs.trans ?_
    calc
      _ ≤ ∫ t in Ioc (20 * signm D.row N) (signH D.row N), |R t| * S := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
          ((hsct.mono_set hsub).mul_const S)
        filter_upwards with t
        simp only [cut_triple_value, abs_mul]
        change |β t| * (|R t| * |Θ (Z c.i) (Z c.k)|) ≤ |R t| * S
        exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (hβb t)).trans (mul_le_mul_of_nonneg_left (hΘb _ _) (abs_nonneg _))
      _ ≤ _ := setIntegral_mono_set (hsct.mul_const S)
        (Eventually.of_forall fun _ => mul_nonneg (abs_nonneg _) hS) (ae_of_all _ hsub)
  have hraw (Z : Config N) : cut_triple_abs_visit D n N s b.i b.j Z =
      cut_triple_abs_visit D n N s a.i a.j Z := by
    rcases hp with ⟨hi,hj⟩ | ⟨hi,hj⟩
    · simp only [hi, hj]
    · simp only [hi, hj, cut_triple_abs_visit, cut_triple_raw_symm D n N s a.j a.i]
  have hXY (Z : Config N) : |X Z| ≤ Y Z := by
    dsimp only [X,Y]
    rw [abs_mul]
    have hb := hpiece b Z
    rw [hraw] at hb
    exact (mul_le_mul (hpiece a Z) hb (abs_nonneg _)
      ((abs_nonneg _).trans (hpiece a Z))).trans_eq (by ring)
  have hS (c : CutTripleIndex N) : Measurable (fun Z : Config N =>
      switchS D.row N (Z c.i) (Z c.k)) := by
    have hm : Measurable (fun Z : Config N => (Z c.i, Z c.k)) :=
      (measurable_pi_apply c.i).prodMk (measurable_pi_apply c.k)
    simpa only [Function.comp_def] using (measurable_switchS D.row hN).comp hm
  have hy : Integrable Y μ := by
    refine hE.mono' ((hE.aestronglyMeasurable.mul (hS a).aestronglyMeasurable).mul
      (hS b).aestronglyMeasurable) (Eventually.of_forall fun Z => ?_)
    have ha := cut_triple_switch_le_one D.row N (Z a.i) (Z a.k)
    have hb := cut_triple_switch_le_one D.row N (Z b.i) (Z b.k)
    simp only [Y, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) ha.1) hb.1)]
    exact (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) ha.1) hb.2).trans
      (mul_le_of_le_one_right (sq_nonneg _) ha.2)
  have hx : Integrable X μ := hy.mono'
    (((cut_triple_piece_measurable D n N hN s hmh a β hβ Θ hΘ).mul
      (cut_triple_piece_measurable D n N hN s hmh b β hβ Θ hΘ)).aestronglyMeasurable)
    (Eventually.of_forall fun Z => by simpa only [Real.norm_eq_abs] using hXY Z)
  exact ⟨hx,hy,abs_integral_le_integral_abs.trans (integral_mono hx.abs hy hXY)⟩

end RieszChaos.ProofsB
