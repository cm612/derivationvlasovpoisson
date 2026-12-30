module

public import RieszChaos.ProofsB.Cut.TrpMixture

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter
open scoped BigOperators

/-- The six-label estimate conditional on the signed and repeated-visit rows
for each of the trial regimes. -/
theorem cut_triple_six_time_of_E1 (H : cut_signed_rows) (H1 : cut_E1) (D : CutTrial) :
    cut_uniform D (fun N => (signRstar D.row N ^ (2 + (D.row.d : ℝ)))^2)
      fun n N s B =>
        ∀ a b : CutTripleIndex N, cut_triple_disjoint a b →
        ∀ β : ℝ → ℝ, Measurable β → (∀ t, |β t| ≤ 1) →
        ∀ Θ : Phase → Phase → ℝ, Measurable (Function.uncurry Θ) →
          (∀ z z', |Θ z z'| ≤ switchS D.row N z z') →
          let μ := productLaw (D.F N) s N
          let X := fun Z => cut_triple_piece D n N s β Θ a Z * cut_triple_piece D n N s β Θ b Z
          Integrable X μ ∧ |∫ Z, X Z ∂μ| ≤ B * signM D.row N ^ 2 := by
  filter_upwards [cut_triple_six_time_conditional H D, H1 D] with n hn h1
  intro η hη
  obtain ⟨C, hC, hN⟩ := hn η hη
  obtain ⟨_, _, hE⟩ := h1 η hη
  refine ⟨C, hC, ?_⟩
  filter_upwards [hN, hE, eventually_ge_atTop (1 : ℕ)] with N hN hE h1N
  intro s hs a b hab β hβ hβb Θ hΘ hΘb
  refine hN s hs a b hab β hβb Θ hΘ hΘb ?_
  let μ := productLaw (D.F N) s N
  let : SFinite μ := by unfold μ productLaw productMeasure; infer_instance
  let c : Fin 2 → CutTripleIndex N := ![a,b]
  let L := fun (e : Fin 2) => cut_raw D n N s (c e).i (c e).j
  let A := fun (e : Fin 2) (Z : Config N) => Θ (Z (c e).i) (Z (c e).k)
  have hAm (e : Fin 2) : Measurable (A e) := by
    have hm : Measurable (fun Z : Config N => (Z (c e).i, Z (c e).k)) :=
      (measurable_pi_apply (c e).i).prodMk (measurable_pi_apply (c e).k)
    simpa only [A, Function.comp_def, Function.uncurry_def] using hΘ.comp hm
  have h := cut_triple_joint (h := signH D.row N) (μ := μ) L
    (cut_triple_weight D.row N β) A
    (fun e => cut_triple_raw_measurable D n N s h1N (cut_triple_symbol_continuous D N h1N).measurable _ _)
    (hβ.indicator measurableSet_Ioi)
    hAm
  have hw (t : ℝ) : |cut_triple_weight D.row N β t| ≤ 1 := by
    by_cases ht : t ∈ Ioi (20 * signm D.row N)
    · simpa [cut_triple_weight, ht] using hβb t
    · simp [cut_triple_weight, ht]
  have hA (e : Fin 2) (Z : Config N) : |A e Z| ≤ 1 :=
    (hΘb _ _).trans (by unfold switchS; split_ifs <;> norm_num)
  have hh : 0 ≤ signH D.row N := (lengthScale_pos D.row.h h1N).le
  have hsct (e : Fin 2) (Z : Config N) :
      Integrable (fun t => |L e t Z|) (volume.restrict (Ioc 0 (signH D.row N))) := by
    have hc := (cut_triple_raw_continuousOn D n N h1N s hs _ _ (c e).hij Z (cut_triple_symbol_continuous D N h1N)).abs
    have hi : IntervalIntegrable (fun t => |L e t Z|) volume 0 (signH D.row N) :=
      ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hh] using hc)
    exact hi.1
  have hsq (e : Fin 2) :
      Integrable (fun Z => (∫ t in Ioc 0 (signH D.row N), |L e t Z|)^2) μ := by
    have he := (hE s hs _ _ (c e).hij).1
    simpa only [L, μ, intervalIntegral.integral_of_le hh] using he
  simpa [Fin.prod_univ_two, c, L, A, cut_triple_value, μ] using h hw hA hsct hsq

end RieszChaos.ProofsB
