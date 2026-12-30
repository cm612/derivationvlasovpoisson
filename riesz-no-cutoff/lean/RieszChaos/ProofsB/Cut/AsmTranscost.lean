module

public import RieszChaos.ProofsB.Cut.AsmNorm
public import RieszChaos.ProofsB.Cut.TwoVisitSwitch

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped BigOperators

/-- The complete inverse-product switch lies in the unit interval. -/
theorem cut_asm_switch_bounds {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (r : ScalesRow) {N : ℕ} (i j : Fin N) (Z : Config N) :
    0 ≤ cutSwitch χ r i j Z ∧ cutSwitch χ r i j Z ≤ 1 := by
  rw [cut_twoVisit_switch_eq]
  have h₀ (e : Fin N × Bool) : 0 ≤ 1 - cut_twoVisitC χ r i j Z e :=
    sub_nonneg.mpr (swi_C_le_one hχ ..)
  have h₁ (e : Fin N × Bool) : 1 - cut_twoVisitC χ r i j Z e ≤ 1 :=
    sub_le_self _ (swi_C_nonneg hχ ..)
  exact ⟨sub_nonneg.mpr (Finset.prod_le_one₀ (fun e _ => h₀ e) (fun e _ => h₁ e)),
    sub_le_self _ (Finset.prod_nonneg fun e _ => h₀ e)⟩

/-- Positivity of the multiplier left after switching, on nonnegative offsets. -/
theorem cut_asm_gate_multiplier_nonneg {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (r : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {u : ℝ} (hu : 0 ≤ u)
    (i j : Fin N) (Z : Config N) :
    0 ≤ 1 - cutEta χ r N u * cutSwitch χ r i j Z := by
  have hp := hχ.mem_Icc (div_nonneg hu
    (mul_nonneg (by norm_num) (signm_pos r hN).le) :
    0 ≤ u / (20 * signm r N))
  have hsw := cut_asm_switch_bounds hχ r i j Z
  unfold cutEta
  exact sub_nonneg.mpr ((mul_le_of_le_one_right (sub_nonneg.mpr hp.2) hsw.2).trans (sub_le_self _ hp.1))

set_option maxHeartbeats 500000 in
/-- The transport term in the tapered primitive is bounded by the exact
transport cost, with the sampling density independent of the symbol and field. -/
theorem cut_asm_transcost_l1 (D : CutTrial) (n : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (s : ℝ) (hs : s ∈ profileTimeInterval D.T) :
    let h := signH D.row N
    let μ := productLaw (D.F N) s N
    let Q (i j : Fin N) (u : ℝ) (Z : Config N) :=
      (1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
        cut_LT D.flow (D.a N) D.χ D.row n s i j u Z
    (∀ i j : Fin N, i < j →
      Integrable (Function.uncurry (Q i j)) ((volume.restrict (Ioc 0 h)).prod μ)) →
    configL1Norm (D.F N) s
        (fun Z => (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
          ∫ u in (0 : ℝ)..h, (1-u/h) * Q i j u Z) ≤
      cut_transcost D.flow (D.F N) (D.a N) D.χ D.row n N s := by
  intro h μ Q hQ
  let : IsProbabilityMeasure (vlasovMeasure (D.F N) s) := D.prob N hN s hs
  let : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin N => vlasovMeasure (D.F N) s)
    infer_instance
  have hh : 0 < h := signH_pos D.row hN
  refine (cut_asm_taper_l1 hh Q hQ).trans_eq ?_
  unfold cut_transcost
  rw [one_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_of_le hh.le, intervalIntegral.integral_of_le hh.le]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  apply integral_congr_ae
  exact ae_of_all _ fun Z => by
    dsimp only [Q]
    rw [abs_mul, abs_of_nonneg (cut_asm_gate_multiplier_nonneg D.hχ D.row hN hu.1.le i j Z)]

end RieszChaos.ProofsB
