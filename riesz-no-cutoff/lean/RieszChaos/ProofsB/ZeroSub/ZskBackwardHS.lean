module

public import RieszChaos.ProofsB.ZeroSub.ZsbWeight
public import RieszChaos.ProofsB.ZeroSub.ZskPropData

/-! # Uniform weighted backward kernels are Hilbert–Schmidt -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

theorem zsk_regular_backward_hs {α T : ℝ} {f : ℝ → Phase → ℝ}
    {F : ℕ → ℝ → Phase → ℝ} {E : ℝ → Pos → Pos}
    {D : LinearisedData α T f} {χ : ℝ → ℝ}
    (H : ZsbFamily α T f F E) (h0 : 0 ∈ profileTimeInterval T)
    {P : ZsbArray D F χ} (hP : ZsbRegular P)
    (R : ℝ) (hR : 0 < R) (n : ℕ) (hn : 1 ≤ n)
    (s : ℝ) (hs : s ∈ profileTimeInterval T) (t : ℝ) (ht : t ∈ profileTimeInterval T) :
    let K := (P R hR n hn).P s t
    Measurable (Function.uncurry K) ∧ IsHilbertSchmidtKernel (vlasovMeasure (F n) 0) K := by
  let lam : ℝ := 1 / 16
  have h1 : 0 < lam := by norm_num [lam]
  have h2 : lam < 1 / 8 := by norm_num [lam]
  obtain ⟨C, hC, hB⟩ := hP.2.1 R hR lam h1 h2
  obtain ⟨_, _, hW⟩ := zsb_weight_norm H h1 h2
  obtain ⟨hw, _⟩ := hW n hn 0 h0
  let K := (P R hR n hn).P s t
  let w := fun z => (F n 0 z) ^ (-(2 * lam))
  obtain ⟨hc, _, hb⟩ := hB n hn s hs t ht
  have hm : Measurable (Function.uncurry K) := hc.continuous.measurable
  refine ⟨hm, (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ?_⟩
  have hI := (hw.integrable_sq.mul_prod hw.integrable_sq).const_mul (C ^ 2)
  apply hI.mono' (hm.pow_const 2).aestronglyMeasurable
  filter_upwards with p
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hx := (hb p.1 p.2).2.2
  have hlt : |K p.1 p.2| ≤ C * w p.1 * w p.2 := by
    dsimp only [K, w]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans
      ((le_add_of_nonneg_right (abs_nonneg _)).trans
        ((le_add_of_nonneg_right (norm_nonneg _)).trans hx))
  calc
    _ = |K p.1 p.2| ^ 2 := (sq_abs _).symm
    _ ≤ (C * w p.1 * w p.2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hlt 2
    _ = _ := by simp [w, mul_pow, mul_assoc]

theorem zsk_extendOperator_norm_le {g : ℝ → Phase → ℝ} {s : ℝ}
    (hm : Measurable (g s)) (hn : ∀ z, 0 ≤ g s z)
    (A : Lp ℝ 2 (vlasovMeasure g s) →L[ℝ] Lp ℝ 2 (vlasovMeasure g s)) :
    ‖zskExtendOperator hm hn A‖ ≤ ‖A‖ := by
  let J := (zskDensityEmbedding hm hn).toContinuousLinearMap
  have hJ : ‖J‖ ≤ 1 := (zskDensityEmbedding hm hn).norm_toContinuousLinearMap_le
  have ha : ‖J†‖ ≤ 1 := by simpa using hJ
  change ‖(J ∘L A) ∘L J†‖ ≤ ‖A‖
  calc
    _ ≤ ‖J ∘L A‖ * ‖J†‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖J‖ * ‖A‖) * ‖J†‖ :=
      mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ (1 * ‖A‖) * 1 := by gcongr
    _ = _ := by simp

#print axioms zsk_regular_backward_hs
#print axioms zsk_extendOperator_norm_le

end RieszChaos.ProofsB
