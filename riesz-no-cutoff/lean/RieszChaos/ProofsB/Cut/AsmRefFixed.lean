module

public import RieszChaos.ProofsB.Cut.AsmRefRemainder

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter
open scoped BigOperators

set_option maxHeartbeats 600000 in
/-- The fixed-row reference norm is bounded by the two clipped E5
statistics, the E4 term and the weighted edge tail. -/
theorem cut_asm_reference_fixed (D : CutTrial) (hg : SgcPath D.α D.T D.g)
    (hmJ : cut_asm_ref_remainder_meas_at D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n N s R, 2 ≤ N → s ∈ profileTimeInterval D.T → 0 ≤ R →
      let h := signH D.row N
      let m := signm D.row N
      let l := 20*m
      let μ := productLaw (D.F N) s N
      let ν := volume.restrict (Ioc l h)
      let P₀ := cut_triple D n N s (cut_asm_ref_coefficient₀ D N) (switchC D.χ D.row N)
      let P₁ := cut_triple D n N s (cut_asm_ref_coefficient₁ D N) (cut_asm_visit_clip D N s R)
      let K (i j : Fin N) (u : ℝ) (Z : Config N) :=
        |cut_raw D n N s i j u Z| *
          cut_twoVisitPairs (cut_twoVisitFactors i j) (cut_twoVisitS D.row i j Z)
      let T := cut_asm_ref_tail_weight D n N s R
      l ≤ h →
      (∀ (Z : Config N) (i j : Fin N), IntervalIntegrable
        (fun u => (1-u/h)*cut_asm_visit_jet D n s i j u Z) volume 0 h) →
      (∀ Z i j, ∀ e ∈ cut_twoVisitFactors i j,
        IntervalIntegrable (fun u => cut_asm_ref_coefficient₀ D N u*cut_raw D n N s i j u Z*
          cut_twoVisitC D.χ D.row i j Z e) volume l h ∧
        IntervalIntegrable (fun u => cut_asm_ref_coefficient₁ D N u*cut_raw D n N s i j u Z*
          cut_asm_visit_clip D N s R (Z (cut_twoVisitMark i j e.2)) (Z e.1)) volume l h) →
      (∀ i j : Fin N, i < j → Integrable (Function.uncurry (K i j)) (ν.prod μ) ∧
        Integrable (Function.uncurry (T i j)) (ν.prod μ)) →
      (B₄ BT B₀ B₁ : ℝ) →
      ((N:ℝ)*m)⁻¹*(∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
        ∫ u in l..h, ∫ Z, K i j u Z ∂μ) ≤ B₄ →
      ((N:ℝ)*m)⁻¹*(∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
        ∫ u in l..h, ∫ Z, T i j u Z ∂μ) ≤ BT →
      Integrable P₀ μ → Integrable P₁ μ →
      configL1Norm (D.F N) s P₀ ≤ B₀ → configL1Norm (D.F N) s P₁ ≤ B₁ →
      Integrable (cut_asm_taper_sum D.row (cut_asm_visit_jet D n (N := N) s)) μ ∧
      configL1Norm (D.F N) s (cut_asm_taper_sum D.row (cut_asm_visit_jet D n (N := N) s)) ≤
        B₀+B₁+C*(1+R)*B₄+BT := by
  obtain ⟨C,hC,H⟩ := cut_asm_ref_remainder_norm D hg hmJ
  refine ⟨C,hC,?_⟩
  intro n N s R hN hs hR h m l μ ν P₀ P₁ K T hlh hi hb hIK B₄ BT B₀ B₁ H₄ HT hI₀ hI₁ h₀ h₁
  let J := fun Z => ((N:ℝ)*m)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
    ∫ u in l..h, cut_asm_reference_remainder D n s R i j u Z
  obtain ⟨hJ,hJ'⟩ := H n N s R hN hs hR hlh hIK B₄ BT H₄ HT
  have hN₀ : 1 ≤ N := by omega
  have he (Z : Config N) : cut_asm_taper_sum D.row (cut_asm_visit_jet D n s) Z =
      P₀ Z-P₁ Z+J Z := cut_asm_ref_clip_identity D n hN₀ s R Z hlh (hi Z) (hb Z)
  have hX : Integrable (fun Z => P₀ Z-P₁ Z+J Z) μ := (hI₀.sub hI₁).add hJ
  refine ⟨hX.congr (ae_of_all _ fun Z => (he Z).symm),?_⟩
  unfold configL1Norm at h₀ h₁ hJ' ⊢
  calc
    _ = ∫ Z, |P₀ Z-P₁ Z+J Z| ∂μ := integral_congr_ae (ae_of_all _ fun Z => congrArg abs (he Z))
    _ ≤ ∫ Z, |P₀ Z|+|P₁ Z|+|J Z| ∂μ := by
      refine integral_mono hX.abs ((hI₀.abs.add hI₁.abs).add hJ.abs) fun Z => ?_
      have hdiff : |P₀ Z-P₁ Z| ≤ |P₀ Z|+|P₁ Z| := by
        rw [sub_eq_add_neg,← abs_neg (P₁ Z)]
        exact abs_add_le _ _
      linarith only [abs_add_le (P₀ Z-P₁ Z) (J Z),hdiff]
    _ = (∫ Z, |P₀ Z| ∂μ)+(∫ Z, |P₁ Z| ∂μ)+(∫ Z, |J Z| ∂μ) := by
      calc
        _ = (∫ Z, |P₀ Z|+|P₁ Z| ∂μ)+(∫ Z, |J Z| ∂μ) :=
          integral_add (hI₀.abs.add hI₁.abs) hJ.abs
        _ = _ := congrArg (·+(∫ Z, |J Z| ∂μ)) (integral_add hI₀.abs hI₁.abs)
    _ ≤ _ := by linarith only [h₀,h₁,hJ']

end RieszChaos.ProofsB
