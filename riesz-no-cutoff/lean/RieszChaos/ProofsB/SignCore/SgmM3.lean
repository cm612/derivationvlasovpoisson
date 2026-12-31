module

public import RieszChaos.ProofsB.SignCore.SgmM2

/-! C1 (`sgmc_meas`), part 3: the price, the main part and the statement. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric
open scoped ENNReal

lemma sgmm_P (D : CutTrial) {r N : ℕ} (κ : ℝ) (mm : ℕ) (blocks : Fin r → SignBlock N) (s : ℝ) :
    Measurable (fun Z : Config N => sgmcP D κ mm blocks s Z) := by
  unfold sgmcP
  exact sgmm_sgqPrice (fun Z => sgqHull (sgwBlock (sgmcW₀ D κ blocks s Z) mm))
    (fun E => sgmm_sgqHull (fun Z => sgwBlock (sgmcW₀ D κ blocks s Z) mm)
      (fun F => sgmm_sgwBlock (fun Z => sgmcW₀ D κ blocks s Z)
        (fun q => sgmm_cutW D κ blocks s q) mm F) E) _

lemma sgmm_main (D : CutTrial) {r N : ℕ} (hN : 1 ≤ N) (n : ℕ)
    {s : ℝ} (hs : s ∈ Icc 0 D.T) (blocks : Fin r → SignBlock N) (hb : SgmcMult D blocks)
    (u : Fin r → ℝ) (κ δ₀ C : ℝ) (m : ℕ) :
    Measurable (sgmcMain D κ δ₀ C m n blocks s u) := by
  unfold sgmcMain
  refine Measurable.indicator ?_ (sgmm_sgmcSet D hN n hs blocks κ δ₀)
  refine ENNReal.measurable_ofReal.comp ?_
  have hT := sgmm_T blocks hb.1
  have hV := sgmm_V D hN n (s := s) blocks u
  have hP := sgmm_P D κ m blocks s
  exact ((measurable_const.mul measurable_const).mul measurable_const).mul
    ((hT.mul hV).mul hP)

/-- C1 (without profile hypotheses, via the path structure of the trial). -/
theorem sgmm_meas_profile (D : CutTrial) {N r : ℕ}
    (hN : 1 ≤ N) (n : ℕ) {s : ℝ} (hs : s ∈ Icc 0 D.T)
    (blocks : Fin r → SignBlock N) (hb : SgmcMult D blocks) (u : Fin r → ℝ) (κ δ₀ C : ℝ)
    (m : ℕ) :
    Measurable (sgmcMain D κ δ₀ C m n blocks s u) ∧ MeasurableSet (sgmGood D N s δ₀) :=
  ⟨sgmm_main D hN n hs blocks hb u κ δ₀ C m, sgmm_sgmGood D hN hs δ₀⟩

end RieszChaos.ProofsB
