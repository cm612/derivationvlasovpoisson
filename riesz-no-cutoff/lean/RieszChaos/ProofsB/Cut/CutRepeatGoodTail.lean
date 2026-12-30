module

public import RieszChaos.ProofsB.Cut.CutRepeatTail
public import RieszChaos.ProofsB.S3.GoodRowMain

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter

/-- The one-row S3 estimate supplies the bad-set probability at a fixed
start time. Only the polynomial envelope on the repeated pair is needed. -/
theorem cut_repeat_good_tail_conditional {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f} {row : ScalesRow}
    (hα : IsRieszExponent α) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α)
    (hf : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) {s : ℝ} (hs : s ∈ Icc 0 T)
    {P : ∀ N, Config N → ℝ} {C e : ℝ} (hC : 0 ≤ C)
    (hP : ∀ᶠ N : ℕ in atTop, ∀ Z, |P N Z| ≤ C * (N : ℝ) ^ e) :
    StarBound (fun N => ∫ Z in {Z : Config N | ¬ PredictionGoodRow 1 α T f χ row flow s N Z},
        P N Z ^ 2 ∂productLaw f s N)
      (fun N => signH row N * signRstar row N ^ (2 * (row.d : ℝ))) := by
  let G := fun N => {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z}
  let c : ℝ := (row.h : ℝ) + (row.Rstar : ℝ) * (2 * (row.d : ℝ))
  have : IsProbabilityMeasure (vlasovMeasure f s) :=
    hf.isProbabilityMeasure_vlasovMeasure hframe (profileTimeInterval_subset hs)
  let hfin (N : ℕ) : IsFiniteMeasure (productLaw f s N) := by
    rw [productLaw_eq_pi]
    infer_instance
  have hgood := prediction_good_probability_row hα hrow hd hf hframe hχ hs
  have ht := cut_repeat_tail_conditional (μ := fun N => productLaw f s N) (G := G)
    (c := c) hC hP (fun D _ => hgood D)
  intro η hη
  obtain ⟨K, hK, hKN⟩ := ht η hη
  refine ⟨K, hK, ?_⟩
  filter_upwards [hKN, eventually_ge_atTop (1 : ℕ)] with N hN hN1
  have hN0 : 0 < (N : ℝ) := zero_lt_one.trans_le (by exact_mod_cast hN1)
  have heq : lengthScale c N = signH row N * signRstar row N ^ (2 * (row.d : ℝ)) := by
    simp only [c, signH, signRstar, lengthScale]
    rw [show -((row.h : ℝ) + (row.Rstar : ℝ) * (2 * (row.d : ℝ))) =
      -(row.h : ℝ) + (-(row.Rstar : ℝ)) * (2 * (row.d : ℝ)) by ring,
      Real.rpow_add hN0, Real.rpow_mul hN0.le]
  simpa only [heq, G, Set.mem_ofPred_eq, Set.compl_ofPred] using hN

end RieszChaos.ProofsB
