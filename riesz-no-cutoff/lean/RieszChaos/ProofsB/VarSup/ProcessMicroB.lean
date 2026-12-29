module

public import RieszChaos.ProofsB.VarSup.ProcessQSmall

/-! # Measurability and centering of the symmetric micro error (TeX 395–405) -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory

theorem varSup_process_micro_b {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame α T f Φ)
    {R s : ℝ} (hR : 0 < R) (hs : s ∈ profileTimeInterval T) :
    let K := fun x y => bKernel (linearisedKernel α f) s x y -
      bKernel (regularisedLinearisedKernel α χ R f) s x y
    Measurable (Function.uncurry K) ∧ IsSeparatelyCentred (vlasovMeasure f s) K := by
  intro K
  let β : ℝ := (α + 3) / 2
  have hβ : IsRieszExponent β := ⟨by dsimp [β]; linarith [hα.1],
    by dsimp [β]; linarith [hα.2]⟩
  have hab : α < β := by dsimp [β]; linarith [hα.2]
  obtain ⟨M, _, hM⟩ := varSup_process_q_small hf hα hβ hab hχ hΦ
  let μ := vlasovMeasure f s
  let Q (x y : Phase) := regularisedLinearisedKernel α χ R f s x y -
    linearisedKernel α f s x y
  obtain ⟨hQ, hc⟩ := hM R hR s hs
  have hr (x : Phase) : Integrable (Q x) μ :=
    ⟨hQ.meas.of_uncurry_left.aestronglyMeasurable, (hQ.row x).trans_lt hQ.fin⟩
  have hl (y : Phase) : Integrable (fun x => Q x y) μ :=
    ⟨hQ.meas.of_uncurry_right.aestronglyMeasurable, (hQ.col y).trans_lt hQ.fin⟩
  have hK : K = fun x y => -(Q x y + Q y x) := by
    funext x y
    simp only [K, Q, bKernel, symmetrisedKernel, transposedKernel]
    ring
  rw [hK]
  refine ⟨(hQ.meas.add (hQ.meas.comp measurable_swap)).neg, ?_, ?_⟩
  · intro x
    rw [integral_neg, integral_add (hr x) (hl x), hc.1 x, hc.2 x, add_zero, neg_zero]
  · intro y
    rw [integral_neg, integral_add (hl y) (hr y), hc.2 y, hc.1 y, add_zero, neg_zero]

end RieszChaos.ProofsB
