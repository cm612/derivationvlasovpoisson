module

public import RieszChaos.ProofsB.Cut.DiscardFastRows
public import RieszChaos.ProofsB.Cut.RepSymMark

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter RieszChaos.Proofs
open scoped ENNReal

/-- Absorb a weight on the integrated mark into its one-particle
density, retaining the spatial or slow-velocity radial integral. -/
theorem cut_source_weighted_row {f : ℝ → Phase → ℝ} {s : ℝ}
    (hf : Measurable (f s)) (hf₀ : ∀ z, 0 ≤ f s z)
    {G : Phase → ℝ} (hG : Measurable G)
    {W U V : Pos → ℝ≥0∞} (hmW : Measurable W) (hmU : Measurable U) (hmV : Measurable V)
    (hd : ∀ z, ENNReal.ofReal (f s z * G z) ≤ W (velocity z))
    (z : Phase) :
    (∫⁻ w, ENNReal.ofReal (G w) * (U (position z - position w) * V (velocity z - velocity w))
      ∂vlasovMeasure f s) ≤
      (∫⁻ x : Pos, U x) * ∫⁻ v : Pos, W v * V (velocity z - v) := by
  let fG := fun t w => f t w * G w
  have hFG : Measurable (fG s) := hf.mul hG
  have hpos : Measurable (fun w : Phase => U (position z - position w)) :=
    hmU.comp (measurable_const.sub measurable_fst)
  have hvel : Measurable (fun w : Phase => V (velocity z - velocity w)) :=
    hmV.comp (measurable_const.sub measurable_snd)
  have hRad : Measurable (fun w : Phase =>
      U (position z - position w) * V (velocity z - velocity w)) := hpos.mul hvel
  have hFull : Measurable (fun w : Phase =>
      ENNReal.ofReal (G w) * (U (position z - position w) * V (velocity z - velocity w))) :=
    hG.ennreal_ofReal.mul hRad
  have heq : (∫⁻ w, ENNReal.ofReal (G w) * (U (position z - position w) * V (velocity z - velocity w))
      ∂vlasovMeasure f s) =
      ∫⁻ w, U (position z - position w) * V (velocity z - velocity w) ∂vlasovMeasure fG s := by
    rw [vlasovMeasure, vlasovMeasure,
      lintegral_withDensity_eq_lintegral_mul _ hf.ennreal_ofReal hFull,
      lintegral_withDensity_eq_lintegral_mul _ hFG.ennreal_ofReal hRad]
    apply lintegral_congr
    intro w
    change ENNReal.ofReal (f s w) * (ENNReal.ofReal (G w) * _) = ENNReal.ofReal (f s w * G w) * _
    rw [ENNReal.ofReal_mul (hf₀ w), mul_assoc]
  rw [heq]
  exact cut_discard_row_lintegral hFG hmW hmU hmV hd z

/-- Schwartz decay supplies a bounded and integrable velocity envelope
even after multiplying by any fixed polynomial in the phase variable. -/
theorem cut_source_polynomial_weight {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      ENNReal.ofReal (f s z * japaneseBracket z ^ k) ≤ cut_chart_weight C (velocity z) := by
  obtain ⟨C,hC,h⟩ := cut_repeat_sym_decay_mul hf k
  refine ⟨C,hC,fun s hs z => ENNReal.ofReal_le_ofReal ?_⟩
  have h1 : 1 ≤ japaneseBracket z := pr_jb_one_le z
  have h0 : 0 < japaneseBracket z := zero_lt_one.trans_le h1
  have hb : japaneseBracket z ^ (-(8 : ℝ)) ≤ (1 + ‖velocity z‖^2)^(-(4:ℝ)) := by
    rw [show (-(8:ℝ)) = (2:ℝ)*(-(4:ℝ)) by norm_num, Real.rpow_mul h0.le,
      Real.rpow_two, japaneseBracket_sq]
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
    change 1 + ‖z.2‖ ^ 2 ≤ 1 + (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
    linarith [sq_nonneg ‖z.1‖]
  have h' := h s hs z
  rw [Real.norm_of_nonneg (hf.positive s hs z).le, mul_comm] at h'
  exact h'.trans (mul_le_mul_of_nonneg_left hb hC)

end RieszChaos.ProofsB
