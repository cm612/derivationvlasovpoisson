module

public import RieszChaos.ProofsB.Cut.CutDefs

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Function
open scoped BigOperators

variable {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow)
    {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : Measurable (fun p : (ℝ × ℝ) × Phase => Φ p.1.1 p.1.2 p.2))
    (n N : ℕ) (i j : Fin N)

include hΦ in
private theorem cut_meas_independent (k : Fin N) :
    Measurable (fun p : ℝ × (ℝ × Config N) => independentPath Φ p.2.1 p.1 (p.2.2 k)) :=
  hΦ.comp (((measurable_fst.comp measurable_snd).add measurable_fst).prodMk
    (measurable_fst.comp measurable_snd) |>.prodMk
      ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)))

include hχ in
private theorem cut_meas_relative_Q {X : Type*} [MeasurableSpace X] {A B : X → Phase}
    (hA : Measurable A) (hB : Measurable B) (l : ℝ) :
    Measurable (fun p => predictionQ α χ row N l (position (A p - B p)) (velocity (A p - B p))) :=
  (measurable_predictionQ hχ row N l).comp
    ((measurable_fst.comp (hA.sub hB)).prodMk (measurable_snd.comp (hA.sub hB)))

include hχ hΦ in
private theorem cut_meas_background :
    ∀ t k, Measurable (fun p : ℝ × (ℝ × Config N) =>
      backgroundPath α χ row Φ n p.2.1 N i j t k p.1 p.2.2) := by
  intro t
  induction t with
  | zero =>
    intro k
    simpa only [backgroundPath] using cut_meas_independent hΦ N k
  | succ t ih =>
    intro k
    by_cases hk : k = i ∨ k = j
    · simpa only [backgroundPath, dite_eq_left hk] using cut_meas_independent hΦ N k
    · simp only [backgroundPath, dite_eq_right hk]
      refine measurable_integralUpdate (fun u (x : ℝ × Config N) =>
        ((N : ℝ)⁻¹) • ∑ l ∈ (predictionIndexSet i j).erase k,
          predictionQ α χ row N (if t + 1 = n then signBPrime row N else signB row N)
            (position (backgroundPath α χ row Φ n x.1 N i j t k u x.2 -
              backgroundPath α χ row Φ n x.1 N i j t l u x.2))
            (velocity (backgroundPath α χ row Φ n x.1 N i j t k u x.2 -
              backgroundPath α χ row Φ n x.1 N i j t l u x.2)))
        ?_ (fun x : ℝ × Config N => x.2 k) ?_
      · exact Measurable.const_smul (Finset.measurable_fun_sum _ fun l _ =>
          cut_meas_relative_Q hχ row N (ih k) (ih l) _) ((N : ℝ)⁻¹)
      · exact (measurable_pi_apply k).comp measurable_snd

include hχ hΦ in
private theorem cut_meas_tested (k : Fin N) :
    ∀ t, Measurable (fun p : ℝ × (ℝ × Config N) =>
      testedPath α χ row Φ n p.2.1 N i j k t p.1 p.2.2) := by
  intro t
  induction t with
  | zero =>
    simpa only [testedPath] using cut_meas_independent hΦ N k
  | succ t ih =>
    simp only [testedPath]
    refine measurable_integralUpdate (fun u (x : ℝ × Config N) =>
      ((N : ℝ)⁻¹) • ∑ l ∈ predictionIndexSet i j,
        predictionQ α χ row N (signB row N)
          (position (testedPath α χ row Φ n x.1 N i j k t u x.2 -
            backgroundPath α χ row Φ n x.1 N i j n l u x.2))
          (velocity (testedPath α χ row Φ n x.1 N i j k t u x.2 -
            backgroundPath α χ row Φ n x.1 N i j n l u x.2)))
      ?_ (fun x : ℝ × Config N => x.2 k) ?_
    · exact Measurable.const_smul (Finset.measurable_fun_sum _ fun l _ =>
        cut_meas_relative_Q hχ row N ih (cut_meas_background hχ row hΦ n N i j n l) _) ((N : ℝ)⁻¹)
    · exact (measurable_pi_apply k).comp measurable_snd

include hχ hΦ in
/-- Each prediction is jointly measurable in elapsed time, start time, and marks. -/
theorem cut_meas_predictedPath (k : Fin N) :
    Measurable (fun p : ℝ × (ℝ × Config N) =>
      predictedPath α χ row Φ n p.2.1 N i j k p.1 p.2.2) := by
  by_cases hij : i ≠ j
  · by_cases hki : k = i
    · simpa only [predictedPath, dite_eq_left hij, dite_eq_left hki] using
        cut_meas_tested hχ row hΦ n N i j i n
    · by_cases hkj : k = j
      · simpa only [predictedPath, dite_eq_left hij, dite_eq_right hki, dite_eq_left hkj] using
          cut_meas_tested hχ row hΦ n N i j j n
      · simpa only [predictedPath, dite_eq_left hij, dite_eq_right hki, dite_eq_right hkj] using
          cut_meas_background hχ row hΦ n N i j n k
  · simpa only [predictedPath, dite_eq_right hij] using cut_meas_independent hΦ N k

end RieszChaos.ProofsB
