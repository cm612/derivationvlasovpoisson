module

public import RieszChaos.ProofsB.Cut.RepSymMark
public import RieszChaos.ProofsB.Cut.SwcHolder
public import RieszChaos.ProofsB.S11.GoodComplement.Moments

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter S11
open scoped ENNReal

/-- The mark envelope has every fixed finite moment under the product law. -/
theorem cut_swc_mark_moment {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile α T f)
    (k p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T, ∀ (N : ℕ) (i j : Fin N),
      (∫⁻ Z : Config N, ENNReal.ofReal ((japaneseBracket (Z i)^k+japaneseBracket (Z j)^k)^p)
        ∂productLaw f s N) ≤ ENNReal.ofReal C := by
  obtain ⟨M,hM,HM⟩ := cut_repeat_sym_mark_moment hf (k*p)
  let C := (2:ℝ)^(p-1)*(2*M)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro s hs N i j
  let : IsProbabilityMeasure (vlasovMeasure f s) := S10.isProbabilityMeasure_vlasovMeasure_of_base hf hs
  let W (l : Fin N) (Z : Config N) := japaneseBracket (Z l)^(k*p)
  have hn (l : Fin N) (Z : Config N) : 0 ≤ W l Z :=
    pow_nonneg (japaneseBracket_pos _).le _
  have hi (l : Fin N) : Integrable (W l) (productLaw f s N) :=
    cut_repeat_sym_integrable_eval hf hs N l _
  have hW (l : Fin N) : (∫⁻ Z, ENNReal.ofReal (W l Z) ∂productLaw f s N) ≤ ENNReal.ofReal M := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi l) (ae_of_all _ (hn l))]
    apply ENNReal.ofReal_le_ofReal
    unfold W
    rw [cut_repeat_sym_moment_eval (T := T)]
    exact HM s hs
  calc
    _ ≤ ∫⁻ Z, ENNReal.ofReal ((2:ℝ)^(p-1)) *
        (ENNReal.ofReal (W i Z) + ENNReal.ofReal (W j Z)) ∂productLaw f s N := by
      apply lintegral_mono
      intro Z
      dsimp only
      rw [← ENNReal.ofReal_add (hn i Z) (hn j Z),← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have h := add_pow_le (pow_nonneg (japaneseBracket_pos (Z i)).le k)
        (pow_nonneg (japaneseBracket_pos (Z j)).le k) p
      simpa only [W, pow_mul] using h
    _ ≤ ENNReal.ofReal ((2:ℝ)^(p-1)) * (ENNReal.ofReal M + ENNReal.ofReal M) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply mul_le_mul' le_rfl
      have hmeas : Measurable (fun Z => ENNReal.ofReal (W i Z)) := by
        have hc : Continuous (fun z : Phase => japaneseBracket z) := by
          unfold japaneseBracket phaseNormSq
          fun_prop
        exact ((hc.measurable.comp (measurable_pi_apply i)).pow_const _).ennreal_ofReal
      rw [lintegral_add_left hmeas]
      exact add_le_add (hW i) (hW j)
    _ = _ := by
      rw [← ENNReal.ofReal_add hM hM,← ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold C
      ring

end RieszChaos.ProofsB
