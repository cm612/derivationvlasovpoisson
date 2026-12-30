module

public import RieszChaos.ProofsB.VarSup.ScoreLine
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set

/-- Pointwise domination of the density and its parameter derivative. -/
theorem varSup_density_dom {α κ H S Q r : ℝ} {g u : ℝ → ℝ → Phase → ℝ}
    (h : VarSupScoreLine α κ H S Q r g u) {a s : ℝ} (ha : a ∈ Ioo (-r) r)
    (hs : s ∈ profileTimeInterval κ) (z : Phase) :
    ‖g a s z‖ ≤ H * japaneseBracket z ^ (-(8 : ℝ)) ∧
      |g a s z * u a s z| ≤ Q * H * japaneseBracket z ^ (-(8 : ℝ)) := by
  have hz := japaneseBracket_pos z
  have hdecay : ‖g a s z‖ ≤ H * japaneseBracket z ^ (-(8 : ℝ)) := by
    rw [Real.rpow_neg hz.le, Real.rpow_ofNat, ← div_eq_mul_inv,
      le_div_iff₀ (pow_pos hz 8), mul_comm]
    exact h.decay a ha s hs z
  refine ⟨hdecay, ?_⟩
  rw [abs_mul, mul_comm |g a s z|, ← Real.norm_eq_abs (g a s z)]
  calc
    |u a s z| * ‖g a s z‖ ≤ Q * (H * japaneseBracket z ^ (-(8 : ℝ))) :=
      mul_le_mul (h.bound a ha s hs z) hdecay (norm_nonneg _) h.hQ
    _ = Q * H * japaneseBracket z ^ (-(8 : ℝ)) := (mul_assoc _ _ _).symm

/-- Differentiating the mass normalization gives the zero mean of the parameter score. -/
theorem varSup_density_zero {α κ H S Q r : ℝ} {g u : ℝ → ℝ → Phase → ℝ}
    (h : VarSupScoreLine α κ H S Q r g u) {a s : ℝ} (ha : a ∈ Ioo (-r) r)
    (hs : s ∈ profileTimeInterval κ)
    (hI : Integrable (fun z : Phase => japaneseBracket z ^ (-(8 : ℝ)))) :
    Integrable (fun z => g a s z * u a s z) ∧ (∫ z, g a s z * u a s z) = 0 := by
  have hnh : ∀ᶠ b in nhds a, b ∈ Ioo (-r) r := isOpen_Ioo.mem_nhds ha
  have hg : Integrable (g a s) :=
    (hI.const_mul H).mono' (h.meas ha hs).1.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => (varSup_density_dom h ha hs z).1)
  have hm : ∀ᶠ b in nhds a, AEStronglyMeasurable (g b s) volume :=
    hnh.mono fun _ hb => (h.meas hb hs).1.aestronglyMeasurable
  obtain ⟨hint, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun b => g b s) (F' := fun b z => g b s z * u b s z) hnh hm hg
    (((h.meas ha hs).1.mul (h.meas ha hs).2).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z _ hb => by
      rw [Real.norm_eq_abs]
      exact (varSup_density_dom h hb hs z).2)
    (hI.const_mul (Q * H))
    (Filter.Eventually.of_forall fun z _ hb => h.density_deriv hb hs z)
  have hconst : HasDerivAt (fun b : ℝ => ∫ z, g b s z) 0 a := by
    apply (hasDerivAt_const a (1 : ℝ)).congr_of_eventuallyEq
    exact hnh.mono fun b hb => h.mass b hb s hs
  exact ⟨hint, hd.unique hconst⟩

end RieszChaos.ProofsB
