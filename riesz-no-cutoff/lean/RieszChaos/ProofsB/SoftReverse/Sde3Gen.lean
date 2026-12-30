module

public import RieszChaos.ProofsB.SoftReverse.SdeDefs

/-! # Generic analysis helpers for the third path expansion (prefix `sde3_`)

* `sde3_continuousOn_integral`: continuity of a parametric integral over `Phase`;
* `sde3_abs_integral_le`: bound of an integral against a probability measure;
* `sde3_pKA_sub`, `sde3_abs_pKA_le`: linearity and a crude bound of the pair statistic. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-- Continuity of a parametric integral over `Phase` for a jointly continuous, uniformly bounded
integrand. -/
lemma sde3_continuousOn_integral {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] (s : Set X)
    (μ : Measure Phase) [IsFiniteMeasure μ] {F : X → Phase → ℝ} {M : ℝ}
    (hF : ContinuousOn (fun p : X × Phase => F p.1 p.2) (s ×ˢ (univ : Set Phase)))
    (hb : ∀ x ∈ s, ∀ w, |F x w| ≤ M) :
    ContinuousOn (fun x => ∫ w, F x w ∂μ) s := by
  refine continuousOn_of_dominated (bound := fun _ => M) (fun x hx => ?_) (fun x hx => ?_)
    (integrable_const M) (ae_of_all μ fun w => ?_)
  · have hc : ContinuousOn (fun w : Phase => F x w) univ :=
      hF.comp (f := fun w : Phase => (x, w)) (continuous_const.prodMk continuous_id).continuousOn
        (fun w _ => ⟨hx, mem_univ w⟩)
    exact (continuousOn_univ.1 hc).aestronglyMeasurable
  · exact ae_of_all μ fun w => by rw [Real.norm_eq_abs]; exact hb x hx w
  · exact hF.comp (f := fun x : X => (x, w)) (continuous_id.prodMk continuous_const).continuousOn
      (fun x hx => ⟨hx, mem_univ w⟩)

/-- An integral against a probability measure of a function bounded by `M` is bounded by `M`. -/
lemma sde3_abs_integral_le (μ : Measure Phase) [IsProbabilityMeasure μ] {F : Phase → ℝ} {M : ℝ}
    (hF : ∀ w, |F w| ≤ M) : |∫ w, F w ∂μ| ≤ M := by
  have h : ‖∫ w, F w ∂μ‖ ≤ M * μ.real univ :=
    norm_integral_le_of_norm_le_const (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hF w)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact h

/-- The pair statistic is additive in the kernel. -/
lemma sde3_pKA_sub {N : ℕ} (f g : Phase → Phase → ℝ) (Z : Config N) :
    pairKernelAverage (fun a b => f a b - g a b) Z = pairKernelAverage f Z - pairKernelAverage g Z := by
  unfold pairKernelAverage
  have hij : ∀ i j : Fin N, (if i < j then f (Z i) (Z j) - g (Z i) (Z j) else 0)
      = (if i < j then f (Z i) (Z j) else 0) - (if i < j then g (Z i) (Z j) else 0) := by
    intro i j
    split_ifs <;> ring
  simp only [hij, Finset.sum_sub_distrib, mul_sub]

/-- The pair statistic is bounded when the kernel is bounded on the configuration. -/
lemma sde3_abs_pKA_le {N : ℕ} (f : Phase → Phase → ℝ) (Z : Config N) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ a b, |f a b| ≤ M) : |pairKernelAverage f Z| ≤ N * M := by
  unfold pairKernelAverage
  have hterm : ∀ i j : Fin N, |(if i < j then f (Z i) (Z j) else 0)| ≤ M := by
    intro i j
    split_ifs
    · exact hf _ _
    · simpa using hM
  have hsum : |∑ i : Fin N, ∑ j : Fin N, (if i < j then f (Z i) (Z j) else 0)| ≤ (N : ℝ) * ((N : ℝ) * M) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hi : ∀ i : Fin N, |∑ j : Fin N, (if i < j then f (Z i) (Z j) else 0)| ≤ (N : ℝ) * M := by
      intro i
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j : Fin N, |(if i < j then f (Z i) (Z j) else 0)| ≤ ∑ _j : Fin N, M :=
            Finset.sum_le_sum (fun j _ => hterm i j)
        _ = (N : ℝ) * M := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    calc ∑ i : Fin N, |∑ j : Fin N, (if i < j then f (Z i) (Z j) else 0)|
        ≤ ∑ _i : Fin N, (N : ℝ) * M := Finset.sum_le_sum (fun i _ => hi i)
      _ = (N : ℝ) * ((N : ℝ) * M) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0; simp
  · have hNr : (0 : ℝ) < N := by exact_mod_cast hpos
    calc (N : ℝ)⁻¹ * |∑ i : Fin N, ∑ j : Fin N, (if i < j then f (Z i) (Z j) else 0)|
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * ((N : ℝ) * M)) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hNr.le)
      _ = (N : ℝ) * M := by field_simp

end RieszChaos.ProofsB
