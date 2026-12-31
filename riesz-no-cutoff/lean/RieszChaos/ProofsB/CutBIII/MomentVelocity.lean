module

public import RieszChaos.ProofsB.CutBIII.Moment

/-!
# `L^{4/3}` moment of the crude majorant under a weighted-decay law

General-D replacement for `exists_productLaw_crudeH_rpow43_le`: the law is
an arbitrary `CutLawDecay` family `F` instead of a fixed `BaseProfile` `f`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.CutBIII

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S11
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S5Additive

lemma norm_velocity_le_japaneseBracket (z : Phase) :
    ‖velocity z‖ ≤ japaneseBracket z := by
  have hjb0 : 0 ≤ japaneseBracket z := by
    linarith [RieszChaos.Proofs.pr_jb_one_le z]
  have h : ‖velocity z‖ ^ 2 ≤ japaneseBracket z ^ 2 := by
    have hsq : japaneseBracket z ^ 2 = 1 + phaseNormSq z := by
      unfold japaneseBracket
      exact Real.sq_sqrt (add_nonneg zero_le_one (phaseNormSq_nonneg z))
    have hvel : ‖velocity z‖ ^ 2 = ‖z.2‖ ^ 2 := rfl
    rw [hsq, hvel]
    unfold phaseNormSq
    nlinarith [sq_nonneg ‖z.1‖]
  have h1 := Real.sqrt_le_sqrt h
  have hjb0 : 0 ≤ japaneseBracket z := by
    linarith [RieszChaos.Proofs.pr_jb_one_le z]
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hjb0] using h1

lemma one_add_velocity_le_two_jb (z : Phase) :
    1 + ‖velocity z‖ ≤ 2 * japaneseBracket z := by
  have h1 : 1 ≤ japaneseBracket z := RieszChaos.Proofs.pr_jb_one_le z
  have h2 := norm_velocity_le_japaneseBracket z
  linarith

/-- Second moment of `∑ (1 + |v_k|)` under a weighted-decay product law. -/
lemma cut_sum_one_add_velocity_sq_le_of_decay
    {T : ℝ} {F : ℕ → ℝ → Phase → ℝ} (hF : CutLawDecay T F) :
    ∃ M2 : ℝ, 0 ≤ M2 ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Set.Icc (0 : ℝ) T,
      (∫ Z : Config N, (∑ p : Fin N, (1 + ‖velocity (Z p)‖)) ^ 2
        ∂(productLaw (F N) s N)) ≤ M2 * (N : ℝ) ^ 2 := by
  obtain ⟨C2, hC20, hC2⟩ := cut_jb_pow_moment_of_decay hF 2
  refine ⟨4 * C2, by positivity, fun N hN s hs => ?_⟩
  have hprob : IsProbabilityMeasure (vlasovMeasure (F N) s) := hF.probability N hN s hs
  haveI := hprob
  have hprodprob : IsProbabilityMeasure (productLaw (F N) s N) := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin N => vlasovMeasure (F N) s))
    infer_instance
  haveI := hprodprob
  have hjmom := hC2 N hN s hs
  have hsq_int : ∀ p : Fin N,
      Integrable (fun Z : Config N => japaneseBracket (Z p) ^ 2) (productLaw (F N) s N) := by
    intro p
    change Integrable (fun Z : Fin N → Phase =>
      (fun z : Phase => japaneseBracket z ^ 2) (Z p))
      (Measure.pi (fun _ : Fin N => vlasovMeasure (F N) s))
    exact integrable_comp_eval (μ := fun _ : Fin N => vlasovMeasure (F N) s)
      (f := fun z : Phase => japaneseBracket z ^ 2) hjmom.1
  have hS_int : Integrable (fun Z : Config N =>
      (∑ p : Fin N, (1 + ‖velocity (Z p)‖)) ^ 2) (productLaw (F N) s N) := by
    have hdom_int : Integrable (fun Z : Config N =>
        (4 * (N : ℝ)) * ∑ p : Fin N, japaneseBracket (Z p) ^ 2) (productLaw (F N) s N) :=
      (integrable_finsetSum Finset.univ fun p _ => hsq_int p).const_mul _
    refine hdom_int.mono' ?_ ?_
    · have hmeas_sum : Measurable (fun Z : Config N =>
          ∑ p : Fin N, (1 + ‖velocity (Z p)‖)) :=
        Finset.measurable_sum _ fun p _ =>
          measurable_const.add (((continuous_snd.measurable).comp (measurable_pi_apply p)).norm)
      exact (hmeas_sum.pow_const 2).aestronglyMeasurable
    · filter_upwards with Z
      have hsum : (∑ p : Fin N, (1 + ‖velocity (Z p)‖)) ^ 2 ≤
          4 * (N : ℝ) * ∑ p : Fin N, japaneseBracket (Z p) ^ 2 := by
        have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
          (f := fun p : Fin N => (1 + ‖velocity (Z p)‖))
        have hcard : ((Finset.univ : Finset (Fin N)).card : ℝ) = (N : ℝ) := by simp
        rw [hcard] at hsq
        calc (∑ p : Fin N, (1 + ‖velocity (Z p)‖)) ^ 2
            ≤ (N : ℝ) * ∑ p : Fin N, (1 + ‖velocity (Z p)‖) ^ 2 := hsq
          _ ≤ (N : ℝ) * ∑ p : Fin N, (2 * japaneseBracket (Z p)) ^ 2 := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_)
                (Nat.cast_nonneg N)
              exact pow_le_pow_left₀ (by positivity) (one_add_velocity_le_two_jb (Z p)) 2
          _ = (N : ℝ) * (4 * ∑ p : Fin N, japaneseBracket (Z p) ^ 2) := by
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => ?_
              ring
          _ = 4 * (N : ℝ) * ∑ p : Fin N, japaneseBracket (Z p) ^ 2 := by ring
      have hnn : 0 ≤ (∑ p : Fin N, (1 + ‖velocity (Z p)‖)) ^ 2 := sq_nonneg _
      rw [Real.norm_of_nonneg hnn]
      exact hsum
  have hdom_int : Integrable (fun Z : Config N =>
      (4 * (N : ℝ)) * ∑ p : Fin N, japaneseBracket (Z p) ^ 2) (productLaw (F N) s N) :=
    (integrable_finsetSum Finset.univ fun p _ => hsq_int p).const_mul _
  have hpoint : ∀ Z : Config N,
      (∑ p : Fin N, (1 + ‖velocity (Z p)‖)) ^ 2 ≤
        4 * (N : ℝ) * ∑ p : Fin N, japaneseBracket (Z p) ^ 2 := by
    intro Z
    have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun p : Fin N => (1 + ‖velocity (Z p)‖))
    have hcard : ((Finset.univ : Finset (Fin N)).card : ℝ) = (N : ℝ) := by simp
    rw [hcard] at hsq
    calc (∑ p : Fin N, (1 + ‖velocity (Z p)‖)) ^ 2
        ≤ (N : ℝ) * ∑ p : Fin N, (1 + ‖velocity (Z p)‖) ^ 2 := hsq
      _ ≤ (N : ℝ) * ∑ p : Fin N, (2 * japaneseBracket (Z p)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_)
            (Nat.cast_nonneg N)
          exact pow_le_pow_left₀ (by positivity) (one_add_velocity_le_two_jb (Z p)) 2
      _ = (N : ℝ) * (4 * ∑ p : Fin N, japaneseBracket (Z p) ^ 2) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          ring
      _ = 4 * (N : ℝ) * ∑ p : Fin N, japaneseBracket (Z p) ^ 2 := by ring
  have hmono := integral_mono hS_int hdom_int hpoint
  have hsum_eq : (∫ Z : Config N,
        ∑ p : Fin N, japaneseBracket (Z p) ^ 2 ∂(productLaw (F N) s N)) =
      ∑ p : Fin N, ∫ Z : Config N,
        japaneseBracket (Z p) ^ 2 ∂(productLaw (F N) s N) :=
    integral_finsetSum Finset.univ (fun p _ => hsq_int p)
  have hcomp : ∀ p : Fin N,
      (∫ Z : Config N, japaneseBracket (Z p) ^ 2 ∂(productLaw (F N) s N)) =
        ∫ z : Phase, japaneseBracket z ^ 2 ∂(vlasovMeasure (F N) s) := by
    intro p
    exact integral_comp_eval (μ := fun _ : Fin N => vlasovMeasure (F N) s) (i := p)
      (f := fun z : Phase => japaneseBracket z ^ 2) hjmom.1.aestronglyMeasurable
  calc (∫ Z : Config N, (∑ p : Fin N, (1 + ‖velocity (Z p)‖)) ^ 2
        ∂(productLaw (F N) s N))
      ≤ ∫ Z : Config N, (4 * (N : ℝ)) * ∑ p : Fin N, japaneseBracket (Z p) ^ 2
          ∂(productLaw (F N) s N) := hmono
    _ = (4 * (N : ℝ)) * ∫ Z : Config N,
          ∑ p : Fin N, japaneseBracket (Z p) ^ 2 ∂(productLaw (F N) s N) := by
        rw [integral_const_mul]
    _ = (4 * (N : ℝ)) * ∑ p : Fin N, ∫ Z : Config N,
          japaneseBracket (Z p) ^ 2 ∂(productLaw (F N) s N) := by rw [hsum_eq]
    _ = (4 * (N : ℝ)) * ∑ p : Fin N, ∫ z : Phase,
          japaneseBracket z ^ 2 ∂(vlasovMeasure (F N) s) := by
        congr 1; exact Finset.sum_congr rfl fun p _ => hcomp p
    _ ≤ (4 * (N : ℝ)) * ∑ _p : Fin N, C2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum fun p _ => hjmom.2
    _ = (4 * C2) * (N : ℝ) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

end RieszChaos.ProofsB.CutBIII
