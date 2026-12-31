module

public import RieszChaos.ProofsB.CutBIII.Moment

/-!
# `L^8` moment of the polynomial symbol weight under a weighted-decay law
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

lemma cut_crudeWeight_eight_moment_of_decay
    {T : ℝ} {F : ℕ → ℝ → Phase → ℝ} (hF : CutLawDecay T F) (exp : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Set.Icc (0 : ℝ) T,
      Integrable (fun Z : Config N => (cutCrudeWeight exp Z) ^ 8)
          (productLaw (F N) s N) ∧
      (∫ Z : Config N, (cutCrudeWeight exp Z) ^ 8 ∂(productLaw (F N) s N)) ≤
        M * (N : ℝ) ^ 8 := by
  obtain ⟨C8, hC80, hC8⟩ := cut_jb_pow_moment_of_decay hF (8 * exp)
  refine ⟨2 ^ 8 * C8, by positivity, fun N hN s hs => ?_⟩
  have hprob : IsProbabilityMeasure (vlasovMeasure (F N) s) := hF.probability N hN s hs
  haveI := hprob
  have hprodprob : IsProbabilityMeasure (productLaw (F N) s N) := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin N => vlasovMeasure (F N) s))
    infer_instance
  haveI := hprodprob
  have hjmom := hC8 N hN s hs
  have hjb_int : ∀ l : Fin N,
      Integrable (fun Z : Config N => japaneseBracket (Z l) ^ (8 * exp))
        (productLaw (F N) s N) := by
    intro l
    change Integrable (fun Z : Fin N → Phase =>
      (fun z : Phase => japaneseBracket z ^ (8 * exp)) (Z l))
      (Measure.pi (fun _ : Fin N => vlasovMeasure (F N) s))
    exact integrable_comp_eval (μ := fun _ : Fin N => vlasovMeasure (F N) s)
      (f := fun z : Phase => japaneseBracket z ^ (8 * exp)) hjmom.1
  let S : Config N → ℝ := fun Z => ∑ l : Fin N, japaneseBracket (Z l) ^ exp
  have hSnn : ∀ Z, 0 ≤ S Z := fun Z =>
    Finset.sum_nonneg fun l _ => pow_nonneg (by linarith [RieszChaos.Proofs.pr_jb_one_le (Z l)]) _
  have hSmeas : Measurable S := by
    unfold S
    refine Finset.measurable_sum _ fun l _ => ?_
    exact (jb_measurable.comp (measurable_pi_apply l)).pow_const exp
  have hdom_int : Integrable (fun Z : Config N =>
      2 ^ 8 * (N : ℝ) ^ 7 * ∑ l : Fin N, japaneseBracket (Z l) ^ (8 * exp))
      (productLaw (F N) s N) :=
    (integrable_finsetSum Finset.univ fun l _ => hjb_int l).const_mul _
  have hpt : ∀ Z : Config N,
      (cutCrudeWeight exp Z) ^ 8 ≤
        2 ^ 8 * (N : ℝ) ^ 7 * ∑ l : Fin N, japaneseBracket (Z l) ^ (8 * exp) := by
    intro Z
    have hjb1 : ∀ l : Fin N, 1 ≤ japaneseBracket (Z l) ^ exp := by
      intro l
      have h1 : 1 ≤ japaneseBracket (Z l) := RieszChaos.Proofs.pr_jb_one_le (Z l)
      exact one_le_pow₀ h1
    have hSgeN : (N : ℝ) ≤ S Z := by
      have hsum : (N : ℝ) = ∑ _l : Fin N, (1 : ℝ) := by simp
      rw [hsum]
      exact Finset.sum_le_sum fun l _ => hjb1 l
    have hSN : 1 ≤ S Z := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hcw : cutCrudeWeight exp Z = 1 + S Z := rfl
    have h1 : cutCrudeWeight exp Z ≤ 2 * S Z := by
      rw [hcw]; linarith
    have h2 : (cutCrudeWeight exp Z) ^ 8 ≤ (2 * S Z) ^ 8 :=
      pow_le_pow_left₀ (cutCrudeWeight_nonneg exp Z) h1 8
    have h3 : (2 * S Z) ^ 8 = 2 ^ 8 * (S Z) ^ 8 := by ring
    have h4 : (S Z) ^ 8 ≤ (N : ℝ) ^ 7 * ∑ l : Fin N, japaneseBracket (Z l) ^ (8 * exp) := by
      have hpow := pow_sum_le_card_mul_sum_pow (s := Finset.univ)
        (f := fun l : Fin N => japaneseBracket (Z l) ^ exp)
        (fun l _ => pow_nonneg (by linarith [RieszChaos.Proofs.pr_jb_one_le (Z l)]) _) 7
      have hcard : ((Finset.univ : Finset (Fin N)).card : ℝ) = (N : ℝ) := by simp
      rw [hcard] at hpow
      refine hpow.trans_eq ?_
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← pow_mul, show exp * (7 + 1) = 8 * exp by ring]
    calc (cutCrudeWeight exp Z) ^ 8
        ≤ 2 ^ 8 * (S Z) ^ 8 := by rw [← h3]; exact h2
      _ ≤ 2 ^ 8 * ((N : ℝ) ^ 7 * ∑ l : Fin N, japaneseBracket (Z l) ^ (8 * exp)) := by
          refine mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 2 ^ 8 * (N : ℝ) ^ 7 * ∑ l : Fin N, japaneseBracket (Z l) ^ (8 * exp) := by ring
  have hmeas_cw : Measurable (fun Z : Config N => (cutCrudeWeight exp Z) ^ 8) :=
    (measurable_cutCrudeWeight exp).pow_const 8
  have hint : Integrable (fun Z : Config N => (cutCrudeWeight exp Z) ^ 8)
      (productLaw (F N) s N) := by
    refine hdom_int.mono' hmeas_cw.aestronglyMeasurable ?_
    filter_upwards with Z
    rw [Real.norm_of_nonneg (pow_nonneg (cutCrudeWeight_nonneg exp Z) 8)]
    exact hpt Z
  refine ⟨hint, ?_⟩
  have hmono := integral_mono hint hdom_int hpt
  have hsum_eq : ∫ Z : Config N,
        ∑ l : Fin N, japaneseBracket (Z l) ^ (8 * exp) ∂(productLaw (F N) s N) =
      ∑ l : Fin N, ∫ Z : Config N,
        japaneseBracket (Z l) ^ (8 * exp) ∂(productLaw (F N) s N) :=
    integral_finsetSum Finset.univ (fun l _ => hjb_int l)
  have hcomp : ∀ l : Fin N,
      (∫ Z : Config N, japaneseBracket (Z l) ^ (8 * exp)
          ∂(productLaw (F N) s N)) =
        ∫ z : Phase, japaneseBracket z ^ (8 * exp) ∂(vlasovMeasure (F N) s) := by
    intro l
    exact integral_comp_eval (μ := fun _ : Fin N => vlasovMeasure (F N) s) (i := l)
      (f := fun z : Phase => japaneseBracket z ^ (8 * exp)) hjmom.1.aestronglyMeasurable
  calc ∫ Z : Config N, (cutCrudeWeight exp Z) ^ 8 ∂(productLaw (F N) s N)
      ≤ ∫ Z : Config N, 2 ^ 8 * (N : ℝ) ^ 7 *
          ∑ l : Fin N, japaneseBracket (Z l) ^ (8 * exp) ∂(productLaw (F N) s N) := hmono
    _ = 2 ^ 8 * (N : ℝ) ^ 7 * ∫ Z : Config N,
          ∑ l : Fin N, japaneseBracket (Z l) ^ (8 * exp) ∂(productLaw (F N) s N) := by
        rw [integral_const_mul]
    _ = 2 ^ 8 * (N : ℝ) ^ 7 * ∑ l : Fin N,
          ∫ Z : Config N, japaneseBracket (Z l) ^ (8 * exp) ∂(productLaw (F N) s N) := by
        rw [hsum_eq]
    _ = 2 ^ 8 * (N : ℝ) ^ 7 * ∑ l : Fin N,
          ∫ z : Phase, japaneseBracket z ^ (8 * exp) ∂(vlasovMeasure (F N) s) := by
        congr 1; exact Finset.sum_congr rfl fun l _ => hcomp l
    _ ≤ 2 ^ 8 * (N : ℝ) ^ 7 * ∑ _l : Fin N, C8 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum fun l _ => hjmom.2
    _ = 2 ^ 8 * C8 * (N : ℝ) ^ 8 := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- ENNReal form of the `L^8` weight moment, ready for Hölder. -/
lemma cut_crudeWeight_eight_lintegral_le_of_decay
    {T : ℝ} {F : ℕ → ℝ → Phase → ℝ} (hF : CutLawDecay T F) (exp : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∫⁻ Z : Config N, ENNReal.ofReal ((cutCrudeWeight exp Z) ^ 8)
          ∂(productLaw (F N) s N) ≤ ENNReal.ofReal (M * (N : ℝ) ^ 8) := by
  obtain ⟨M, hM0, hM⟩ := cut_crudeWeight_eight_moment_of_decay hF exp
  refine ⟨M, hM0, fun N hN s hs => ?_⟩
  obtain ⟨hint, hle⟩ := hM N hN s hs
  have hnn : ∀ Z : Config N, 0 ≤ (cutCrudeWeight exp Z) ^ 8 := fun Z =>
    pow_nonneg (cutCrudeWeight_nonneg exp Z) 8
  have hmeas : Measurable (fun Z : Config N => (cutCrudeWeight exp Z) ^ 8) :=
    (measurable_cutCrudeWeight exp).pow_const 8
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)]
  exact ENNReal.ofReal_le_ofReal hle

end RieszChaos.ProofsB.CutBIII
