module

public import RieszChaos.ProofsB.VarSup.TimeRep
public import RieszChaos.ProofsB.VarSup.Compose
public import RieszChaos.ProofsB.VarSup.SignedDyson
public import RieszChaos.Proofs.Dyson

/-! # Identification of each positive degree of the propagator -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Proofs Set
open scoped ENNReal

theorem varSup_dyson_rep {μ : Measure Phase} [IsProbabilityMeasure μ] {δ : ℝ} {R : ℝ≥0∞}
    (A : ℝ → VarSupOp μ) (K : ℝ → Phase → Phase → ℝ) (ha : Continuous A)
    (hm : Measurable (fun p : ℝ × Phase × Phase => K p.1 p.2.1 p.2.2))
    (h : ∀ s ∈ Icc 0 δ, VarSupUniform μ (K s) R ∧ RepresentsIntegralOperator (K s) (-A s))
    (n : ℕ) :
    ∃ S, ∀ t ∈ Icc 0 δ, VarSupUniform μ (varSupSignedDyson μ K n t) S ∧
      RepresentsIntegralOperator (varSupSignedDyson μ K n t) (pr_dyson A 0 (n+1) t) := by
  induction n with
  | zero =>
    refine ⟨ENNReal.ofReal δ * R, fun t ht => ?_⟩
    have hi := varSup_time_rep (fun s => -A s) K ha.neg hm ht
      (fun s hs => (h s ⟨hs.1,hs.2.trans ht.2⟩).1)
      (fun s hs => (h s ⟨hs.1,hs.2.trans ht.2⟩).2)
    simpa only [varSupSignedDyson, pr_dyson, mul_one, intervalIntegral.integral_neg] using hi
  | succ n ih =>
    obtain ⟨S,ih⟩ := ih
    refine ⟨ENNReal.ofReal δ * (R*S), fun t ht => ?_⟩
    let B := pr_dyson A 0 (n+1)
    let L (s : ℝ) (x z : Phase) := ∫ y, K s x y * varSupSignedDyson μ K n s y z ∂μ
    have hl : Measurable (fun p : (ℝ × Phase × Phase) × Phase =>
        K p.1.1 p.1.2.1 p.2 * varSupSignedDyson μ K n p.1.1 p.2 p.1.2.2) :=
      (hm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd))).mul
        ((varSupSignedDyson_meas μ K hm n).comp
          (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd.snd)))
    have hp (s) (hs : s ∈ Icc 0 t) : s ∈ Icc 0 δ := ⟨hs.1,hs.2.trans ht.2⟩
    have hi := varSup_time_rep (fun s => -A s * B s) L
      (ha.neg.mul (pr_dyson_continuous ha 0 (n+1)))
      hl.stronglyMeasurable.integral_prod_right'.measurable ht
      (fun s hs => (h s (hp s hs)).1.comp (ih s (hp s hs)).1)
      (fun s hs => varSup_rep_comp (h s (hp s hs)).1.schur (ih s (hp s hs)).1.schur
        (h s (hp s hs)).2 (ih s (hp s hs)).2)
    rw [pr_dyson, varSupSignedDyson]
    have he : (fun s => -A s * B s) = (fun s => -(A s * B s)) := by
      funext s
      exact neg_mul (A s) (B s)
    rw [he, intervalIntegral.integral_neg] at hi
    exact hi

end RieszChaos.ProofsB
