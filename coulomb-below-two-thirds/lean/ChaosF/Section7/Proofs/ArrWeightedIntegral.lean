module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.ArrWeightedInstant
public import ChaosF.Section7.Proofs.ArrWeightedTime

/-! # Uniform time-integrated estimates for the weighted envelope -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set

theorem arr_weighted_integral (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ s ∈ Icc 0 T, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
      ∀ d : ℝ, 0 < d → d ≤ 1 →
      ∀ (n : ℕ) (x : Fin n → ℝ → Pos) (w : Fin n → ℝ) (W B : ℝ),
      (∀ i, Continuous (x i)) → (∀ i, 0 ≤ w i) → 0 ≤ B → ∑ i, w i ≤ W →
      (∀ u ∈ Icc a b, ∀ y ≥ d, ∀ X : Pos,
        ∑ i ∈ Finset.univ.filter (fun i => ‖x i u-X‖ ≤ y), w i ≤ W*y^3+B) →
      let G := fun z : Phase => ∫ u in a..b,
        ∑ i, w i * (1 / (d + ‖x i u - (E.φ u s z).1‖)^2)
      (∀ z, 0 ≤ G z ∧ G z ≤ (b-a)*(C*(W+B/d^2))) ∧
        Integrable (fun z => G z ^ 2) (RepulsiveChaos.markLaw E.f s) ∧
        (∫ z, G z ^ 2 ∂(RepulsiveChaos.markLaw E.f s)) ≤ (b-a)^2*(C*W*(W+B/d)) := by
  obtain ⟨C, hC, hinstant⟩ := arr_weighted_instant T pad Cf cf
  refine ⟨C, hC, ?_⟩
  intro E hE hT s hs a b ha hab hb d hd hd₁ n x w W B hx hw hB ht h G
  have hphysical {u : ℝ} (hu : u ∈ Icc a b) : u ∈ Icc 0 T :=
    ⟨ha.trans hu.1, hu.2.trans hb⟩
  have hpad {u : ℝ} (hu : u ∈ Icc 0 T) : u ∈ paddedWindow E.T pad := by
    have hp := hE.data.pad_pos
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  let μ := RepulsiveChaos.markLaw E.f s
  have : IsProbabilityMeasure μ :=
    (dns_markLaw_facts hE.data.toDensData s (hpad hs)).1
  let τ := fun u : ℝ => max a (min b u)
  have hτ : Continuous τ := continuous_const.max (continuous_const.min continuous_id)
  have hτmem (u : ℝ) : τ u ∈ Icc a b :=
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hτeq (u : ℝ) (hu : u ∈ Icc a b) : τ u = u := by
    exact (congrArg (max a) (min_eq_right hu.2)).trans (max_eq_right hu.1)
  let Φ := fun p : ℝ × Phase => E.φ (τ p.1) s p.2
  have hΦ : Continuous Φ :=
    hE.flow.joint_continuous.comp_continuous
      ((hτ.comp continuous_fst).prodMk (continuous_const.prodMk continuous_snd))
      (fun p => ⟨hpad (hphysical (hτmem p.1)), hpad hs, mem_univ _⟩)
  let F := fun u (z : Phase) => ∑ i, w i * (1 / (d + ‖x i u - (Φ (u,z)).1‖)^2)
  have hF : Measurable (Function.uncurry F) := by
    change Measurable (fun p : ℝ × Phase => ∑ i, w i *
       (1 / (d + ‖x i p.1 - (Φ p).1‖)^2))
    apply Finset.measurable_sum
    intro i _
    have hxi : Measurable (fun p : ℝ × Phase => x i p.1) :=
      ((hx i).comp continuous_fst).measurable
    have hpos := hΦ.fst.measurable
    fun_prop
  have hFeq (u : ℝ) (hu : u ∈ Icc a b) (z : Phase) :
      F u z = ∑ i, w i * (1 / (d + ‖x i u - (E.φ u s z).1‖)^2) := by
    simp only [F, Φ, hτeq u hu]
  have hinst (u : ℝ) (hu : u ∈ Ioc a b) :=
    hinstant E hE hT s hs u (hphysical ⟨hu.1.le,hu.2⟩) d hd hd₁ n (fun i => x i u)
      w W B hw hB ht (h u ⟨hu.1.le,hu.2⟩)
  have hW : 0 ≤ W := (Finset.sum_nonneg fun i _ => hw i).trans ht
  have hM : 0 ≤ C * (W + B/d^2) :=
    mul_nonneg hC.le (add_nonneg hW (div_nonneg hB (sq_nonneg d)))
  have hpoint (u : ℝ) (hu : u ∈ Ioc a b) (z : Phase) :
      0 ≤ F u z ∧ F u z ≤ C * (W + B / d^2) := by
    rw [hFeq u ⟨hu.1.le,hu.2⟩]
    exact (hinst u hu).1 z
  have hmoment (u : ℝ) (hu : u ∈ Ioc a b) :
      (∫ z, (F u z)^2 ∂μ) ≤ C*W*(W+B/d) := by
    simp_rw [hFeq u ⟨hu.1.le,hu.2⟩]
    exact (hinst u hu).2.2
  have heq : (fun z => ∫ u in a..b, F u z) = G := by
    funext z
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hab] at hu
    exact hFeq u hu z
  have hbound := arr_weighted_time μ F hab hM hF hpoint hmoment
  dsimp only at hbound
  simp_rw [congrFun heq] at hbound
  exact hbound

end ChaosF.Proofs
