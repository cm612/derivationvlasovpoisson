module

public import ChaosF.Section7.Proofs.ArrWeightedBall
public import ChaosF.Section7.Proofs.ArrWeightedLaw
public import ChaosF.Section7.Proofs.ArrWeightedVariance

/-! # Instantaneous bounds for the weighted replacement envelope -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set

private theorem arr_weighted_instant_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} (w : Fin n → ℝ) (K : Fin n → Ω → ℝ)
    (hK : ∀ i j, Integrable (fun z => K i z * K j z) μ) :
    Integrable (fun z => (∑ i, w i * K i z)^2) μ := by
  have he (z : Ω) : (∑ i, w i * K i z)^2 =
      ∑ i, ∑ j, (w i * w j) * (K i z * K j z) := by
    rw [pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [he]
  exact integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => (hK i j).const_mul (w i * w j)

theorem arr_weighted_instant (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ s ∈ Icc 0 T, ∀ u ∈ Icc 0 T, ∀ d : ℝ, 0 < d → d ≤ 1 →
      ∀ (n : ℕ) (x : Fin n → Pos) (w : Fin n → ℝ) (W B : ℝ),
      (∀ i, 0 ≤ w i) → 0 ≤ B → ∑ i, w i ≤ W →
      (∀ y ≥ d, ∀ a : Pos,
        ∑ i ∈ Finset.univ.filter (fun i => ‖x i - a‖ ≤ y), w i ≤ W*y^3+B) →
      let F := fun z : Phase => ∑ i, w i * (1 / (d + ‖x i - (E.φ u s z).1‖)^2)
      (∀ z, 0 ≤ F z ∧ F z ≤ C*(W+B/d^2)) ∧
        Integrable (fun z => F z ^ 2) (RepulsiveChaos.markLaw E.f s) ∧
        (∫ z, F z ^ 2 ∂(RepulsiveChaos.markLaw E.f s)) ≤ C*W*(W+B/d) := by
  obtain ⟨A, hA, hlaw⟩ := arr_weighted_law T pad Cf cf
  let C := max 33 (80 * A)
  have hC : 0 < C := (by norm_num : (0 : ℝ) < 33).trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro E hE hT s hs u hu d hd hd₁ n x w W B hw hB ht h F
  let K := fun i (z : Phase) => 1 / (d + ‖x i - (E.φ u s z).1‖)^2
  let μ := RepulsiveChaos.markLaw E.f s
  have hW : 0 ≤ W := (Finset.sum_nonneg fun i _ => hw i).trans ht
  have hpair (i j : Fin n) :=
    hlaw E hE hT s hs u hu d hd (x i) (x j)
  refine ⟨?_, arr_weighted_instant_integrable μ w K (fun i j => (hpair i j).1), ?_⟩
  · intro z
    change 0 ≤ ∑ i, w i * K i z ∧ _
    refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (by dsimp [K]; positivity)), ?_⟩
    let a := (E.φ u s z).1
    have hball := arr_weighted_ball w (fun i => ‖x i - a‖) hw (fun _ => norm_nonneg _)
      hW hB hd hd₁ ht (fun y hy => h y hy a)
    calc
      F z = ∑ i, w i / (d + ‖x i - a‖)^2 := by simp only [F, a, mul_one_div]
      _ ≤ 33 * (W + B / d^2) := hball
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _)
        (add_nonneg hW (div_nonneg hB (sq_nonneg d)))
  · refine (arr_weighted_variance_potential μ x w K hA.le hw hB hd hd₁ ht
      (fun a y hy => h y hy a) (fun i j => (hpair i j).1) (fun i j => (hpair i j).2)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hW)
      (add_nonneg hW (div_nonneg hB hd.le))

end ChaosF.Proofs
