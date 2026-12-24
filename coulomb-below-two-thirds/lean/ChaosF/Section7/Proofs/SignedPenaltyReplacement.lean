module

public import ChaosF.Section7.Proofs.SignedClippedImpulse

@[expose] public section
namespace ChaosF.S7

/-- Replacing a single independent source in all receiver sums costs
the sum of the old and new clipped-source envelopes. Centering constants
are unchanged, and receiver placement weights are held fixed. -/
theorem signed_penalty_replacement {ι κ Ω : Type*} [Fintype ι] [Fintype κ]
    (T : ℝ) (hT : 0 ≤ T) (π : ι → ℝ) (hπ : ∀ i, 0 ≤ π i)
    (X : ι → κ → Ω → Phase) (G : ι → κ → Ω → ℝ)
    (hX : ∀ i j z, ‖X i j z‖ ≤ G i j z) (c : ι → Phase)
    (j : κ) (Z Z' : κ → Ω) (hZ : ∀ k, k ≠ j → Z k = Z' k) :
    let B := fun Z : κ → Ω => ∑ i, π i * signedHuber T
      ‖(∑ k, rproj T (X i k (Z k))) - c i‖
    let E := fun z : Ω => ∑ i, π i * min T (G i j z)
    |B Z-B Z'| ≤ (2*T)*(E (Z j)+E (Z' j)) := by
  classical
  let Y := fun i (W : κ → Ω) => (∑ k, rproj T (X i k (W k))) - c i
  let Q := fun z : Ω => ∑ i, π i * min T (G i j z)
  have hz (i : ι) : Y i Z-Y i Z' = rproj T (X i j (Z j))-rproj T (X i j (Z' j)) := by
    unfold Y
    rw [sub_sub_sub_cancel_right,←Finset.sum_sub_distrib]
    exact Finset.sum_eq_single j (fun k _ hk => by rw [hZ k hk,sub_self])
      (fun h => (h (Finset.mem_univ j)).elim)
  have hb (i : ι) : ‖Y i Z-Y i Z'‖ ≤ min T (G i j (Z j)) + min T (G i j (Z' j)) := by
    rw [hz]
    exact (norm_sub_le _ _).trans (add_le_add (by
      rw [signed_rproj_norm T hT]
      exact min_le_min le_rfl (hX _ _ _)) (by
      rw [signed_rproj_norm T hT]
      exact min_le_min le_rfl (hX _ _ _)))
  change |(∑ i, π i*signedHuber T ‖Y i Z‖) -
    (∑ i, π i*signedHuber T ‖Y i Z'‖)| ≤ (2*T)*(Q (Z j)+Q (Z' j))
  rw [←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |π i*signedHuber T ‖Y i Z‖-π i*signedHuber T ‖Y i Z'‖| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, π i * ((2*T)*(min T (G i j (Z j))+min T (G i j (Z' j)))) := by
      apply Finset.sum_le_sum
      intro i _
      rw [←mul_sub,abs_mul,abs_of_nonneg (hπ i)]
      exact mul_le_mul_of_nonneg_left ((signed_huber_lipschitz T hT _ _).trans
        (mul_le_mul_of_nonneg_left (hb i) (by positivity))) (hπ i)
    _ = _ := by
      unfold Q
      rw [←Finset.sum_add_distrib,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring

end ChaosF.S7
