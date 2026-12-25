module
public import ChaosF.Section7.Proofs.SignedClippedImpulse

@[expose] public section
namespace ChaosF.S7
open S6 Set

/-- The discarded receiver mass is paid at the clipping cap; the
outside-source sum itself does not lose any marks when a receiver is cut. -/
theorem signed_placement_cut_loss {F : Pred} {N m : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (Z : Config N) (Q : Set Phase)
    (w : (Fin (m+1) → Fin N) → ℝ) (hw : ∀ t, 0≤w t)
    (B : ℝ) :
    open Classical in
    let I := Finset.univ.filter (fun t : Fin (m+1) → Fin N => Function.Injective t)
    let w' := fun t => if Z (t 0)∈Q then 0 else w t
    (∑ t∈I, if Z (t 0)∈Q then w t else 0)≤B →
    ∀ k : ℕ, (∑ t∈I, w t*‖Jhat F L χ Z (t 0)‖^k) ≤
      (∑ t∈I, w' t*‖Jhat F L χ Z (t 0)‖^k)+(T0 L)^k*B := by
  classical
  dsimp only
  intro hcut k
  let I := Finset.univ.filter (fun t : Fin (m+1) → Fin N => Function.Injective t)
  let w' := fun t => if Z (t 0)∈Q then 0 else w t
  let w'' := fun t => if Z (t 0)∈Q then w t else 0
  have hp : 0≤T0 L := by unfold T0 scGam powScale Restart.sq; positivity
  have hcap (i) : ‖Jhat F L χ Z i‖≤T0 L := (signed_rproj_norm (T0 L) hp _).trans_le (min_le_left _ _)
  calc
    (∑ t∈I, w t*‖Jhat F L χ Z (t 0)‖^k) =
        (∑ t∈I, w' t*‖Jhat F L χ Z (t 0)‖^k) +
          (∑ t∈I, w'' t*‖Jhat F L χ Z (t 0)‖^k) := by
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t _
      by_cases hz : Z (t 0)∈Q <;> simp [w',w'',hz]
    _ ≤ (∑ t∈I, w' t*‖Jhat F L χ Z (t 0)‖^k) +
        ∑ t∈I, (T0 L)^k*w'' t := by
      apply add_le_add le_rfl
      apply Finset.sum_le_sum
      intro t _
      rw [mul_comm ((T0 L)^k) (w'' t)]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hcap _) k) ?_
      by_cases hz : Z (t 0)∈Q <;> simp [w'',hz,hw]
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcut (pow_nonneg hp _))

end ChaosF.S7
