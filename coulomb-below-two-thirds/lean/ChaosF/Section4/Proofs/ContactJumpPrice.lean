module
public import ChaosF.Section4.Proofs.ContactJump
public import ChaosF.Section4.Proofs.ContactArithmetic

@[expose] public section
namespace ChaosF.Proofs
open Set Classical
set_option backward.isDefEq.respectTransparency false

/-- At a switch each label can be charged at most once for every other
label. No cancellation or sign assumption on individual jumps is used. -/
theorem contact_jump_price_sum {ι : Type*} [LinearOrder ι] (U : Finset ι)
    (price : ι→ι→ℝ) (K : ℝ) (k : ℝ) (J : ι→ℝ)
    (hcard : (U.card:ℝ)≤k) (hK : 0≤K)
    (hP : ∀ i∈U,∀ j∈U,price i j≤K)
    (hJ : ∀ j∈U,0≤J j) :
    ∑ i∈U,∑ j∈U.filter (fun j=>i<j),price i j*J j ≤
      K*k*∑ j∈U,J j := by
  calc
    _ ≤ ∑ i∈U,∑ j∈U.filter (fun j=>i<j),K*J j := by
      apply Finset.sum_le_sum
      intro i hi
      exact Finset.sum_le_sum fun j hj=>mul_le_mul_of_nonneg_right
        (hP i hi j (Finset.mem_filter.mp hj).1) (hJ j (Finset.mem_filter.mp hj).1)
    _ ≤ ∑ _i∈U,∑ j∈U,K*J j := by
      apply Finset.sum_le_sum
      intro i hi
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun j hj _=>mul_nonneg hK (hJ j hj))
    _ = (U.card:ℝ)*K*∑ j∈U,J j := by simp [Finset.mul_sum,nsmul_eq_mul]; ring
    _ ≤ _ := by
      have h : 0≤∑ j∈U,J j := Finset.sum_nonneg hJ
      simpa [mul_comm K (U.card:ℝ)] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcard hK) h

theorem contact_price_mu_le_one (ε : ℝ) (hε : 0<ε) (r : ℝ) (hr : 0≤r) :
    Sparse.mu (r/ε)≤1 := by
  unfold Sparse.mu
  exact inv_le_one_of_one_le₀ (by linarith [div_nonneg hr hε.le])

/-- The jump term in the scalar inequality for fixed membership. -/
theorem contact_work_jump_bound {N : ℕ} (P : Work.Pars) (hε : 0<P.ε) (U : Finset (Fin N))
    (γ : ℝ→Config N) (g : ℝ→Phase→ℝ) (J : Finset ℝ) (hcard : (U.card:ℝ)≤P.k) :
    ∑ t∈J,∑ i∈U,∑ l∈U.filter (fun l=>i<l),
      Work.s P N^2*Sparse.mu (‖(γ t i).1-(γ t l).1‖/P.ε) * ‖Work.jump g t (γ t l).1 (γ t l).2‖ ≤
        Work.s P N^2*P.k * ∑ t∈J,∑ l∈U,‖Work.jump g t (γ t l).1 (γ t l).2‖ := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t ht
  exact contact_jump_price_sum U
    (fun i l=>Work.s P N^2*Sparse.mu (‖(γ t i).1-(γ t l).1‖/P.ε))
    (Work.s P N^2) P.k (fun l=>‖Work.jump g t (γ t l).1 (γ t l).2‖)
    hcard (sq_nonneg _) (fun i hi l hl=>mul_le_of_le_one_right (sq_nonneg _)
      (contact_price_mu_le_one P.ε hε _ (norm_nonneg _))) (fun l hl=>show 0≤‖Work.jump g t (γ t l).1 (γ t l).2‖ from norm_nonneg (Work.jump g t (γ t l).1 (γ t l).2))

end ChaosF.Proofs
