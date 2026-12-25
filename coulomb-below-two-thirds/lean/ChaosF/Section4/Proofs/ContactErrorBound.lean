module
public import ChaosF.Section4.Proofs.ContactWorkSplit
public import ChaosF.Section2.Proofs.VirialSoftened

@[expose] public section
namespace ChaosF.Proofs
open Set Classical
set_option backward.isDefEq.respectTransparency false

/-- The scalar price, also used by the signed scalar estimate. -/
noncomputable def contactPrice {N : ℕ} (ε : ℝ) (Z : Config N) (i j : Fin N) : ℝ :=
  (charge N/ε)*Sparse.mu (‖(Z i).1-(Z j).1‖/ε)

theorem contact_price_nonneg {N : ℕ} (ε : ℝ) (hε : 0<ε) (Z : Config N) (i j : Fin N) :
    0≤contactPrice ε Z i j := by
  unfold contactPrice Sparse.mu RepulsiveChaos.charge
  positivity

/-- One spatial difference costs the same pair weight as the Hessian
transport term, so the fixed-set price estimate applies to both. -/
theorem contact_pair_length_bound {N : ℕ} (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (ε : ℝ) (hε : 0<ε)
    (Z : Config N) (i j : Fin N) :
    ‖(Z i).1-(Z j).1‖*‖contactPairForce ζ ε Z i j‖ ≤ 8*contactPrice ε Z i j := by
  let r := ‖(Z i).1-(Z j).1‖
  let q := charge N
  have hr : 0≤r := norm_nonneg _
  have hq : 0≤q := by unfold q RepulsiveChaos.charge; positivity
  have hh : 0<ε+r := by positivity
  unfold contactPairForce contactPrice Sparse.mu
  rw [norm_smul,Real.norm_of_nonneg hq]
  change r*(q*‖coreForce ζ ε ((Z i).1-(Z j).1)‖) ≤ 8*(q/ε*(1+r/ε)⁻¹)
  calc
    _ ≤ r*(q*(8/(ε+r)^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (coreForce_le_softened_proof ζ hζ hε _) hq) hr
    _ ≤ (ε+r)*(q*(8/(ε+r)^2)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by field_simp

/-- Error from the spatial part of the symmetrised work. -/
theorem contact_spatial_error_bound {N : ℕ} (ζ : ℝ → ℝ) (hζ : Cutoff ζ)
    (ε : ℝ) (hε : 0<ε) (U : Finset (Fin N)) (Z : Config N)
    (g : ℝ → Phase → ℝ) (u M : ℝ) (hM : 0≤M)
    (hLip : ∀ i∈U,∀ j∈U, ‖Work.Ag g u (Z i).1 (Z i).2-Work.Ag g u (Z j).1 (Z i).2‖ ≤
      M*‖(Z i).1-(Z j).1‖) :
    |∑ i∈U,∑ j∈U.filter (fun j=>i<j),
      (Work.Ag g u (Z i).1 (Z i).2-Work.Ag g u (Z j).1 (Z i).2) (contactPairForce ζ ε Z i j)| ≤
      8*M*(∑ i∈U,∑ j∈U.filter (fun j=>i<j),contactPrice ε Z i j) := by
  rw [← Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  calc
    _ ≤ ‖Work.Ag g u (Z i).1 (Z i).2-Work.Ag g u (Z j).1 (Z i).2‖ *
      ‖contactPairForce ζ ε Z i j‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (M*‖(Z i).1-(Z j).1‖)*‖contactPairForce ζ ε Z i j‖ :=
      mul_le_mul_of_nonneg_right (hLip i hi j (Finset.mem_filter.mp hj).1) (norm_nonneg _)
    _ = M*(‖(Z i).1-(Z j).1‖*‖contactPairForce ζ ε Z i j‖) := by ring
    _ ≤ M*(8*contactPrice ε Z i j) :=
      mul_le_mul_of_nonneg_left (contact_pair_length_bound ζ hζ ε hε Z i j) hM
    _ = _ := by ring

theorem contact_exterior_error_bound {N : ℕ} (ζ : ℝ → ℝ) (ε : ℝ) (U : Finset (Fin N))
    (Z : Config N) (g : ℝ → Phase → ℝ) (u M : ℝ)
    (hM : ∀ i∈U,‖Work.Ag g u (Z i).1 (Z i).2‖ ≤ M) :
    |∑ i∈U, Work.Ag g u (Z i).1 (Z i).2 (Work.acc ζ ε U Z i)| ≤
      M*∑ i∈U, ‖Work.acc ζ ε U Z i‖ := by
  rw [← Real.norm_eq_abs,Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi =>
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hM i hi) (norm_nonneg _)))

end ChaosF.Proofs
