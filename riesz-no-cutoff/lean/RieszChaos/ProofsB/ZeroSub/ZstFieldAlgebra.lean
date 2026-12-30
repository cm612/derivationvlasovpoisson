module

public import RieszChaos.ProofsB.VarSup.ProcessFieldAlgebra

@[expose] public section

namespace RieszChaos.ProofsB

/-- Recentring the force and its first projection changes only the one-body remainder. -/
theorem zst_field_algebra_change (α : ℝ) (f ρ : ℝ → Phase → ℝ) (s : ℝ)
    (g : Phase → Pos →L[ℝ] ℝ) (c d : Phase → ℝ) {n : ℕ} (hn : 0 < n) (Z : Config n)
    {B E L : ℝ} (hB : 0 ≤ B)
    (hg : ∀ x, ‖g x‖ ≤ B) (hd : ∀ x, |d x| ≤ B)
    (hE : ∀ x, ‖rieszField α ρ s x‖ ≤ E)
    (hδE : ∀ x, ‖rieszField α ρ s x - rieszField α f s x‖ ≤ (n : ℝ)⁻¹ * L)
    (hδc : ∀ x, |c x - d x| ≤ (n : ℝ)⁻¹ * L) :
    |(n : ℝ)^(-(1/2 : ℝ)) * (∑ i, (c (Z i) + g (Z i)
      (RieszChaos.rieszAcceleration α Z i - rieszField α f s (position (Z i)))))| ≤
      |(n : ℝ)^(-(3/2 : ℝ)) *
        pairSumFin (fun x y => g x (linearisedForceKernel α ρ s x y) + d y) Z| +
      (n : ℝ)^(-(1/2 : ℝ)) * (B + B * E + L + B * L) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let w := (n : ℝ)^(-(1/2 : ℝ))
  let v := (n : ℝ)^(-(3/2 : ℝ))
  let D (x : Phase) := d x - g x (rieszField α ρ s (position x))
  let R (x : Phase) := c x - d x +
    g x (rieszField α ρ s (position x) - rieszField α f s (position x))
  let P := v * pairSumFin (fun x y => g x (linearisedForceKernel α ρ s x y) + d y) Z
  have hw : 0 ≤ w := Real.rpow_nonneg hnR.le _
  have hv : 0 ≤ v := Real.rpow_nonneg hnR.le _
  have hvw : v * (n : ℝ) = w := by
    simpa only [v,w,show -(3/2 : ℝ) + 1 = -(1/2 : ℝ) by norm_num,Real.rpow_one] using
      (Real.rpow_add hnR (-(3/2 : ℝ)) 1).symm
  have hd' (x : Phase) : |D x| ≤ B + B * E := by
    have hg' : |g x (rieszField α ρ s (position x))| ≤ B * E := by
      rw [← Real.norm_eq_abs]
      exact ((g x).le_opNorm _).trans (mul_le_mul (hg x) (hE _) (norm_nonneg _) hB)
    exact (abs_sub _ _).trans (add_le_add (hd x) hg')
  have hr' (x : Phase) : |R x| ≤ (n : ℝ)⁻¹ * (L + B * L) := by
    have hg' : |g x (rieszField α ρ s (position x) - rieszField α f s (position x))| ≤
        B * ((n : ℝ)⁻¹ * L) := by
      rw [← Real.norm_eq_abs]
      exact ((g x).le_opNorm _).trans (mul_le_mul (hg x) (hδE _) (norm_nonneg _) hB)
    exact (abs_add_le _ _).trans ((add_le_add (hδc x) hg').trans_eq (by ring))
  have hsum (a : Phase → ℝ) (C : ℝ) (h : ∀ x, |a x| ≤ C) :
      |∑ i, a (Z i)| ≤ (n : ℝ) * C := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h (Z i)).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hD : |v * ∑ i, D (Z i)| ≤ w * (B + B * E) := by
    rw [abs_mul, abs_of_nonneg hv, ← hvw, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hsum D _ hd') hv
  have hR : |w * ∑ i, R (Z i)| ≤ w * (L + B * L) := by
    rw [abs_mul, abs_of_nonneg hw]
    refine mul_le_mul_of_nonneg_left ((hsum R _ hr').trans_eq ?_) hw
    rw [← mul_assoc, mul_inv_cancel₀ hnR.ne', one_mul]
  have heq : (∑ i, (c (Z i) + g (Z i) (RieszChaos.rieszAcceleration α Z i -
      rieszField α f s (position (Z i))))) =
      (∑ i, (d (Z i) + g (Z i) (RieszChaos.rieszAcceleration α Z i -
        rieszField α ρ s (position (Z i))))) + ∑ i, R (Z i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [R]
    simp only [map_sub]
    ring
  change |w * _| ≤ |P| + w * _
  rw [heq, mul_add, varSup_field_algebra α ρ s g d hn Z]
  change |P + v * (∑ i, D (Z i)) + w * (∑ i, R (Z i))| ≤ _
  calc
    _ ≤ |P| + |v * (∑ i, D (Z i))| + |w * ∑ i, R (Z i)| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ |P| + w * (B + B * E) + w * (L + B * L) := add_le_add (add_le_add_right hD _) hR
    _ = _ := by ring

#print axioms zst_field_algebra_change

end RieszChaos.ProofsB
