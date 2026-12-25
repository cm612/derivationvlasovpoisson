module
public import RepulsiveChaos.Stress.Rest.Removable.RemovalGrad
public import RepulsiveChaos.Stress.Rest.Growing.Defs

/-! # Removable work: sums over bumps and pairs (blueprint `R5`, algebra and continuity).

* `velGrad_continuous`: the velocity gradient of a `C¹` function on `ℝ × Phase` is jointly continuous.
* `nominal_inner_eq`: pairing of the velocity gradient of the nominal majorant with a vector is the sum over bumps.
* `pair_antisym_sum`: the internal pair sum of the velocity gradients is the signed growing work integrand. -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set

/-- Joint continuity of the velocity gradient of a `C¹` function. -/
theorem velGrad_continuous (H : ℝ × Phase → ℝ) (hH : ContDiff ℝ 1 H) :
    Continuous (fun tz : ℝ × Phase => velGrad H tz.1 tz.2) := by
  let Λ : Pos →L[ℝ] (ℝ × Phase) :=
    (0 : Pos →L[ℝ] ℝ).prod ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos))
  have hφ : ∀ (t : ℝ) (z : Phase), HasFDerivAt (fun v : Pos => ((t, (z.1, v)) : ℝ × Phase)) Λ z.2 := by
    intro t z
    exact (hasFDerivAt_const t z.2).prodMk ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))
  have hfd : ∀ (t : ℝ) (z : Phase),
      fderiv ℝ (fun v : Pos => H (t, (z.1, v))) z.2 = (fderiv ℝ H (t, z)).comp Λ := by
    intro t z
    have hdiffH : DifferentiableAt ℝ H (t, z) := (hH.differentiable (by norm_num)) _
    exact (hdiffH.hasFDerivAt.comp z.2 (hφ t z)).fderiv
  have hcont : Continuous (fun tz : ℝ × Phase => (fderiv ℝ H tz).comp Λ) :=
    (hH.continuous_fderiv (by norm_num)).clm_comp continuous_const
  have heq : (fun tz : ℝ × Phase => velGrad H tz.1 tz.2) =
      fun tz => (InnerProductSpace.toDual ℝ Pos).symm ((fderiv ℝ H tz).comp Λ) := by
    funext tz
    unfold velGrad gradient
    rw [hfd]
  rw [heq]
  exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp hcont

/-- The pairing of the velocity gradient of the nominal majorant with `e` is the sum over the bumps. -/
theorem nominal_inner_eq (Tn t : ℝ) (b : RemovableBumps) (z : Phase) (e : Pos) :
    inner ℝ (velGrad (nominalRemovableMajorant Tn b) t z) e =
      ∑ α, if t < b.removal α then
        fderiv ℝ (fun u : Pos => positiveBump (freeCoordinate Tn t (z.1, u) - b.center α)) z.2 e else 0 := by
  have h1 : inner ℝ (velGrad (nominalRemovableMajorant Tn b) t z) e =
      fderiv ℝ (fun v : Pos => nominalRemovableMajorant Tn b (t, (z.1, v))) z.2 e := inner_gradient_left
  rw [h1]
  exact nominal_fderiv_eq Tn t b z.1 z.2 e

/-- Finite antisymmetry identity: the internal pair sum of the velocity gradients is the signed pair sum. -/
theorem pair_antisym_sum {n : ℕ} (M : Finset (Fin n)) (F : Fin n → Fin n → ℝ) (N : Fin n → Fin n → Pos)
    (G : Fin n → Pos) (hF : ∀ i j, F i j = F j i) (hN : ∀ i j, N i j = -N j i) :
    ∑ i ∈ M, inner ℝ (G i) (∑ j ∈ M.filter (fun j => i ≠ j), F i j • N i j) =
      ∑ i ∈ M, ∑ j ∈ M.filter (fun j => i < j), F i j * inner ℝ (N i j) (G i - G j) := by
  have hL : ∀ i ∈ M, inner ℝ (G i) (∑ j ∈ M.filter (fun j => i ≠ j), F i j • N i j) =
      ∑ j ∈ M, if i ≠ j then F i j * inner ℝ (N i j) (G i) else 0 := by
    intro i _
    rw [inner_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    split_ifs with h
    · rw [inner_smul_right, real_inner_comm (N i j) (G i)]
    · rfl
  have hR : ∀ i ∈ M, ∑ j ∈ M.filter (fun j => i < j), F i j * inner ℝ (N i j) (G i - G j) =
      ∑ j ∈ M, if i < j then F i j * (inner ℝ (N i j) (G i) - inner ℝ (N i j) (G j)) else 0 := by
    intro i _
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    split_ifs with h
    · rw [inner_sub_right]
    · rfl
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR]
  have key1 : ∑ i ∈ M, ∑ j ∈ M, (if i < j then F i j * inner ℝ (N i j) (G j) else 0) =
      -∑ i ∈ M, ∑ j ∈ M, (if j < i then F i j * inner ℝ (N i j) (G i) else 0) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    by_cases h : y < x
    · simp only [h, if_true, ite_true]
      rw [hF y x, hN y x, inner_neg_left]
      ring
    · simp only [h, if_false, ite_false, neg_zero]
  have split1 : ∀ i j : Fin n, (if i ≠ j then F i j * inner ℝ (N i j) (G i) else 0) =
      (if i < j then F i j * inner ℝ (N i j) (G i) else 0) +
        (if j < i then F i j * inner ℝ (N i j) (G i) else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.2 h.le]
  have split2 : ∀ i j : Fin n, (if i < j then F i j * (inner ℝ (N i j) (G i) - inner ℝ (N i j) (G j)) else 0) =
      (if i < j then F i j * inner ℝ (N i j) (G i) else 0) -
        (if i < j then F i j * inner ℝ (N i j) (G j) else 0) := by
    intro i j
    split_ifs <;> ring
  simp only [split1, split2, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith [key1]

end RepulsiveChaos
end
