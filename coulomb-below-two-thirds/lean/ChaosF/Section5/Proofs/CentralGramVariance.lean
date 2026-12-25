module
public import ChaosF.Section5.Proofs.VisitGram

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Finset Classical Filter

/-- Weighted Schur bound with the diagonal included. -/
theorem central_gram_schur {ι : Type} (S : Finset ι) (D : ι→ℝ) (Γ : ι→ι→ℝ) (B : ℝ)
    (hΓ : ∀ i j,0≤Γ i j) (hsym : ∀ i j,Γ i j=Γ j i)
    (hrow : ∀ i∈S,∑ j∈S,Γ i j≤B) :
    ∑ i∈S,∑ j∈S,D i*D j*Γ i j≤B*∑ i∈S,(D i)^2 := by
  have hp (i j : ι) : D i*D j*Γ i j≤((D i)^2+(D j)^2)/2*Γ i j :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (D i-D j)]) (hΓ i j)
  have h := sum_le_sum fun i (_ : i∈S)=>sum_le_sum fun j (_ : j∈S)=>hp i j
  have he : ∑ i∈S,∑ j∈S,((D i)^2+(D j)^2)/2*Γ i j =
      ∑ i∈S,(D i)^2*(∑ j∈S,Γ i j) := by
    -- pull the second term through transposition
    have hs : (∑ i∈S,∑ j∈S,(D j)^2/2*Γ i j)=∑ i∈S,∑ j∈S,(D i)^2/2*Γ i j := by
      rw [sum_comm]
      exact sum_congr rfl fun i _=>sum_congr rfl fun j _=>by rw [hsym j i]
    -- prove directly using the expansion
    calc
      _ = (∑ i∈S,(D i)^2/2*∑ j∈S,Γ i j)+(∑ i∈S,∑ j∈S,(D j)^2/2*Γ i j) := by
        simp_rw [add_div,add_mul,sum_add_distrib,mul_sum]
      _ = 2*(∑ i∈S,(D i)^2/2*∑ j∈S,Γ i j) := by
        rw [hs]
        have hsum : (∑ i∈S,(D i)^2/2*∑ j∈S,Γ i j)=∑ i∈S,∑ j∈S,(D i)^2/2*Γ i j := by simp_rw [mul_sum]
        rw [←hsum]; ring
      _ = _ := by simp_rw [mul_sum]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
  rw [he] at h
  exact h.trans (by
    rw [mul_sum]
    exact sum_le_sum fun i hi=>(mul_le_mul_of_nonneg_left (hrow i hi) (sq_nonneg _)).trans_eq (by ring))

/-- Independent fresh marks: the single-column second moment is
controlled by the Gram matrix of the conditioned rows. -/
theorem central_gram_variance {α ι : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0<N) (S : Finset ι) (z : ι→α)
    (W : α→α→ℝ) (C U B : ℝ) (hC : 0≤C) (hU : 0≤U)
    (hWm : Measurable (Function.uncurry W)) (hWb : ∀ x y,0≤W x y ∧ W x y≤C)
    (D : ι→ℝ) (hD : ∀ i,0≤D i)
    (F : ι→α→ℝ) (hFm : ∀ i,Measurable (F i))
    (hFb : ∀ i y,|F i y|≤U*D i*W (z i) y)
    (hΓ : ∀ i∈S,∑ j∈S,visitGram μ N W (z i) (z j)≤B) :
    (N:ℝ)*(∫ y,(∑ i∈S,F i y)^2 ∂μ)≤U^2*B*∑ i∈S,(D i)^2 := by
  let V := fun i j=>visitGram μ N W (z i) (z j)
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have hVi (i j : ι) : 0≤V i j := mul_nonneg hn.le (integral_nonneg fun y=>mul_nonneg (hWb _ _).1 (hWb _ _).1)
  have hVs (i j : ι) : V i j=V j i := by unfold V visitGram; simp_rw [mul_comm (W (z i) _) (W (z j) _)]
  have hWm' (i : ι) : Measurable (W (z i)) := hWm.comp (measurable_const.prodMk measurable_id)
  have hI (i j : ι) : Integrable (fun y=>W (z i) y*W (z j) y) μ := by
    apply (integrable_const (C*C)).mono' ((hWm' i).mul (hWm' j)).aestronglyMeasurable
    filter_upwards [] with y
    change ‖W (z i) y*W (z j) y‖≤C*C
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hWb _ _).1 (hWb _ _).1)]
    exact mul_le_mul (hWb _ _).2 (hWb _ _).2 (hWb _ _).1 hC
  have hFI (i j : ι) : Integrable (fun y=>F i y*F j y) μ := by
    apply (integrable_const (U*D i*C*(U*D j*C))).mono' ((hFm i).mul (hFm j)).aestronglyMeasurable
    filter_upwards [] with y
    change ‖F i y*F j y‖≤U*D i*C*(U*D j*C)
    rw [Real.norm_eq_abs,abs_mul]
    have hi := (hFb i y).trans (mul_le_mul_of_nonneg_left (hWb _ _).2 (mul_nonneg hU (hD i)))
    have hj := (hFb j y).trans (mul_le_mul_of_nonneg_left (hWb _ _).2 (mul_nonneg hU (hD j)))
    exact mul_le_mul hi hj (abs_nonneg _) (mul_nonneg (mul_nonneg hU (hD i)) hC)
  have hIle (i j : ι) : (N:ℝ)*(∫ y,F i y*F j y ∂μ)≤U^2*D i*D j*V i j := by
    have hmul (y : α) : F i y*F j y≤(U^2*D i*D j)*(W (z i) y*W (z j) y) := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact (mul_le_mul (hFb i y) (hFb j y) (abs_nonneg _) (mul_nonneg (mul_nonneg hU (hD i)) (hWb _ _).1)).trans_eq (by ring)
    have hi := integral_mono (hFI i j) ((hI i j).const_mul _) hmul
    rw [integral_const_mul] at hi
    exact (mul_le_mul_of_nonneg_left hi hn.le).trans_eq (by unfold V visitGram; ring)
  have he : (fun y=>(∑ i∈S,F i y)^2)=(fun y=>∑ i∈S,∑ j∈S,F i y*F j y) := by
    funext y; rw [pow_two,sum_mul]; simp_rw [mul_sum]
  rw [he,integral_finsetSum S (fun i _=>integrable_finsetSum _ fun j _=>hFI i j)]
  simp_rw [integral_finsetSum S (fun j _=>hFI _ j),mul_sum]
  have hsum : (∑ i∈S,∑ j∈S,U^2*D i*D j*V i j)=U^2*(∑ i∈S,∑ j∈S,D i*D j*V i j) := by
    simp_rw [mul_sum]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
  calc
    _ ≤ ∑ i∈S,∑ j∈S,U^2*D i*D j*V i j := sum_le_sum fun i _=>sum_le_sum fun j _=>hIle i j
    _ = _ := hsum
    _ ≤ _ := (mul_le_mul_of_nonneg_left (central_gram_schur S D V B hVi hVs hΓ) (sq_nonneg U)).trans_eq (by simp only [←mul_sum]; ring)

end ChaosF.Proofs
