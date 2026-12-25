module
public import RieszChaos.ProofsB.InfoData.PerturbBackwardGronwall
public import RieszChaos.ProofsB.InfoData.PerturbTopJet
public import RieszChaos.ProofsB.InfoData.PerturbParamFlowFirst

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter
open scoped Interval ContDiff

/-- Quantitative top-order backward path estimate. It suffices that
the differentiated equation is valid and the lower jets are bounded.
No norm over all phase points is put inside the Grönwall inequality:
it is applied at each actual terminal x separately. -/
theorem w1_backward_top_jet_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (k : ℕ) (hk : 2≤k)
    {t D : ℝ} (ht : 0≤t) (hD : 1≤D)
    (F Ψ : ℝ→E→E) (x : E) (a : ℝ→ℝ)
    (ha : ContinuousOn a (Icc 0 t)) (han : ∀ r∈Icc 0 t,0≤a r)
    (hreg : ∀ r∈Icc 0 t,ContDiffAt ℝ k (Ψ r) x ∧ ContDiffAt ℝ k (F r) (Ψ r x))
    (hlo : ∀ r∈Icc 0 t,∀ j : ℕ,1≤j→j<k→
      ‖iteratedFDeriv ℝ j (Ψ r) x‖≤D ∧ ‖iteratedFDeriv ℝ j (F r) (Ψ r x)‖≤D)
    (hfield : ∀ r∈Icc 0 t,‖iteratedFDeriv ℝ k (F r) (Ψ r x)‖≤a r)
    (hcont : ContinuousOn (fun r=>‖iteratedFDeriv ℝ k (Ψ r) x‖) (Icc 0 t))
    (hEq : ∀ s∈Icc 0 t,‖iteratedFDeriv ℝ k (Ψ s) x‖≤
      ∫ r in s..t,‖iteratedFDeriv ℝ k (F r ∘ Ψ r) x‖) :
    let K := (Fintype.card (OrderedFinpartition k):ℝ)*D^(k+1)
    ∀ s∈Icc 0 t,‖iteratedFDeriv ℝ k (Ψ s) x‖≤
      (∫ r in 0..t,K*(1+a r))*Real.exp (K*(t-s)) := by
  dsimp only
  let K := (Fintype.card (OrderedFinpartition k):ℝ)*D^(k+1)
  have hK : 0≤K := by unfold K; positivity
  let u := fun r=>‖iteratedFDeriv ℝ k (Ψ r) x‖
  let a' := fun r=>K*(1+a r)
  have ha' : ContinuousOn a' (Icc 0 t) := continuousOn_const.mul (continuousOn_const.add ha)
  have ha'n (r : ℝ) (hr : r∈Icc 0 t) : 0≤a' r := mul_nonneg hK (by linarith [han r hr])
  have hb (r : ℝ) (hr : r∈Icc 0 t) : ‖iteratedFDeriv ℝ k (F r ∘ Ψ r) x‖≤a' r+K*u r := by
    refine (w1_comp_linear_top hk x (hreg r hr).1 (hreg r hr).2 hD
      (fun j hj hjk=>(hlo r hr j hj hjk).1) (fun j hj hjk=>(hlo r hr j hj hjk).2)).trans ?_
    change K*(1+u r+‖iteratedFDeriv ℝ k (F r) (Ψ r x)‖)≤_
    unfold a'
    nlinarith [mul_le_mul_of_nonneg_left (hfield r hr) hK]
  have hback (s : ℝ) (hs : s∈Icc 0 t) : u s≤0+∫ r in s..t,(a' r+K*u r) := by
    rw [zero_add]
    refine (hEq s hs).trans ?_
    rw [intervalIntegral.integral_of_le hs.2,intervalIntegral.integral_of_le hs.2]
    refine integral_mono_of_nonneg (ae_of_all _ fun _=>norm_nonneg _)
      (((ha'.add (continuousOn_const.mul hcont)).mono (Icc_subset_Icc hs.1 le_rfl)).intervalIntegrable_of_Icc hs.2).1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr=>hb r ⟨hs.1.trans hr.1.le,hr.2⟩)
  intro s hs
  simpa [K,a',u] using w1_backward_integral_gronwall ht (show (0:ℝ)≤0 by norm_num)
    hK u a' hcont ha' (fun _ _=>norm_nonneg _) ha'n hback s hs

/-- The previous field's parameter derivative enters the first-order
backward equation only as an inhomogeneous source. This is the precise
scalar inequality used for the first joint jet. -/
theorem w1_backward_first_jet_bound {P X : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {t K : ℝ} (ht : 0≤t) (hK : 0≤K)
    (F Ψ : ℝ→P×X→X) (x : P×X) (a : ℝ→ℝ)
    (ha : ContinuousOn a (Icc 0 t)) (han : ∀ r∈Icc 0 t,0≤a r)
    (hreg : ∀ r∈Icc 0 t,DifferentiableAt ℝ (Ψ r) x ∧ DifferentiableAt ℝ (F r) (x.1,Ψ r x))
    (hfield : ∀ r∈Icc 0 t,‖fderiv ℝ (F r) (x.1,Ψ r x)‖≤a r)
    (hspatial : ∀ r∈Icc 0 t,‖fderiv ℝ (fun y=>F r (x.1,y)) (Ψ r x)‖≤K)
    (hcont : ContinuousOn (fun r=>‖fderiv ℝ (Ψ r) x‖) (Icc 0 t))
    (hEq : ∀ s∈Icc 0 t,‖fderiv ℝ (Ψ s) x‖≤
      1+∫ r in s..t,‖fderiv ℝ (fun q=>F r (q.1,Ψ r q)) x‖) :
    ∀ s∈Icc 0 t,‖fderiv ℝ (Ψ s) x‖≤(1+∫ r in 0..t,a r)*Real.exp (K*(t-s)) := by
  let u := fun r=>‖fderiv ℝ (Ψ r) x‖
  have hb (r : ℝ) (hr : r∈Icc 0 t) : ‖fderiv ℝ (fun q=>F r (q.1,Ψ r q)) x‖≤a r+K*u r := by
    refine (w1_fixed_parameter_first_comp (F r) (Ψ r) x (hreg r hr).2 (hreg r hr).1).trans ?_
    rw [w1_fixed_parameter_partial_deriv (F r) x.1 (Ψ r x) (hreg r hr).2]
    exact add_le_add (hfield r hr) (mul_le_mul_of_nonneg_right (hspatial r hr) (norm_nonneg _))
  have hback (s : ℝ) (hs : s∈Icc 0 t) : u s≤1+∫ r in s..t,(a r+K*u r) := by
    refine (hEq s hs).trans (add_le_add_right ?_ _)
    rw [intervalIntegral.integral_of_le hs.2,intervalIntegral.integral_of_le hs.2]
    refine integral_mono_of_nonneg (ae_of_all _ fun _=>norm_nonneg _)
      (((ha.add (continuousOn_const.mul hcont)).mono (Icc_subset_Icc hs.1 le_rfl)).intervalIntegrable_of_Icc hs.2).1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr=>hb r ⟨hs.1.trans hr.1.le,hr.2⟩)
  exact w1_backward_integral_gronwall ht zero_le_one hK u a hcont ha (fun _ _=>norm_nonneg _) han hback

end RieszChaos.ProofsB
