module

public import VPFPChaos.Infra.Dynkin.Taylor
public import VPFPChaos.Infra.Dynkin.Remainder

/-!
# Analytic facts on the generator `genK`

Helper for `Formula.lean` (D9). The generator is written in closed form through the derivative
of `ψ` at `z` in the slot directions, which gives its joint continuity and a uniform bound.
Blueprint `harness/blueprint/DYNKIN.md`, section D9.
-/

@[expose] public section

namespace VPFPChaos.Dynkin

open CoulombCutoff MeasureTheory Filter Topology

variable {k : ℕ}

/-- The linear map placing a phase vector in the `i`-th slot of a configuration. -/
noncomputable def slotCLM (i : Fin k) : Phase →L[ℝ] (Fin k → Phase) :=
  ContinuousLinearMap.pi fun j =>
    if j = i then ContinuousLinearMap.id ℝ Phase else 0

theorem update_eq_add_slotCLM (z : Fin k → Phase) (i : Fin k) (y : Phase) :
    Function.update z i y = z + slotCLM i (y + -(z i)) := by
  funext j
  by_cases h : j = i
  · subst h
    simp [slotCLM]
  · simp [slotCLM, h]

/-- Derivative of the slot map at the current value of the slot. -/
theorem hasFDerivAt_slot {ψ : (Fin k → Phase) → ℝ} (hψ : Differentiable ℝ ψ)
    (z : Fin k → Phase) (i : Fin k) :
    HasFDerivAt (fun y : Phase => ψ (Function.update z i y))
      ((fderiv ℝ ψ z).comp (slotCLM i)) (z i) := by
  have h1 : HasFDerivAt (fun y : Phase => z + slotCLM i (y + -(z i))) (slotCLM i) (z i) := by
    have h := (slotCLM i).hasFDerivAt.comp (z i)
      ((hasFDerivAt_id (z i)).add_const (-(z i)))
    simp only [ContinuousLinearMap.comp_id] at h
    exact (h.const_add z)
  have hd : HasFDerivAt ψ (fderiv ℝ ψ z) (z + slotCLM i (z i + -(z i))) := by
    simpa using (hψ z).hasFDerivAt
  have h2 := hd.comp (z i) h1
  have e : (fun y : Phase => ψ (Function.update z i y))
      = fun y : Phase => ψ (z + slotCLM i (y + -(z i))) := by
    funext y
    rw [update_eq_add_slotCLM]
  rw [e]
  exact h2

/-- The velocity–gradient pairing in the `x`-slot is a derivative of `ψ` at `z`. -/
theorem inner_gradX {ψ : (Fin k → Phase) → ℝ} (hψ : Differentiable ℝ ψ)
    (z : Fin k → Phase) (i : Fin k) :
    inner ℝ (z i).2 (gradient (fun x => ψ (Function.update z i (x, (z i).2))) (z i).1)
      = fderiv ℝ ψ z (slotCLM i (ContinuousLinearMap.inl ℝ Pos Pos (z i).2)) := by
  have hp : HasFDerivAt (fun x : Pos => ((x, (z i).2) : Phase))
      (ContinuousLinearMap.inl ℝ Pos Pos) (z i).1 := by
    have h := ((ContinuousLinearMap.inl ℝ Pos Pos).hasFDerivAt (x := (z i).1)).add_const
      ((0 : Pos), (z i).2)
    simpa using h
  have hg := (hasFDerivAt_slot hψ z i).comp (z i).1 hp
  have e : (fun x : Pos => ψ (Function.update z i (x, (z i).2)))
      = (fun y : Phase => ψ (Function.update z i y)) ∘ fun x : Pos => ((x, (z i).2) : Phase) := rfl
  rw [e, real_inner_comm]
  unfold gradient
  rw [InnerProductSpace.toDual_symm_apply, hg.fderiv]
  rfl

/-- The velocity–gradient pairing in the `v`-slot is a derivative of `ψ` at `z`. -/
theorem inner_gradV {ψ : (Fin k → Phase) → ℝ} (hψ : Differentiable ℝ ψ)
    (z : Fin k → Phase) (i : Fin k) (β : Pos) :
    inner ℝ β (gradient (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2)
      = fderiv ℝ ψ z (slotCLM i (ContinuousLinearMap.inr ℝ Pos Pos β)) := by
  have hp : HasFDerivAt (fun v : Pos => (((z i).1, v) : Phase))
      (ContinuousLinearMap.inr ℝ Pos Pos) (z i).2 := by
    have h := ((ContinuousLinearMap.inr ℝ Pos Pos).hasFDerivAt (x := (z i).2)).add_const
      ((z i).1, (0 : Pos))
    simpa using h
  have hg := (hasFDerivAt_slot hψ z i).comp (z i).2 hp
  have e : (fun v : Pos => ψ (Function.update z i ((z i).1, v)))
      = (fun y : Phase => ψ (Function.update z i y)) ∘ fun v : Pos => (((z i).1, v) : Phase) := rfl
  rw [e, real_inner_comm]
  unfold gradient
  rw [InnerProductSpace.toDual_symm_apply, hg.fderiv]
  rfl

/-- Closed form of the generator in terms of the derivatives of `ψ` at `z`. -/
theorem genK_eq_closed {ψ : (Fin k → Phase) → ℝ} (hψ : ContDiff ℝ 2 ψ) (σ : ℝ)
    (z : Fin k → Phase) (β : Fin k → Pos) :
    genK σ ψ z β
      = ∑ i : Fin k, (fderiv ℝ ψ z (slotCLM i (ContinuousLinearMap.inl ℝ Pos Pos (z i).2))
          + fderiv ℝ ψ z (slotCLM i (ContinuousLinearMap.inr ℝ Pos Pos (β i))))
        + σ * ∑ i : Fin k, ∑ a : Fin 3, iteratedFDeriv ℝ 2 ψ z
          ![liftPV 0 (Pi.single i (EuclideanSpace.single a 1)),
            liftPV 0 (Pi.single i (EuclideanSpace.single a 1))] := by
  have hd : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  unfold genK
  simp only [inner_gradX hd, inner_gradV hd]
  rw [← sum_hessian_basis hψ z, Finset.mul_sum, Finset.sum_add_distrib]

theorem norm_slotCLM_inl_le (i : Fin k) (v : Pos) :
    ‖slotCLM i (ContinuousLinearMap.inl ℝ Pos Pos v)‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun j => ?_
  by_cases h : j = i
  · subst h
    simp [slotCLM, Prod.norm_def]
  · simp [slotCLM, h]

theorem norm_slotCLM_inr_le (i : Fin k) (β : Pos) :
    ‖slotCLM i (ContinuousLinearMap.inr ℝ Pos Pos β)‖ ≤ ‖β‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg β)).2 fun j => ?_
  by_cases h : j = i
  · subst h
    simp [slotCLM, Prod.norm_def]
  · simp [slotCLM, h]

/-- Joint continuity of the generator in the configuration and the drift. -/
theorem continuous_genK {ψ : (Fin k → Phase) → ℝ} (hψ : ContDiff ℝ 2 ψ) (σ : ℝ) :
    Continuous (fun q : (Fin k → Phase) × (Fin k → Pos) => genK σ ψ q.1 q.2) := by
  have hcD : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by norm_num)
  have hd1 : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (by norm_num)
  have hcD2 : Continuous (fderiv ℝ (fderiv ℝ ψ)) := hd1.continuous_fderiv (by norm_num)
  have e : (fun q : (Fin k → Phase) × (Fin k → Pos) => genK σ ψ q.1 q.2)
      = fun q => (∑ i : Fin k, (fderiv ℝ ψ q.1 (slotCLM i (ContinuousLinearMap.inl ℝ Pos Pos
          (q.1 i).2)) + fderiv ℝ ψ q.1 (slotCLM i (ContinuousLinearMap.inr ℝ Pos Pos (q.2 i)))))
        + σ * ∑ i : Fin k, ∑ a : Fin 3, iteratedFDeriv ℝ 2 ψ q.1
          ![liftPV 0 (Pi.single i (EuclideanSpace.single a 1)),
            liftPV 0 (Pi.single i (EuclideanSpace.single a 1))] :=
    funext fun q => genK_eq_closed hψ σ q.1 q.2
  rw [e]
  refine Continuous.add (continuous_finsetSum _ fun i _ => Continuous.add ?_ ?_) ?_
  · refine Continuous.clm_apply (hcD.comp continuous_fst) ?_
    exact (slotCLM i).continuous.comp ((ContinuousLinearMap.inl ℝ Pos Pos).continuous.comp
      (continuous_snd.comp ((continuous_apply i).comp continuous_fst)))
  · refine Continuous.clm_apply (hcD.comp continuous_fst) ?_
    exact (slotCLM i).continuous.comp ((ContinuousLinearMap.inr ℝ Pos Pos).continuous.comp
      ((continuous_apply i).comp continuous_snd))
  · refine continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun a _ => ?_)
    simp only [iteratedFDeriv_two_pair]
    exact ((hcD2.comp continuous_fst).clm_apply continuous_const).clm_apply continuous_const

/-- Uniform bound on the generator: `|genK| ≤ k K (M + C + 3|σ|)` when velocities are bounded by
`M` and drifts by `C`. -/
theorem abs_genK_le {ψ : (Fin k → Phase) → ℝ} {K : ℝ} (hψ : IsC3b ψ K) (σ : ℝ)
    (z : Fin k → Phase) (β : Fin k → Pos) {M C : ℝ} (hz : ∀ i, ‖(z i).2‖ ≤ M)
    (hβ : ∀ i, ‖β i‖ ≤ C) :
    |genK σ ψ z β| ≤ k * K * (M + C + 3 * |σ|) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hψ.bound0 0)
  rw [genK_eq_closed (hψ.contDiff.of_le (by norm_num)) σ z β]
  have hM : ∀ i, 0 ≤ M := fun i => (norm_nonneg _).trans (hz i)
  have hC : ∀ i, 0 ≤ C := fun i => (norm_nonneg _).trans (hβ i)
  have hA : ∀ i : Fin k, |fderiv ℝ ψ z (slotCLM i (ContinuousLinearMap.inl ℝ Pos Pos (z i).2))
      + fderiv ℝ ψ z (slotCLM i (ContinuousLinearMap.inr ℝ Pos Pos (β i)))| ≤ K * M + K * C := by
    intro i
    have h1 := abs_fderiv_le hψ z (slotCLM i (ContinuousLinearMap.inl ℝ Pos Pos (z i).2))
    have h2 := abs_fderiv_le hψ z (slotCLM i (ContinuousLinearMap.inr ℝ Pos Pos (β i)))
    have h1' := mul_le_mul_of_nonneg_left (norm_slotCLM_inl_le i (z i).2) hK
    have h2' := mul_le_mul_of_nonneg_left (norm_slotCLM_inr_le i (β i)) hK
    have h3 := hz i
    have h4 := hβ i
    have h5 : K * ‖(z i).2‖ ≤ K * M := mul_le_mul_of_nonneg_left h3 hK
    have h6 : K * ‖β i‖ ≤ K * C := mul_le_mul_of_nonneg_left h4 hK
    have := abs_add_le (fderiv ℝ ψ z (slotCLM i (ContinuousLinearMap.inl ℝ Pos Pos (z i).2)))
      (fderiv ℝ ψ z (slotCLM i (ContinuousLinearMap.inr ℝ Pos Pos (β i))))
    linarith
  have hL : |∑ i : Fin k, ∑ a : Fin 3, iteratedFDeriv ℝ 2 ψ z
      ![liftPV 0 (Pi.single i (EuclideanSpace.single a 1)),
        liftPV 0 (Pi.single i (EuclideanSpace.single a 1))]| ≤ 3 * k * K := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ i : Fin k, |∑ a : Fin 3, iteratedFDeriv ℝ 2 ψ z
        ![liftPV 0 (Pi.single i (EuclideanSpace.single a 1)),
          liftPV 0 (Pi.single i (EuclideanSpace.single a 1))]| ≤ 3 * K := by
      intro i
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hx : ∀ a : Fin 3, ‖liftPV (0 : Fin k → Pos) (Pi.single i (EuclideanSpace.single a 1))‖
          ≤ 1 := by
        intro a
        refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
        by_cases h : j = i
        · subst h
          simp [liftPV, Prod.norm_def]
        · simp [liftPV, h]
      have hb : ∀ a : Fin 3, |iteratedFDeriv ℝ 2 ψ z
          ![liftPV 0 (Pi.single i (EuclideanSpace.single a 1)),
            liftPV 0 (Pi.single i (EuclideanSpace.single a 1))]| ≤ K := by
        intro a
        refine (abs_iter2_le hψ z _ _).trans ?_
        have := mul_le_mul (hx a) (hx a) (norm_nonneg _) zero_le_one
        nlinarith [norm_nonneg (liftPV (0 : Fin k → Pos) (Pi.single i (EuclideanSpace.single a 1)))]
      have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hb a
      simpa [Finset.sum_const, Finset.card_univ] using this
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
    simpa [Finset.sum_const, Finset.card_univ, mul_comm, mul_left_comm, mul_assoc] using this
  have hT : |∑ i : Fin k, (fderiv ℝ ψ z (slotCLM i (ContinuousLinearMap.inl ℝ Pos Pos (z i).2))
      + fderiv ℝ ψ z (slotCLM i (ContinuousLinearMap.inr ℝ Pos Pos (β i))))|
      ≤ k * (K * M) + k * (K * C) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hA i
    simpa [Finset.sum_const, Finset.card_univ] using this
  have hsig : |σ * ∑ i : Fin k, ∑ a : Fin 3, iteratedFDeriv ℝ 2 ψ z
      ![liftPV 0 (Pi.single i (EuclideanSpace.single a 1)),
        liftPV 0 (Pi.single i (EuclideanSpace.single a 1))]| ≤ |σ| * (3 * k * K) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hL (abs_nonneg σ)
  have htri := abs_add_le (∑ i : Fin k, (fderiv ℝ ψ z (slotCLM i (ContinuousLinearMap.inl ℝ Pos Pos
      (z i).2)) + fderiv ℝ ψ z (slotCLM i (ContinuousLinearMap.inr ℝ Pos Pos (β i)))))
    (σ * ∑ i : Fin k, ∑ a : Fin 3, iteratedFDeriv ℝ 2 ψ z
      ![liftPV 0 (Pi.single i (EuclideanSpace.single a 1)),
        liftPV 0 (Pi.single i (EuclideanSpace.single a 1))])
  nlinarith [htri, hT, hsig]

end VPFPChaos.Dynkin
