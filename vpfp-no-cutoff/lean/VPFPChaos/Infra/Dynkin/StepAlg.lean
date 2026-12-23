module

public import VPFPChaos.Infra.Dynkin.Taylor

/-!
# Algebra of the one-step expansion (support for D8)

Pure algebra and calculus, no probability: the affine decomposition of `liftPV`, the partial
derivatives of `ψ` along one particle, and the identity
`genK σ ψ z β = fderiv ψ z (liftPV (velocities) β) + σ ∑ᵢ Δᵥᵢ ψ`.
-/

@[expose] public section

namespace VPFPChaos.Dynkin

open CoulombCutoff MeasureTheory
open scoped NNReal

variable {k : ℕ}

/-- The orthonormal basis `e₀, e₁, e₂` of `Pos = ℝ³`. -/
noncomputable abbrev eB : OrthonormalBasis (Fin 3) ℝ Pos := EuclideanSpace.basisFun (Fin 3) ℝ

theorem sliceCLM_apply' (i j : Fin k) (w : Pos) :
    sliceCLM i w j = (0, if j = i then w else 0) := by
  by_cases h : j = i
  · subst h
    simp [sliceCLM]
  · simp [sliceCLM, h]

/-- Second derivative of `ψ` along an affine slice. -/
theorem iteratedFDeriv_two_affine {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ψ : (Fin k → Phase) → ℝ} (hψ : ContDiff ℝ 2 ψ) (z : Fin k → Phase)
    (S : X →L[ℝ] (Fin k → Phase)) (x0 x : X) (m : Fin 2 → X) :
    iteratedFDeriv ℝ 2 (fun v => ψ (z + S (v - x0))) x m
      = iteratedFDeriv ℝ 2 ψ (z + S (x - x0)) (fun i => S (m i)) := by
  have h1 : (fun v : X => ψ (z + S (v - x0)))
      = fun v => ((fun y : Fin k → Phase => ψ (z + y)) ∘ S) (v + -x0) := by
    funext v
    simp [sub_eq_add_neg]
  have hc : ContDiff ℝ 2 (fun y : Fin k → Phase => ψ (z + y)) :=
    hψ.comp (contDiff_const.add contDiff_id)
  rw [h1, iteratedFDeriv_comp_add_right, ContinuousLinearMap.iteratedFDeriv_comp_right S hc _ (by norm_num),
    iteratedFDeriv_comp_add_left, sub_eq_add_neg]
  rfl


theorem liftPV_affine (h : ℝ) (v β : Fin k → Pos) (w : Fin k → Pos) :
    liftPV (fun i => h • v i) (fun i => h • β i + w i) = h • liftPV v β + liftPV 0 w := by
  funext i
  simp [liftPV, Prod.smul_mk, Prod.mk_add_mk]

theorem liftPV_split (a b : Fin k → Pos) : liftPV a b = liftPV a 0 + liftPV 0 b := by
  funext i
  simp [liftPV]

theorem liftPV_eq_sum (v β : Fin k → Pos) :
    liftPV v β = ∑ i : Fin k, liftPV (Pi.single i (v i)) (Pi.single i (β i)) := by
  funext j
  refine Prod.ext ?_ ?_ <;> simp [liftPV, Prod.fst_sum, Prod.snd_sum, Pi.single_apply]

/-- The `x`-direction of particle `i` in the configuration. -/
noncomputable def sliceXCLM (i : Fin k) : Pos →L[ℝ] (Fin k → Phase) :=
  ContinuousLinearMap.pi fun j =>
    ContinuousLinearMap.prod (if j = i then ContinuousLinearMap.id ℝ Pos else 0) (0 : Pos →L[ℝ] Pos)

theorem sliceXCLM_eq (i : Fin k) (a : Pos) : sliceXCLM i a = liftPV (Pi.single i a) 0 := by
  funext j
  by_cases h : j = i
  · subst h
    simp [sliceXCLM, liftPV]
  · simp [sliceXCLM, liftPV, h]

/-- The chain rule along one particle. -/
theorem fderiv_affine_slice {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ψ : (Fin k → Phase) → ℝ} (hψ : Differentiable ℝ ψ) (z : Fin k → Phase) (S : X →L[ℝ] (Fin k → Phase))
    (x0 a : X) :
    fderiv ℝ (fun x => ψ (z + S (x - x0))) x0 a = fderiv ℝ ψ z (S a) := by
  have hsub : HasFDerivAt (fun x : X => x - x0) (ContinuousLinearMap.id ℝ X) x0 :=
    (hasFDerivAt_id x0).sub_const x0
  have hS : HasFDerivAt (fun x => S (x - x0)) (S.comp (ContinuousLinearMap.id ℝ X)) x0 :=
    S.hasFDerivAt.comp x0 hsub
  have h1 : HasFDerivAt (fun x => z + S (x - x0)) S x0 := by
    have := hS.const_add z
    simpa using this
  have h2 := (hψ (z + S (x0 - x0))).hasFDerivAt.comp x0 h1
  have h3 : fderiv ℝ (fun x => ψ (z + S (x - x0))) x0 = (fderiv ℝ ψ (z + S (x0 - x0))).comp S :=
    h2.fderiv
  rw [h3]
  simp

theorem update_eq_sliceX (z : Fin k → Phase) (i : Fin k) (x : Pos) :
    Function.update z i (x, (z i).2) = z + sliceXCLM i (x - (z i).1) := by
  funext j
  by_cases h : j = i
  · subst h
    simp only [sliceXCLM]
    ext <;> simp
  · simp [sliceXCLM, h]

theorem update_eq_sliceV (z : Fin k → Phase) (i : Fin k) (y : Pos) :
    Function.update z i ((z i).1, y) = z + sliceCLM i (y - (z i).2) := by
  rw [sub_eq_add_neg]
  exact update_eq_add_sliceCLM z i y

theorem inner_gradient_real (f : Pos → ℝ) (x a : Pos) :
    inner ℝ a (gradient f x) = fderiv ℝ f x a := by
  rw [real_inner_comm]
  unfold gradient
  exact InnerProductSpace.toDual_symm_apply

theorem fderiv_liftPV_affine (ψ : (Fin k → Phase) → ℝ) (z : Fin k → Phase) (h : ℝ)
    (v β w : Fin k → Pos) :
    fderiv ℝ ψ z (liftPV (fun i => h • v i) (fun i => h • β i + w i))
      = h * fderiv ℝ ψ z (liftPV v β) + fderiv ℝ ψ z (liftPV 0 w) := by
  rw [liftPV_affine, map_add, map_smul, smul_eq_mul]

theorem fderiv_liftPV {ψ : (Fin k → Phase) → ℝ} (hψ : Differentiable ℝ ψ) (z : Fin k → Phase)
    (v β : Fin k → Pos) :
    fderiv ℝ ψ z (liftPV v β)
      = ∑ i : Fin k, (fderiv ℝ ψ z (sliceXCLM i (v i)) + fderiv ℝ ψ z (sliceCLM i (β i))) := by
  rw [liftPV_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [liftPV_split, map_add, ← sliceXCLM_eq, ← sliceCLM_eq]

/-- The generator is the first order part along the velocities plus `σ` times the Laplacian
in the velocities: `genK σ ψ z β = Dψ(z)[(v, β)] + σ ∑ᵢ Δᵥᵢψ`. -/
theorem genK_eq_fderiv {σ : ℝ} {ψ : (Fin k → Phase) → ℝ} (hψ : Differentiable ℝ ψ)
    (z : Fin k → Phase) (β : Fin k → Pos) :
    genK σ ψ z β = fderiv ℝ ψ z (liftPV (fun i => (z i).2) β)
      + σ * ∑ i : Fin k, Laplacian.laplacian (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2 := by
  rw [fderiv_liftPV hψ, Finset.mul_sum, ← Finset.sum_add_distrib]
  unfold genK
  refine Finset.sum_congr rfl fun i _ => ?_
  have hx : fderiv ℝ (fun x => ψ (Function.update z i (x, (z i).2))) (z i).1 (z i).2
      = fderiv ℝ ψ z (sliceXCLM i (z i).2) := by
    have : (fun x : Pos => ψ (Function.update z i (x, (z i).2)))
        = fun x => ψ (z + sliceXCLM i (x - (z i).1)) :=
      funext fun x => by rw [update_eq_sliceX]
    rw [this]
    exact fderiv_affine_slice hψ z (sliceXCLM i) (z i).1 (z i).2
  have hv : fderiv ℝ (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2 (β i)
      = fderiv ℝ ψ z (sliceCLM i (β i)) := by
    have : (fun v : Pos => ψ (Function.update z i ((z i).1, v)))
        = fun y => ψ (z + sliceCLM i (y - (z i).2)) :=
      funext fun y => by rw [update_eq_sliceV]
    rw [this]
    exact fderiv_affine_slice hψ z (sliceCLM i) (z i).2 (β i)
  rw [inner_gradient_real, inner_gradient_real, hx, hv]

theorem iteratedFDeriv_two_diag {ψ : (Fin k → Phase) → ℝ} (z : Fin k → Phase) (u : Fin k → Phase) :
    iteratedFDeriv ℝ 2 ψ z ![u, u] = fderiv ℝ (fderiv ℝ ψ) z u u := by
  rw [iteratedFDeriv_two_apply]
  simp

/-- The Laplacian in the velocity of particle `i` is the sum of the second derivatives of `ψ`
along the basis slices. -/
theorem laplacian_slice (ψ : (Fin k → Phase) → ℝ) (hψ : ContDiff ℝ 2 ψ) (z : Fin k → Phase)
    (i : Fin k) :
    Laplacian.laplacian (fun v : Pos => ψ (Function.update z i ((z i).1, v))) (z i).2
      = ∑ a : Fin 3, iteratedFDeriv ℝ 2 ψ z ![sliceCLM i (eB a), sliceCLM i (eB a)] := by
  have hf : (fun v : Pos => ψ (Function.update z i ((z i).1, v)))
      = fun v => ψ (z + sliceCLM i (v - (z i).2)) := by
    funext v
    rw [update_eq_sliceV]
  rw [hf, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ eB]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [iteratedFDeriv_two_affine hψ z (sliceCLM i) (z i).2 (z i).2, sub_self, map_zero, add_zero]
  congr 1
  funext j
  fin_cases j <;> rfl

/-- Expansion of a velocity-type vector in the basis of the particles. -/
theorem liftPV_zero_basis (w : Fin k → Pos) :
    liftPV 0 w = ∑ i : Fin k, ∑ a : Fin 3, inner ℝ (eB a) (w i) • sliceCLM i (eB a) := by
  have h1 : liftPV (0 : Fin k → Pos) w = ∑ i : Fin k, sliceCLM i (w i) := by
    funext j
    refine Prod.ext ?_ ?_
    · simp [liftPV, Prod.fst_sum, sliceCLM_apply', Finset.sum_apply]
    · simp [liftPV, Prod.snd_sum, sliceCLM_apply', Finset.sum_apply]
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← eB.sum_repr' (w i)]
  rw [map_sum]
  simp [map_smul]

/-- The quadratic form of `D²ψ` on a lifted noise vector. -/
theorem fderiv2_liftPV_zero (ψ : (Fin k → Phase) → ℝ) (z : Fin k → Phase) (w : Fin k → Pos) :
    fderiv ℝ (fderiv ℝ ψ) z (liftPV 0 w) (liftPV 0 w)
      = ∑ i : Fin k, ∑ a : Fin 3, ∑ j : Fin k, ∑ b : Fin 3,
          inner ℝ (eB a) (w i) * (inner ℝ (eB b) (w j)
            * fderiv ℝ (fderiv ℝ ψ) z (sliceCLM j (eB b)) (sliceCLM i (eB a))) := by
  rw [liftPV_zero_basis w]
  simp [map_sum, map_smul, Finset.mul_sum, smul_eq_mul]


/-- The generator in the basis of the particles. -/
theorem genK_eq_quadratic {σ : ℝ} {ψ : (Fin k → Phase) → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (z : Fin k → Phase) (β : Fin k → Pos) :
    genK σ ψ z β = fderiv ℝ ψ z (liftPV (fun i => (z i).2) β)
      + σ * ∑ i : Fin k, ∑ a : Fin 3,
          fderiv ℝ (fderiv ℝ ψ) z (sliceCLM i (eB a)) (sliceCLM i (eB a)) := by
  rw [genK_eq_fderiv (hψ.differentiable (by norm_num)) z β]
  congr 1
  simp only [laplacian_slice ψ hψ z, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  rw [iteratedFDeriv_two_diag]

/-- The ideal step polynomial: first order in the frozen drift, second order in the noise. -/
noncomputable def stepPoly (ψ : (Fin k → Phase) → ℝ) (z : Fin k → Phase) (β : Fin k → Pos)
    (h : ℝ) (Wn : Fin k → Pos) : ℝ :=
  fderiv ℝ ψ z (liftPV (fun i => h • (z i).2) (fun i => h • β i + Wn i))
    + (1 / 2) * iteratedFDeriv ℝ 2 ψ z ![liftPV 0 Wn, liftPV 0 Wn]

/-- Expansion of the step polynomial in the basis of the particles. -/
theorem stepPoly_decomp (ψ : (Fin k → Phase) → ℝ) (z : Fin k → Phase) (β : Fin k → Pos)
    (h : ℝ) (Wn : Fin k → Pos) :
    stepPoly ψ z β h Wn
      = h * fderiv ℝ ψ z (liftPV (fun i => (z i).2) β)
        + ∑ i : Fin k, ∑ a : Fin 3, inner ℝ (eB a) (Wn i) * fderiv ℝ ψ z (sliceCLM i (eB a))
        + (1 / 2) * ∑ i : Fin k, ∑ a : Fin 3, ∑ j : Fin k, ∑ b : Fin 3,
            inner ℝ (eB a) (Wn i) * (inner ℝ (eB b) (Wn j)
              * fderiv ℝ (fderiv ℝ ψ) z (sliceCLM j (eB b)) (sliceCLM i (eB a))) := by
  unfold stepPoly
  rw [fderiv_liftPV_affine, iteratedFDeriv_two_diag, fderiv2_liftPV_zero, liftPV_zero_basis]
  simp only [map_sum, map_smul, smul_eq_mul]

end VPFPChaos.Dynkin
