module

public import VPFPChaos.Setting.Forward
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Taylor expansion and the Laplacian as a sum of second derivatives

Blueprint `harness/blueprint/DYNKIN.md`, section D5. The class `IsC3b` of test functions on `k`
particles, the lift `liftPV` of position and velocity increments, the second order Taylor
estimate `taylor2`, the generator `genK` of the `k`-particle subsystem, and the identities
`sum_hessian_basis` (Laplacian in the velocities as a sum of second derivatives along the
velocity basis) and `genK_split` (affinity in the drift).

Main declarations: `IsC3b`, `liftPV`, `taylor2`, `genK`, `genK_eq_configGen`,
`sum_hessian_basis`, `genK_split`.
-/

@[expose] public section

namespace VPFPChaos.Dynkin

open CoulombCutoff MeasureTheory
open scoped NNReal

/-- `C^3` test function on `k` particles with bounds `K` on `ψ` and on its derivatives. -/
structure IsC3b {k : ℕ} (ψ : (Fin k → Phase) → ℝ) (K : ℝ) : Prop where
  contDiff : ContDiff ℝ 3 ψ
  bound0 : ∀ z, |ψ z| ≤ K
  bound1 : ∀ z, ‖fderiv ℝ ψ z‖ ≤ K
  bound2 : ∀ z, ‖iteratedFDeriv ℝ 2 ψ z‖ ≤ K
  bound3 : ∀ z, ‖iteratedFDeriv ℝ 3 ψ z‖ ≤ K

/-- Pairs of position and velocity increments, as an element of the configuration space. -/
def liftPV {k : ℕ} (a b : Fin k → Pos) : Fin k → Phase := fun i => (a i, b i)

/-- The `n`-th derivative of a restriction to a line `τ ↦ z + τ • Δ`. -/
theorem iteratedDeriv_line {k : ℕ} {ψ : (Fin k → Phase) → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (z Δ : Fin k → Phase) {n : ℕ} (hn : n ≤ 3) (τ : ℝ) :
    iteratedDeriv n (fun τ : ℝ => ψ (z + τ • Δ)) τ = iteratedFDeriv ℝ n ψ (z + τ • Δ) (fun _ => Δ) := by
  set L : ℝ →L[ℝ] (Fin k → Phase) := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) Δ
    with hL
  have hLx : ∀ t : ℝ, L t = t • Δ := fun t => by simp [hL]
  have hf : ContDiff ℝ 3 (fun v : Fin k → Phase => ψ (z + v)) :=
    hψ.comp (contDiff_const.add contDiff_id)
  have hφ : (fun τ : ℝ => ψ (z + τ • Δ)) = (fun v : Fin k → Phase => ψ (z + v)) ∘ L :=
    funext fun t => by simp [hLx]
  rw [hφ, iteratedDeriv_eq_iteratedFDeriv, ContinuousLinearMap.iteratedFDeriv_comp_right L hf τ (i := n) (by exact_mod_cast hn),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left]
  simp only [hLx, one_smul]

/-- The one-dimensional Taylor estimate of order two with the Lagrange remainder. -/
theorem taylor1d {φ : ℝ → ℝ} (hφ : ContDiff ℝ 3 φ) {M : ℝ}
    (hM : ∀ y, |iteratedDeriv 3 φ y| ≤ M) :
    |φ 1 - φ 0 - iteratedDeriv 1 φ 0 - (1 / 2) * iteratedDeriv 2 φ 0| ≤ M / 6 := by
  have hu : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have huniq : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) 1) := by
    rw [hu]
    exact uniqueDiffOn_Icc zero_lt_one
  have hconv : ∀ n : ℕ, n ≤ 3 → ∀ y ∈ Set.uIcc (0 : ℝ) 1,
      iteratedDerivWithin n φ (Set.uIcc 0 1) y = iteratedDeriv n φ y := fun n hn y hy =>
    iteratedDerivWithin_eq_iteratedDeriv huniq ((hφ.of_le (by exact_mod_cast hn)).contDiffAt) hy
  have hf : ContDiffOn ℝ 2 φ (Set.uIcc 0 1) := (hφ.of_le (by norm_num)).contDiffOn
  have hsub : ∀ y ∈ Set.uIoo (0 : ℝ) 1, y ∈ Set.uIcc (0 : ℝ) 1 := fun y hy => by
    rw [hu]
    have hy' : y ∈ Set.Ioo (0 : ℝ) 1 := by simpa [Set.uIoo] using hy
    exact Set.Ioo_subset_Icc_self hy'
  have hf' : DifferentiableOn ℝ (iteratedDerivWithin 2 φ (Set.uIcc 0 1)) (Set.uIoo 0 1) := by
    have hd : Differentiable ℝ (iteratedDeriv 2 φ) := hφ.differentiable_iteratedDeriv 2 (by norm_num)
    refine hd.differentiableOn.congr fun y hy => ?_
    exact hconv 2 (by norm_num) y (hsub y hy)
  obtain ⟨x', hx', heq⟩ := taylor_mean_remainder_lagrange (x := 1) (x₀ := 0) (n := 2)
    (by norm_num) hf hf'
  have hx'c : x' ∈ Set.uIcc (0 : ℝ) 1 := hsub x' hx'
  rw [taylor_within_apply] at heq
  have h3 := hconv 3 le_rfl x' hx'c
  have h0 := hconv 0 (by norm_num) 0 (by simp)
  have h1 := hconv 1 (by norm_num) 0 (by simp)
  have h2 := hconv 2 (by norm_num) 0 (by simp)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, smul_eq_mul,
    iteratedDeriv_zero, Nat.factorial] at heq
  norm_num at heq
  have hval : φ 1 - φ 0 - deriv φ 0 - (1 / 2) * iteratedDeriv 2 φ 0 =
      iteratedDeriv 3 φ x' / 6 := by
    linarith
  rw [iteratedDeriv_one, hval, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  exact div_le_div_of_nonneg_right (hM x') (by norm_num)

/-- The second order Taylor estimate for `C^3` functions on `k` particles. -/
theorem taylor2 {k : ℕ} {ψ : (Fin k → Phase) → ℝ} {K : ℝ} (hψ : IsC3b ψ K)
    (z Δ : Fin k → Phase) :
    |ψ (z + Δ) - ψ z - fderiv ℝ ψ z Δ - (1 / 2) * iteratedFDeriv ℝ 2 ψ z ![Δ, Δ]|
      ≤ K / 6 * ‖Δ‖ ^ 3 := by
  have hM : ∀ y : ℝ, |iteratedDeriv 3 (fun τ : ℝ => ψ (z + τ • Δ)) y| ≤ K * ‖Δ‖ ^ 3 := by
    intro y
    rw [iteratedDeriv_line hψ.contDiff z Δ le_rfl y, ← Real.norm_eq_abs]
    calc ‖iteratedFDeriv ℝ 3 ψ (z + y • Δ) (fun _ => Δ)‖
        ≤ ‖iteratedFDeriv ℝ 3 ψ (z + y • Δ)‖ * ∏ _i : Fin 3, ‖Δ‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 3 ψ (z + y • Δ)‖ * ‖Δ‖ ^ 3 := by simp [Finset.prod_const]
      _ ≤ K * ‖Δ‖ ^ 3 := mul_le_mul_of_nonneg_right (hψ.bound3 _) (by positivity)
  have key := taylor1d (φ := fun τ : ℝ => ψ (z + τ • Δ))
    (hψ.contDiff.comp (contDiff_const.add (contDiff_id.smul contDiff_const))) hM
  beta_reduce at key
  have d1 : iteratedDeriv 1 (fun τ : ℝ => ψ (z + τ • Δ)) 0 = fderiv ℝ ψ z Δ := by
    rw [iteratedDeriv_line hψ.contDiff z Δ (by norm_num) 0, zero_smul, add_zero,
      iteratedFDeriv_one_apply]
  have d2 : iteratedDeriv 2 (fun τ : ℝ => ψ (z + τ • Δ)) 0 = iteratedFDeriv ℝ 2 ψ z ![Δ, Δ] := by
    rw [iteratedDeriv_line hψ.contDiff z Δ (by norm_num) 0, zero_smul, add_zero]
    congr 1
    funext j
    fin_cases j <;> rfl
  simp only [one_smul, zero_smul, add_zero] at key
  rw [d1, d2] at key
  calc _ ≤ K * ‖Δ‖ ^ 3 / 6 := key
    _ = K / 6 * ‖Δ‖ ^ 3 := by ring

/-- The linear map `w ↦ (0, w)` placed in the `i`-th particle, as a map into the configuration. -/
noncomputable def sliceCLM {k : ℕ} (i : Fin k) : Pos →L[ℝ] (Fin k → Phase) :=
  ContinuousLinearMap.pi fun j =>
    ContinuousLinearMap.prod (0 : Pos →L[ℝ] Pos)
      (if j = i then ContinuousLinearMap.id ℝ Pos else 0)

theorem sliceCLM_eq {k : ℕ} (i : Fin k) (w : Pos) : sliceCLM i w = liftPV 0 (Pi.single i w) := by
  funext j
  by_cases h : j = i
  · subst h
    simp [sliceCLM, liftPV]
  · simp [sliceCLM, liftPV, h]

theorem update_eq_add_sliceCLM {k : ℕ} (z : Fin k → Phase) (i : Fin k) (v : Pos) :
    Function.update z i ((z i).1, v) = z + sliceCLM i (v + -(z i).2) := by
  funext j
  by_cases h : j = i
  · subst h
    simp only [sliceCLM]
    ext <;> simp
  · simp [sliceCLM, h]

/-- The second derivative of a velocity slice, in terms of the lifted directions. -/
theorem iteratedFDeriv_slice {k : ℕ} {ψ : (Fin k → Phase) → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (z : Fin k → Phase) (i : Fin k) (m : Fin 2 → Pos) :
    iteratedFDeriv ℝ 2 (fun v : Pos => ψ (Function.update z i ((z i).1, v))) (z i).2 m
      = iteratedFDeriv ℝ 2 ψ z (fun j => liftPV 0 (Pi.single i (m j))) := by
  have hF : ContDiff ℝ 2 (fun u : Fin k → Phase => ψ (z + u)) :=
    hψ.comp (contDiff_const.add contDiff_id)
  have hfun : (fun v : Pos => ψ (Function.update z i ((z i).1, v))) =
      fun x : Pos => (fun w : Pos => ψ (z + sliceCLM i w)) (x + -(z i).2) := by
    funext v
    simp only [update_eq_add_sliceCLM]
  have hshift := iteratedFDeriv_comp_add_right (𝕜 := ℝ)
    (f := fun w : Pos => ψ (z + sliceCLM i w)) 2 (-(z i).2) ((z i).2)
  beta_reduce at hshift
  rw [add_neg_cancel] at hshift
  rw [hfun, hshift]
  have hc : (fun w : Pos => ψ (z + sliceCLM i w)) = (fun u : Fin k → Phase => ψ (z + u)) ∘ sliceCLM i :=
    rfl
  rw [hc, ContinuousLinearMap.iteratedFDeriv_comp_right (sliceCLM i) hF 0 (i := 2) (by norm_num),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, iteratedFDeriv_comp_add_left,
    add_zero]
  congr 1
  funext j
  exact sliceCLM_eq i (m j)

/-- The quadratic part of the Taylor polynomial is the Laplacian in the velocities. -/
theorem sum_hessian_basis {k : ℕ} {ψ : (Fin k → Phase) → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (z : Fin k → Phase) :
    ∑ i : Fin k, Laplacian.laplacian (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2
      = ∑ i : Fin k, ∑ a : Fin 3,
          iteratedFDeriv ℝ 2 ψ z
            ![liftPV 0 (Pi.single i (EuclideanSpace.single a 1)),
              liftPV 0 (Pi.single i (EuclideanSpace.single a 1))] := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [EuclideanSpace.basisFun_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [iteratedFDeriv_slice hψ z i
    ![EuclideanSpace.single a 1, EuclideanSpace.single a 1]]
  congr 1
  funext j
  fin_cases j <;> rfl

/-- The `k`-particle generator with drift `β`. -/
noncomputable def genK {k : ℕ} (σ : ℝ) (ψ : (Fin k → Phase) → ℝ) (z : Fin k → Phase)
    (β : Fin k → Pos) : ℝ :=
  ∑ i : Fin k,
    (inner ℝ (z i).2 (gradient (fun x => ψ (Function.update z i (x, (z i).2))) (z i).1)
      + inner ℝ (β i)
          (gradient (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2)
      + σ * Laplacian.laplacian (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2)

theorem genK_eq_configGen (I : Interaction) {N : ℕ} (ψ : Config N → ℝ) (z : Config N) :
    genK I.σ ψ z (force I N z) = configGen I N ψ z := rfl

/-- The generator is affine in the drift. -/
theorem genK_split {k : ℕ} (σ : ℝ) {ψ : (Fin k → Phase) → ℝ} (z : Fin k → Phase)
    (β : Fin k → Pos) :
    genK σ ψ z β = genK σ ψ z 0 + ∑ i : Fin k,
      inner ℝ (β i) (gradient (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2) := by
  unfold genK
  simp only [Pi.zero_apply, inner_zero_left, add_zero]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end VPFPChaos.Dynkin
