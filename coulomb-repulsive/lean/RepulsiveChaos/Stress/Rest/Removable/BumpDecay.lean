module

public import RepulsiveChaos.Stress.Rest.Removable.Slice
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Removable work: derivative decay of the positive bump (R2 helper). -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Metric Finset Filter Topology

/-- The inner product as a continuous bilinear map on `Pos` (non-semilinear copy of `innerSL`). -/
noncomputable def innerCLM : Pos →L[ℝ] Pos →L[ℝ] ℝ := innerSL ℝ

theorem innerCLM_norm_le : ‖innerCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun y => by show ‖innerSL ℝ y‖ ≤ 1 * ‖y‖; rw [innerSL_apply_norm, one_mul])

theorem nsmul_innerCLM_norm (x : Pos) : ‖(2:ℕ) • innerCLM x‖ = 2 * ‖x‖ := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, innerCLM, innerSL_apply_norm]
  norm_num

/-- First iterated derivative of `‖x‖²` on `Pos`. -/
theorem sqNorm_iter1 (x : Pos) : ‖iteratedFDeriv ℝ 1 (fun y : Pos => ‖y‖ ^ 2) x‖ = 2 * ‖x‖ := by
  rw [norm_iteratedFDeriv_one, fderiv_norm_sq_apply]
  have : (2:ℕ) • innerSL ℝ x = (2:ℕ) • innerCLM x := rfl
  rw [this, nsmul_innerCLM_norm]

/-- The derivative of `‖·‖²` is the linear map `y ↦ 2 • innerCLM y`. -/
theorem sqNorm_fderiv_eq : fderiv ℝ (fun y : Pos => ‖y‖ ^ 2) =
    fun y => (2:ℕ) • innerCLM y := by
  rw [fderiv_norm_sq]
  rfl

theorem sqNorm_fderiv_fderiv (x : Pos) :
    fderiv ℝ (fderiv ℝ (fun y : Pos => ‖y‖ ^ 2)) x = (2:ℕ) • innerCLM := by
  rw [sqNorm_fderiv_eq]
  exact ContinuousLinearMap.fderiv ((2:ℕ) • innerCLM)

theorem sqNorm_iter2 (x : Pos) : ‖iteratedFDeriv ℝ 2 (fun y : Pos => ‖y‖ ^ 2) x‖ ≤ 2 := by
  have e1 := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := fun y : Pos => ‖y‖ ^ 2) (n := 1) (x := x)
  have e2 := norm_iteratedFDeriv_one (𝕜 := ℝ) (f := fderiv ℝ (fun y : Pos => ‖y‖ ^ 2)) (x := x)
  have e : ‖iteratedFDeriv ℝ 2 (fun y : Pos => ‖y‖ ^ 2) x‖ =
      ‖fderiv ℝ (fderiv ℝ (fun y : Pos => ‖y‖ ^ 2)) x‖ := e1.symm.trans e2
  rw [e, sqNorm_fderiv_fderiv, two_nsmul]
  have h1 := norm_add_le innerCLM innerCLM
  have h2 : ‖innerCLM‖ ≤ 1 := innerCLM_norm_le
  linarith

theorem sqNorm_iter3 (x : Pos) : iteratedFDeriv ℝ 3 (fun y : Pos => ‖y‖ ^ 2) x = 0 := by
  have e1 := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := fun y : Pos => ‖y‖ ^ 2) (n := 2) (x := x)
  have e2 := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := fderiv ℝ (fun y : Pos => ‖y‖ ^ 2)) (n := 1) (x := x)
  have hG : fderiv ℝ (fderiv ℝ (fun y : Pos => ‖y‖ ^ 2)) = fun _ => (2:ℕ) • innerCLM := by
    funext y; exact sqNorm_fderiv_fderiv y
  have hzero : iteratedFDeriv ℝ 1 (fderiv ℝ (fderiv ℝ (fun y : Pos => ‖y‖ ^ 2))) x = 0 := by
    rw [hG]
    exact congrFun (iteratedFDeriv_succ_const 0 _) x
  have h3 : ‖iteratedFDeriv ℝ 3 (fun y : Pos => ‖y‖ ^ 2) x‖ = 0 := by
    rw [← e1, ← e2, hzero, norm_zero]
  exact norm_eq_zero.mp h3

/-- The quadratic `‖u.1‖² + ‖u.2‖²` on the phase space. -/
noncomputable def sqQ (u : Phase) : ℝ := ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2

theorem sqQ_eq_sum : sqQ = (fun v : Phase => ‖v.1‖ ^ 2) + (fun v : Phase => ‖v.2‖ ^ 2) := rfl

theorem fst_clm_norm_le : ‖ContinuousLinearMap.fst ℝ Pos Pos‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun v => by show ‖v.1‖ ≤ 1 * ‖v‖; rw [one_mul, Prod.norm_def]; exact le_max_left _ _)

theorem snd_clm_norm_le : ‖ContinuousLinearMap.snd ℝ Pos Pos‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun v => by show ‖v.2‖ ≤ 1 * ‖v‖; rw [one_mul, Prod.norm_def]; exact le_max_right _ _)

/-- Precomposition with a linear map of norm at most `1` does not increase the `i`-th derivative. -/
theorem norm_iter_comp_clm (L : Phase →L[ℝ] Pos) (hL : ‖L‖ ≤ 1) (i : ℕ) (hi : i ≤ 3) (u : Phase) :
    ‖iteratedFDeriv ℝ i (fun v => ‖L v‖ ^ 2) u‖ ≤ ‖iteratedFDeriv ℝ i (fun y : Pos => ‖y‖ ^ 2) (L u)‖ := by
  have hcomp : (fun v : Phase => ‖L v‖ ^ 2) = (fun y : Pos => ‖y‖ ^ 2) ∘ L := rfl
  rw [hcomp, ContinuousLinearMap.iteratedFDeriv_comp_right L (contDiff_norm_sq (𝕜 := ℝ) (n := 3))
    u (by exact_mod_cast hi)]
  have h := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ i (fun y : Pos => ‖y‖ ^ 2) (L u)) (fun _ : Fin i => L)
  have hprod : ∏ _j : Fin i, ‖L‖ ≤ 1 := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hL
  calc ‖(iteratedFDeriv ℝ i (fun y : Pos => ‖y‖ ^ 2) (L u)).compContinuousLinearMap (fun _ => L)‖
      ≤ ‖iteratedFDeriv ℝ i (fun y : Pos => ‖y‖ ^ 2) (L u)‖ * ∏ _j : Fin i, ‖L‖ := h
    _ ≤ ‖iteratedFDeriv ℝ i (fun y : Pos => ‖y‖ ^ 2) (L u)‖ * 1 :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = _ := mul_one _

theorem sqQ_iter_le (i : ℕ) (hi : i ≤ 3) (u : Phase) :
    ‖iteratedFDeriv ℝ i sqQ u‖ ≤
      ‖iteratedFDeriv ℝ i (fun y : Pos => ‖y‖ ^ 2) u.1‖ + ‖iteratedFDeriv ℝ i (fun y : Pos => ‖y‖ ^ 2) u.2‖ := by
  have hC1 : ContDiffAt ℝ i (fun v : Phase => ‖v.1‖ ^ 2) u :=
    ((contDiff_norm_sq (𝕜 := ℝ) (n := 3)).comp contDiff_fst).contDiffAt.of_le (by exact_mod_cast hi)
  have hC2 : ContDiffAt ℝ i (fun v : Phase => ‖v.2‖ ^ 2) u :=
    ((contDiff_norm_sq (𝕜 := ℝ) (n := 3)).comp contDiff_snd).contDiffAt.of_le (by exact_mod_cast hi)
  rw [sqQ_eq_sum, iteratedFDeriv_add_apply hC1 hC2]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact norm_iter_comp_clm (ContinuousLinearMap.fst ℝ Pos Pos) fst_clm_norm_le i hi u
  · exact norm_iter_comp_clm (ContinuousLinearMap.snd ℝ Pos Pos) snd_clm_norm_le i hi u

theorem sqQ_iter1 (u : Phase) : ‖iteratedFDeriv ℝ 1 sqQ u‖ ≤ 2 * ‖u.1‖ + 2 * ‖u.2‖ := by
  refine (sqQ_iter_le 1 (by norm_num) u).trans ?_
  rw [sqNorm_iter1, sqNorm_iter1]

theorem sqQ_iter2 (u : Phase) : ‖iteratedFDeriv ℝ 2 sqQ u‖ ≤ 4 := by
  refine (sqQ_iter_le 2 (by norm_num) u).trans ?_
  have h1 := sqNorm_iter2 u.1
  have h2 := sqNorm_iter2 u.2
  linarith

theorem sqQ_iter3 (u : Phase) : iteratedFDeriv ℝ 3 sqQ u = 0 := by
  have h := sqQ_iter_le 3 (by norm_num) u
  rw [sqNorm_iter3, sqNorm_iter3] at h
  have : ‖iteratedFDeriv ℝ 3 sqQ u‖ = 0 := le_antisymm (by simpa using h) (norm_nonneg _)
  exact norm_eq_zero.mp this

theorem sqQ_contDiff : ContDiff ℝ 3 sqQ :=
  ((contDiff_norm_sq (𝕜 := ℝ) (n := 3)).comp contDiff_fst).add
    ((contDiff_norm_sq (𝕜 := ℝ) (n := 3)).comp contDiff_snd)

theorem sqQ_nonneg (u : Phase) : 0 ≤ sqQ u := by unfold sqQ; positivity

theorem positiveBump_eq (u : Phase) : positiveBump u = Real.exp (-Real.sqrt (1 + sqQ u)) := by
  unfold positiveBump phaseEuclideanNorm sqQ
  rw [Real.sq_sqrt (by positivity)]

/-- `positiveBump` is smooth. -/
theorem positiveBump_contDiff : ContDiff ℝ 3 positiveBump := by
  have h : positiveBump = fun u => Real.exp (-Real.sqrt (1 + sqQ u)) := funext positiveBump_eq
  rw [h]
  have h1 : ContDiff ℝ 3 (fun u => 1 + sqQ u) := contDiff_const.add sqQ_contDiff
  have h2 : ContDiff ℝ 3 (fun u => Real.sqrt (1 + sqQ u)) :=
    h1.sqrt (fun u => (by linarith [sqQ_nonneg u] : (0:ℝ) < 1 + sqQ u).ne')
  exact Real.contDiff_exp.comp h2.neg

/-- The phase root `h(u) = sqrt(1 + sqQ u)`. -/
noncomputable def hRoot (u : Phase) : ℝ := Real.sqrt (1 + sqQ u)

/-- Constant bounding the derivatives of `sqrt` at `1` up to order `3`. -/
noncomputable def sqrtConst : ℝ :=
  ∑ j ∈ Finset.range 4, ‖iteratedFDerivWithin ℝ j Real.sqrt (Set.Ioi (0:ℝ)) 1‖

theorem sqrtConst_nonneg : 0 ≤ sqrtConst := Finset.sum_nonneg (fun j _ => norm_nonneg _)

theorem sqrt_iter_le (j : ℕ) (hj : j ≤ 3) :
    ‖iteratedFDerivWithin ℝ j Real.sqrt (Set.Ioi (0:ℝ)) 1‖ ≤ sqrtConst := by
  unfold sqrtConst
  exact Finset.single_le_sum (f := fun j => ‖iteratedFDerivWithin ℝ j Real.sqrt (Set.Ioi (0:ℝ)) 1‖)
    (fun j _ => norm_nonneg _) (Finset.mem_range.2 (by omega))

/-- `‖u.1‖ + ‖u.2‖ ≤ 2 * sqrt (sqQ u)`. -/
theorem sum_norm_le_sqrt (u : Phase) : ‖u.1‖ + ‖u.2‖ ≤ 2 * Real.sqrt (sqQ u) := by
  have h : (‖u.1‖ + ‖u.2‖) / 2 ≤ Real.sqrt (sqQ u) := by
    rw [← Real.sqrt_sq (by linarith [norm_nonneg u.1, norm_nonneg u.2] :
      (0:ℝ) ≤ (‖u.1‖ + ‖u.2‖) / 2)]
    exact Real.sqrt_le_sqrt (by unfold sqQ; nlinarith [sq_nonneg (‖u.1‖ - ‖u.2‖)])
  linarith

/-- The rescaled quadratic `u ↦ (1 + sqQ u) / (1 + sqQ u0)` has derivative `c⁻¹ • D sqQ`. -/
theorem scaled_iter_eq (u0 : Phase) (j : ℕ) (hj : 1 ≤ j) (hj3 : j ≤ 3) :
    iteratedFDeriv ℝ j (fun u => (1 + sqQ u) / (1 + sqQ u0)) u0 =
      (1 + sqQ u0)⁻¹ • iteratedFDeriv ℝ j sqQ u0 := by
  have hc : (fun u => (1 + sqQ u) / (1 + sqQ u0)) =
      fun u => (1 + sqQ u0)⁻¹ • ((fun _ : Phase => (1:ℝ)) + sqQ) u := by
    funext u
    simp only [Pi.add_apply, smul_eq_mul]
    ring
  have hne : j ≠ 0 := by omega
  have hA : ContDiffAt ℝ j (fun _ : Phase => (1:ℝ)) u0 := contDiffAt_const
  have hB : ContDiffAt ℝ j sqQ u0 := (sqQ_contDiff.of_le (by exact_mod_cast hj3)).contDiffAt
  have hAB : ContDiffAt ℝ j ((fun _ : Phase => (1:ℝ)) + sqQ) u0 := hA.add hB
  rw [hc, iteratedFDeriv_const_smul_apply' hAB, iteratedFDeriv_add_apply hA hB,
    iteratedFDeriv_const_of_ne hne, Pi.zero_apply, zero_add]

/-- Norm bound for the rescaled quadratic: `‖D^j f(u0)‖ ≤ (4/λ)^j`, `λ = sqrt (1 + sqQ u0)`. -/
theorem scaled_bound (u0 : Phase) (j : ℕ) (hj : 1 ≤ j) (hj3 : j ≤ 3) :
    ‖iteratedFDeriv ℝ j (fun u => (1 + sqQ u) / (1 + sqQ u0)) u0‖ ≤
      (4 / Real.sqrt (1 + sqQ u0)) ^ j := by
  have hcpos : (0:ℝ) < 1 + sqQ u0 := by linarith [sqQ_nonneg u0]
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = Real.sqrt (1 + sqQ u0) := ⟨_, rfl⟩
  have hlamsq : lam * lam = 1 + sqQ u0 := by rw [hlam]; exact Real.mul_self_sqrt hcpos.le
  have hlamnn : 0 ≤ lam := by rw [hlam]; exact Real.sqrt_nonneg _
  have hlam1 : 1 ≤ lam := by nlinarith [sqQ_nonneg u0]
  have hlampos : 0 < lam := by linarith
  rw [← hlam, scaled_iter_eq u0 j hj hj3, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hcpos.le)]
  interval_cases j
  · have h1 := sqQ_iter1 u0
    have h2 := sum_norm_le_sqrt u0
    have hs : Real.sqrt (sqQ u0) ≤ lam := by
      rw [hlam]; exact Real.sqrt_le_sqrt (by linarith [sqQ_nonneg u0])
    have hm := mul_le_mul_of_nonneg_right hs hlampos.le
    rw [pow_one]
    calc (1 + sqQ u0)⁻¹ * ‖iteratedFDeriv ℝ 1 sqQ u0‖
        ≤ (1 + sqQ u0)⁻¹ * (4 * Real.sqrt (sqQ u0)) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hcpos.le)
      _ ≤ 4 / lam := by
          rw [inv_mul_eq_div, div_le_div_iff₀ hcpos hlampos]
          nlinarith
  · have h1 := sqQ_iter2 u0
    have hl2 : lam ^ 2 = 1 + sqQ u0 := by rw [sq]; exact hlamsq
    calc (1 + sqQ u0)⁻¹ * ‖iteratedFDeriv ℝ 2 sqQ u0‖
        ≤ (1 + sqQ u0)⁻¹ * 4 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hcpos.le)
      _ ≤ (4 / lam) ^ 2 := by
          rw [div_pow, hl2, show (1 + sqQ u0)⁻¹ * 4 = 4 / (1 + sqQ u0) by ring,
            div_le_div_iff₀ hcpos hcpos]
          nlinarith
  · rw [sqQ_iter3 u0, norm_zero, mul_zero]
    positivity

/-- The rescaled square root `G u = sqrt ((1 + sqQ u) / (1 + sqQ u0))` has a bound on its derivatives. -/
theorem sqrt_comp_bound (u0 : Phase) (j : ℕ) (hj : 1 ≤ j) (hj3 : j ≤ 3) :
    ‖iteratedFDeriv ℝ j (fun u => Real.sqrt ((1 + sqQ u) / (1 + sqQ u0))) u0‖ ≤
      (j.factorial : ℝ) * sqrtConst * (4 / Real.sqrt (1 + sqQ u0)) ^ j := by
  have hcpos : (0:ℝ) < 1 + sqQ u0 := by linarith [sqQ_nonneg u0]
  have hf : ContDiff ℝ 3 (fun u => (1 + sqQ u) / (1 + sqQ u0)) :=
    (contDiff_const.add sqQ_contDiff).div_const _
  have hg : ContDiffOn ℝ 3 Real.sqrt (Set.Ioi 0) := fun x hx =>
    (Real.contDiffAt_sqrt (ne_of_gt hx)).contDiffWithinAt
  have hrange : Set.range (fun u => (1 + sqQ u) / (1 + sqQ u0)) ⊆ Set.Ioi 0 := by
    rintro _ ⟨u, rfl⟩
    exact div_pos (by linarith [sqQ_nonneg u]) hcpos
  have key := norm_iteratedFDeriv_comp_le' (𝕜 := ℝ) (g := Real.sqrt)
    (f := fun u => (1 + sqQ u) / (1 + sqQ u0)) (n := j) (N := 3) (t := Set.Ioi 0)
    (C := sqrtConst) (D := 4 / Real.sqrt (1 + sqQ u0))
    hrange (uniqueDiffOn_Ioi 0) hg hf (by exact_mod_cast hj3) u0
    (fun i hi => by
      show ‖iteratedFDerivWithin ℝ i Real.sqrt (Set.Ioi (0:ℝ)) ((1 + sqQ u0) / (1 + sqQ u0))‖ ≤ _
      rw [div_self hcpos.ne']
      exact sqrt_iter_le i (by omega))
    (fun i hi1 hij => scaled_bound u0 i hi1 (by omega))
  exact key

/-- Derivative bound for `hRoot` at a point, with constant `λ`-scaling removed. -/
theorem hRoot_bound (u0 : Phase) (j : ℕ) (hj : 1 ≤ j) (hj3 : j ≤ 3) :
    ‖iteratedFDeriv ℝ j hRoot u0‖ ≤ (j.factorial : ℝ) * sqrtConst * 4 ^ j := by
  have hcpos : (0:ℝ) < 1 + sqQ u0 := by linarith [sqQ_nonneg u0]
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = Real.sqrt (1 + sqQ u0) := ⟨_, rfl⟩
  have hlamsq : lam * lam = 1 + sqQ u0 := by rw [hlam]; exact Real.mul_self_sqrt hcpos.le
  have hlamnn : 0 ≤ lam := by rw [hlam]; exact Real.sqrt_nonneg _
  have hlam1 : 1 ≤ lam := by nlinarith [sqQ_nonneg u0]
  have hlampos : 0 < lam := by linarith
  have hsne : Real.sqrt (1 + sqQ u0) ≠ 0 := (Real.sqrt_pos.2 hcpos).ne'
  have hfun : hRoot = fun u => lam • Real.sqrt ((1 + sqQ u) / (1 + sqQ u0)) := by
    funext u
    rw [hlam, smul_eq_mul, Real.sqrt_div' _ hcpos.le]
    unfold hRoot
    field_simp
  have hfAt : ContDiffAt ℝ j (fun u => (1 + sqQ u) / (1 + sqQ u0)) u0 :=
    ((contDiff_const.add sqQ_contDiff).div_const _ |>.of_le
      (by exact_mod_cast hj3)).contDiffAt
  have hGat : ContDiffAt ℝ j (fun u => Real.sqrt ((1 + sqQ u) / (1 + sqQ u0))) u0 :=
    hfAt.sqrt (show (1 + sqQ u0) / (1 + sqQ u0) ≠ 0 by rw [div_self hcpos.ne']; exact one_ne_zero)
  rw [hfun, iteratedFDeriv_const_smul_apply' hGat, norm_smul, Real.norm_of_nonneg hlamnn]
  have hcomp := sqrt_comp_bound u0 j hj hj3
  rw [← hlam] at hcomp
  have hnn : 0 ≤ (j.factorial : ℝ) * sqrtConst := mul_nonneg (Nat.cast_nonneg _) sqrtConst_nonneg
  have hpow : lam ≤ lam ^ j := le_self_pow₀ hlam1 (by omega)
  have hkey : lam * (4 / lam) ^ j ≤ 4 ^ j := by
    rw [div_pow, mul_div_assoc', div_le_iff₀ (pow_pos hlampos j)]
    have := mul_le_mul_of_nonneg_left hpow (pow_pos (by norm_num : (0:ℝ) < 4) j).le
    nlinarith
  calc lam * ‖iteratedFDeriv ℝ j (fun u => Real.sqrt ((1 + sqQ u) / (1 + sqQ u0))) u0‖
      ≤ lam * ((j.factorial : ℝ) * sqrtConst * (4 / lam) ^ j) :=
        mul_le_mul_of_nonneg_left hcomp hlamnn
    _ = (j.factorial : ℝ) * sqrtConst * (lam * (4 / lam) ^ j) := by ring
    _ ≤ (j.factorial : ℝ) * sqrtConst * 4 ^ j := mul_le_mul_of_nonneg_left hkey hnn

/-- Bound on `hRoot` derivatives by `D^j` with `D = 24 (C + 1)`, uniform in the base point. -/
theorem hRoot_deriv_le (u0 : Phase) (j : ℕ) (hj : 1 ≤ j) (hj3 : j ≤ 3) :
    ‖iteratedFDeriv ℝ j hRoot u0‖ ≤ (24 * (sqrtConst + 1)) ^ j := by
  refine (hRoot_bound u0 j hj hj3).trans ?_
  have hC := sqrtConst_nonneg
  have hfac : (j.factorial : ℝ) ≤ 6 := by interval_cases j <;> norm_num [Nat.factorial]
  have hx : (1:ℝ) ≤ 6 * (sqrtConst + 1) := by linarith
  have hpow : 6 * (sqrtConst + 1) ≤ (6 * (sqrtConst + 1)) ^ j := le_self_pow₀ hx (by omega)
  have h4 : (24 * (sqrtConst + 1)) ^ j = 4 ^ j * (6 * (sqrtConst + 1)) ^ j := by
    rw [← mul_pow]; congr 1; ring
  rw [h4]
  have h4pos : (0:ℝ) < 4 ^ j := by positivity
  calc (j.factorial : ℝ) * sqrtConst * 4 ^ j ≤ 6 * sqrtConst * 4 ^ j :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac hC) h4pos.le
    _ ≤ 4 ^ j * (6 * (sqrtConst + 1)) := by nlinarith
    _ ≤ 4 ^ j * (6 * (sqrtConst + 1)) ^ j := mul_le_mul_of_nonneg_left hpow h4pos.le

theorem exp_iter_norm (y : ℝ) (i : ℕ) :
    ‖iteratedFDerivWithin ℝ i Real.exp Set.univ y‖ = Real.exp y := by
  rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have h := iteratedDeriv_exp_const_mul i 1
  simp only [one_mul, one_pow] at h
  rw [h]
  simp [Real.norm_of_nonneg (Real.exp_pos y).le]

/-- Decay of the derivatives of `positiveBump`: `‖D^i β(u)‖ ≤ K β(u)` for `i ≤ 3`. -/
theorem positiveBump_iter_bound (i : ℕ) (hi : i ≤ 3) (u0 : Phase) :
    ‖iteratedFDeriv ℝ i positiveBump u0‖ ≤ 6 * (24 * (sqrtConst + 1)) ^ 3 * positiveBump u0 := by
  have hC := sqrtConst_nonneg
  have hD1 : (1:ℝ) ≤ 24 * (sqrtConst + 1) := by linarith
  have hpb : positiveBump = Real.exp ∘ (fun u => -hRoot u) := by
    funext u
    show positiveBump u = Real.exp (-hRoot u)
    rw [positiveBump_eq]
    rfl
  have hR : ContDiff ℝ 3 hRoot := contDiff_iff_contDiffAt.2 fun x =>
    ((contDiff_const.add sqQ_contDiff).contDiffAt (x := x)).sqrt
      (show (0:ℝ) < 1 + sqQ x by linarith [sqQ_nonneg x]).ne'
  rw [hpb]
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · rw [norm_iteratedFDeriv_zero]
    show ‖Real.exp (-hRoot u0)‖ ≤ 6 * (24 * (sqrtConst + 1)) ^ 3 * Real.exp (-hRoot u0)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have h3 : (1:ℝ) ≤ (24 * (sqrtConst + 1)) ^ 3 := one_le_pow₀ hD1
    nlinarith [Real.exp_pos (-hRoot u0)]
  · have hneg : (fun u => -hRoot u) = fun u => (-1:ℝ) • hRoot u := by
      funext u; simp
    have key := norm_iteratedFDeriv_comp_le' (𝕜 := ℝ) (g := Real.exp)
      (f := fun u => -hRoot u) (n := i) (N := 3) (t := Set.univ)
      (C := Real.exp (-hRoot u0)) (D := 24 * (sqrtConst + 1))
      (Set.subset_univ _) isOpen_univ.uniqueDiffOn
      (Real.contDiff_exp.of_le le_top).contDiffOn (hR.neg) (by exact_mod_cast hi) u0
      (fun j _ => by
        show ‖iteratedFDerivWithin ℝ j Real.exp Set.univ (-hRoot u0)‖ ≤ Real.exp (-hRoot u0)
        exact (exp_iter_norm _ j).le)
      (fun j hj1 hji => by
        rw [hneg, iteratedFDeriv_const_smul_apply' (hR.of_le (by exact_mod_cast (show j ≤ 3 by omega))).contDiffAt,
          norm_smul]
        simp only [norm_neg, norm_one, one_mul]
        exact hRoot_deriv_le u0 j hj1 (by omega))
    have hfac : ((i.factorial : ℕ) : ℝ) ≤ 6 := by interval_cases i <;> norm_num [Nat.factorial]
    have hDi : (24 * (sqrtConst + 1)) ^ i ≤ (24 * (sqrtConst + 1)) ^ 3 := pow_le_pow_right₀ hD1 hi
    have hexp := (Real.exp_pos (-hRoot u0)).le
    calc _ ≤ (i.factorial : ℝ) * Real.exp (-hRoot u0) * (24 * (sqrtConst + 1)) ^ i := key
      _ ≤ 6 * Real.exp (-hRoot u0) * (24 * (sqrtConst + 1)) ^ 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hfac hexp) hDi
            (pow_nonneg (by linarith) _) (by positivity)
      _ = 6 * (24 * (sqrtConst + 1)) ^ 3 * (Real.exp ∘ fun u => -hRoot u) u0 := by
          simp only [Function.comp]; ring

end RepulsiveChaos
