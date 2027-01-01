module

public import VPFPChaos.Tracking.X2.X2ExpCut
public import VPFPChaos.Infra.Dynkin.GenK

/-!
# X2: the `genK` chain rule on `exp (lam * g)`

We specialise the gradient and Laplacian chain rules to the configuration
generator of Part C (`Dynkin.genK`) and obtain

`genK σ (exp (lam * g)) z β = exp (lam * g z) *
  (lam * genK σ g z β + σ * lam ^ 2 * ∑ i, ‖∂_{v_i} g z‖ ^ 2)`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos.Tracking.Interface CoulombCutoff MeasureTheory Set Classical Filter Topology
open scoped NNReal ENNReal

/-- Differentiability of a position slice of a `C^2` function on configurations. -/
lemma trkX2_sliceX_contDiff {k : ℕ} {g : (Fin k → Phase) → ℝ} (hg : ContDiff ℝ 2 g)
    (z : Fin k → Phase) (i : Fin k) :
    ContDiff ℝ 2 (fun x : Pos => g (Function.update z i (x, (z i).2))) := by
  have hf : ContDiff ℝ 2 (fun x : Pos => Function.update z i (x, (z i).2)) := by
    have h1 : ContDiff ℝ 2 (fun x : Pos => ((x, (z i).2) : Phase) + -(z i)) := by fun_prop
    have heq : (fun x : Pos => Function.update z i (x, (z i).2)) =
        fun x : Pos => z + VPFPChaos.Dynkin.slotCLM i (((x, (z i).2) : Phase) + -(z i)) := by
      funext x
      rw [VPFPChaos.Dynkin.update_eq_add_slotCLM]
    rw [heq]
    exact contDiff_const.add ((VPFPChaos.Dynkin.slotCLM i).contDiff.comp h1)
  exact hg.comp hf

/-- Differentiability of a velocity slice of a `C^2` function on configurations. -/
lemma trkX2_sliceV_contDiff {k : ℕ} {g : (Fin k → Phase) → ℝ} (hg : ContDiff ℝ 2 g)
    (z : Fin k → Phase) (i : Fin k) :
    ContDiff ℝ 2 (fun v : Pos => g (Function.update z i ((z i).1, v))) := by
  have hf : ContDiff ℝ 2 (fun v : Pos => Function.update z i ((z i).1, v)) := by
    have h1 : ContDiff ℝ 2 (fun v : Pos => v + -(z i).2) :=
      contDiff_id.add contDiff_const
    have heq : (fun v : Pos => Function.update z i ((z i).1, v)) =
        fun v : Pos => z + VPFPChaos.Dynkin.sliceCLM i (v + -(z i).2) := by
      funext v
      rw [VPFPChaos.Dynkin.update_eq_add_sliceCLM]
    rw [heq]
    exact contDiff_const.add ((VPFPChaos.Dynkin.sliceCLM i).contDiff.comp h1)
  exact hg.comp hf

/-- Chain rule for the generator on `exp (lam * g)`. -/
theorem trkX2_genK_exp {k : ℕ} (σ lam : ℝ) {g : (Fin k → Phase) → ℝ}
    (hg : ContDiff ℝ 2 g) (z : Fin k → Phase) (β : Fin k → Pos) :
    VPFPChaos.Dynkin.genK σ (fun y => Real.exp (lam * g y)) z β =
      Real.exp (lam * g z) *
        (lam * VPFPChaos.Dynkin.genK σ g z β +
          σ * lam ^ 2 * ∑ i : Fin k,
            ‖gradient (fun v : Pos => g (Function.update z i ((z i).1, v))) (z i).2‖ ^ 2) := by
  have hsliceX : ∀ i : Fin k,
      ContDiff ℝ 2 (fun x : Pos => g (Function.update z i (x, (z i).2))) :=
    fun i => trkX2_sliceX_contDiff hg z i
  have hsliceV : ∀ i : Fin k,
      ContDiff ℝ 2 (fun v : Pos => g (Function.update z i ((z i).1, v))) :=
    fun i => trkX2_sliceV_contDiff hg z i
  have hgx : ∀ i : Fin k,
      gradient (fun x : Pos =>
          Real.exp (lam * g (Function.update z i (x, (z i).2)))) (z i).1
        = (Real.exp (lam * g z) * lam) •
            gradient (fun x : Pos => g (Function.update z i (x, (z i).2))) (z i).1 := by
    intro i
    have hdiff : DifferentiableAt ℝ
        (fun x : Pos => g (Function.update z i (x, (z i).2))) (z i).1 :=
      ((hsliceX i).contDiffAt).differentiableAt (by norm_num)
    have h := trkX2_gradient_exp_pos (h := fun x : Pos => g (Function.update z i (x, (z i).2)))
      hdiff lam
    simpa [Function.update_eq_self] using h
  have hgv : ∀ i : Fin k,
      gradient (fun v : Pos =>
          Real.exp (lam * g (Function.update z i ((z i).1, v)))) (z i).2
        = (Real.exp (lam * g z) * lam) •
            gradient (fun v : Pos => g (Function.update z i ((z i).1, v))) (z i).2 := by
    intro i
    have hdiff : DifferentiableAt ℝ
        (fun v : Pos => g (Function.update z i ((z i).1, v))) (z i).2 :=
      ((hsliceV i).contDiffAt).differentiableAt (by norm_num)
    have h := trkX2_gradient_exp_pos (h := fun v : Pos => g (Function.update z i ((z i).1, v)))
      hdiff lam
    simpa [Function.update_eq_self] using h
  have hlap : ∀ i : Fin k,
      Laplacian.laplacian (fun v : Pos =>
          Real.exp (lam * g (Function.update z i ((z i).1, v)))) (z i).2
        = Real.exp (lam * g z) *
            (lam * Laplacian.laplacian (fun v : Pos => g (Function.update z i ((z i).1, v)))
                (z i).2
              + lam ^ 2 * ‖gradient (fun v : Pos => g (Function.update z i ((z i).1, v)))
                (z i).2‖ ^ 2) := by
    intro i
    have h := trkX2_laplacian_exp_mul (h := fun v : Pos => g (Function.update z i ((z i).1, v)))
      (x := (z i).2) ((hsliceV i).contDiffAt) lam
    simpa [Function.update_eq_self] using h
  unfold VPFPChaos.Dynkin.genK
  simp_rw [hgx, hgv, hlap]
  simp only [real_inner_smul_right]
  have hsum : ∀ i : Fin k,
      Real.exp (lam * g z) * lam *
          inner ℝ (z i).2 (gradient (fun x : Pos => g (Function.update z i (x, (z i).2))) (z i).1)
        + Real.exp (lam * g z) * lam *
          inner ℝ (β i) (gradient (fun v : Pos => g (Function.update z i ((z i).1, v))) (z i).2)
        + σ * (Real.exp (lam * g z) *
          (lam * Laplacian.laplacian (fun v : Pos => g (Function.update z i ((z i).1, v))) (z i).2
            + lam ^ 2 * ‖gradient (fun v : Pos => g (Function.update z i ((z i).1, v))) (z i).2‖ ^ 2))
      = Real.exp (lam * g z) *
          (lam * (inner ℝ (z i).2 (gradient (fun x : Pos => g (Function.update z i (x, (z i).2))) (z i).1)
            + inner ℝ (β i) (gradient (fun v : Pos => g (Function.update z i ((z i).1, v))) (z i).2)
            + σ * Laplacian.laplacian (fun v : Pos => g (Function.update z i ((z i).1, v))) (z i).2)
          + σ * lam ^ 2 * ‖gradient (fun v : Pos => g (Function.update z i ((z i).1, v))) (z i).2‖ ^ 2) := by
    intro i; ring
  simp_rw [hsum]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

end VPFPChaos.Tracking.X2
