module

public import ChaosF.Final.Proofs.AdjOpC

/-! # ADJ-OP (D): part (iii) of J2, the order-zero bound `|K * J_{h,u}| ≤ C₀ M` for `h ∈ C¹`, `|h| ≤ M`.

No bound on `∇h` is needed: the components `ρ_k y = ⟪e_k, J_{h,u}(y)⟫` are bounded by `C M e^{-c/2 ‖y‖}`
(`adj_op_inner_bound`), and `norm_kernelConv_le_one` bounds the kernel convolution of bounded integrable functions. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

theorem adj_norm_fderiv (g : Phase → ℝ) (z : Phase) :
    ‖fderiv ℝ g z‖ = ‖iteratedFDeriv ℝ 1 g z‖ := by
  have h1 := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 0) (f := g) (x := z)
  rw [norm_iteratedFDeriv_zero] at h1
  exact h1

theorem adj_expW_le_one (c : ℝ) (hc : 0 ≤ c) (y : Pos) : expW c y ≤ 1 := by
  unfold expW
  exact Real.exp_le_one_iff.2 (by nlinarith [norm_nonneg y])

/-- **J2 (iii)**: the order-zero bound. -/
theorem adj_op_iii {T pad : ℝ} {f : ℝ → Phase → ℝ} (hD : adj_Data T pad f) (hpad : 0 < pad) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ u ∈ adj_I T pad, ∀ (h : Phase → ℝ) (M : ℝ), ContDiff ℝ 1 h → (∀ z, |h z| ≤ M) →
      ∀ x : Pos, |adj_kernelConvolution (adj_testCurrent f (fun _ => h) u) x| ≤ C₀ * M := by
  obtain ⟨C, c, hC0, hc, hb⟩ := adj_op_decay hD hpad
  have hC : 0 ≤ C := hC0.le
  have hc2 : 0 < c / 2 := by linarith
  set I : ℝ := ∫ v : Pos, expW (c / 2) v with hIdef
  have hI0 : 0 ≤ I := integral_nonneg fun v => expW_nonneg _ _
  refine ⟨3 * C * I * (4 * Real.pi + I),
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) hI0) (by linarith [Real.pi_pos]), ?_⟩
  intro u hu h M hh hhb x
  have hM : 0 ≤ M := (abs_nonneg _).trans (hhb 0)
  have hgs : ContDiff ℝ 1 (f u) := (adj_op_contDiff hD hpad hu).of_le (by simp)
  have hgc : Continuous (f u) := hgs.continuous
  have hg0 : ∀ z : Phase, ‖f u z‖ ≤ C * expW c z := fun z => by
    have := hb u hu z 0 (Nat.zero_le _)
    rwa [norm_iteratedFDeriv_zero] at this
  have hg1 : ∀ z : Phase, ‖fderiv ℝ (f u) z‖ ≤ C * expW c z := fun z => by
    rw [adj_norm_fderiv]
    exact hb u hu z 1 (by norm_num)
  have hbd : ∀ k : Fin 3, ∀ y : Pos,
      |inner ℝ (EuclideanSpace.single k (1 : ℝ)) (adj_Jvec (f u) h y)| ≤
        C * M * (I * expW (c / 2) y) := fun k y =>
    adj_op_inner_bound hc hC hM hgs hh hg0 hg1 hhb y _ (by simp)
  have hR : ∀ k : Fin 3, ∀ y : Pos,
      |inner ℝ (EuclideanSpace.single k (1 : ℝ)) (adj_Jvec (f u) h y)| ≤ C * M * I := fun k y =>
    (hbd k y).trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right hI0 (adj_expW_le_one _ hc2.le y)) (mul_nonneg hC hM))
  have hmeas : ∀ k : Fin 3, AEStronglyMeasurable
      (fun y : Pos => inner ℝ (EuclideanSpace.single k (1 : ℝ)) (adj_Jvec (f u) h y)) volume := fun k =>
    ((continuous_const.inner continuous_id).comp_stronglyMeasurable
      (adj_op_Jvec_sm hgc hh)).aestronglyMeasurable
  have hint : ∀ k : Fin 3, Integrable
      (fun y : Pos => inner ℝ (EuclideanSpace.single k (1 : ℝ)) (adj_Jvec (f u) h y)) := fun k =>
    Integrable.mono' ((expW_integrable hc2).const_mul (C * M * I)) (hmeas k)
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs]
        exact (hbd k y).trans_eq (by ring))
  have hT : adj_testCurrent f (fun _ => h) u = adj_Jvec (f u) h := rfl
  rw [hT, adj_op_kernel_parseval (adj_Jvec (f u) h) x (fun k => hint k) (fun k y => hR k y)]
  have hpt : ∀ k : Fin 3,
      |inner ℝ (EuclideanSpace.single k (1 : ℝ))
        (CoulombCutoff.kernelConv 1 (fun y : Pos => inner ℝ (EuclideanSpace.single k (1 : ℝ))
          (adj_Jvec (f u) h y)) x)| ≤ C * M * I * (4 * Real.pi + I) := by
    intro k
    have hnorm := CoulombCutoff.norm_kernelConv_le_one 1 (hint k) (hR k) x
    have hL : ∫ y : Pos, |inner ℝ (EuclideanSpace.single k (1 : ℝ)) (adj_Jvec (f u) h y)| ≤ C * M * I * I := by
      calc ∫ y : Pos, |inner ℝ (EuclideanSpace.single k (1 : ℝ)) (adj_Jvec (f u) h y)|
          ≤ ∫ y : Pos, C * M * I * expW (c / 2) y :=
            integral_mono (hint k).abs ((expW_integrable hc2).const_mul (C * M * I)) (fun y => by
              have := hbd k y
              exact this.trans_eq (by ring))
        _ = C * M * I * I := by rw [integral_const_mul]
    have hn : ‖CoulombCutoff.kernelConv 1 (fun y : Pos => inner ℝ (EuclideanSpace.single k (1 : ℝ))
          (adj_Jvec (f u) h y)) x‖ ≤ C * M * I * (4 * Real.pi + I) := by
      rw [abs_one, one_mul] at hnorm
      calc _ ≤ 4 * Real.pi * (C * M * I) + ∫ y : Pos, |inner ℝ (EuclideanSpace.single k (1 : ℝ))
            (adj_Jvec (f u) h y)| := hnorm
        _ ≤ 4 * Real.pi * (C * M * I) + C * M * I * I := by linarith
        _ = C * M * I * (4 * Real.pi + I) := by ring
    refine (abs_real_inner_le_norm _ _).trans ?_
    simpa using hn
  calc |∑ k : Fin 3, inner ℝ (EuclideanSpace.single k (1 : ℝ))
        (CoulombCutoff.kernelConv 1 (fun y : Pos => inner ℝ (EuclideanSpace.single k (1 : ℝ))
          (adj_Jvec (f u) h y)) x)|
      ≤ ∑ k : Fin 3, |inner ℝ (EuclideanSpace.single k (1 : ℝ))
        (CoulombCutoff.kernelConv 1 (fun y : Pos => inner ℝ (EuclideanSpace.single k (1 : ℝ))
          (adj_Jvec (f u) h y)) x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin 3, C * M * I * (4 * Real.pi + I) := Finset.sum_le_sum fun k _ => hpt k
    _ = 3 * C * I * (4 * Real.pi + I) * M := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

end ChaosF.Proofs
