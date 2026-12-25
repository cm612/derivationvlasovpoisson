module

public import ChaosF.Final.Proofs.AdjOpF

/-! # ADJ-OP (G): part (i) of J2

`K * J_{h,u} = ∑_k ⟪e_k, kernelConv 1 ρ_k⟫` with `ρ_k y = ∫_v F_{e_k}(y,v)` (`adj_op_inner_eq`, `adj_op_kernel_parseval`);
`ρ_k` is `C⁴` with bounded derivatives (`ex_velocity_integral`), and `kernelConv_holder_top` gives the kernel bounds. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

theorem adj_op_i {T pad : ℝ} {f : ℝ → Phase → ℝ} (hD : adj_Data T pad f) (hpad : 0 < pad) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ u ∈ adj_I T pad, ∀ (h : Phase → ℝ) (M : ℝ), ContDiff ℝ 4 h →
      (∀ j : ℕ, j ≤ 4 → ∀ z : Phase, ‖iteratedFDeriv ℝ j h z‖ ≤ M) →
      ContDiff ℝ 4 (fun x : Pos => adj_kernelConvolution (adj_testCurrent f (fun _ => h) u) x) ∧
      ∀ j : ℕ, j ≤ 4 → ∀ x : Pos,
        ‖iteratedFDeriv ℝ j (fun x : Pos => adj_kernelConvolution (adj_testCurrent f (fun _ => h) u) x) x‖
          ≤ C₁ * M := by
  obtain ⟨C, c, hC0, hc, hb⟩ := adj_op_decay hD hpad
  obtain ⟨R₀, hR₀, hV⟩ := ex_velocity_integral 4 hc
  obtain ⟨K₀, hK₀, hK⟩ := kernelConv_holder_top 4
  refine ⟨90 * K₀ * C * R₀, mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK₀) hC0.le) hR₀, ?_⟩
  intro u hu h M hh hhb
  have hM : 0 ≤ M := by
    have := hhb 0 (Nat.zero_le _) 0
    rw [norm_iteratedFDeriv_zero] at this
    exact (norm_nonneg _).trans this
  have hhb0 : ∀ z : Phase, |h z| ≤ M := fun z => by
    have := hhb 0 (Nat.zero_le _) z
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    exact this
  have hbh : ∀ z : Phase, ‖fderiv ℝ h z‖ ≤ M := fun z => by
    rw [adj_norm_fderiv]
    exact hhb 1 (by norm_num) z
  have hgs : ContDiff ℝ 1 (f u) := (adj_op_contDiff hD hpad hu).of_le (by simp)
  have hg5 : ContDiff ℝ 5 (f u) := (adj_op_contDiff hD hpad hu).of_le (by simp)
  have hh1 : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  have hg0 : ∀ z : Phase, ‖f u z‖ ≤ C * expW c z := fun z => by
    have := hb u hu z 0 (Nat.zero_le _)
    rwa [norm_iteratedFDeriv_zero] at this
  have hg1 : ∀ z : Phase, ‖fderiv ℝ (f u) z‖ ≤ C * expW c z := fun z => by
    rw [adj_norm_fderiv]
    exact hb u hu z 1 (by norm_num)
  have hgb : ∀ j : ℕ, j ≤ 5 → ∀ z : Phase, ‖iteratedFDeriv ℝ j (f u) z‖ ≤ C * expW c z :=
    fun j hj z => hb u hu z j hj
  -- the components of the current and the weighted derivatives
  have hcomp : ∀ k : Fin 3, ∀ y : Pos, inner ℝ (EuclideanSpace.single k (1 : ℝ)) (adj_Jvec (f u) h y) =
      ∫ v : Pos, adj_op_Fk (f u) h (EuclideanSpace.single k (1 : ℝ)) (y, v) := fun k y =>
    adj_op_inner_eq hc hC0.le hM hgs hh1 hg0 hg1 hhb0 hbh y (EuclideanSpace.single k (1 : ℝ)) (by simp)
  have hF : ∀ k : Fin 3, ContDiff ℝ 4 (adj_op_Fk (f u) h (EuclideanSpace.single k (1 : ℝ))) ∧
      ∀ j : ℕ, j ≤ 4 → ∀ z : Phase, ‖iteratedFDeriv ℝ j (adj_op_Fk (f u) h (EuclideanSpace.single k (1 : ℝ))) z‖
        ≤ 30 * M * C * expW c z := fun k =>
    adj_op_Fk_bound hg5 hgb hh hhb hC0.le hM _ (by simp)
  have hex : ∀ k : Fin 3, ContDiff ℝ 4 (fun x : Pos => ∫ v : Pos, adj_op_Fk (f u) h (EuclideanSpace.single k (1 : ℝ)) (x, v)) ∧
      (∀ j : ℕ, j ≤ 4 → ∀ x : Pos, ‖iteratedFDeriv ℝ j (fun x : Pos => ∫ v : Pos,
        adj_op_Fk (f u) h (EuclideanSpace.single k (1 : ℝ)) (x, v)) x‖ ≤ |30 * M * C| * R₀) ∧
      (∀ j : ℕ, j ≤ 4 → Integrable (fun x : Pos => iteratedFDeriv ℝ j (fun x : Pos => ∫ v : Pos,
        adj_op_Fk (f u) h (EuclideanSpace.single k (1 : ℝ)) (x, v)) x)) ∧
      (∀ j : ℕ, j ≤ 4 → ∫ x : Pos, ‖iteratedFDeriv ℝ j (fun x : Pos => ∫ v : Pos,
        adj_op_Fk (f u) h (EuclideanSpace.single k (1 : ℝ)) (x, v)) x‖ ≤ |30 * M * C| * R₀) := fun k =>
    hV (30 * M * C) _ (hF k).1 (hF k).2
  have hρeq : ∀ k : Fin 3, (fun y : Pos => inner ℝ (EuclideanSpace.single k (1 : ℝ)) (adj_Jvec (f u) h y)) =
      fun x : Pos => ∫ v : Pos, adj_op_Fk (f u) h (EuclideanSpace.single k (1 : ℝ)) (x, v) :=
    fun k => funext (hcomp k)
  have hmeas : ∀ k : Fin 3, AEStronglyMeasurable (fun x : Pos => ∫ v : Pos,
      adj_op_Fk (f u) h (EuclideanSpace.single k (1 : ℝ)) (x, v)) volume := fun k =>
    (hex k).1.continuous.aestronglyMeasurable
  have hint : ∀ k : Fin 3, Integrable (fun x : Pos => ∫ v : Pos,
      adj_op_Fk (f u) h (EuclideanSpace.single k (1 : ℝ)) (x, v)) := fun k => by
    have h0 := (hex k).2.2.1 0 (Nat.zero_le _)
    refine (integrable_norm_iff (hmeas k)).1 ?_
    simpa only [norm_iteratedFDeriv_zero] using h0.norm
  have hRb : ∀ k : Fin 3, ∀ y : Pos,
      |inner ℝ (EuclideanSpace.single k (1 : ℝ)) (adj_Jvec (f u) h y)| ≤ |30 * M * C| * R₀ := fun k y => by
    rw [hcomp k y, ← Real.norm_eq_abs]
    have := (hex k).2.1 0 (Nat.zero_le _) y
    rwa [norm_iteratedFDeriv_zero] at this
  have hρint : ∀ k : Fin 3, Integrable (fun y : Pos => inner ℝ (EuclideanSpace.single k (1 : ℝ)) (adj_Jvec (f u) h y)) := fun k => by
    rw [hρeq k]
    exact hint k
  have hfun : (fun x : Pos => adj_kernelConvolution (adj_testCurrent f (fun _ => h) u) x) =
      fun x : Pos => ∑ k : Fin 3, inner ℝ (EuclideanSpace.single k (1 : ℝ))
        (CoulombCutoff.kernelConv 1 (fun x : Pos => ∫ v : Pos,
          adj_op_Fk (f u) h (EuclideanSpace.single k (1 : ℝ)) (x, v)) x) := by
    funext x
    show adj_kernelConvolution (adj_Jvec (f u) h) x = _
    rw [adj_op_kernel_parseval (adj_Jvec (f u) h) x hρint hRb]
    exact Finset.sum_congr rfl fun k _ => by rw [hρeq k]
  have hKk : ∀ k : Fin 3, ContDiff ℝ 4 (CoulombCutoff.kernelConv 1 (fun x : Pos => ∫ v : Pos,
      adj_op_Fk (f u) h (EuclideanSpace.single k (1 : ℝ)) (x, v))) ∧
      ∀ j : ℕ, j ≤ 4 → ∀ x : Pos, ‖iteratedFDeriv ℝ j (CoulombCutoff.kernelConv 1 (fun x : Pos => ∫ v : Pos,
        adj_op_Fk (f u) h (EuclideanSpace.single k (1 : ℝ)) (x, v))) x‖ ≤ K₀ * (|30 * M * C| * R₀) := fun k =>
    ⟨(hK _ _ (hex k).1 (fun j hj => (hex k).2.2.1 j hj) (hex k).2.1 (hex k).2.2.2).1,
     fun j hj x => (hK _ _ (hex k).1 (fun j hj => (hex k).2.2.1 j hj) (hex k).2.1 (hex k).2.2.2).2.1 j hj x⟩
  rw [hfun]
  have hR' : |30 * M * C| * R₀ = 30 * M * C * R₀ := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM) hC0.le)]
  have hsum_cd : ContDiff ℝ 4 (fun x : Pos => ∑ k : Fin 3, inner ℝ (EuclideanSpace.single k (1 : ℝ))
      (CoulombCutoff.kernelConv 1 (fun x : Pos => ∫ v : Pos,
        adj_op_Fk (f u) h (EuclideanSpace.single k (1 : ℝ)) (x, v)) x)) :=
    ContDiff.sum fun k _ => (innerSL ℝ (EuclideanSpace.single k (1 : ℝ))).contDiff.comp (hKk k).1
  refine ⟨hsum_cd, fun j hj x => ?_⟩
  have hjsum : ∀ k ∈ (Finset.univ : Finset (Fin 3)), ContDiff ℝ j (fun x : Pos =>
      inner ℝ (EuclideanSpace.single k (1 : ℝ)) (CoulombCutoff.kernelConv 1 (fun x : Pos => ∫ v : Pos,
        adj_op_Fk (f u) h (EuclideanSpace.single k (1 : ℝ)) (x, v)) x)) := fun k _ =>
    ((innerSL ℝ (EuclideanSpace.single k (1 : ℝ))).contDiff.comp (hKk k).1).of_le (by exact_mod_cast hj)
  rw [iteratedFDeriv_sum hjsum, Finset.sum_apply]
  have hbk : ∀ k : Fin 3, ‖iteratedFDeriv ℝ j (fun x : Pos => inner ℝ (EuclideanSpace.single k (1 : ℝ))
      (CoulombCutoff.kernelConv 1 (fun x : Pos => ∫ v : Pos,
        adj_op_Fk (f u) h (EuclideanSpace.single k (1 : ℝ)) (x, v)) x)) x‖ ≤ K₀ * (30 * M * C * R₀) := fun k => by
    have hcomp' := ContinuousLinearMap.norm_iteratedFDeriv_comp_left (innerSL ℝ (EuclideanSpace.single k (1 : ℝ)))
      ((hKk k).1.contDiffAt (x := x)) (N := (4 : ℕ∞)) (n := j) (by exact_mod_cast hj)
    have hn1 : ‖innerSL ℝ (EuclideanSpace.single k (1 : ℝ))‖ ≤ 1 := by
      rw [innerSL_apply_norm]
      simp
    have hB := (hKk k).2 j hj x
    calc _ ≤ ‖innerSL ℝ (EuclideanSpace.single k (1 : ℝ))‖ * ‖iteratedFDeriv ℝ j
          (CoulombCutoff.kernelConv 1 (fun x : Pos => ∫ v : Pos,
            adj_op_Fk (f u) h (EuclideanSpace.single k (1 : ℝ)) (x, v))) x‖ := hcomp'
      _ ≤ 1 * (K₀ * (30 * M * C * R₀)) := mul_le_mul hn1 (by rw [← hR']; exact hB) (norm_nonneg _) zero_le_one
      _ = K₀ * (30 * M * C * R₀) := one_mul _
  calc _ ≤ ∑ k : Fin 3, ‖iteratedFDeriv ℝ j (fun x : Pos => inner ℝ (EuclideanSpace.single k (1 : ℝ))
          (CoulombCutoff.kernelConv 1 (fun x : Pos => ∫ v : Pos,
            adj_op_Fk (f u) h (EuclideanSpace.single k (1 : ℝ)) (x, v)) x)) x‖ := norm_sum_le _ _
    _ ≤ ∑ k : Fin 3, K₀ * (30 * M * C * R₀) := Finset.sum_le_sum fun k _ => hbk k
    _ = (90 * K₀ * C * R₀) * M := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end ChaosF.Proofs
