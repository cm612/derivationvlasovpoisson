module

public import RieszChaos.ProofsB.MicGraphNorm
public import RieszChaos.Setting.Empirical
public import RieszChaos.Setting.Linearised
public import RieszChaos.Setting.Measures

/-!
# Moment bound for pair averages of centred kernels (`eq:graph`, M5)

For a probability measure `μ`, a bounded measurable symmetric kernel `p` with
`∫ p(z,w) dμ(w) = 0` for all `z`, and `l ≥ 1`, the normalised pair statistic
`N⁻¹ ∑_{i<j} p(Z_i,Z_j)` under `μ^{⊗N}` satisfies

  `‖B_N(p)‖_{2l} ≤ C_l (A + M/N)`,

with `A = sup_z (∫ p(z,w)² dμ(w))^{1/2}` (the row norm) and `M = sup |p|`.  The proof combines
the undecoupled Giné--Latała--Zinn bound `glz_undecoupled_moment` (Part A,
`CoulombCutoff.Infra.Probability.Undecouple`) with the comparisons `‖p‖_HS ≤ A` and
`‖p‖_op ≤ A` of `MicGraphNorm`.

Main declarations: `mic_graph_moment` (abstract `μ`) and `mic_graph_moment_pairKernel`
(`pairKernelAverage` under `productLaw f s N`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace RieszChaos.ProofsB

open CoulombCutoff RieszChaos

/-- Arithmetic of the four GLZ terms: with `q ≥ 0`, the GLZ bound by the row norm `A` and the
sup norm `M` is at most `C_q (A + M/N)`. -/
lemma mic_glz_arith {q : ℝ} (hq : 0 ≤ q) {N : ℕ} (hN : 1 ≤ N) {C : ℝ} (hC : 0 ≤ C)
    (A M H2 O : ℝ≥0∞) (hH2 : H2 ≤ A) (hO : O ≤ A) :
    ENNReal.ofReal C * (ENNReal.ofReal (Real.sqrt q) * H2 + ENNReal.ofReal q * O +
        ENNReal.ofReal (q ^ (3 / 2 : ℝ) / Real.sqrt N) * A + ENNReal.ofReal (q ^ 2 / N) * M) ≤
      ENNReal.ofReal (C * (Real.sqrt q + q + q ^ (3 / 2 : ℝ) + q ^ 2)) *
        (A + ENNReal.ofReal (N : ℝ)⁻¹ * M) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsN : (1 : ℝ) ≤ Real.sqrt N := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hN'
  have hq32 : 0 ≤ q ^ (3 / 2 : ℝ) := Real.rpow_nonneg hq _
  have hsq0 : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have h3 : ENNReal.ofReal (q ^ (3 / 2 : ℝ) / Real.sqrt N) ≤ ENNReal.ofReal (q ^ (3 / 2 : ℝ)) :=
    ENNReal.ofReal_le_ofReal (div_le_self hq32 hsN)
  have h4 : ENNReal.ofReal (q ^ 2 / N) = ENNReal.ofReal (q ^ 2) * ENNReal.ofReal (N : ℝ)⁻¹ := by
    rw [← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv]
  have e1 : ENNReal.ofReal (Real.sqrt q + q + q ^ (3 / 2 : ℝ)) =
      ENNReal.ofReal (Real.sqrt q) + ENNReal.ofReal q + ENNReal.ofReal (q ^ (3 / 2 : ℝ)) := by
    rw [ENNReal.ofReal_add (add_nonneg hsq0 hq) hq32, ENNReal.ofReal_add hsq0 hq]
  have hinner : ENNReal.ofReal (Real.sqrt q) * H2 + ENNReal.ofReal q * O +
      ENNReal.ofReal (q ^ (3 / 2 : ℝ) / Real.sqrt N) * A + ENNReal.ofReal (q ^ 2 / N) * M ≤
      ENNReal.ofReal (Real.sqrt q + q + q ^ (3 / 2 : ℝ)) * A +
        ENNReal.ofReal (q ^ 2) * (ENNReal.ofReal (N : ℝ)⁻¹ * M) := by
    rw [h4, mul_assoc (ENNReal.ofReal (q ^ 2)) (ENNReal.ofReal (N : ℝ)⁻¹) M, e1, add_mul, add_mul]
    exact add_le_add (add_le_add (add_le_add (mul_le_mul_right hH2 _) (mul_le_mul_right hO _))
      (mul_le_mul_left h3 _)) le_rfl
  have hK1 : C * (Real.sqrt q + q + q ^ (3 / 2 : ℝ)) ≤
      C * (Real.sqrt q + q + q ^ (3 / 2 : ℝ) + q ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith [sq_nonneg q]) hC
  have hK2 : C * q ^ 2 ≤ C * (Real.sqrt q + q + q ^ (3 / 2 : ℝ) + q ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith [sq_nonneg q]) hC
  calc ENNReal.ofReal C * (ENNReal.ofReal (Real.sqrt q) * H2 + ENNReal.ofReal q * O +
        ENNReal.ofReal (q ^ (3 / 2 : ℝ) / Real.sqrt N) * A + ENNReal.ofReal (q ^ 2 / N) * M)
      ≤ ENNReal.ofReal C * (ENNReal.ofReal (Real.sqrt q + q + q ^ (3 / 2 : ℝ)) * A +
          ENNReal.ofReal (q ^ 2) * (ENNReal.ofReal (N : ℝ)⁻¹ * M)) :=
        mul_le_mul_right hinner _
    _ = (ENNReal.ofReal C * ENNReal.ofReal (Real.sqrt q + q + q ^ (3 / 2 : ℝ))) * A +
          (ENNReal.ofReal C * ENNReal.ofReal (q ^ 2)) * (ENNReal.ofReal (N : ℝ)⁻¹ * M) := by
        ring
    _ = ENNReal.ofReal (C * (Real.sqrt q + q + q ^ (3 / 2 : ℝ))) * A +
          ENNReal.ofReal (C * q ^ 2) * (ENNReal.ofReal (N : ℝ)⁻¹ * M) := by
        rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_mul hC]
    _ ≤ ENNReal.ofReal (C * (Real.sqrt q + q + q ^ (3 / 2 : ℝ) + q ^ 2)) * A +
          ENNReal.ofReal (C * (Real.sqrt q + q + q ^ (3 / 2 : ℝ) + q ^ 2)) *
            (ENNReal.ofReal (N : ℝ)⁻¹ * M) :=
        add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _)
          (mul_le_mul_left (ENNReal.ofReal_le_ofReal hK2) _)
    _ = ENNReal.ofReal (C * (Real.sqrt q + q + q ^ (3 / 2 : ℝ) + q ^ 2)) *
            (A + ENNReal.ofReal (N : ℝ)⁻¹ * M) := by
        ring

/-- M5, `eq:graph`: `L^{2l}` bound of the normalised pair statistic of a centred symmetric
kernel under `μ^{⊗N}`, by the row norm and the sup norm. -/
theorem mic_graph_moment (l : ℕ) (hl : 1 ≤ l) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : Type) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
      (N : ℕ) (_ : 1 ≤ N) (p : α → α → ℝ), Measurable (Function.uncurry p) →
      (∀ z z', p z z' = p z' z) → (∀ z, ∫ z', p z z' ∂μ = 0) →
      eLpNorm (fun Z : Fin N → α => (N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, p (Z i) (Z j))
        (ENNReal.ofReal (2 * (l : ℝ))) (Measure.pi fun _ : Fin N => μ) ≤
        ENNReal.ofReal C * (rowNorm μ p + ENNReal.ofReal (N : ℝ)⁻¹ * supNorm p) := by
  obtain ⟨C0, hC0, hG⟩ := glz_undecoupled_moment.{0}
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hq : (2 : ℝ) ≤ 2 * l := by linarith
  have hq0 : (0 : ℝ) ≤ 2 * l := by linarith
  have hpos : 0 < C0 * (Real.sqrt (2 * l) + 2 * l + (2 * l) ^ (3 / 2 : ℝ) + (2 * l) ^ 2) := by
    have h1 := Real.sqrt_nonneg (2 * (l : ℝ))
    have h2 := Real.rpow_nonneg hq0 (3 / 2 : ℝ)
    have h3 : (0 : ℝ) < (2 * (l : ℝ)) ^ 2 := pow_pos (by linarith) 2
    exact mul_pos hC0 (by linarith)
  refine ⟨C0 * (Real.sqrt (2 * l) + 2 * l + (2 * l) ^ (3 / 2 : ℝ) + (2 * l) ^ 2), hpos, ?_⟩
  intro α _ μ _ N hN p hm hs hc
  have h := hG α μ N hN (2 * (l : ℝ)) hq p hm hs hc
  have hH2 := mic_HNorm2_le μ p hm
  have hO := mic_opNormL2_le μ p hm
  exact h.trans (mic_glz_arith hq0 hN hC0.le (rowNorm μ p) (supNorm p) (HNorm2 μ p)
    (opNormL2 μ p) hH2 hO)

/-- The pair statistic written with the index set `Finset.Ioi i`. -/
lemma mic_pairKernel_eq_Ioi {N : ℕ} (P : Phase → Phase → ℝ) (Z : Config N) :
    pairKernelAverage P Z = (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, P (Z i) (Z j) := by
  unfold pairKernelAverage
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hset : Finset.univ.filter (fun j : Fin N => i < j) = Finset.Ioi i := by
    ext j; simp
  rw [← hset, Finset.sum_filter]

/-- M5 under the time-`s` product law of a probability density `f_s dz`: the pair statistic
`pairKernelAverage P` has `L^{2l}` norm bounded by the row norm and the sup norm. -/
theorem mic_graph_moment_pairKernel (l : ℕ) (hl : 1 ≤ l) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → Phase → ℝ) (s : ℝ) [IsProbabilityMeasure (vlasovMeasure f s)]
      (N : ℕ) (_ : 1 ≤ N) (P : Phase → Phase → ℝ), Measurable (Function.uncurry P) →
      (∀ z z', P z z' = P z' z) → (∀ z, ∫ z', P z z' ∂(vlasovMeasure f s) = 0) →
      eLpNorm (fun Z : Config N => pairKernelAverage P Z) (ENNReal.ofReal (2 * (l : ℝ)))
        (productLaw f s N) ≤
        ENNReal.ofReal C * (rowNorm (vlasovMeasure f s) P +
          ENNReal.ofReal (N : ℝ)⁻¹ * supNorm P) := by
  obtain ⟨C, hC, hG⟩ := mic_graph_moment l hl
  refine ⟨C, hC, ?_⟩
  intro f s _ N hN P hm hs hc
  have key : (fun Z : Config N => pairKernelAverage P Z) =
      fun Z : Config N => (N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, P (Z i) (Z j) :=
    funext fun Z => mic_pairKernel_eq_Ioi P Z
  rw [key]
  exact hG Phase (vlasovMeasure f s) N hN P hm hs hc

end RieszChaos.ProofsB
