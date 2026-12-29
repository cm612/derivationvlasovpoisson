module

public import RieszChaos.ProofsB.VarSup.ProcessPairL2
public import RieszChaos.ProofsB.VarSup.ProcessCriteria

/-! # Quadratic approximants to the stopped likelihood (TeX 605–639) -/

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f} {m : ℕ}

/-- Each approximating kernel is separately centred. The regularity
constant here can depend on the fixed regularization. -/
structure VarSupQuadratic (μ : Measure Phase) (T : ℝ) where
  K : processTimeInterval T → Phase → Phase → ℝ
  c : processTimeInterval T → ℝ
  meas : ∀ t, Measurable (Function.uncurry (K t))
  bounded : ∀ t, ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, |K t x y| ≤ C
  centre : ∀ t, IsSeparatelyCentred μ (K t)
  cont : ∀ x y, Continuous (fun t => K t x y)
  time : ∃ L : ℝ, 0 ≤ L ∧ ∀ s t, |c t - c s| ≤ L * dist s t ∧
    (∫ p, (K t p.1 p.2 - K s p.1 p.2)^2 ∂μ.prod μ) ≤ L * dist s t ^ 2

noncomputable def varSupQuadPath {μ : Measure Phase} (Q : VarSupQuadratic μ T)
    {n : ℕ} (z : Config n) (t : processTimeInterval T) : ℝ :=
  pairKernelAverage (Q.K t) z + Q.c t

/-- Comparison with the unstopped quadratic statistic until the first hit. -/
def VarSupQuadApprox (f : ℝ → Phase → ℝ)
    (Q : ℕ → VarSupQuadratic (vlasovMeasure f 0) T)
    (X : (n : ℕ) → Config n → C(processTimeInterval T, (Fin m → ℝ) × ℝ)) : Prop :=
  ∀ M : ℝ, 0 < M → ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
    ∀ᶠ r in atTop, ∀ᶠ n in atTop, initialProductLaw (f 0) n
      {z | ∃ t, VarSupPrefix Prod.snd M (X n z) t ∧
        ε < |varSupQuadPath (Q r) z t - (X n z t).2|} ≤ δ

/-- Continuity of the approximating path is deterministic. -/
theorem varSup_quad_continuous {μ : Measure Phase} (Q : VarSupQuadratic μ T)
    {n : ℕ} (z : Config n) : Continuous (varSupQuadPath Q z) := by
  obtain ⟨L,hL,h⟩ := Q.time
  have hc : LipschitzWith ⟨L,hL⟩ Q.c := by
    apply LipschitzWith.of_dist_le_mul
    intro t s
    rw [Real.dist_eq,dist_comm t s]
    exact (h s t).1
  apply Continuous.add _ hc.continuous
  apply continuous_const.mul
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  by_cases hij : i < j
  · simp only [if_pos hij]
    exact Q.cont _ _
  · simp only [if_neg hij]
    exact continuous_const

theorem varSup_quad_pair_sub {n : ℕ} (K H : Phase → Phase → ℝ) (z : Config n) :
    pairKernelAverage K z - pairKernelAverage H z =
      pairKernelAverage (fun x y => K x y - H x y) z := by
  simp only [pairKernelAverage,← mul_sub,← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split <;> simp

end RieszChaos.ProofsB
