module
public import ChaosF.Section7.Proofs.SignedKernelImpulseBound
public import ChaosF.Section7.Proofs.SignedFixedKernelMeas

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6

/-- A bounded spatial force has a measurable impulse and integrable first
and second norms under any finite mark law, uniformly in the fixed receiver. -/
theorem signed_kernel_moments_integrable {F : Pred} {N : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ)
    (ha : L.I.a∈paddedWindow F.E.T pad) (hb : L.I.b∈paddedWindow F.E.T pad) (hh : 0 < L.I.h)
    (U : Pos → Pos) (hU : Measurable U) (D : ℝ) (hD : 0 ≤ D) (hB : ∀ z, ‖U z‖ ≤ D)
    (μ : Measure Phase) [IsFiniteMeasure μ] (z : Phase) :
    let X := signedKernelImpulse F L U z
    Measurable X ∧ Integrable X μ ∧ Integrable (fun y => ‖X y‖^2) μ := by
  let X := signedKernelImpulse F L U z
  have hs : Icc L.I.a L.I.b ⊆ paddedWindow F.E.T pad := fun _ hu =>
    ⟨ha.1.trans_le hu.1,hu.2.trans_lt hb.2⟩
  have hX : Measurable X := signed_fixed_kernel_meas L h.env.flow ha hs hL.order U hU z
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hBX (y) : ‖X y‖ ≤ L.I.h*(charge N*D) := by
    have hd := signed_kernel_impulse_dominate (F:=F) L U z y hL.order hh hL.len
      (fun _ => charge N*D) intervalIntegrable_const (fun _ _ => mul_nonneg hq hD)
      (fun u _ => by
        rw [norm_smul,Real.norm_of_nonneg hq]
        exact mul_le_mul_of_nonneg_left (hB _) hq)
    rw [intervalIntegral.integral_const,smul_eq_mul] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right hL.len (mul_nonneg hq hD))
  refine ⟨hX,Integrable.of_bound hX.aestronglyMeasurable _ (ae_of_all _ hBX),?_⟩
  exact Integrable.of_bound (hX.norm.pow_const 2).aestronglyMeasurable ((L.I.h*(charge N*D))^2)
    (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hBX y) 2)

end ChaosF.S7
