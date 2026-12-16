module

public import CoulombCutoff.Setting.ParticleSystem
public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import CoulombCutoff.Infra.Flow.GlobalSolution

/-!
# Global flows of Lipschitz vector fields

Infrastructure I1, node A.I1.1 (PLAN §3). Realises the existence of the particle flow of rev4
`eq:particles` (R4.1.3, used in rev4 Theorem 1, `theo:main`, and in the definition of `F_N` of
R4.2.2) and of the characteristics of R4.4.3.
Lean form: the flow of an autonomous globally Lipschitz field `F : E → E` on a finite-dimensional
real normed space, as a predicate `IsFlow F Φ` (no `Classical.choose` in statements); the field
`particleField Kε` of the cutoff particle system is Lipschitz, so `IsParticleFlow` is non-vacuous.
Differs from the paper: the paper takes existence for granted (Lipschitz field).

Main declarations: `IsFlow`, `exists_flow_of_lipschitz`, `isParticleFlow_iff_isFlow`,
`particleField_sub_le`, `exists_particleFlow`.
-/

@[expose] public section

namespace CoulombCutoff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `Φ t x` is the value at time `t ∈ ℝ` of the solution of `ẏ = F(y)` started at `x`
(infrastructure I1, A.I1.1). -/
structure IsFlow (F : E → E) (Φ : ℝ → E → E) : Prop where
  /-- Initial condition. -/
  zero : ∀ x, Φ 0 x = x
  /-- The ODE, for all times. -/
  deriv : ∀ x t, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t

/-- A.I1.1 (I1; serves rev4 Theorem 1 and R4.4.3): a globally Lipschitz field on a
finite-dimensional real normed space has a global flow. -/
theorem exists_flow_of_lipschitz [FiniteDimensional ℝ E] {K : NNReal} {F : E → E}
    (hF : LipschitzWith K F) : ∃ Φ : ℝ → E → E, IsFlow F Φ := by
  have hcont : Continuous (Function.uncurry fun (_ : ℝ) (y : E) => F y) :=
    hF.continuous.comp continuous_snd
  choose y hy0 hy using fun x : E => exists_global_solution (K := K) hcont (fun _ => hF) 0 x
  exact ⟨fun t x => y x t, ⟨fun x => hy0 x, fun x t => hy x t⟩⟩

end General

/-- A.Set.7 / A.I1.1: `IsParticleFlow` is `IsFlow` of `particleField` (rev4 `eq:particles`). -/
theorem isParticleFlow_iff_isFlow {N : ℕ} (Kε : Pos → Pos) (Φ : ℝ → Config N → Config N) :
    IsParticleFlow Kε Φ ↔ IsFlow (particleField Kε) Φ :=
  ⟨fun h => ⟨h.zero, h.deriv⟩, fun h => ⟨h.zero, h.deriv⟩⟩

/-- A.I1.1 (rev4 `eq:particles`, R4.1.3): the particle field of a cutoff kernel with
`0 < ε`, `0 ≤ C₀` is globally Lipschitz in the sup norm of `Config N`, with constant
`1 + 2 C₀ ε⁻³` (velocity component `1`; force component `(N-1)/N · 2 C₀ ε⁻³ ≤ 2 C₀ ε⁻³`). -/
theorem particleField_sub_le {N : ℕ} {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hε : 0 < ε) (hC₀ : 0 ≤ C₀)
    (hK : IsCutoffKernel ω ε C₀ Kε) (Z Z' : Config N) :
    ‖particleField Kε Z - particleField Kε Z'‖ ≤ (1 + 2 * C₀ * (ε ^ 3)⁻¹) * ‖Z - Z'‖ := by
  set C : ℝ := C₀ * (ε ^ 3)⁻¹ with hC
  have hC0 : 0 ≤ C := by positivity
  have hZ : ∀ i, ‖Z i - Z' i‖ ≤ ‖Z - Z'‖ := fun i => norm_le_pi_norm (Z - Z') i
  have hZ1 : ∀ i, ‖(Z i).1 - (Z' i).1‖ ≤ ‖Z - Z'‖ := fun i =>
    le_trans (by simpa using norm_fst_le (Z i - Z' i)) (hZ i)
  have hZ2 : ∀ i, ‖(Z i).2 - (Z' i).2‖ ≤ ‖Z - Z'‖ := fun i =>
    le_trans (by simpa using norm_snd_le (Z i - Z' i)) (hZ i)
  have hn : 0 ≤ ‖Z - Z'‖ := norm_nonneg _
  have hr : 0 ≤ (1 + 2 * C₀ * (ε ^ 3)⁻¹) * ‖Z - Z'‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg hr).2 fun i => ?_
  have hforce : ‖particleForce Kε Z i - particleForce Kε Z' i‖ ≤ 2 * C * ‖Z - Z'‖ := by
    have hij : ∀ j ∈ Finset.univ.erase i,
        ‖Kε ((Z i).1 - (Z j).1) - Kε ((Z' i).1 - (Z' j).1)‖ ≤ 2 * C * ‖Z - Z'‖ := by
      intro j _
      refine (hK.lipschitz _ _).trans ?_
      have : ‖((Z i).1 - (Z j).1) - ((Z' i).1 - (Z' j).1)‖ ≤ 2 * ‖Z - Z'‖ := by
        calc _ = ‖((Z i).1 - (Z' i).1) - ((Z j).1 - (Z' j).1)‖ := by congr 1; abel
          _ ≤ ‖(Z i).1 - (Z' i).1‖ + ‖(Z j).1 - (Z' j).1‖ := norm_sub_le _ _
          _ ≤ 2 * ‖Z - Z'‖ := by linarith [hZ1 i, hZ1 j]
      calc C₀ * (ε ^ 3)⁻¹ * ‖_‖ ≤ C * (2 * ‖Z - Z'‖) := by gcongr
        _ = 2 * C * ‖Z - Z'‖ := by ring
    unfold particleForce
    rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, norm_inv, Real.norm_natCast]
    have hcard : ((Finset.univ.erase i).card : ℝ) = N - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
      have : 1 ≤ N := Fin.pos i
      simp [Nat.cast_sub this]
    have hNpos : (0 : ℝ) < N := by exact_mod_cast Fin.pos i
    calc (N : ℝ)⁻¹ * ‖∑ j ∈ Finset.univ.erase i,
            (Kε ((Z i).1 - (Z j).1) - Kε ((Z' i).1 - (Z' j).1))‖
        ≤ (N : ℝ)⁻¹ * ((Finset.univ.erase i).card * (2 * C * ‖Z - Z'‖)) := by
          gcongr
          simpa using (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ hij)
      _ = ((N - 1) / N) * (2 * C * ‖Z - Z'‖) := by rw [hcard]; field_simp
      _ ≤ 1 * (2 * C * ‖Z - Z'‖) := by
          gcongr
          rw [div_le_one hNpos]; linarith
      _ = _ := one_mul _
  have : ‖particleField Kε Z i - particleField Kε Z' i‖ =
      max ‖(Z i).2 - (Z' i).2‖ ‖particleForce Kε Z i - particleForce Kε Z' i‖ := by
    simp [particleField, Prod.norm_def]
  show ‖particleField Kε Z i - particleField Kε Z' i‖ ≤ _
  rw [this]
  refine max_le ?_ ?_
  · nlinarith [hZ2 i, mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hC0) hn]
  · nlinarith [hforce, hC]

/-- A.I1.1 (non-vacuity of A.Set.7, rev4 `eq:particles`): the particle flow exists for every
cutoff kernel of the class `eq:core` with `ε > 0`. -/
theorem exists_particleFlow {N : ℕ} {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hε : 0 < ε) (hC₀ : 0 ≤ C₀)
    (hK : IsCutoffKernel ω ε C₀ Kε) : ∃ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ := by
  have hL : LipschitzWith (Real.toNNReal (1 + 2 * C₀ * (ε ^ 3)⁻¹)) (particleField (N := N) Kε) :=
    LipschitzWith.of_dist_le_mul fun Z Z' => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
      exact particleField_sub_le hε hC₀ hK Z Z'
  obtain ⟨Φ, hΦ⟩ := exists_flow_of_lipschitz hL
  exact ⟨Φ, (isParticleFlow_iff_isFlow Kε Φ).2 hΦ⟩

end CoulombCutoff
