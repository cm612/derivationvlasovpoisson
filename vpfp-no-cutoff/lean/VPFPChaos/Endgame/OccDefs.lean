module

public import VPFPChaos.Stops.FirstTest
public import VPFPChaos.Endgame.Setting
public import VPFPChaos.Occupation.Profile

/-! # Time spent by a pair at short distances: definitions (companion note)

The structure is that of `first_approach_pair` (`Stops/First*.lean`), with the occupation function `occPsi` in place of the angular
function, both signs, and the original process with a good stop. The plan is `harness/blueprint/lean/OccShellPlan.lean`. -/

@[expose] public section

open VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin VPFPChaos.Stops CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open Classical

namespace VPFPChaos.Endgame

/-! ## Definitions -/

/-- What is used of the occupation function: smooth off `z = 0`, nonnegative, supported in `|z| ≤ 1/8`, and the three norms. -/
structure IsOcc (I : Interaction) (N : ℕ) (l0 B h : ℝ) (Ψ : Pos → Pos → ℝ) : Prop where
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Phase => Ψ q.1 q.2) {q | q.1 ≠ 0}
  nonneg : ∀ z u, 0 ≤ Ψ z u
  supp : ∀ z u, 1 / 8 < ‖z‖ → Ψ z u = 0
  star : ∀ lam ∈ Icc (l0 / 2) l0,
    starIntE I.ε (rStarE N I.ε) (2 * I.c / N) lam Ψ ≤ ENNReal.ofReal (B ^ (256 / 255 : ℝ)) ∧
    starIntE I.ε (rStarE N I.ε) (2 * I.c / N) lam (fun z u => ‖gradient (fun u' => Ψ z u') u‖) ≤ ENNReal.ofReal (B ^ (256 / 255 : ℝ)) ∧
    starIntE I.ε (rStarE N I.ε) (2 * I.c / N) lam
      (fun z u => max (pairOp I.ε (2 * I.c / N) I.σ Ψ z u + 1 / 2 * jb u * (if ‖z‖ ≤ 2 * h then 1 else 0)) 0) ≤
        ENNReal.ofReal (B ^ (256 / 255 : ℝ))

/-- The cut function: `0` for `|z| ≤ ρ/2`, `Ψ` for `|z| ≥ ρ`, `|u| ≤ U`, and `0` for `|u|² ≥ 2U²` (`phiCut` with general radii). -/
noncomputable def relCut (ρ U : ℝ) (Ψ : Pos → Pos → ℝ) (z u : Pos) : ℝ :=
  Real.smoothTransition ((4 * ‖z‖ ^ 2 / ρ ^ 2 - 1) / 3) * (1 - Real.smoothTransition (‖u‖ ^ 2 / U ^ 2 - 1)) * Ψ z u

/-- The test function on pairs. -/
noncomputable def psiRel (I : Interaction) (ρ U : ℝ) (Ψ : Pos → Pos → ℝ) (w : Fin 2 → Phase) : ℝ :=
  perSum I.geom (fun q : Phase => relCut ρ U Ψ q.1 q.2) (relOf w)

/-- The observable `⟨u⟩ 1_{r ≤ 2h}`. -/
noncomputable def occObs (G : Geometry) (h : ℝ) (w : Fin 2 → Phase) : ℝ :=
  jb ((w 0).2 - (w 1).2) * (if rd G (w 0).1 (w 1).1 ≤ 2 * h then 1 else 0)

/-- Majorants, on `|z| > ρ`: the value of `Ψ`, -/
noncomputable def valO (ρ : ℝ) (Ψ : Pos → Pos → ℝ) : Phase → ℝ≥0∞ :=
  {q : Phase | ρ < ‖q.1‖}.indicator fun q => ENNReal.ofReal (Ψ q.1 q.2)
/-- its velocity gradient, -/
noncomputable def gradO (ρ : ℝ) (Ψ : Pos → Pos → ℝ) : Phase → ℝ≥0∞ :=
  {q : Phase | ρ < ‖q.1‖}.indicator fun q => ENNReal.ofReal ‖gradient (fun u' => Ψ q.1 u') q.2‖
/-- and the generator with the observable. -/
noncomputable def genO (I : Interaction) (N : ℕ) (h ρ : ℝ) (Ψ : Pos → Pos → ℝ) : Phase → ℝ≥0∞ :=
  {q : Phase | ρ < ‖q.1‖}.indicator fun q => ENNReal.ofReal
    (pairOp I.ε (2 * I.c / N) I.σ Ψ q.1 q.2 + 1 / 2 * jb q.2 * (if ‖q.1‖ ≤ 2 * h then 1 else 0))

/-- The kernel of the reduced norm for the sign `ε`. -/
noncomputable def relKerE (ε lam a : ℝ) (q : Phase) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp ((-ε * lam * a / ‖q.1‖ - lam * ‖q.2‖ ^ 2 / 2) / 255))

/-- Admissible majorants for the sign `I.ε`. -/
structure IsMajE (I : Interaction) (N : ℕ) (l0 B : ℝ) (H : Phase → ℝ≥0∞) : Prop where
  meas : Measurable H
  supp : ∀ z u, 1 / 8 < ‖z‖ → H (z, u) = 0
  bound : ∀ lam ∈ Icc (l0 / 2) l0, ∫⁻ q : Phase, H q ^ (256 / 255 : ℝ) * relKerE I.ε lam (2 * I.c / N) q ≤ ENNReal.ofReal (B ^ (256 / 255 : ℝ))

variable {I : Interaction}

theorem relOf_shift (a b : Pos) (w : Fin 2 → Phase) : relOf (shift a b w) = relOf w := by
  simp [relOf, shift]

theorem ofReal_rpow_cancel {B : ℝ} (hB : 0 ≤ B) : ENNReal.ofReal (B ^ (256 / 255 : ℝ)) ^ (255 / 256 : ℝ) = ENNReal.ofReal B := by
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_mul hB, show (256 / 255 : ℝ) * (255 / 256) = 1 by norm_num,
    Real.rpow_one]

/-- The integrand of `occ_shell` is the observable. -/
theorem occObs_if (G : Geometry) (h : ℝ) (P : Prop) [Decidable P] (a b : Phase) :
    (if P then ENNReal.ofReal (jb (a.2 - b.2)) * (if rd G a.1 b.1 ≤ 2 * h then 1 else 0) else 0) =
      (if P then ENNReal.ofReal (occObs G h ![a, b]) else 0) := by
  by_cases hP : P
  · rw [ite_eq_left hP, ite_eq_left hP]
    show _ = ENNReal.ofReal (jb (a.2 - b.2) * (if rd G a.1 b.1 ≤ 2 * h then 1 else 0))
    by_cases h2 : rd G a.1 b.1 ≤ 2 * h
    · rw [ite_eq_left h2, ite_eq_left h2, mul_one, mul_one]
    · rw [ite_eq_right h2, ite_eq_right h2, mul_zero, mul_zero, ENNReal.ofReal_zero]
  · rw [ite_eq_right hP, ite_eq_right hP]

theorem occObs_nonneg (G : Geometry) (h : ℝ) (w : Fin 2 → Phase) : 0 ≤ occObs G h w := by
  unfold occObs jb
  split_ifs <;> positivity

theorem occObs_measurable (G : Geometry) (h : ℝ) : Measurable (occObs G h) := by
  unfold occObs jb
  refine Measurable.mul (by fun_prop) (Measurable.ite ?_ measurable_const measurable_const)
  exact measurableSet_le (measurable_rd_coord G 0 1) measurable_const

/-- `λ(t) ∈ [λ_0/2, λ_0]` for `t ≤ T`, from `T κ ≤ log 2`. -/
theorem lam_mem_ok {T : ℝ≥0} {c : StopConsts} (hc : c.Ok I T) {t : ℝ≥0} (ht : t ≤ T) : lam c.l0 c.κ t ∈ Icc (c.l0 / 2) c.l0 := by
  obtain ⟨h1, -, h3, h4, -⟩ := hc
  have htT : (t : ℝ) ≤ T := NNReal.coe_le_coe.2 ht
  have h5 : c.κ * t ≤ Real.log 2 := by nlinarith [t.coe_nonneg]
  unfold lam
  constructor
  · have : Real.exp (-Real.log 2) ≤ Real.exp (-c.κ * t) := Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_neg, Real.exp_log (by norm_num)] at this
    nlinarith
  · have : Real.exp (-c.κ * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg h3 t.coe_nonneg])
    nlinarith

/-- From `IsGoodStop.good` (`Good`: distances `> r_*`, `|v_i - B| < M√L`) and `solAt = solOf` before the lifetime. -/
theorem good_pair {T : ℝ≥0} {N : ℕ} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {c : StopConsts} {ζ : Sp N → ℝ≥0∞} (hζ : IsGoodStop I T N fIn W c ζ)
    {p : Sp N} {t : ℝ≥0} (ht : (t : ℝ≥0∞) < ζ p) {i j : Fin N} (hij : i ≠ j) :
    rStarE N I.ε < rd I.geom (solAt I p.2 p.1.1 t i).1 (solAt I p.2 p.1.1 t j).1 ∧
      ‖(solAt I p.2 p.1.1 t i).2 - (solAt I p.2 p.1.1 t j).2‖ < 2 * c.M * Real.sqrt (Lg N) + 1 := by
  have hl : (t : ℝ≥0∞) < lifetime I p.2 p.1.1 := ht.trans_le (hζ.le_life p)
  have hg := hζ.good p t hl ht
  have he : solAt I p.2 p.1.1 t = solOf I hl t := by unfold solAt; rw [dite_eq_left hl]
  rw [he]
  refine ⟨hg.1 i j hij, ?_⟩
  have h1 := hg.2.1 i
  have h2 := hg.2.1 j
  have h3 := norm_sub_le_norm_sub_add_norm_sub (solOf I hl t i).2 (B0eff I.geom 0) (solOf I hl t j).2
  rw [norm_sub_rev (B0eff I.geom 0)] at h3
  linarith

end VPFPChaos.Endgame
