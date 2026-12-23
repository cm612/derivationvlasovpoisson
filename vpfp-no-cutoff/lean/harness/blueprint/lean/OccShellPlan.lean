module

public import VPFPChaos.Stops.FirstTest
public import VPFPChaos.Endgame.Setting
public import VPFPChaos.Occupation.Profile

/-! # Decomposition of `occ_shell` (companion note, time spent by a pair at short distances)

The structure is that of `first_approach_pair` (`FirstApproachPlan.lean`), with the test function `occPsi` in place of the angular
function, both signs, and the original process with a good stop in place of the measures `μ^{(k)}`. The periodic sum, the majorants and
the two-particle integral are the same. -/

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

/-! ## A. The test function (file `Endgame/OccTest.lean`). Same proofs as in `Stops/FirstTest.lean`. -/

/-- `OccStar` with `r_0 = 1/8` and `4h ≤ 4N^{-3/8} ≤ 1/8` for `N` large (support of `occPsi`: `occCut (‖z‖/h) = 0` for `‖z‖ ≥ 4h`, `angPhi = 0` for `‖z‖ > r_0`). -/
theorem isOcc_exists (hocc : OccStar) (l0 : ℝ) (hl0 : 0 < l0) (h2c : 2 * I.c * l0 ≤ 1) : ∃ (C : ℝ) (N0 : ℕ), 0 ≤ C ∧ 3 ≤ N0 ∧
    ∀ N : ℕ, N0 ≤ N → ∀ h : ℝ, bR N ≤ h → h ≤ Dd N → 2 * h < 1 / 8 ∧ ∃ Ψ : Pos → Pos → ℝ, IsOcc I N l0 (C * h ^ 3) h Ψ := by sorry

/-- `phiCut_contDiff`, `phiCut_compact`, `phiCut_supp`, `perSum_iter_bound`, `psiPair_C3b`. -/
theorem psiRel_C3b {N : ℕ} {l0 B h ρ U : ℝ} (hρ : 0 < ρ) (hU : 0 < U) {Ψ : Pos → Pos → ℝ} (hΨ : IsOcc I N l0 B h Ψ) :
    ∃ K : ℝ, IsC3b (psiRel I ρ U Ψ) K := by sorry

theorem psiRel_nonneg {N : ℕ} {l0 B h ρ U : ℝ} {Ψ : Pos → Pos → ℝ} (hΨ : IsOcc I N l0 B h Ψ) (w : Fin 2 → Phase) :
    0 ≤ psiRel I ρ U Ψ w := by sorry

theorem relOf_shift (a b : Pos) (w : Fin 2 → Phase) : relOf (shift a b w) = relOf w := by
  simp [relOf, shift]

/-! ## B. Pointwise bounds (file `Endgame/OccPointwise.lean`) -/

/-- The value: `0 ≤ relCut ≤ Ψ`. -/
theorem val_pointwise {N : ℕ} {l0 B h ρ U : ℝ} (hρ : 0 < ρ) (hU : 1 ≤ U) {Ψ : Pos → Pos → ℝ} (hΨ : IsOcc I N l0 B h Ψ) (w : Fin 2 → Phase)
    (hr : ρ < rd I.geom (w 0).1 (w 1).1) :
    ENNReal.ofReal (psiRel I ρ U Ψ w) ≤ perSum I.geom (valO ρ Ψ) (relOf w) := by sorry

/-- The generator, for `|u| < U`, where the cut is invisible: `gen_pointwise` of `first_approach_pair` (`K_near_regular`, `genK_rel`: `Stops/FirstGen.lean`).
If `r > 1/8` both `ψ` (near `w`) and the observable vanish (`2h < 1/8`). -/
theorem genO_pointwise (I : Interaction) : ∃ CK : ℝ, 0 ≤ CK ∧ ∀ {N : ℕ} {l0 B h ρ U : ℝ}, 1 ≤ N → 0 < ρ → 1 ≤ U → 2 * h < 1 / 8 →
    ∀ {Ψ : Pos → Pos → ℝ}, IsOcc I N l0 B h Ψ → ∀ w : Fin 2 → Phase, ρ < rd I.geom (w 0).1 (w 1).1 → ‖(w 0).2 - (w 1).2‖ < U →
      ENNReal.ofReal (max (genK I.σ (psiRel I ρ U Ψ) w (intForce I N w) + occObs I.geom h w / 2) 0) ≤
        perSum I.geom (genO I N h ρ Ψ + (fun _ => ENNReal.ofReal CK) * gradO ρ Ψ) (relOf w) := by sorry

/-- The velocity gradients, for every `u`: `|∇_u(χ(|u|²/U²)Ψ)| ≤ |∇_uΨ| + C Ψ`, twice (`gradV` sums over the two particles) (`U ≥ 1`; the derivative of `smoothTransition` is bounded). -/
theorem gradO_pointwise (I : Interaction) : ∃ Cχ : ℝ, 0 ≤ Cχ ∧ ∀ {N : ℕ} {l0 B h ρ U : ℝ}, 0 < ρ → 1 ≤ U →
    ∀ {Ψ : Pos → Pos → ℝ}, IsOcc I N l0 B h Ψ → ∀ w : Fin 2 → Phase, ρ < rd I.geom (w 0).1 (w 1).1 →
      ENNReal.ofReal (gradV (psiRel I ρ U Ψ) w) ≤ perSum I.geom ((fun _ => ENNReal.ofReal 2) * gradO ρ Ψ + (fun _ => ENNReal.ofReal Cχ) * valO ρ Ψ) (relOf w) := by sorry

/-! ## C. The majorants (file `Endgame/OccMaj.lean`) -/

theorem isMajE_all {N : ℕ} {l0 B h : ℝ} (hρ : 0 < rStarE N I.ε) (hB : 0 ≤ B) (hh : 2 * h < 1 / 8) {Ψ : Pos → Pos → ℝ} (hΨ : IsOcc I N l0 B h Ψ) :
    IsMajE I N l0 B (valO (rStarE N I.ε) Ψ) ∧ IsMajE I N l0 B (gradO (rStarE N I.ε) Ψ) ∧ IsMajE I N l0 B (genO I N h (rStarE N I.ε) Ψ) := by sorry

/-- `(a+b)^{p'} ≤ 2^{p'}(a^{p'} + b^{p'})` and `B_1^{p'} + B_2^{p'} ≤ (B_1+B_2)^{p'}`. -/
theorem IsMajE.add {N : ℕ} {l0 B1 B2 : ℝ} (h1 : 0 ≤ B1) (h2 : 0 ≤ B2) {H1 H2 : Phase → ℝ≥0∞} (m1 : IsMajE I N l0 B1 H1) (m2 : IsMajE I N l0 B2 H2) :
    IsMajE I N l0 (2 * (B1 + B2)) (H1 + H2) := by sorry

theorem IsMajE.const_mul {N : ℕ} {l0 B C : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) {H : Phase → ℝ≥0∞} (m : IsMajE I N l0 B H) :
    IsMajE I N l0 (C * B) ((fun _ => ENNReal.ofReal C) * H) := by sorry

theorem measurable_perSum (G : Geometry) {H : Phase → ℝ≥0∞} (hH : Measurable H) : Measurable (perSum G H) := by sorry

/-! ## D. The dual bound (file `Endgame/OccDual.lean`) -/

/-- The potential is above its pole for both signs: `g_lower_attr` for `ε = -1`; for `ε = 1`, `g_singular` near the periods and `g_lower_rep` elsewhere. -/
theorem g_pole_lower (I : Interaction) : ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ x : Pos, 0 < Metric.infDist x I.geom.periods →
    I.ε * I.c / Metric.infDist x I.geom.periods - Cg ≤ I.g x := by sorry

/-- `pair_dual_integral` for both signs (same proof, `wk_inv_le` with `g_pole_lower`). -/
theorem pair_dual_integralE (I : Interaction) (l0 : ℝ) (hl0 : 0 < l0) : ∃ Cd : ℝ≥0∞, Cd ≠ ⊤ ∧ ∀ (N : ℕ) (A κ t : ℝ), 1 ≤ N →
    lam l0 κ t ∈ Icc (l0 / 2) l0 → ∀ H : Phase → ℝ≥0∞, Measurable H → (∀ z u, 1 / 8 < ‖z‖ → H (z, u) = 0) →
      ∫⁻ w in Aset I.ε I.geom N A 2, perSum I.geom H (relOf w) ^ (256 / 255 : ℝ) *
          ENNReal.ofReal (wk I N (k := 2) (by norm_num) l0 κ t w) ^ (-(1 / 255 : ℝ)) ≤
        Cd * ∫⁻ q : Phase, H q ^ (256 / 255 : ℝ) * relKerE I.ε (lam l0 κ t) (2 * I.c / N) q := by sorry

/-- `λ(t) ∈ [λ_0/2, λ_0]` for `t ≤ T`, from `T κ ≤ log 2`. -/
theorem lam_mem_ok {T : ℝ≥0} {c : StopConsts} (hc : c.Ok I T) {t : ℝ≥0} (ht : t ≤ T) : lam c.l0 c.κ t ∈ Icc (c.l0 / 2) c.l0 := by sorry

theorem ofReal_rpow_cancel {B : ℝ} (hB : 0 ≤ B) : ENNReal.ofReal (B ^ (256 / 255 : ℝ)) ^ (255 / 256 : ℝ) = ENNReal.ofReal B := by
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_mul hB, show (256 / 255 : ℝ) * (255 / 256) = 1 by norm_num,
    Real.rpow_one]

/-- The expectation of a majorant before the stop. -/
theorem occ_mu_bound {T : ℝ≥0} {c : StopConsts} (hc : c.Ok I T) : ∃ Cm : ℝ, 0 ≤ Cm ∧ ∀ (N : ℕ) (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (ζ : Sp N → ℝ≥0∞), 1 ≤ N → IsGoodStop I T N fIn W c ζ → ∀ ι : Fin 2 → Fin N, Function.Injective ι → ∀ t : ℝ≥0, t ≤ T →
      ∀ (B : ℝ) (H : Phase → ℝ≥0∞), 0 ≤ B → IsMajE I N c.l0 B H →
        ∫⁻ p, (if (t : ℝ≥0∞) < ζ p then perSum I.geom H (relOf fun l => solAt I p.2 p.1.1 t (ι l)) else 0) ∂(PP fIn N W) ≤
          ENNReal.ofReal (Cm * B) := by
  obtain ⟨Cd, hCd, hd⟩ := pair_dual_integralE I c.l0 hc.1
  refine ⟨(ENNReal.ofReal (c.C0 ^ 2) ^ (1 / 256 : ℝ) * Cd ^ (255 / 256 : ℝ)).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro N fIn W ζ hN hζ ι hι t ht B H hB hH
  have hfin : ENNReal.ofReal (c.C0 ^ 2) ^ (1 / 256 : ℝ) * Cd ^ (255 / 256 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hCd)
  have h1 := hζ.dual 2 (by norm_num) ι hι t ht (fun w => perSum I.geom H (relOf w))
    ((measurable_perSum I.geom hH.meas).comp (by unfold relOf; fun_prop)) (fun a b w => by simp only [relOf_shift])
  have hl := lam_mem_ok hc ht
  refine h1.trans ?_
  have h2 := (hd N c.A c.κ t hN hl H hH.meas hH.supp).trans (mul_le_mul_right (hH.bound _ hl) _)
  have h3 := ENNReal.rpow_le_rpow h2 (show (0 : ℝ) ≤ 255 / 256 by norm_num)
  refine (mul_le_mul_right h3 _).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 255 / 256), ofReal_rpow_cancel hB, ← mul_assoc,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]

/-- The external flux: `IsGoodStop.flux`, `gradO_pointwise` on `𝒜_2`, `pair_dual_integralE`. -/
theorem occ_flux_bound {T : ℝ≥0} {c : StopConsts} (hc : c.Ok I T) : ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ (N : ℕ) (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (ζ : Sp N → ℝ≥0∞), 3 ≤ N → IsGoodStop I T N fIn W c ζ → ∀ ι : Fin 2 → Fin N, Function.Injective ι → ∀ t : ℝ≥0, t ≤ T →
      ∀ (B : ℝ) (H : Phase → ℝ≥0∞), 0 ≤ B → IsMajE I N c.l0 B H → ∀ (ψ : (Fin 2 → Phase) → ℝ) (K : ℝ), IsC3b ψ K →
        (∀ a b z, ψ (shift a b z) = ψ z) →
        (∀ w ∈ Aset I.ε I.geom N c.A 2, ENNReal.ofReal (gradV ψ w) ≤ perSum I.geom H (relOf w)) →
        ENNReal.ofReal |∫ p, (if (t : ℝ≥0∞) < ζ p then fluxTerm I N ι ψ (solAt I p.2 p.1.1 t) else 0) ∂(PP fIn N W)| ≤ ENNReal.ofReal (Cf * B) := by
  obtain ⟨Cd, hCd, hd⟩ := pair_dual_integralE I c.l0 hc.1
  refine ⟨(ENNReal.ofReal c.CF * Cd ^ (255 / 256 : ℝ)).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro N fIn W ζ hN hζ ι hι t ht B H hB hH ψ K hψ hsh hle
  have hfin : ENNReal.ofReal c.CF * Cd ^ (255 / 256 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hCd)
  have hl := lam_mem_ok hc ht
  refine (hζ.flux ι hι t ht ψ K hψ hsh).trans ?_
  have h0 : ∫⁻ z in Aset I.ε I.geom N c.A 2, ENNReal.ofReal (gradV ψ z) ^ (256 / 255 : ℝ) *
      ENNReal.ofReal (wk I N (by norm_num : 0 < 2) c.l0 c.κ t z) ^ (-(1 / 255 : ℝ)) ≤
      ∫⁻ w in Aset I.ε I.geom N c.A 2, perSum I.geom H (relOf w) ^ (256 / 255 : ℝ) *
          ENNReal.ofReal (wk I N (k := 2) (by norm_num) c.l0 c.κ t w) ^ (-(1 / 255 : ℝ)) :=
    setLIntegral_mono' (measurableSet_Aset _ _ _ _ _) fun w hw =>
      mul_le_mul_left (ENNReal.rpow_le_rpow (hle w hw) (by norm_num)) _
  have h2 := h0.trans ((hd N c.A c.κ t (by omega) hl H hH.meas hH.supp).trans (mul_le_mul_right (hH.bound _ hl) _))
  have h3 := ENNReal.rpow_le_rpow h2 (show (0 : ℝ) ≤ 255 / 256 by norm_num)
  refine (mul_le_mul_right h3 _).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 255 / 256), ofReal_rpow_cancel hB, ← mul_assoc,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]

/-! ## E. Before the stop (file `Endgame/OccShell.lean`) -/

/-- From `IsGoodStop.good` (`Good`: distances `> r_*`, `|v_i - B| < M√L`) and `solAt = solOf` before the lifetime. -/
theorem good_pair {T : ℝ≥0} {N : ℕ} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {c : StopConsts} {ζ : Sp N → ℝ≥0∞} (hζ : IsGoodStop I T N fIn W c ζ)
    {p : Sp N} {t : ℝ≥0} (ht : (t : ℝ≥0∞) < ζ p) {i j : Fin N} (hij : i ≠ j) :
    rStarE N I.ε < rd I.geom (solAt I p.2 p.1.1 t i).1 (solAt I p.2 p.1.1 t j).1 ∧
      ‖(solAt I p.2 p.1.1 t i).2 - (solAt I p.2 p.1.1 t j).2‖ < 2 * c.M * Real.sqrt (Lg N) + 1 := by sorry

theorem occObs_measurable (G : Geometry) (h : ℝ) : Measurable (occObs G h) := by sorry
theorem occObs_nonneg (G : Geometry) (h : ℝ) (w : Fin 2 → Phase) : 0 ≤ occObs G h w := by sorry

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

/-! ## F. Assembly: proved -/

theorem occ_shell (hocc : OccStar) (T : ℝ≥0) (c : StopConsts) (hc : c.Ok I T) :
    ∃ (C : ℝ) (N0 : ℕ), ∀ (N : ℕ) (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (ζ : Sp N → ℝ≥0∞), N0 ≤ N → IsGoodStop I T N fIn W c ζ →
      ∀ (i j : Fin N), i ≠ j → ∀ h : ℝ, bR N ≤ h → h ≤ Dd N →
        ∫⁻ p, (∫⁻ u in Icc (0 : ℝ) T, (if (u.toNNReal : ℝ≥0∞) < ζ p then
            ENNReal.ofReal (jb ((solAt I p.2 p.1.1 u.toNNReal i).2 - (solAt I p.2 p.1.1 u.toNNReal j).2)) *
              (if rd I.geom (solAt I p.2 p.1.1 u.toNNReal i).1 (solAt I p.2 p.1.1 u.toNNReal j).1 ≤ 2 * h then 1 else 0)
            else 0)) ∂(PP fIn N W) ≤ ENNReal.ofReal (C * h ^ 3) := by
  obtain ⟨C, N0, hC, hN03, hΨ⟩ := isOcc_exists (I := I) hocc c.l0 hc.1 hc.2.1
  obtain ⟨CK, hCK, hgen⟩ := genO_pointwise I
  obtain ⟨Cχ, hCχ, hgrad⟩ := gradO_pointwise I
  obtain ⟨Cm, hCm, hmu⟩ := occ_mu_bound (I := I) hc
  obtain ⟨Cf, hCf, hfl⟩ := occ_flux_bound (I := I) hc
  set K1 : ℝ := Cm + T * (Cm * (2 * (1 + CK)) + Cf * (2 * (2 + Cχ))) with hK1
  refine ⟨2 * (K1 * C), N0, ?_⟩
  intro N fIn W ζ hN hζ i j hij h hh1 hh2
  have hN3 : 3 ≤ N := hN03.trans hN
  obtain ⟨h8, Ψ, hO⟩ := hΨ N hN h hh1 hh2
  have hh0 : 0 ≤ h := le_trans (by unfold bR; positivity) hh1
  set B : ℝ := C * h ^ 3 with hB
  have hB0 : 0 ≤ B := by positivity
  set ρ := rStarE N I.ε with hρdef
  have hρ : 0 < ρ := by
    have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hlog : 0 < Real.log N := Real.log_pos hN1
    rw [hρdef]; unfold rStarE
    split_ifs
    · positivity
    · exact rStar_pos hN3
  set U : ℝ := 2 * c.M * Real.sqrt (Lg N) + 1 with hU
  have hM : 1 ≤ c.M := hc.2.2.2.2.2.1
  have hU1 : 1 ≤ U := by rw [hU]; have : 0 ≤ 2 * c.M * Real.sqrt (Lg N) := by positivity
                         linarith
  obtain ⟨m1, m2, m3⟩ := isMajE_all hρ hB0 h8 hO
  have mg := m3.add hB0 (by positivity) (m2.const_mul hCK hB0)
  have mf := (m2.const_mul (show (0 : ℝ) ≤ 2 by norm_num) hB0).add (by positivity) (by positivity) (m1.const_mul hCχ hB0)
  obtain ⟨K, hK⟩ := psiRel_C3b hρ (zero_lt_one.trans_le hU1) hO
  let ι : Fin 2 → Fin N := ![i, j]
  have hι : Function.Injective ι := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [ι]
  have hψsh : ∀ a b w, psiRel I ρ U Ψ (shift a b w) = psiRel I ρ U Ψ w := fun a b w => by unfold psiRel; rw [relOf_shift]
  have hD := hζ.dynkin T le_rfl ι hι (psiRel I ρ U Ψ) K hK (psiRel_nonneg hO) (occObs I.geom h) (occObs_measurable _ _) (occObs_nonneg _ _)
  -- the left side
  have hL : ∀ (p : Sp N) (u : ℝ), (if (u.toNNReal : ℝ≥0∞) < ζ p then
            ENNReal.ofReal (jb ((solAt I p.2 p.1.1 u.toNNReal i).2 - (solAt I p.2 p.1.1 u.toNNReal j).2)) *
              (if rd I.geom (solAt I p.2 p.1.1 u.toNNReal i).1 (solAt I p.2 p.1.1 u.toNNReal j).1 ≤ 2 * h then 1 else 0) else 0) =
        (if (u.toNNReal : ℝ≥0∞) < ζ p then ENNReal.ofReal (occObs I.geom h (fun l => solAt I p.2 p.1.1 u.toNNReal (ι l))) else 0) := by
    have hv : ∀ z : Config N, (fun l => z (ι l)) = ![z i, z j] := fun z => by
      funext l; fin_cases l <;> rfl
    simp only [hv]
    exact fun p u => occObs_if _ _ _ _ _
  rw [lintegral_congr fun p => lintegral_congr fun u => hL p u]
  -- the initial term
  have e1 : ∫⁻ p, (if 0 < ζ p then ENNReal.ofReal (psiRel I ρ U Ψ (fun l => solAt I p.2 p.1.1 0 (ι l))) else 0) ∂(PP fIn N W) ≤
      ENNReal.ofReal (Cm * B) := by
    refine (lintegral_mono fun p => ?_).trans (hmu N fIn W ζ (by omega) hζ ι hι 0 zero_le B _ hB0 m1)
    by_cases hp : 0 < ζ p
    · have hp' : ((0 : ℝ≥0) : ℝ≥0∞) < ζ p := by simpa using hp
      rw [ite_eq_left hp, ite_eq_left hp']
      exact val_pointwise hρ hU1 hO _ (good_pair hζ hp' (hι.ne (by decide))).1
    · rw [ite_eq_right hp]; exact zero_le
  -- the time integral
  have e2 : ∀ u ∈ Icc (0 : ℝ) T, (∫⁻ p, (if (u.toNNReal : ℝ≥0∞) < ζ p then
              ENNReal.ofReal (max (genK I.σ (psiRel I ρ U Ψ) (fun l => solAt I p.2 p.1.1 u.toNNReal (ι l))
                (intForce I N (fun l => solAt I p.2 p.1.1 u.toNNReal (ι l))) + occObs I.geom h (fun l => solAt I p.2 p.1.1 u.toNNReal (ι l)) / 2) 0)
              else 0) ∂(PP fIn N W)
            + ENNReal.ofReal |∫ p, (if (u.toNNReal : ℝ≥0∞) < ζ p then fluxTerm I N ι (psiRel I ρ U Ψ) (solAt I p.2 p.1.1 u.toNNReal) else 0) ∂(PP fIn N W)|)
        ≤ ENNReal.ofReal ((Cm * (2 * (1 + CK)) + Cf * (2 * (2 + Cχ))) * B) := by
    intro u hu
    have hu' : u.toNNReal ≤ T := by
      rw [← Real.toNNReal_coe (r := T)]; exact Real.toNNReal_le_toNNReal hu.2
    have g1 := hmu N fIn W ζ (by omega) hζ ι hι u.toNNReal hu' _ _ (by positivity) mg
    have g2 := hfl N fIn W ζ hN3 hζ ι hι u.toNNReal hu' _ _ (by positivity) mf (psiRel I ρ U Ψ) K hK hψsh
      (fun w hw => hgrad hρ hU1 hO w (hw.1 0 1 (by decide)))
    have : (Cm * (2 * (1 + CK)) + Cf * (2 * (2 + Cχ))) * B = Cm * (2 * (B + CK * B)) + Cf * (2 * (2 * B + Cχ * B)) := by ring
    rw [this, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add ((lintegral_mono fun p => ?_).trans g1) g2
    by_cases hp : (u.toNNReal : ℝ≥0∞) < ζ p
    · rw [ite_eq_left hp, ite_eq_left hp]
      have hg := good_pair hζ hp (hι.ne (show (0 : Fin 2) ≠ 1 by decide))
      exact hgen (by omega) hρ hU1 h8 hO _ hg.1 hg.2
    · rw [ite_eq_right hp]; exact zero_le
  have e3 := setLIntegral_mono' (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := T)) e2
  rw [setLIntegral_const, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (by positivity)] at e3
  have e4 := hD.trans (add_le_add e1 e3)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at e4
  have e5 := mul_le_mul_right e4 (2 : ℝ≥0∞)
  rw [← mul_assoc, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul] at e5
  refine e5.trans (le_of_eq ?_)
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  rw [hK1, hB]; ring

end VPFPChaos.Endgame
