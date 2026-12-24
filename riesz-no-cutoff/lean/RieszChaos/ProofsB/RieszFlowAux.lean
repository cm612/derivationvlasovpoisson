module

public import RieszChaos.Setting.Prelude
public import CoulombCutoff.Infra.Flow.Liouville
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Proof of `exists_rieszParticleFlow`

Adapted from Part A `CoulombCutoff.Infra.Flow.{GlobalSolution,Existence,Group,TimeIndependent,
TimeDependent,Dependence,Liouville}` and from
`coulomb-repulsive/lean/RepulsiveChaos/Infra/Flow/Core.lean` (kernel derivative formulas).

The true Riesz flow is constructed on the collision-free set by energy conservation and
collision avoidance; global existence is obtained through globally Lipschitz truncations of the
kernel, which also give measurability (pointwise limit) and volume preservation (Liouville).
-/

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology Metric InnerProductSpace
open scoped NNReal ENNReal

/-- Copy of `RieszChaos.rieszAcceleration` (`Setting/ParticleFlow.lean:37-41`) so that this
module only imports `Setting.Prelude` and can be imported by `Setting/ParticleFlow.lean`. -/
noncomputable def rieszAcceleration {N : ℕ} (α : ℝ) (Z : Config N) (i : Fin N) : Pos :=
  (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i,
    rieszKernel α (configPosition Z i - configPosition Z j)

/-- Copy of `RieszChaos.rieszParticleField` (`Setting/ParticleFlow.lean:46-47`). -/
noncomputable def rieszParticleField {N : ℕ} (α : ℝ) (Z : Config N) : Config N :=
  fun i => (configVelocity Z i, rieszAcceleration α Z i)

/-- Copy of `RieszChaos.rieszAcceleration_eq_zero_of_le_one`
(`Setting/ParticleFlow.lean:51-63`). -/
lemma rieszAcceleration_eq_zero_of_le_one {N : ℕ} (hN : N ≤ 1) (α : ℝ)
    (Z : Config N) (i : Fin N) : rieszAcceleration α Z i = 0 := by
  unfold rieszAcceleration
  have hcard : (Finset.univ.erase i).card = 0 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  have hempty : (Finset.univ.erase i : Finset (Fin N)) = ∅ := Finset.card_eq_zero.mp hcard
  simp [hempty]

/-- Copy of `RieszChaos.volume_phase_position_eq_zero`
(`Setting/ParticleFlow.lean:181-188`). -/
lemma volume_phase_position_eq_zero (p : Pos) :
    (volume : Measure Phase) {z : Phase | position z = p} = 0 := by
  have hset : {z : Phase | position z = p} = {p} ×ˢ (Set.univ : Set Pos) := by
    ext z
    simp [position]
  rw [hset, show (volume : Measure Phase) =
    (volume : Measure Pos).prod (volume : Measure Pos) from rfl]
  rw [Measure.prod_prod]
  simp

/-- Copy of `RieszChaos.sigmaFinite_volume_config`
(`Setting/ParticleFlow.lean:193-197`). -/
lemma sigmaFinite_volume_config (N : ℕ) : SigmaFinite (volume : Measure (Config N)) := by
  rw [show (volume : Measure (Config N)) =
    Measure.pi (fun _ : Fin N => (volume : Measure Phase)) from rfl]
  exact Measure.pi.sigmaFinite _

/-- Copy of `RieszChaos.volume_collisionPair_eq_zero`
(`Setting/ParticleFlow.lean:202-243`). -/
lemma volume_collisionPair_eq_zero {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    (volume : Measure (Config N))
      {Z : Config N | configPosition Z i = configPosition Z j} = 0 := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    have : SigmaFinite (volume : Measure (Config n)) := sigmaFinite_volume_config n
    obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hij.symm
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Phase) i
    let A : Set (Phase × Config n) :=
      {p | position p.1 = position (p.2 j')}
    have hE : {Z : Config (n + 1) | configPosition Z i = configPosition Z j} = e ⁻¹' A := by
      ext Z
      simp [e, A, configPosition, Fin.removeNth_apply, hj']
    have hA : MeasurableSet A := by
      have h1 : Continuous (fun p : Phase × Config n => position p.1) :=
        continuous_fst.comp continuous_fst
      have h2 : Continuous (fun p : Phase × Config n => position (p.2 j')) :=
        continuous_fst.comp ((continuous_apply j').comp continuous_snd)
      exact (isClosed_eq h1 h2).measurableSet
    have hmp := measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => (volume : Measure Phase)) i
    have hvol : (volume : Measure (Config (n + 1))) =
        Measure.pi (fun _ : Fin (n + 1) => (volume : Measure Phase)) := rfl
    rw [hE, hvol, hmp.measure_preimage hA.nullMeasurableSet]
    have htarget : ((volume : Measure Phase).prod (volume : Measure (Config n))) =
        (volume : Measure Phase).prod
          (Measure.pi fun _ : Fin n => (volume : Measure Phase)) := by
      rfl
    rw [← htarget]
    rw [Measure.prod_apply_symm hA]
    change (∫⁻ y : Config n,
      (volume : Measure Phase) {x : Phase | (x, y) ∈ A}
        ∂(volume : Measure (Config n))) = 0
    have hright : Measurable (fun y : Config n =>
        (volume : Measure Phase) {x : Phase | (x, y) ∈ A}) :=
      measurable_measure_prodMk_right hA
    rw [lintegral_eq_zero_iff hright]
    filter_upwards with y
    have hsec : {x : Phase | (x, y) ∈ A} =
        {x : Phase | position x = position (y j')} := by
      ext x
      simp [A]
    rw [hsec]
    exact volume_phase_position_eq_zero (position (y j'))

/-- Copy of `RieszChaos.volume_collisionSet_eq_zero`
(`Setting/ParticleFlow.lean:248-266`). -/
theorem volume_collisionSet_eq_zero (N : ℕ) :
    (volume : Measure (Config N)) (collisionSet N) = 0 := by
  have hset : collisionSet N =
      ⋃ i : Fin N, ⋃ j : {j : Fin N // i ≠ j},
        {Z : Config N | configPosition Z i = configPosition Z j} := by
    ext Z
    simp only [collisionSet, Set.mem_iUnion]
    constructor
    · rintro ⟨i, j, hij, hpos⟩
      exact ⟨i, ⟨j, hij⟩, hpos⟩
    · rintro ⟨i, ⟨j, hij⟩, hpos⟩
      exact ⟨i, j, hij, hpos⟩
  rw [hset, measure_iUnion_null_iff]
  intro i
  rw [measure_iUnion_null_iff]
  intro j
  exact volume_collisionPair_eq_zero j.2

/-- Copy of `RieszChaos.restrict_collisionSet_compl_eq_volume`
(`Setting/ParticleFlow.lean:272-275`). -/
lemma restrict_collisionSet_compl_eq_volume (N : ℕ) :
    (volume : Measure (Config N)).restrict (collisionSet N)ᶜ = volume := by
  apply Measure.restrict_eq_self_of_ae_mem
  exact compl_mem_ae_iff.2 (volume_collisionSet_eq_zero N)

/-! ## The Riesz potential and energy -/

/-- The repulsive Riesz potential `|x|^{1-α}/(α-1)`, total at zero. -/
noncomputable def rieszPotential (α : ℝ) (x : Pos) : ℝ :=
  ‖x‖ ^ (1 - α : ℝ) / (α - 1)

/-- Energy of a configuration: kinetic plus pair potential (ordered pair sum). -/
noncomputable def rieszEnergy (α : ℝ) (N : ℕ) (Z : Config N) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin N, ‖configVelocity Z i‖ ^ 2 +
    (2 * (N : ℝ))⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      rieszPotential α (configPosition Z i - configPosition Z j)

/-! ## Derivative formulas for the kernel and potential -/

private theorem norm_rpow_fderiv_off (x : Pos) (p : ℝ) (hx : x ≠ 0) :
    HasFDerivAt (fun x : Pos => ‖x‖ ^ p) ((p * ‖x‖ ^ (p - 2)) • innerSL ℝ x) x := by
  apply HasStrictFDerivAt.hasFDerivAt
  convert (hasStrictFDerivAt_norm_sq x).rpow_const (p := p / 2) (by simp [hx]) using 0
  simp_rw [← Real.rpow_natCast_mul (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  ring_nf

private theorem radial_fderiv {x : Pos} (hx : x ≠ 0) (p c : ℝ) :
    HasFDerivAt (fun y : Pos => (c * ‖y‖ ^ p) • y)
      ((c * ‖x‖ ^ p) • ContinuousLinearMap.id ℝ Pos +
        ((c * p * ‖x‖ ^ (p - 2)) • innerSL ℝ x).smulRight x) x := by
  have h := (norm_rpow_fderiv_off x p hx).const_mul c
  have hh := h.smul (hasFDerivAt_id x)
  convert hh using 1
  · rfl
  · congr 2
    simp [smul_smul, mul_assoc]

/-- The Fréchet derivative of the Riesz kernel away from the origin. -/
theorem hasFDerivAt_rieszKernel {α : ℝ} {x : Pos} (hx : x ≠ 0) :
    HasFDerivAt (rieszKernel α)
      ((‖x‖ ^ (-(1 + α))) • ContinuousLinearMap.id ℝ Pos +
        (((-(1 + α)) * ‖x‖ ^ (-(1 + α) - 2)) • innerSL ℝ x).smulRight x) x := by
  have h := radial_fderiv hx (-(1 + α)) 1
  have he : (fun y : Pos => (1 * ‖y‖ ^ (-(1 + α))) • y) =ᶠ[𝓝 x] rieszKernel α := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    rw [rieszKernel_of_ne_zero α hy]
    simp
  refine (h.congr_of_eventuallyEq he.symm).congr_fderiv ?_
  ext v
  simp [mul_assoc]

/-- Operator norm bound on the derivative of the Riesz kernel. -/
theorem norm_fderiv_rieszKernel_le {α : ℝ} (hα : 1 < α) {x : Pos} (hx : x ≠ 0) :
    ‖fderiv ℝ (rieszKernel α) x‖ ≤ (2 + α) * ‖x‖ ^ (-(1 + α)) := by
  rw [(hasFDerivAt_rieszKernel hx).fderiv]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hpow : ‖x‖ ^ (-(1 + α)) = ‖x‖ ^ (-(1 + α) - 2) * ‖x‖ ^ (2 : ℝ) := by
    rw [← Real.rpow_add hxpos]
    congr 1
    ring
  have hpow2 : ‖x‖ ^ (2 : ℝ) = ‖x‖ ^ 2 := Real.rpow_natCast _ 2
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h1 : (((‖x‖ ^ (-(1 + α))) • ContinuousLinearMap.id ℝ Pos +
      (((-(1 + α)) * ‖x‖ ^ (-(1 + α) - 2)) • innerSL ℝ x).smulRight x) v)
      = ‖x‖ ^ (-(1 + α)) • v + (((-(1 + α)) * ‖x‖ ^ (-(1 + α) - 2) * inner ℝ x v) • x) := by
    change (‖x‖ ^ (-(1 + α))) • v +
      (((-(1 + α)) * ‖x‖ ^ (-(1 + α) - 2)) * inner ℝ x v) • x = _
    ring_nf
  rw [h1]
  have hp : -(1 + α) ≤ 0 := by linarith
  have hαpos : (0 : ℝ) < 1 + α := by linarith
  have h2 : ‖((( -(1 + α)) * ‖x‖ ^ (-(1 + α) - 2) * inner ℝ x v) • x)‖
      ≤ (1 + α) * ‖x‖ ^ (-(1 + α)) * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos hαpos,
      abs_of_nonneg (Real.rpow_nonneg hxpos.le _)]
    have hinner : |inner ℝ x v| ≤ ‖x‖ * ‖v‖ := abs_real_inner_le_norm x v
    have hA : 0 ≤ (1 + α) * ‖x‖ ^ (-(1 + α) - 2) := by positivity
    have hstep : (1 + α) * ‖x‖ ^ (-(1 + α) - 2) * |inner ℝ x v| * ‖x‖
        ≤ (1 + α) * ‖x‖ ^ (-(1 + α) - 2) * (‖x‖ * ‖v‖) * ‖x‖ := by
      refine mul_le_mul_of_nonneg_right ?_ hxpos.le
      exact mul_le_mul_of_nonneg_left hinner hA
    refine hstep.trans (le_of_eq ?_)
    calc (1 + α) * ‖x‖ ^ (-(1 + α) - 2) * (‖x‖ * ‖v‖) * ‖x‖
        = (1 + α) * (‖x‖ ^ (-(1 + α) - 2) * ‖x‖ ^ 2) * ‖v‖ := by ring
      _ = (1 + α) * ‖x‖ ^ (-(1 + α)) * ‖v‖ := by rw [← hpow2, ← hpow]
  calc ‖‖x‖ ^ (-(1 + α)) • v + (((-(1 + α)) * ‖x‖ ^ (-(1 + α) - 2) * inner ℝ x v) • x)‖
      ≤ ‖‖x‖ ^ (-(1 + α)) • v‖ + ‖((( -(1 + α)) * ‖x‖ ^ (-(1 + α) - 2) * inner ℝ x v) • x)‖ :=
        norm_add_le _ _
    _ ≤ ‖x‖ ^ (-(1 + α)) * ‖v‖ + (1 + α) * ‖x‖ ^ (-(1 + α)) * ‖v‖ := by
        refine add_le_add ?_ h2
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hxpos.le _)]
    _ = (2 + α) * ‖x‖ ^ (-(1 + α)) * ‖v‖ := by ring

/-- The Riesz kernel is locally Lipschitz on `{b ≤ |x|}`. -/
theorem lipschitzOn_rieszKernel {α : ℝ} (hα : 1 < α) {b : ℝ} (hb : 0 < b) :
    ∃ K : NNReal, LipschitzOnWith K (rieszKernel α) {x : Pos | b ≤ ‖x‖} := by
  have hb2 : 0 < b / 2 := by positivity
  have hα0 : 0 ≤ 2 + α := by linarith
  have hpowdiv : (b / 2) ^ (-(1 + α)) = 2 ^ (1 + α) * b ^ (-(1 + α)) := by
    rw [Real.div_rpow hb.le (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv]
    rw [mul_comm]
    congr 1
    rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  let C : ℝ := (2 + α) * (2 ^ (1 + α) * b ^ (-(1 + α)))
  let L : ℝ := max C (4 * b ^ (-(1 + α)))
  have hLnn : 0 ≤ L := by
    apply le_trans _ (le_max_left C (4 * b ^ (-(1 + α))))
    dsimp [C]
    positivity
  let K : NNReal := ⟨L, hLnn⟩
  refine ⟨K, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [dist_eq_norm, dist_eq_norm]
  by_cases hxy : ‖x - y‖ ≤ b / 2
  · -- mean value inequality on the ball of radius b/2 around x
    have hball_sub : closedBall x (b / 2) ⊆ {z : Pos | b / 2 ≤ ‖z‖} := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm] at hz
      have hzx : ‖x - z‖ ≤ b / 2 := by simpa [norm_sub_rev] using hz
      have h1 : ‖x‖ - ‖z‖ ≤ ‖x - z‖ := by
        have := norm_sub_norm_le x z
        linarith [norm_sub_rev x z]
      have hx2 : b ≤ ‖x‖ := hx
      show b / 2 ≤ ‖z‖
      linarith
    have hdiff : ∀ z ∈ closedBall x (b / 2), DifferentiableAt ℝ (rieszKernel α) z := by
      intro z hz
      have hz0 : z ≠ 0 := by
        have := hball_sub hz
        have hb2' : 0 < b / 2 := by positivity
        exact norm_pos_iff.mp (lt_of_lt_of_le hb2' this)
      exact (hasFDerivAt_rieszKernel hz0).differentiableAt
    have hbd : ∀ z ∈ closedBall x (b / 2), ‖fderiv ℝ (rieszKernel α) z‖ ≤ C := by
      intro z hz
      have hz0 : z ≠ 0 := by
        have := hball_sub hz
        exact norm_pos_iff.mp (lt_of_lt_of_le hb2 this)
      have hz2 : b / 2 ≤ ‖z‖ := hball_sub hz
      have hstep : (2 + α) * ‖z‖ ^ (-(1 + α)) ≤ (2 + α) * (b / 2) ^ (-(1 + α)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hb2 hz2 (by linarith)) (by linarith)
      refine (norm_fderiv_rieszKernel_le hα hz0).trans (hstep.trans (le_of_eq ?_))
      dsimp [C]
      rw [hpowdiv]
    have hyball : y ∈ closedBall x (b / 2) := by
      simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hxy
    have hM : ‖rieszKernel α y - rieszKernel α x‖ ≤ C * ‖y - x‖ :=
      (convex_closedBall x (b / 2)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (f := rieszKernel α) (C := C) hdiff hbd (mem_closedBall_self (by positivity)) hyball
    have hM' : ‖rieszKernel α x - rieszKernel α y‖ ≤ C * ‖x - y‖ := by
      rwa [norm_sub_rev (rieszKernel α y) (rieszKernel α x), norm_sub_rev y x] at hM
    have hCL : C ≤ L := le_max_left _ _
    exact hM'.trans (mul_le_mul_of_nonneg_right hCL (norm_nonneg _))
  · push_neg at hxy
    have hkx : ‖rieszKernel α x‖ = ‖x‖ ^ (-α) := norm_rieszKernel α (norm_pos_iff.mp (hb.trans_le hx))
    have hky : ‖rieszKernel α y‖ = ‖y‖ ^ (-α) := norm_rieszKernel α (norm_pos_iff.mp (hb.trans_le hy))
    have hmono : ‖x‖ ^ (-α) ≤ b ^ (-α) ∧ ‖y‖ ^ (-α) ≤ b ^ (-α) := by
      constructor
      · exact Real.rpow_le_rpow_of_nonpos hb hx (by linarith)
      · exact Real.rpow_le_rpow_of_nonpos hb hy (by linarith)
    have hlt : ‖rieszKernel α x - rieszKernel α y‖ ≤ 2 * b ^ (-α) := by
      refine (norm_sub_le _ _).trans ?_
      rw [hkx, hky]
      linarith [hmono.1, hmono.2]
    have hb1 : 2 * b ^ (-α) = (4 * b ^ (-(1 + α))) * (b / 2) := by
      have he : b ^ (-α) = b ^ (-(1 + α)) * b := by
        conv_lhs => rw [show (-α : ℝ) = -(1 + α) + 1 by ring]
        rw [Real.rpow_add hb, Real.rpow_one]
      rw [he]
      ring
    have h4 : 0 ≤ 4 * b ^ (-(1 + α)) := by positivity
    have h2 : (4 * b ^ (-(1 + α))) * (b / 2) ≤ L * ‖x - y‖ := by
      have hL4 : 4 * b ^ (-(1 + α)) ≤ L := le_max_right _ _
      calc (4 * b ^ (-(1 + α))) * (b / 2) ≤ L * (b / 2) :=
            mul_le_mul_of_nonneg_right hL4 (by positivity)
        _ ≤ L * ‖x - y‖ := mul_le_mul_of_nonneg_left hxy.le hLnn
    calc ‖rieszKernel α x - rieszKernel α y‖ ≤ 2 * b ^ (-α) := hlt
      _ = (4 * b ^ (-(1 + α))) * (b / 2) := hb1
      _ ≤ L * ‖x - y‖ := h2

/-- Globally Lipschitz extension of `rieszKernel α` agreeing on `{b ≤ |x|}`. -/
theorem exists_rieszKernel_lipschitz_extension {α : ℝ} (hα : 1 < α) {b : ℝ} (hb : 0 < b) :
    ∃ (F : Pos → Pos) (L : NNReal), LipschitzWith L F ∧
      ∀ x : Pos, b ≤ ‖x‖ → F x = rieszKernel α x := by
  obtain ⟨K, hK⟩ := lipschitzOn_rieszKernel hα hb
  obtain ⟨F, hF, hFeq⟩ := hK.extend_finite_dimension
  exact ⟨F, _, hF, fun x hx => (hFeq hx).symm⟩

/-- Fréchet derivative of the Riesz potential away from the origin. -/
theorem hasFDerivAt_rieszPotential {α : ℝ} (hα1 : α ≠ 1) {x : Pos} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Pos => rieszPotential α y) (- innerSL ℝ (rieszKernel α x)) x := by
  have h0 := (norm_rpow_fderiv_off x (1 - α) hx).const_mul ((α - 1)⁻¹)
  have h1 : HasFDerivAt (fun y : Pos => (α - 1)⁻¹ * ‖y‖ ^ (1 - α))
      (((α - 1)⁻¹ * ((1 - α) * ‖x‖ ^ ((1 - α) - 2))) • innerSL ℝ x) x := by
    convert h0 using 1
    ext v
    simp [smul_smul]
  have hfun : (fun y : Pos => rieszPotential α y)
      = fun y : Pos => (α - 1)⁻¹ * ‖y‖ ^ (1 - α) := by
    funext y
    rw [rieszPotential, div_eq_mul_inv, mul_comm]
  rw [hfun]
  refine h1.congr_fderiv ?_
  ext v
  have hcoef : (α - 1)⁻¹ * ((1 - α) * ‖x‖ ^ (1 - α - 2)) = -(‖x‖ ^ (-(1 + α))) := by
    have he : (1 - α - 2 : ℝ) = -(1 + α) := by ring
    rw [he]
    have hinv : (α - 1)⁻¹ * (1 - α) = -1 := by
      have hne : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
      field_simp
      ring
    calc (α - 1)⁻¹ * ((1 - α) * ‖x‖ ^ (-(1 + α)))
        = ((α - 1)⁻¹ * (1 - α)) * ‖x‖ ^ (-(1 + α)) := by ring
      _ = -1 * ‖x‖ ^ (-(1 + α)) := by rw [hinv]
      _ = -(‖x‖ ^ (-(1 + α))) := by ring
  rw [hcoef]
  simp [rieszKernel_of_ne_zero α hx, innerSL_apply_apply, inner_smul_left]

/-- Chain rule for the Riesz potential along a differentiable curve. -/
theorem hasDerivAt_rieszPotential_comp {α : ℝ} (hα1 : α ≠ 1) {x : ℝ → Pos} {x' : Pos} {t : ℝ}
    (hx : x t ≠ 0) (h : HasDerivAt x x' t) :
    HasDerivAt (fun s => rieszPotential α (x s)) (- inner ℝ (rieszKernel α (x t)) x') t := by
  have h2 := (hasFDerivAt_rieszPotential (α := α) hα1 hx).comp_hasDerivAt t h
  convert h2 using 1
  · rfl
  · change -(innerSL ℝ (rieszKernel α (x t)) x') = - inner ℝ (rieszKernel α (x t)) x'
    rw [innerSL_apply_apply]

/-- Antisymmetric double sum over ordered distinct pairs. -/
lemma sum_erase_antisymm {N : ℕ} (f : Fin N → Fin N → Pos) (g : Fin N → Pos)
    (hanti : ∀ i j, f j i = - f i j) :
    (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, inner ℝ (f i j) (g j))
      = - ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, inner ℝ (f i j) (g i) := by
  have hdiag : ∀ i, f i i = 0 := by
    intro i
    have h := hanti i i
    have h2 : f i i + f i i = 0 := by
      nth_rw 1 [h]
      abel
    have h3 : (2 : ℝ) • f i i = 0 := by rw [two_smul]; exact h2
    exact (smul_eq_zero.mp h3).resolve_left (by norm_num)
  have hzero1 : ∀ i, inner ℝ (f i i) (g i) = 0 := fun i => by rw [hdiag i, inner_zero_left]
  calc (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, inner ℝ (f i j) (g j))
      = ∑ i : Fin N, ∑ j : Fin N, inner ℝ (f i j) (g j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_erase (s := Finset.univ) (f := fun j => inner ℝ (f i j) (g j))
          (a := i) (by simp [hdiag i])]
    _ = ∑ j : Fin N, ∑ i : Fin N, inner ℝ (f i j) (g j) := Finset.sum_comm
    _ = ∑ j : Fin N, ∑ i ∈ Finset.univ.erase j, (- inner ℝ (f j i) (g j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_erase (s := Finset.univ) (f := fun i => inner ℝ (f i j) (g j))
          (a := j) (by simp [hdiag j])]
        exact Finset.sum_congr rfl fun i _ => by rw [hanti i j, inner_neg_left]; ring
    _ = - ∑ j : Fin N, ∑ i ∈ Finset.univ.erase j, inner ℝ (f j i) (g j) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_neg_distrib]
    _ = - ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, inner ℝ (f i j) (g i) := rfl

/-- The energy has zero derivative along a true collision-free Riesz trajectory. -/
theorem hasDerivAt_rieszEnergy_zero {α : ℝ} (hα : 1 < α) {N : ℕ} (hN : 2 ≤ N)
    {γ : ℝ → Config N} {t : ℝ} (hγ : HasDerivAt γ (rieszParticleField α (γ t)) t)
    (hfree : IsCollisionFree (γ t)) :
    HasDerivAt (fun s => rieszEnergy α N (γ s)) 0 t := by
  have hNne : (N : ℝ) ≠ 0 := by
    have : 0 < N := by omega
    exact_mod_cast Nat.pos_iff_ne_zero.mp this
  have hγi : ∀ i : Fin N, HasDerivAt (fun s => γ s i) (rieszParticleField α (γ t) i) t :=
    fun i => (hasDerivAt_pi.mp hγ) i
  have hx : ∀ i : Fin N, HasDerivAt (fun s => configPosition (γ s) i)
      (configVelocity (γ t) i) t := fun i =>
    (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (hγi i)
  have hv : ∀ i : Fin N, HasDerivAt (fun s => configVelocity (γ s) i)
      (rieszAcceleration α (γ t) i) t := fun i =>
    (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (hγi i)
  have hkin : HasDerivAt (fun s => (1 / 2 : ℝ) * ∑ i : Fin N, ‖configVelocity (γ s) i‖ ^ 2)
      (∑ i : Fin N, inner ℝ (configVelocity (γ t) i) (rieszAcceleration α (γ t) i)) t := by
    have h := (HasDerivAt.fun_sum (u := Finset.univ)
        (A := fun i s => ‖configVelocity (γ s) i‖ ^ 2) (fun i _ => (hv i).norm_sq)).const_mul (1 / 2 : ℝ)
    convert h using 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hpot : HasDerivAt
      (fun s => ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        rieszPotential α (configPosition (γ s) i - configPosition (γ s) j))
      (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        - inner ℝ (rieszKernel α (configPosition (γ t) i - configPosition (γ t) j))
          (configVelocity (γ t) i - configVelocity (γ t) j)) t := by
    refine HasDerivAt.fun_sum (u := Finset.univ) (A := fun i s =>
      ∑ j ∈ Finset.univ.erase i,
        rieszPotential α (configPosition (γ s) i - configPosition (γ s) j)) (fun i _ => ?_)
    refine HasDerivAt.fun_sum (u := Finset.univ.erase i) (A := fun j s =>
      rieszPotential α (configPosition (γ s) i - configPosition (γ s) j)) (fun j hj => ?_)
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    refine hasDerivAt_rieszPotential_comp (α := α) (by linarith : α ≠ 1)
      (x := fun s => configPosition (γ s) i - configPosition (γ s) j)
      ?_ ((hx i).sub (hx j))
    exact sub_ne_zero.mpr (hfree i j hij)
  have hpotE : HasDerivAt
      (fun s => (2 * (N : ℝ))⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        rieszPotential α (configPosition (γ s) i - configPosition (γ s) j))
      ((2 * (N : ℝ))⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        - inner ℝ (rieszKernel α (configPosition (γ t) i - configPosition (γ t) j))
          (configVelocity (γ t) i - configVelocity (γ t) j)) t :=
    hpot.const_mul ((2 * (N : ℝ))⁻¹)
  have hE := hkin.add hpotE
  convert hE using 1
  · funext s; rfl
  -- derivative is zero
  set x : Fin N → Pos := fun i => configPosition (γ t) i
  set v : Fin N → Pos := fun i => configVelocity (γ t) i
  set a : Fin N → Pos := fun i => rieszAcceleration α (γ t) i
  set K : Fin N → Fin N → Pos := fun i j => rieszKernel α (x i - x j)
  have hA : (∑ i : Fin N, inner ℝ (v i) (a i))
      = (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, inner ℝ (K i j) (v i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change inner ℝ (v i) (rieszAcceleration α (γ t) i) = _
    rw [rieszAcceleration, inner_smul_right, inner_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [real_inner_comm]
  have hanti : ∀ i j : Fin N, K j i = - K i j := by
    intro i j
    change rieszKernel α (x j - x i) = - rieszKernel α (x i - x j)
    have h : x j - x i = -(x i - x j) := by abel
    rw [h, rieszKernel_neg]
  have hB := sum_erase_antisymm K v hanti
  have hsplit : (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        - inner ℝ (K i j) (v i - v j))
      = - ((∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, inner ℝ (K i j) (v i))
          - ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, inner ℝ (K i j) (v j)) := by
    have h2 : ∀ i : Fin N, (∑ j ∈ Finset.univ.erase i,
        - inner ℝ (K i j) (v i - v j))
        = - ((∑ j ∈ Finset.univ.erase i, inner ℝ (K i j) (v i))
            - ∑ j ∈ Finset.univ.erase i, inner ℝ (K i j) (v j)) := by
      intro i
      rw [Finset.sum_neg_distrib]
      congr 1
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [inner_sub_right]
    calc (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, - inner ℝ (K i j) (v i - v j))
        = ∑ i : Fin N, - ((∑ j ∈ Finset.univ.erase i, inner ℝ (K i j) (v i))
            - ∑ j ∈ Finset.univ.erase i, inner ℝ (K i j) (v j)) :=
          Finset.sum_congr rfl fun i _ => h2 i
      _ = - ((∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, inner ℝ (K i j) (v i))
            - ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, inner ℝ (K i j) (v j)) := by
          rw [Finset.sum_neg_distrib]
          congr 1
          rw [Finset.sum_sub_distrib]
  change 0 = (∑ i : Fin N, inner ℝ (v i) (a i)) +
      (2 * (N : ℝ))⁻¹ * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        - inner ℝ (K i j) (v i - v j))
  rw [hA, hsplit, hB]
  field_simp
  ring

/-! ## Topology of the collision-free set and continuity of the energy -/

/-- The collision set is closed. -/
lemma isClosed_collisionSet (N : ℕ) : IsClosed (collisionSet N) := by
  have h : collisionSet N = ⋃ ij : {ij : Fin N × Fin N // ij.1 ≠ ij.2},
      {Z : Config N | configPosition Z ij.1.1 = configPosition Z ij.1.2} := by
    ext Z
    constructor
    · rintro ⟨i, j, hij, heq⟩
      exact Set.mem_iUnion.mpr ⟨⟨(i, j), hij⟩, heq⟩
    · intro hZ
      rcases Set.mem_iUnion.mp hZ with ⟨⟨⟨i, j⟩, hij⟩, heq⟩
      exact ⟨i, j, hij, heq⟩
  rw [h]
  refine isClosed_iUnion_of_finite fun ij => ?_
  exact isClosed_eq (continuous_fst.comp (continuous_apply ij.1.1))
    (continuous_fst.comp (continuous_apply ij.1.2))

/-- The collision-free set is open. -/
lemma isOpen_isCollisionFree (N : ℕ) : IsOpen {Z : Config N | IsCollisionFree Z} := by
  have h : {Z : Config N | IsCollisionFree Z} = (collisionSet N)ᶜ := by
    ext Z
    exact isCollisionFree_iff_not_mem_collisionSet Z
  rw [h]
  exact (isClosed_collisionSet N).isOpen_compl

/-- The kinetic part of the energy is continuous. -/
lemma continuous_rieszKinetic (N : ℕ) :
    Continuous (fun Z : Config N => (1 / 2 : ℝ) * ∑ i : Fin N, ‖configVelocity Z i‖ ^ 2) := by
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ => ?_)
  exact (continuous_norm.comp (continuous_snd.comp (continuous_apply i))).pow 2

/-- The Riesz potential is continuous at every nonzero point. -/
lemma continuousAt_rieszPotential {α : ℝ} {x : Pos} (hx : x ≠ 0) :
    ContinuousAt (rieszPotential α) x := by
  have hnorm : ContinuousAt (fun y : Pos => ‖y‖) x := continuous_norm.continuousAt
  have hpow : ContinuousAt (fun y : Pos => ‖y‖ ^ (1 - α)) x :=
    hnorm.rpow_const (Or.inl (norm_ne_zero_iff.mpr hx))
  exact hpow.div_const (α - 1)

/-- The pair-potential sum is continuous on the collision-free set. -/
lemma continuousOn_rieszPotentialSum (α : ℝ) (N : ℕ) :
    ContinuousOn (fun Z : Config N => ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      rieszPotential α (configPosition Z i - configPosition Z j))
      {Z : Config N | IsCollisionFree Z} := by
  refine continuousOn_finsetSum Finset.univ fun i _ => ?_
  refine continuousOn_finsetSum (Finset.univ.erase i) fun j hj => ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  have hmap : Continuous (fun Z : Config N => configPosition Z i - configPosition Z j) :=
    (continuous_fst.comp (continuous_apply i)).sub (continuous_fst.comp (continuous_apply j))
  have hpot : ContinuousOn (rieszPotential α) {x : Pos | x ≠ 0} := fun x hx =>
    (continuousAt_rieszPotential (α := α) hx).continuousWithinAt
  exact hpot.comp hmap.continuousOn (fun Z hZ => sub_ne_zero.mpr (hZ i j hij))

/-- The energy is continuous on the collision-free set. -/
lemma continuousOn_rieszEnergy (α : ℝ) (N : ℕ) :
    ContinuousOn (fun Z : Config N => rieszEnergy α N Z) {Z : Config N | IsCollisionFree Z} := by
  unfold rieszEnergy
  exact (continuous_rieszKinetic N).continuousOn.add
    (continuous_const.continuousOn.mul (continuousOn_rieszPotentialSum α N))

/-- The energy is continuous at every collision-free configuration. -/
lemma continuousAt_rieszEnergy {α : ℝ} {N : ℕ} {Z : Config N} (hZ : IsCollisionFree Z) :
    ContinuousAt (fun Z : Config N => rieszEnergy α N Z) Z :=
  (continuousOn_rieszEnergy α N).continuousAt ((isOpen_isCollisionFree N).mem_nhds hZ)

/-! ## Conservation of energy along solutions -/

/-- Energy is constant along any global collision-free Riesz trajectory. -/
lemma rieszEnergy_eq_of_solution {α : ℝ} (hα : 1 < α) {N : ℕ} (hN : 2 ≤ N)
    {γ : ℝ → Config N} (hγ : ∀ t, HasDerivAt γ (rieszParticleField α (γ t)) t)
    (hfree : ∀ t, IsCollisionFree (γ t)) {a b : ℝ} {t : ℝ} (ht : t ∈ Icc a b) :
    rieszEnergy α N (γ t) = rieszEnergy α N (γ a) := by
  have hγcont : Continuous γ := continuous_iff_continuousAt.mpr fun s => (hγ s).continuousAt
  have hcont : ContinuousOn (fun s => rieszEnergy α N (γ s)) (Icc a b) :=
    (continuousOn_rieszEnergy α N).comp hγcont.continuousOn (fun s _ => hfree s)
  refine constant_of_has_deriv_right_zero hcont ?_ t ht
  intro x _
  exact (hasDerivAt_rieszEnergy_zero hα hN (hγ x) (hfree x)).hasDerivWithinAt

/-! ## Elementary energy bounds and collision avoidance -/

lemma rieszPotential_nonneg {α : ℝ} (hα : 1 < α) (x : Pos) : 0 ≤ rieszPotential α x := by
  by_cases hx : x = 0
  · subst hx
    have hne : (1 - α : ℝ) ≠ 0 := by linarith
    simp [rieszPotential, Real.zero_rpow hne]
  · exact (div_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _) (by linarith)).le

lemma rieszEnergy_nonneg {α : ℝ} (hα : 1 < α) (N : ℕ) (Z : Config N) :
    0 ≤ rieszEnergy α N Z := by
  unfold rieszEnergy
  refine add_nonneg ?_ ?_
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => by positivity)
  · refine mul_nonneg (inv_nonneg.mpr (by positivity)) ?_
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => rieszPotential_nonneg hα _

lemma rieszEnergy_pos {α : ℝ} (hα : 1 < α) {N : ℕ} (hN : 2 ≤ N) {Z : Config N}
    (hZ : IsCollisionFree Z) : 0 < rieszEnergy α N Z := by
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have hi : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  have hmem : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ _⟩
  have hxne : configPosition Z i0 - configPosition Z i1 ≠ 0 :=
    sub_ne_zero.mpr (hZ i0 i1 hi)
  have hpos_term : 0 < rieszPotential α (configPosition Z i0 - configPosition Z i1) :=
    div_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hxne) _) (by linarith)
  have hinner : 0 < ∑ j ∈ Finset.univ.erase i0,
      rieszPotential α (configPosition Z i0 - configPosition Z j) :=
    lt_of_lt_of_le hpos_term (Finset.single_le_sum
      (f := fun j => rieszPotential α (configPosition Z i0 - configPosition Z j))
      (fun j _ => rieszPotential_nonneg hα _) hmem)
  have houter : 0 < ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      rieszPotential α (configPosition Z i - configPosition Z j) :=
    lt_of_lt_of_le hinner (Finset.single_le_sum
      (f := fun i => ∑ j ∈ Finset.univ.erase i,
        rieszPotential α (configPosition Z i - configPosition Z j))
      (fun i _ => Finset.sum_nonneg fun j _ => rieszPotential_nonneg hα _) (Finset.mem_univ i0))
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hcoef : 0 < (2 * (N : ℝ))⁻¹ := by positivity
  have hkin : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin N, ‖configVelocity Z i‖ ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => by positivity)
  have hmul : 0 < (2 * (N : ℝ))⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      rieszPotential α (configPosition Z i - configPosition Z j) := mul_pos hcoef houter
  unfold rieszEnergy
  linarith

/-- Energy bound: pair separations are bounded below by a positive constant. -/
lemma riesz_sep_bound {α : ℝ} (hα : 1 < α) {N : ℕ} (hN : 2 ≤ N) {Z : Config N}
    (hZ : IsCollisionFree Z) {i j : Fin N} (hij : i ≠ j) :
    (2 * (N : ℝ) * (α - 1) * rieszEnergy α N Z) ^ (1 / (1 - α) : ℝ) ≤
      ‖configPosition Z i - configPosition Z j‖ := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set e := rieszEnergy α N Z with he
  set S := ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      rieszPotential α (configPosition Z i - configPosition Z j) with hSdef
  have hpotnonneg : 0 ≤ (2 * (N : ℝ))⁻¹ * S :=
    mul_nonneg (inv_nonneg.mpr (by positivity))
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => rieszPotential_nonneg hα _)
  have hkin : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin N, ‖configVelocity Z i‖ ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => by positivity)
  have he' : e = (1 / 2 : ℝ) * ∑ i : Fin N, ‖configVelocity Z i‖ ^ 2 +
      (2 * (N : ℝ))⁻¹ * S := rfl
  have hS_le : S ≤ 2 * (N : ℝ) * e := by
    have h1 : (2 * (N : ℝ))⁻¹ * S ≤ e := by linarith
    have hnonzero : (2 * (N : ℝ)) ≠ 0 := by positivity
    calc S = (2 * (N : ℝ)) * ((2 * (N : ℝ))⁻¹ * S) := by
          rw [← mul_assoc, mul_inv_cancel₀ hnonzero, one_mul]
      _ ≤ (2 * (N : ℝ)) * e := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hV_le_S : rieszPotential α (configPosition Z i - configPosition Z j) ≤ S := by
    have hinner : rieszPotential α (configPosition Z i - configPosition Z j) ≤
        ∑ k ∈ Finset.univ.erase i,
          rieszPotential α (configPosition Z i - configPosition Z k) :=
      Finset.single_le_sum (f := fun k => rieszPotential α (configPosition Z i - configPosition Z k))
        (fun k _ => rieszPotential_nonneg hα _) hmem
    exact hinner.trans (Finset.single_le_sum
      (f := fun i => ∑ k ∈ Finset.univ.erase i,
        rieszPotential α (configPosition Z i - configPosition Z k))
      (fun i _ => Finset.sum_nonneg fun k _ => rieszPotential_nonneg hα _) (Finset.mem_univ i))
  have hVle : rieszPotential α (configPosition Z i - configPosition Z j) ≤ 2 * (N : ℝ) * e :=
    hV_le_S.trans hS_le
  have hxne : configPosition Z i - configPosition Z j ≠ 0 := sub_ne_zero.mpr (hZ i j hij)
  have hxpos : 0 < ‖configPosition Z i - configPosition Z j‖ := norm_pos_iff.mpr hxne
  have hden : 0 < α - 1 := by linarith
  rw [rieszPotential] at hVle
  have hpowle : ‖configPosition Z i - configPosition Z j‖ ^ (1 - α) ≤
      2 * (N : ℝ) * (α - 1) * e := by
    have h := (div_le_iff₀ hden).mp hVle
    calc ‖configPosition Z i - configPosition Z j‖ ^ (1 - α)
        ≤ 2 * (N : ℝ) * e * (α - 1) := h
      _ = 2 * (N : ℝ) * (α - 1) * e := by ring
  have hbasepos : 0 < 2 * (N : ℝ) * (α - 1) * e := by
    have hepos : 0 < e := rieszEnergy_pos hα hN hZ
    positivity
  have hqneg : (1 / (1 - α) : ℝ) ≤ 0 := by
    have : 1 - α < 0 := by linarith
    exact div_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith)
  have hapos : 0 < ‖configPosition Z i - configPosition Z j‖ ^ (1 - α) :=
    Real.rpow_pos_of_pos hxpos _
  have hmono := Real.rpow_le_rpow_of_nonpos hapos hpowle hqneg
  have hpow : (‖configPosition Z i - configPosition Z j‖ ^ (1 - α)) ^ (1 / (1 - α) : ℝ)
      = ‖configPosition Z i - configPosition Z j‖ := by
    rw [← Real.rpow_mul hxpos.le]
    have hmul : (1 - α) * (1 / (1 - α)) = 1 := by
      have hne : 1 - α ≠ 0 := by linarith
      field_simp
    rw [hmul, Real.rpow_one]
  rwa [hpow] at hmono

/-- Energy bound: velocities are bounded by the energy. -/
lemma riesz_velocity_bound {α : ℝ} (hα : 1 < α) {N : ℕ} (hN : 2 ≤ N) {Z : Config N}
    (hZ : IsCollisionFree Z) (i : Fin N) :
    ‖configVelocity Z i‖ ^ 2 ≤ 2 * rieszEnergy α N Z := by
  set e := rieszEnergy α N Z with he
  set S := ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      rieszPotential α (configPosition Z i - configPosition Z j) with hSdef
  have hpotnonneg : 0 ≤ (2 * (N : ℝ))⁻¹ * S :=
    mul_nonneg (inv_nonneg.mpr (by positivity))
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => rieszPotential_nonneg hα _)
  have hsingle : ‖configVelocity Z i‖ ^ 2 ≤ ∑ k : Fin N, ‖configVelocity Z k‖ ^ 2 :=
    Finset.single_le_sum (f := fun k => ‖configVelocity Z k‖ ^ 2)
      (fun k _ => by positivity) (Finset.mem_univ i)
  have he' : e = (1 / 2 : ℝ) * ∑ k : Fin N, ‖configVelocity Z k‖ ^ 2 +
      (2 * (N : ℝ))⁻¹ * S := rfl
  linarith

/-! ## Regularized fields and flows -/

/-- Acceleration with a globally Lipschitz kernel `F`. -/
noncomputable def regAccel (F : Pos → Pos) {N : ℕ} (Z : Config N) (i : Fin N) : Pos :=
  (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, F (configPosition Z i - configPosition Z j)

/-- The particle field associated with a Lipschitz kernel `F`. -/
noncomputable def regField (F : Pos → Pos) {N : ℕ} (Z : Config N) : Config N :=
  fun i => (configVelocity Z i, regAccel F Z i)

lemma regField_lipschitz {N : ℕ} {F : Pos → Pos} {L : NNReal} (hF : LipschitzWith L F) :
    LipschitzWith (max 1 (2 * L)) (regField (N := N) F) := by
  refine LipschitzWith.of_dist_le_mul fun Z Z' => ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hZ : ∀ i : Fin N, ‖(Z - Z') i‖ ≤ ‖Z - Z'‖ := fun i => norm_le_pi_norm (Z - Z') i
  have hZ1 : ∀ i : Fin N, ‖configPosition Z i - configPosition Z' i‖ ≤ ‖Z - Z'‖ := fun i =>
    ((norm_fst_le ((Z - Z') i)).trans (hZ i))
  have hmax : (1 : ℝ) ≤ ((max 1 (2 * L) : NNReal) : ℝ) := by
    have := le_max_left (1 : NNReal) (2 * L)
    exact_mod_cast this
  have hmax2 : (2 * (L : ℝ)) ≤ ((max 1 (2 * L) : NNReal) : ℝ) := by
    have := le_max_right (1 : NNReal) (2 * L)
    have h' : ((2 * L : NNReal) : ℝ) ≤ ((max 1 (2 * L) : NNReal) : ℝ) := by exact_mod_cast this
    simpa [NNReal.coe_mul] using h'
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  show max ‖configVelocity Z i - configVelocity Z' i‖
      ‖regAccel F Z i - regAccel F Z' i‖ ≤ ((max 1 (2 * L) : NNReal) : ℝ) * ‖Z - Z'‖
  refine max_le ?_ ?_
  · have hv : ‖configVelocity Z i - configVelocity Z' i‖ ≤ ‖Z - Z'‖ :=
      (norm_snd_le ((Z - Z') i)).trans (hZ i)
    calc ‖configVelocity Z i - configVelocity Z' i‖ ≤ ‖Z - Z'‖ := hv
      _ ≤ ((max 1 (2 * L) : NNReal) : ℝ) * ‖Z - Z'‖ := by
          nlinarith [norm_nonneg (Z - Z')]
  · have hNpos : (0 : ℝ) < N := by exact_mod_cast Fin.pos i
    have hterm : ∀ j ∈ Finset.univ.erase i,
        ‖F (configPosition Z i - configPosition Z j) - F (configPosition Z' i - configPosition Z' j)‖
          ≤ 2 * (L : ℝ) * ‖Z - Z'‖ := by
      intro j _
      have h1 := hF.dist_le_mul (configPosition Z i - configPosition Z j)
        (configPosition Z' i - configPosition Z' j)
      rw [dist_eq_norm, dist_eq_norm] at h1
      refine h1.trans ?_
      have hdiff : ‖(configPosition Z i - configPosition Z j) -
          (configPosition Z' i - configPosition Z' j)‖ ≤ 2 * ‖Z - Z'‖ := by
        have he : (configPosition Z i - configPosition Z j) -
            (configPosition Z' i - configPosition Z' j)
            = (configPosition Z i - configPosition Z' i) -
              (configPosition Z j - configPosition Z' j) := by abel
        rw [he]
        have h2 := add_le_add (hZ1 i) (hZ1 j)
        calc ‖(configPosition Z i - configPosition Z' i) -
              (configPosition Z j - configPosition Z' j)‖
            ≤ ‖configPosition Z i - configPosition Z' i‖ +
              ‖configPosition Z j - configPosition Z' j‖ := norm_sub_le _ _
          _ ≤ 2 * ‖Z - Z'‖ := by linarith
      calc (L : ℝ) * ‖(configPosition Z i - configPosition Z j) -
            (configPosition Z' i - configPosition Z' j)‖
          ≤ (L : ℝ) * (2 * ‖Z - Z'‖) := mul_le_mul_of_nonneg_left hdiff L.2
        _ = 2 * (L : ℝ) * ‖Z - Z'‖ := by ring
    have hsum : ‖∑ j ∈ Finset.univ.erase i,
          (F (configPosition Z i - configPosition Z j) -
            F (configPosition Z' i - configPosition Z' j))‖
        ≤ (N : ℝ) * (2 * (L : ℝ) * ‖Z - Z'‖) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j ∈ Finset.univ.erase i,
            ‖F (configPosition Z i - configPosition Z j) -
              F (configPosition Z' i - configPosition Z' j)‖
          ≤ ∑ j ∈ Finset.univ.erase i, (2 * (L : ℝ) * ‖Z - Z'‖) :=
            Finset.sum_le_sum hterm
        _ = ((Finset.univ.erase i).card : ℝ) * (2 * (L : ℝ) * ‖Z - Z'‖) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * (2 * (L : ℝ) * ‖Z - Z'‖) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hc : (Finset.univ.erase i).card ≤ N := by
              simpa using Finset.card_le_univ (Finset.univ.erase i)
            exact_mod_cast hc
    unfold regAccel
    rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, norm_inv, Real.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ j ∈ Finset.univ.erase i,
          (F (configPosition Z i - configPosition Z j) -
            F (configPosition Z' i - configPosition Z' j))‖
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (2 * (L : ℝ) * ‖Z - Z'‖)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 2 * (L : ℝ) * ‖Z - Z'‖ := by field_simp
      _ ≤ ((max 1 (2 * L) : NNReal) : ℝ) * ‖Z - Z'‖ := by
          nlinarith [norm_nonneg (Z - Z')]

/-- Energy conservation along a regularized flow on an interval where the kernel agrees
with the Riesz kernel. -/
lemma rieszEnergy_eq_of_reg_solution {α : ℝ} (hα : 1 < α) {N : ℕ} (hN : 2 ≤ N)
    {r : ℝ} (hr : 0 < r) {F : Pos → Pos}
    (hFagree : ∀ x : Pos, r ≤ ‖x‖ → F x = rieszKernel α x)
    {γ : ℝ → Config N} (hγ : ∀ s, HasDerivAt γ (regField F (γ s)) s)
    {a b : ℝ} (hab : a ≤ b)
    (hsep : ∀ s ∈ Icc a b, ∀ i j : Fin N, i ≠ j →
      r ≤ ‖configPosition (γ s) i - configPosition (γ s) j‖) :
    ∀ s ∈ Icc a b, rieszEnergy α N (γ s) = rieszEnergy α N (γ a) := by
  have hfree : ∀ s ∈ Icc a b, IsCollisionFree (γ s) := by
    intro s hs i j hij hpos
    have h1 := hsep s hs i j hij
    have h2 : ‖configPosition (γ s) i - configPosition (γ s) j‖ = 0 := by
      simp [configPosition, hpos]
    linarith
  have hγtrue : ∀ s ∈ Icc a b, HasDerivAt γ (rieszParticleField α (γ s)) s := by
    intro s hs
    refine (hγ s).congr_deriv ?_
    funext i
    apply Prod.ext
    · rfl
    · change (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i,
          F (configPosition (γ s) i - configPosition (γ s) j)
        = (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i,
          rieszKernel α (configPosition (γ s) i - configPosition (γ s) j)
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      exact hFagree _ (hsep s hs i j hij)
  have hγcont : Continuous γ := continuous_iff_continuousAt.mpr fun s => (hγ s).continuousAt
  have hcont : ContinuousOn (fun s => rieszEnergy α N (γ s)) (Icc a b) :=
    (continuousOn_rieszEnergy α N).comp hγcont.continuousOn (fun s hs => hfree s hs)
  intro s hs
  refine constant_of_has_deriv_right_zero hcont ?_ s hs
  intro x hx
  have hxmem : x ∈ Icc a b := ⟨hx.1, le_of_lt hx.2⟩
  exact (hasDerivAt_rieszEnergy_zero hα hN (hγtrue x hxmem) (hfree x hxmem)).hasDerivWithinAt

/-- Local propagation of the energy separation bound. -/
lemma reg_local_good {α : ℝ} (hα : 1 < α) {N : ℕ} (hN : 2 ≤ N)
    {r b e : ℝ} (hr : 0 < r) (hrb : r < b)
    (hbdef : b = (2 * (N : ℝ) * (α - 1) * e) ^ (1 / (1 - α) : ℝ))
    {F : Pos → Pos} (hFagree : ∀ x : Pos, r ≤ ‖x‖ → F x = rieszKernel α x)
    {γ : ℝ → Config N} (hγd : ∀ s, HasDerivAt γ (regField F (γ s)) s)
    {s0 : ℝ}
    (hgood : ∀ i j : Fin N, i ≠ j →
      b ≤ ‖configPosition (γ s0) i - configPosition (γ s0) j‖)
    (hE : rieszEnergy α N (γ s0) = e) :
    ∃ δ > 0, ∀ s : ℝ, |s - s0| < δ →
      (∀ i j : Fin N, i ≠ j →
        b ≤ ‖configPosition (γ s) i - configPosition (γ s) j‖) ∧
      rieszEnergy α N (γ s) = e := by
  have hγcont : Continuous γ := continuous_iff_continuousAt.mpr fun s => (hγd s).continuousAt
  let U : Set ℝ := ⋂ p : {p : Fin N × Fin N // p.1 ≠ p.2},
    {u : ℝ | r < ‖configPosition (γ u) p.1.1 - configPosition (γ u) p.1.2‖}
  have hUopen : IsOpen U := by
    refine isOpen_iInter_of_finite fun p => ?_
    have hcont : Continuous (fun u : ℝ =>
        ‖configPosition (γ u) p.1.1 - configPosition (γ u) p.1.2‖) :=
      continuous_norm.comp
        (((continuous_fst.comp (continuous_apply p.1.1)).comp hγcont).sub
          ((continuous_fst.comp (continuous_apply p.1.2)).comp hγcont))
    exact isOpen_lt continuous_const hcont
  have hs0U : s0 ∈ U :=
    Set.mem_iInter.mpr fun p => lt_of_lt_of_le hrb (hgood p.1.1 p.1.2 p.2)
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hUopen s0 hs0U
  refine ⟨δ, hδpos, fun s hs => ?_⟩
  have hsep_r : ∀ u ∈ Icc (min s0 s) (max s0 s), ∀ i j : Fin N, i ≠ j →
      r ≤ ‖configPosition (γ u) i - configPosition (γ u) j‖ := by
    intro u hu i j hij
    have hudist : |u - s0| < δ := by
      have hle : |u - s0| ≤ |s - s0| := by
        rcases le_total s0 s with hss | hss
        · have hu' : s0 ≤ u ∧ u ≤ s := by
            simpa [min_eq_left hss, max_eq_right hss] using hu
          rw [abs_of_nonneg (by linarith : 0 ≤ u - s0), abs_of_nonneg (by linarith : 0 ≤ s - s0)]
          linarith [hu'.2]
        · have hu' : s ≤ u ∧ u ≤ s0 := by
            simpa [min_eq_right hss, max_eq_left hss] using hu
          rw [abs_of_nonpos (by linarith : u - s0 ≤ 0), abs_of_nonpos (by linarith : s - s0 ≤ 0)]
          linarith [hu'.1]
      linarith
    have huU : u ∈ U := hball (by rw [mem_ball, Real.dist_eq]; exact hudist)
    have hp := Set.mem_iInter.mp huU ⟨(i, j), hij⟩
    exact le_of_lt hp
  have hEeq : rieszEnergy α N (γ s) = e := by
    rcases le_total s0 s with hss | hss
    · have h1 := rieszEnergy_eq_of_reg_solution hα hN hr hFagree hγd hss
        (fun u hu => hsep_r u (by simpa [min_eq_left hss, max_eq_right hss] using hu))
        s (by simp [min_eq_left hss, max_eq_right hss, hss])
      rw [h1, hE]
    · have h1 := rieszEnergy_eq_of_reg_solution hα hN hr hFagree hγd hss
        (fun u hu => hsep_r u (by simpa [min_eq_right hss, max_eq_left hss] using hu))
        s0 (by simp [min_eq_right hss, max_eq_left hss, hss])
      rw [← h1, hE]
  refine ⟨fun i j hij => ?_, hEeq⟩
  have hfree_s : IsCollisionFree (γ s) := by
    intro i j hij' hpos
    have h1 := hsep_r s ⟨min_le_right _ _, le_max_right _ _⟩ i j hij'
    have h2 : ‖configPosition (γ s) i - configPosition (γ s) j‖ = 0 := by
      simp [configPosition, hpos]
    linarith
  have hsb := riesz_sep_bound hα hN hfree_s hij
  rw [hEeq] at hsb
  rw [hbdef]
  exact hsb

/-- Forward first-exit: the regularized flow stays in the energy separation region. -/
lemma regFlow_stays_sep_nonneg {α : ℝ} (hα : 1 < α) {N : ℕ} (hN : 2 ≤ N)
    {r : ℝ} (hr : 0 < r)
    {F : Pos → Pos} (hFagree : ∀ x : Pos, r ≤ ‖x‖ → F x = rieszKernel α x)
    {Φ : ℝ → Config N → Config N} (hΦ0 : ∀ Z, Φ 0 Z = Z)
    (hΦd : ∀ (Z : Config N) (t : ℝ), HasDerivAt (fun s => Φ s Z) (regField F (Φ t Z)) t)
    {Z : Config N} (hZ : IsCollisionFree Z)
    (hrb : r < (2 * (N : ℝ) * (α - 1) * rieszEnergy α N Z) ^ (1 / (1 - α) : ℝ))
    {t : ℝ} (ht : 0 ≤ t) :
    ∀ s ∈ Icc 0 t, ∀ i j : Fin N, i ≠ j →
      (2 * (N : ℝ) * (α - 1) * rieszEnergy α N Z) ^ (1 / (1 - α) : ℝ) ≤
        ‖configPosition (Φ s Z) i - configPosition (Φ s Z) j‖ := by
  set e := rieszEnergy α N Z with he
  set b := (2 * (N : ℝ) * (α - 1) * e) ^ (1 / (1 - α) : ℝ) with hbdef
  have hbpos : 0 < b := by
    apply Real.rpow_pos_of_pos
    have hepos : 0 < e := rieszEnergy_pos hα hN hZ
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    positivity
  let γ : ℝ → Config N := fun s => Φ s Z
  have hγ0 : γ 0 = Z := hΦ0 Z
  have hγd : ∀ s, HasDerivAt γ (regField F (γ s)) s := fun s => hΦd Z s
  have hγcont : Continuous γ := continuous_iff_continuousAt.mpr fun s => (hγd s).continuousAt
  have hgood0 : ∀ i j : Fin N, i ≠ j →
      b ≤ ‖configPosition (γ 0) i - configPosition (γ 0) j‖ := by
    rw [hγ0]
    exact fun i j hij => riesz_sep_bound hα hN hZ hij
  have hE0 : rieszEnergy α N (γ 0) = e := by rw [hγ0]
  -- contradiction from a bad time
  by_contra hcon
  push Not at hcon
  let Bad : Set ℝ := {s | s ∈ Icc (0 : ℝ) t ∧
    ¬ (∀ i j : Fin N, i ≠ j →
      b ≤ ‖configPosition (γ s) i - configPosition (γ s) j‖)}
  have hBadne : Bad.Nonempty := by
    rcases hcon with ⟨s, hs, i, j, hij, hlt⟩
    exact ⟨s, hs, fun hall => not_le.mpr hlt (hall i j hij)⟩
  have hBadBdd : BddBelow Bad := ⟨0, fun y hy => hy.1.1⟩
  set τ := sInf Bad with hτdef
  have hτ0 : 0 ≤ τ := le_csInf hBadne fun y hy => hy.1.1
  have hτt : τ ≤ t := by
    rcases hBadne with ⟨y, hy⟩
    exact (csInf_le hBadBdd hy).trans hy.1.2
  have hτmem : τ ∈ Icc (0 : ℝ) t := ⟨hτ0, hτt⟩
  -- Good on [0, τ]
  have hgood_lt : ∀ u ∈ Ico (0 : ℝ) τ, ∀ i j : Fin N, i ≠ j →
      b ≤ ‖configPosition (γ u) i - configPosition (γ u) j‖ := by
    intro u hu i j hij
    by_contra hlt
    have huBad : u ∈ Bad := ⟨⟨hu.1, le_of_lt (lt_of_lt_of_le hu.2 hτt)⟩,
      fun hall => hlt (hall i j hij)⟩
    have : τ ≤ u := csInf_le hBadBdd huBad
    exact lt_irrefl _ (lt_of_le_of_lt this hu.2)
  -- τ > 0 via local propagation at 0
  obtain ⟨δ0, hδ0pos, hδ0⟩ := reg_local_good hα hN hr hrb hbdef hFagree hγd hgood0 hE0
  have hτpos : 0 < τ := by
    by_contra hτnonpos
    have hτle : τ ≤ 0 := le_of_not_gt hτnonpos
    have hτeq : τ = 0 := le_antisymm hτle hτ0
    have hlt : τ < δ0 := by rw [hτeq]; exact hδ0pos
    obtain ⟨y, hyBad, hyδ⟩ := exists_lt_of_csInf_lt hBadne hlt
    have hyI : 0 ≤ y := hyBad.1.1
    have hyabs : |y - 0| < δ0 := by simpa [abs_of_nonneg hyI] using hyδ
    have hg := (hδ0 y hyabs).1
    exact hyBad.2 hg
  have hgoodτ : ∀ i j : Fin N, i ≠ j →
      b ≤ ‖configPosition (γ τ) i - configPosition (γ τ) j‖ := by
    intro i j hij
    have hcontsep : Continuous (fun s : ℝ =>
        ‖configPosition (γ s) i - configPosition (γ s) j‖) :=
      continuous_norm.comp
        (((continuous_fst.comp (continuous_apply i)).comp hγcont).sub
          ((continuous_fst.comp (continuous_apply j)).comp hγcont))
    have hclosed : IsClosed {s : ℝ | b ≤ ‖configPosition (γ s) i - configPosition (γ s) j‖} :=
      isClosed_le continuous_const hcontsep
    have hsub : Ico (0 : ℝ) τ ⊆ {s : ℝ |
        b ≤ ‖configPosition (γ s) i - configPosition (γ s) j‖} :=
      fun u hu => hgood_lt u hu i j hij
    have hτcl : τ ∈ closure (Ico (0 : ℝ) τ) := by
      rw [closure_Ico (Ne.symm hτpos.ne')]
      exact ⟨hτ0, le_rfl⟩
    exact (hclosed.closure_subset_iff.mpr hsub) hτcl
  -- energy at τ
  have hEτ : rieszEnergy α N (γ τ) = e := by
    have hsep_interval : ∀ u ∈ Icc (0 : ℝ) τ, ∀ i j : Fin N, i ≠ j →
        r ≤ ‖configPosition (γ u) i - configPosition (γ u) j‖ := by
      intro u hu i j hij
      rcases lt_or_eq_of_le hu.2 with hult | heq
      · have := hgood_lt u ⟨hu.1, hult⟩ i j hij
        exact le_trans (le_of_lt hrb) this
      · rw [heq]
        have := hgoodτ i j hij
        exact le_trans (le_of_lt hrb) this
    have h1 := rieszEnergy_eq_of_reg_solution hα hN hr hFagree hγd hτ0 hsep_interval τ
      ⟨hτ0, le_rfl⟩
    rw [h1, hE0]
  -- local propagation at τ
  obtain ⟨δ1, hδ1pos, hδ1⟩ := reg_local_good hα hN hr hrb hbdef hFagree hγd hgoodτ hEτ
  have hlt2 : τ < τ + δ1 := by linarith
  obtain ⟨y, hyBad, hyτ⟩ := exists_lt_of_csInf_lt hBadne hlt2
  have hyge : τ ≤ y := csInf_le hBadBdd hyBad
  have hyabs : |y - τ| < δ1 := by
    rw [abs_of_nonneg (by linarith : 0 ≤ y - τ)]
    linarith
  have hg := (hδ1 y hyabs).1
  exact hyBad.2 hg

/-- Backward first-exit: the regularized flow stays in the energy separation region. -/
lemma regFlow_stays_sep_nonpos {α : ℝ} (hα : 1 < α) {N : ℕ} (hN : 2 ≤ N)
    {r : ℝ} (hr : 0 < r)
    {F : Pos → Pos} (hFagree : ∀ x : Pos, r ≤ ‖x‖ → F x = rieszKernel α x)
    {Φ : ℝ → Config N → Config N} (hΦ0 : ∀ Z, Φ 0 Z = Z)
    (hΦd : ∀ (Z : Config N) (t : ℝ), HasDerivAt (fun s => Φ s Z) (regField F (Φ t Z)) t)
    {Z : Config N} (hZ : IsCollisionFree Z)
    (hrb : r < (2 * (N : ℝ) * (α - 1) * rieszEnergy α N Z) ^ (1 / (1 - α) : ℝ))
    {t : ℝ} (ht : t ≤ 0) :
    ∀ s ∈ Icc t 0, ∀ i j : Fin N, i ≠ j →
      (2 * (N : ℝ) * (α - 1) * rieszEnergy α N Z) ^ (1 / (1 - α) : ℝ) ≤
        ‖configPosition (Φ s Z) i - configPosition (Φ s Z) j‖ := by
  set e := rieszEnergy α N Z with he
  set b := (2 * (N : ℝ) * (α - 1) * e) ^ (1 / (1 - α) : ℝ) with hbdef
  let γ : ℝ → Config N := fun s => Φ s Z
  have hγ0 : γ 0 = Z := hΦ0 Z
  have hγd : ∀ s, HasDerivAt γ (regField F (γ s)) s := fun s => hΦd Z s
  have hγcont : Continuous γ := continuous_iff_continuousAt.mpr fun s => (hγd s).continuousAt
  have hgood0 : ∀ i j : Fin N, i ≠ j →
      b ≤ ‖configPosition (γ 0) i - configPosition (γ 0) j‖ := by
    rw [hγ0]
    exact fun i j hij => riesz_sep_bound hα hN hZ hij
  have hE0 : rieszEnergy α N (γ 0) = e := by rw [hγ0]
  by_contra hcon
  push Not at hcon
  let Bad : Set ℝ := {s | s ∈ Icc t 0 ∧
    ¬ (∀ i j : Fin N, i ≠ j →
      b ≤ ‖configPosition (γ s) i - configPosition (γ s) j‖)}
  have hBadne : Bad.Nonempty := by
    rcases hcon with ⟨s, hs, i, j, hij, hlt⟩
    exact ⟨s, hs, fun hall => not_le.mpr hlt (hall i j hij)⟩
  have hBadBdd : BddAbove Bad := ⟨0, fun y hy => hy.1.2⟩
  set τ := sSup Bad with hτdef
  have hτt : t ≤ τ := by
    rcases hBadne with ⟨y, hy⟩
    exact hy.1.1.trans (le_csSup hBadBdd hy)
  have hτ0 : τ ≤ 0 := csSup_le hBadne fun y hy => hy.1.2
  have hgood_gt : ∀ u ∈ Ioc τ 0, ∀ i j : Fin N, i ≠ j →
      b ≤ ‖configPosition (γ u) i - configPosition (γ u) j‖ := by
    intro u hu i j hij
    by_contra hlt
    have huBad : u ∈ Bad := ⟨⟨(hτt.trans hu.1.le), hu.2⟩,
      fun hall => hlt (hall i j hij)⟩
    have : u ≤ τ := le_csSup hBadBdd huBad
    exact lt_irrefl _ (lt_of_lt_of_le hu.1 this)
  obtain ⟨δ0, hδ0pos, hδ0⟩ := reg_local_good hα hN hr hrb hbdef hFagree hγd hgood0 hE0
  have hτneg : τ < 0 := by
    by_contra hτnonneg
    have hτge : 0 ≤ τ := le_of_not_gt hτnonneg
    have hτeq : τ = 0 := le_antisymm hτ0 hτge
    have hlt : τ - δ0 < τ := by linarith
    obtain ⟨y, hyBad, hygt⟩ := exists_lt_of_lt_csSup hBadne (by rw [← hτdef]; exact hlt)
    rw [hτeq] at hygt
    have hy0 : y ≤ 0 := hyBad.1.2
    have hyabs : |y - 0| < δ0 := by
      rw [sub_zero, abs_of_nonpos hy0]
      linarith
    have hg := (hδ0 y hyabs).1
    exact hyBad.2 hg
  have hgoodτ : ∀ i j : Fin N, i ≠ j →
      b ≤ ‖configPosition (γ τ) i - configPosition (γ τ) j‖ := by
    intro i j hij
    have hcontsep : Continuous (fun s : ℝ =>
        ‖configPosition (γ s) i - configPosition (γ s) j‖) :=
      continuous_norm.comp
        (((continuous_fst.comp (continuous_apply i)).comp hγcont).sub
          ((continuous_fst.comp (continuous_apply j)).comp hγcont))
    have hclosed : IsClosed {s : ℝ | b ≤ ‖configPosition (γ s) i - configPosition (γ s) j‖} :=
      isClosed_le continuous_const hcontsep
    have hsub : Ioc τ 0 ⊆ {s : ℝ |
        b ≤ ‖configPosition (γ s) i - configPosition (γ s) j‖} :=
      fun u hu => hgood_gt u hu i j hij
    have hτcl : τ ∈ closure (Ioc τ 0) := by
      rw [closure_Ioc hτneg.ne]
      exact ⟨le_rfl, hτ0⟩
    exact (hclosed.closure_subset_iff.mpr hsub) hτcl
  have hEτ : rieszEnergy α N (γ τ) = e := by
    have hsep_interval : ∀ u ∈ Icc τ 0, ∀ i j : Fin N, i ≠ j →
        r ≤ ‖configPosition (γ u) i - configPosition (γ u) j‖ := by
      intro u hu i j hij
      rcases lt_or_eq_of_le hu.1 with hlt | heq
      · have := hgood_gt u ⟨hlt, hu.2⟩ i j hij
        exact le_trans (le_of_lt hrb) this
      · rw [← heq]
        have := hgoodτ i j hij
        exact le_trans (le_of_lt hrb) this
    have h1 := rieszEnergy_eq_of_reg_solution hα hN hr hFagree hγd hτ0 hsep_interval 0
      ⟨hτ0, le_rfl⟩
    rw [← h1]
    simpa [hγ0] using hE0
  obtain ⟨δ1, hδ1pos, hδ1⟩ := reg_local_good hα hN hr hrb hbdef hFagree hγd hgoodτ hEτ
  have hlt2 : τ - δ1 < τ := by linarith
  obtain ⟨y, hyBad, hygt⟩ := exists_lt_of_lt_csSup hBadne (by rw [← hτdef]; exact hlt2)
  have hyle : y ≤ τ := le_csSup hBadBdd hyBad
  have hyabs : |y - τ| < δ1 := by
    rw [abs_of_nonpos (by linarith : y - τ ≤ 0)]
    linarith
  have hg := (hδ1 y hyabs).1
  exact hyBad.2 hg

/-! ## Regularized flows from Lipschitz kernel extensions -/

/-- The sequence of regularization radii `1/(n+1)`. -/
noncomputable def rseq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma rseq_pos (n : ℕ) : 0 < rseq n := by unfold rseq; positivity

lemma rseq_lt_of_pos {x : ℝ} (hx : 0 < x) : ∃ n : ℕ, rseq n < x :=
  exists_nat_one_div_lt hx

/-- Lipschitz constant of the position-only acceleration with Lipschitz kernel `F`. -/
lemma regAccelPos_lipschitz {N : ℕ} {F : Pos → Pos} {L : NNReal} (hF : LipschitzWith L F) :
    LipschitzWith (2 * L) (fun X : Fin N → Pos => fun i : Fin N =>
      (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, F (X i - X j)) := by
  refine LipschitzWith.of_dist_le_mul fun X X' => ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Fin.pos i
  have hX : ∀ k : Fin N, ‖X k - X' k‖ ≤ ‖X - X'‖ := fun k => norm_le_pi_norm (X - X') k
  have hterm : ∀ j ∈ Finset.univ.erase i,
      ‖F (X i - X j) - F (X' i - X' j)‖ ≤ 2 * (L : ℝ) * ‖X - X'‖ := by
    intro j _
    have h1 := hF.dist_le_mul (X i - X j) (X' i - X' j)
    rw [dist_eq_norm, dist_eq_norm] at h1
    refine h1.trans ?_
    have hdiff : ‖(X i - X j) - (X' i - X' j)‖ ≤ 2 * ‖X - X'‖ := by
      have he : (X i - X j) - (X' i - X' j) = (X - X') i - (X - X') j := by
        change (X i - X j) - (X' i - X' j) = (X i - X' i) - (X j - X' j)
        abel
      rw [he]
      have h2 : ‖X i - X' i‖ + ‖X j - X' j‖ ≤ 2 * ‖X - X'‖ := by
        linarith [hX i, hX j]
      calc ‖(X - X') i - (X - X') j‖
          ≤ ‖(X - X') i‖ + ‖(X - X') j‖ := norm_sub_le _ _
        _ ≤ 2 * ‖X - X'‖ := by simpa only [Pi.sub_apply] using h2
    calc (L : ℝ) * ‖(X i - X j) - (X' i - X' j)‖
        ≤ (L : ℝ) * (2 * ‖X - X'‖) := mul_le_mul_of_nonneg_left hdiff L.2
      _ = 2 * (L : ℝ) * ‖X - X'‖ := by ring
  have hsum : ‖∑ j ∈ Finset.univ.erase i,
        (F (X i - X j) - F (X' i - X' j))‖
      ≤ (N : ℝ) * (2 * (L : ℝ) * ‖X - X'‖) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Finset.univ.erase i,
          ‖F (X i - X j) - F (X' i - X' j)‖
        ≤ ∑ j ∈ Finset.univ.erase i, (2 * (L : ℝ) * ‖X - X'‖) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.univ.erase i).card : ℝ) * (2 * (L : ℝ) * ‖X - X'‖) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (2 * (L : ℝ) * ‖X - X'‖) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hc : (Finset.univ.erase i).card ≤ N := by
            simpa using Finset.card_le_univ (Finset.univ.erase i)
          exact_mod_cast hc
  change ‖(N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, F (X i - X j) -
      (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, F (X' i - X' j)‖ ≤ _
  rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, norm_inv, Real.norm_natCast]
  have hcast : ((2 * L : NNReal) : ℝ) = 2 * (L : ℝ) := by push_cast; ring
  rw [hcast]
  calc (N : ℝ)⁻¹ * ‖∑ j ∈ Finset.univ.erase i,
        (F (X i - X j) - F (X' i - X' j))‖
      ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (2 * (L : ℝ) * ‖X - X'‖)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * (L : ℝ) * ‖X - X'‖ := by field_simp

/-- The flow of a regularized Lipschitz field preserves Lebesgue measure. -/
theorem flow_measurePreserving_of_regField {N : ℕ} {F : Pos → Pos} {L : NNReal}
    (hF : LipschitzWith L F) {Φ : ℝ → Config N → Config N}
    (hΦ : CoulombCutoff.IsFlow (regField F) Φ) (t : ℝ) :
    MeasurePreserving (Φ t) (volume : Measure (Config N)) volume := by
  set e := MeasurableEquiv.arrowProdEquivProdArrow Pos Pos (Fin N) with he
  have hmp : MeasurePreserving e (volume : Measure (Config N))
      (volume : Measure ((Fin N → Pos) × (Fin N → Pos))) :=
    measurePreserving_arrowProdEquivProdArrow Pos Pos (Fin N) (fun _ => volume) (fun _ => volume)
  let a : (Fin N → Pos) → (Fin N → Pos) := fun X i =>
    (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, F (X i - X j)
  have ha : LipschitzWith (2 * L) a := regAccelPos_lipschitz hF
  haveI : (volume : Measure Pos).IsAddHaarMeasure := inferInstance
  haveI : (volume : Measure (Fin N → Pos)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin N => (volume : Measure Pos))
  let G : ℝ → (Fin N → Pos) → (Fin N → Pos) := fun _ => a
  have hGL : ∀ r, LipschitzWith (2 * L) (G r) := fun _ => ha
  have hcont : Continuous (fun p : ℝ × (Fin N → Pos) => G p.1 p.2) :=
    ha.continuous.comp continuous_snd
  let Ψ : ℝ → ℝ → ((Fin N → Pos) × (Fin N → Pos)) → ((Fin N → Pos) × (Fin N → Pos)) :=
    fun r s x => e (Φ (r - s) (e.symm x))
  have hfl : CoulombCutoff.IsTimeDepFlow (CoulombCutoff.hamField G) Ψ := by
    refine ⟨fun r x => ?_, fun s x r => ?_⟩
    · simp [Ψ, hΦ.zero]
    · have h1 := ((hΦ.deriv (e.symm x) (r - s)).comp_sub_const r s)
      have h2 := (CoulombCutoff.splitCLM N).hasFDerivAt.comp_hasDerivAt r h1
      convert h2 using 1
      · rfl
      · change CoulombCutoff.hamField G r (e (Φ (r - s) (e.symm x))) = _
        generalize Φ (r - s) (e.symm x) = Z
        apply Prod.ext
        · rfl
        · funext i
          rfl
  have hM := CoulombCutoff.hamFlow_measurePreserving hcont hGL hfl t 0
  have hmp' : MeasurePreserving e.symm (volume : Measure ((Fin N → Pos) × (Fin N → Pos)))
      (volume : Measure (Config N)) := hmp.symm e
  have hh := (hmp'.comp hM).comp hmp
  convert hh using 1
  funext Z
  simp [Ψ]

/-- Chosen Lipschitz extension of the Riesz kernel agreeing on `{rseq n ≤ |x|}`. -/
noncomputable def regKernelExt (α : ℝ) (hα : 1 < α) (n : ℕ) : Pos → Pos :=
  Classical.choose (exists_rieszKernel_lipschitz_extension hα (rseq_pos n))

noncomputable def regKernelLip (α : ℝ) (hα : 1 < α) (n : ℕ) : NNReal :=
  Classical.choose (Classical.choose_spec (exists_rieszKernel_lipschitz_extension hα (rseq_pos n)))

theorem regKernelExt_spec (α : ℝ) (hα : 1 < α) (n : ℕ) :
    LipschitzWith (regKernelLip α hα n) (regKernelExt α hα n) ∧
      ∀ x : Pos, rseq n ≤ ‖x‖ → regKernelExt α hα n x = rieszKernel α x :=
  Classical.choose_spec (Classical.choose_spec
    (exists_rieszKernel_lipschitz_extension hα (rseq_pos n)))

noncomputable def regFieldExt (α : ℝ) (hα : 1 < α) (n N : ℕ) : Config N → Config N :=
  regField (regKernelExt α hα n)

lemma regFieldExt_lip (α : ℝ) (hα : 1 < α) (n N : ℕ) :
    LipschitzWith (max 1 (2 * regKernelLip α hα n)) (regFieldExt α hα n N) :=
  regField_lipschitz (regKernelExt_spec α hα n).1

noncomputable def regFlowExt (α : ℝ) (hα : 1 < α) (n N : ℕ) : ℝ → Config N → Config N :=
  Classical.choose (CoulombCutoff.exists_flow_of_lipschitz (regFieldExt_lip α hα n N))

lemma regFlowExt_isFlow (α : ℝ) (hα : 1 < α) (n N : ℕ) :
    CoulombCutoff.IsFlow (regFieldExt α hα n N) (regFlowExt α hα n N) :=
  Classical.choose_spec (CoulombCutoff.exists_flow_of_lipschitz (regFieldExt_lip α hα n N))

lemma regFlowExt_zero (α : ℝ) (hα : 1 < α) (n N : ℕ) (Z : Config N) :
    regFlowExt α hα n N 0 Z = Z :=
  (regFlowExt_isFlow α hα n N).zero Z

lemma regFlowExt_deriv (α : ℝ) (hα : 1 < α) (n N : ℕ) (Z : Config N) (t : ℝ) :
    HasDerivAt (fun s => regFlowExt α hα n N s Z)
      (regFieldExt α hα n N (regFlowExt α hα n N t Z)) t :=
  (regFlowExt_isFlow α hα n N).deriv Z t

lemma regFlowExt_continuous (α : ℝ) (hα : 1 < α) (n N : ℕ) :
    Continuous (fun p : ℝ × Config N => regFlowExt α hα n N p.1 p.2) :=
  CoulombCutoff.continuous_flow (regFieldExt_lip α hα n N) (regFlowExt_isFlow α hα n N)

lemma regFlowExt_measurable (α : ℝ) (hα : 1 < α) (n N : ℕ) (t : ℝ) :
    Measurable (fun Z : Config N => regFlowExt α hα n N t Z) :=
  ((regFlowExt_continuous α hα n N).comp (continuous_const.prodMk continuous_id)).measurable

lemma regFlowExt_add (α : ℝ) (hα : 1 < α) (n N : ℕ) (s t : ℝ) (Z : Config N) :
    regFlowExt α hα n N (s + t) Z =
      regFlowExt α hα n N s (regFlowExt α hα n N t Z) :=
  CoulombCutoff.flow_add (regFieldExt_lip α hα n N) (regFlowExt_isFlow α hα n N) s t Z

lemma regFlowExt_measurePreserving (α : ℝ) (hα : 1 < α) (n N : ℕ) (t : ℝ) :
    MeasurePreserving (regFlowExt α hα n N t) (volume : Measure (Config N)) volume :=
  flow_measurePreserving_of_regField (regKernelExt_spec α hα n).1
    (regFlowExt_isFlow α hα n N) t

lemma regFieldExt_eq_rieszParticleField {α : ℝ} (hα : 1 < α) {n N : ℕ} {Z : Config N}
    (hsep : ∀ i j : Fin N, i ≠ j →
      rseq n ≤ ‖configPosition Z i - configPosition Z j‖) :
    regFieldExt α hα n N Z = rieszParticleField α Z := by
  funext i
  apply Prod.ext
  · rfl
  · change (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i,
        regKernelExt α hα n (configPosition Z i - configPosition Z j)
      = (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i,
        rieszKernel α (configPosition Z i - configPosition Z j)
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    exact (regKernelExt_spec α hα n).2 _ (hsep i j hij)

lemma regFlowExt_sep_bound {α : ℝ} (hα : 1 < α) {N : ℕ} (hN : 2 ≤ N) (n : ℕ)
    {Z : Config N} (hZ : IsCollisionFree Z)
    (hrb : rseq n < (2 * (N : ℝ) * (α - 1) * rieszEnergy α N Z) ^ (1 / (1 - α) : ℝ))
    (t : ℝ) :
    ∀ i j : Fin N, i ≠ j →
      (2 * (N : ℝ) * (α - 1) * rieszEnergy α N Z) ^ (1 / (1 - α) : ℝ) ≤
        ‖configPosition (regFlowExt α hα n N t Z) i -
          configPosition (regFlowExt α hα n N t Z) j‖ := by
  have hgood := (regKernelExt_spec α hα n).2
  have hflow := regFlowExt_isFlow α hα n N
  have hd : ∀ (Z : Config N) (t : ℝ), HasDerivAt (fun s => regFlowExt α hα n N s Z)
      (regField (regKernelExt α hα n) (regFlowExt α hα n N t Z)) t :=
    fun Z t => hflow.deriv Z t
  rcases le_total 0 t with ht | ht
  · have h := regFlow_stays_sep_nonneg hα hN (rseq_pos n) hgood
      (fun Z => hflow.zero Z) hd hZ hrb ht
    exact fun i j hij => h t ⟨ht, le_rfl⟩ i j hij
  · have h := regFlow_stays_sep_nonpos hα hN (rseq_pos n) hgood
      (fun Z => hflow.zero Z) hd hZ hrb ht
    exact fun i j hij => h t ⟨le_rfl, ht⟩ i j hij

/-- The true Riesz trajectory predicate. -/
def IsRieszTrajectory (α : ℝ) {N : ℕ} (Z : Config N) (γ : ℝ → Config N) : Prop :=
  γ 0 = Z ∧ (∀ t, IsCollisionFree (γ t)) ∧
    ∀ t, HasDerivAt γ (rieszParticleField α (γ t)) t

lemma regFlowExt_isCollisionFree {α : ℝ} (hα : 1 < α) {N : ℕ} (hN : 2 ≤ N) (n : ℕ)
    {Z : Config N} (hZ : IsCollisionFree Z)
    (hrb : rseq n < (2 * (N : ℝ) * (α - 1) * rieszEnergy α N Z) ^ (1 / (1 - α) : ℝ))
    (t : ℝ) : IsCollisionFree (regFlowExt α hα n N t Z) := by
  intro i j hij hpos
  have h1 := regFlowExt_sep_bound hα hN n hZ hrb t i j hij
  have h2 : ‖configPosition (regFlowExt α hα n N t Z) i -
      configPosition (regFlowExt α hα n N t Z) j‖ = 0 := by
    simp [configPosition, hpos]
  have hbpos : 0 < (2 * (N : ℝ) * (α - 1) * rieszEnergy α N Z) ^ (1 / (1 - α) : ℝ) := by
    apply Real.rpow_pos_of_pos
    have hepos := rieszEnergy_pos hα hN hZ
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    positivity
  linarith

lemma regFlowExt_true_deriv {α : ℝ} (hα : 1 < α) {N : ℕ} (hN : 2 ≤ N) (n : ℕ)
    {Z : Config N} (hZ : IsCollisionFree Z)
    (hrb : rseq n < (2 * (N : ℝ) * (α - 1) * rieszEnergy α N Z) ^ (1 / (1 - α) : ℝ))
    (t : ℝ) :
    HasDerivAt (fun s => regFlowExt α hα n N s Z)
      (rieszParticleField α (regFlowExt α hα n N t Z)) t := by
  have h := regFlowExt_deriv α hα n N Z t
  have hsep : ∀ i j : Fin N, i ≠ j →
      rseq n ≤ ‖configPosition (regFlowExt α hα n N t Z) i -
        configPosition (regFlowExt α hα n N t Z) j‖ := by
    intro i j hij
    have h1 := regFlowExt_sep_bound hα hN n hZ hrb t i j hij
    exact le_of_lt (hrb.trans_le h1)
  exact h.congr_deriv (regFieldExt_eq_rieszParticleField hα hsep)

lemma exists_rieszTrajectory {α : ℝ} (hα : 1 < α) {N : ℕ} (hN : 2 ≤ N)
    {Z : Config N} (hZ : IsCollisionFree Z) :
    ∃ γ : ℝ → Config N, IsRieszTrajectory α Z γ := by
  have hbpos : 0 < (2 * (N : ℝ) * (α - 1) * rieszEnergy α N Z) ^ (1 / (1 - α) : ℝ) := by
    apply Real.rpow_pos_of_pos
    have hepos := rieszEnergy_pos hα hN hZ
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    positivity
  obtain ⟨n, hn⟩ := rseq_lt_of_pos hbpos
  exact ⟨fun t => regFlowExt α hα n N t Z,
    regFlowExt_zero α hα n N Z,
    fun t => regFlowExt_isCollisionFree hα hN n hZ hn t,
    fun t => regFlowExt_true_deriv hα hN n hZ hn t⟩

lemma rieszTrajectory_unique {α : ℝ} (hα : 1 < α) {N : ℕ} (hN : 2 ≤ N)
    {Z : Config N} {γ η : ℝ → Config N}
    (hγ : IsRieszTrajectory α Z γ) (hη : IsRieszTrajectory α Z η) : γ = η := by
  have hZ : IsCollisionFree Z := by
    rw [← hγ.1]
    exact hγ.2.1 0
  have hbpos : 0 < (2 * (N : ℝ) * (α - 1) * rieszEnergy α N Z) ^ (1 / (1 - α) : ℝ) := by
    apply Real.rpow_pos_of_pos
    have hepos := rieszEnergy_pos hα hN hZ
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    positivity
  obtain ⟨n, hn⟩ := rseq_lt_of_pos hbpos
  have hEeq : ∀ (τ : ℝ → Config N), IsRieszTrajectory α Z τ →
      ∀ s, rieszEnergy α N (τ s) = rieszEnergy α N Z := by
    intro τ hτ s
    rcases le_total 0 s with hs | hs
    · have h := rieszEnergy_eq_of_solution hα hN hτ.2.2 hτ.2.1 (a := 0) (b := s) (t := s)
        ⟨hs, le_rfl⟩
      simpa [hτ.1] using h
    · have h := rieszEnergy_eq_of_solution hα hN hτ.2.2 hτ.2.1 (a := s) (b := 0) (t := 0)
        ⟨hs, le_rfl⟩
      simpa [hτ.1] using h.symm
  have hsol : ∀ (τ : ℝ → Config N), IsRieszTrajectory α Z τ →
      ∀ s, HasDerivAt τ (regFieldExt α hα n N (τ s)) s := by
    intro τ hτ s
    have hsep : ∀ i j : Fin N, i ≠ j →
        rseq n ≤ ‖configPosition (τ s) i - configPosition (τ s) j‖ := by
      intro i j hij
      have h1 := riesz_sep_bound hα hN (hτ.2.1 s) hij
      rw [hEeq τ hτ s] at h1
      exact le_of_lt (hn.trans_le h1)
    exact (hτ.2.2 s).congr_deriv (regFieldExt_eq_rieszParticleField hα hsep).symm
  exact CoulombCutoff.ode_global_unique (regFieldExt_lip α hα n N) (hsol γ hγ) (hsol η hη)
    (by rw [hγ.1, hη.1])

/-- The chosen global Riesz flow (totalised by the identity off the collision-free set). -/
noncomputable def rieszFlowTrue (α : ℝ) (N : ℕ) (t : ℝ) (Z : Config N) : Config N := by
  classical
  exact if h : ∃ γ : ℝ → Config N, IsRieszTrajectory α Z γ then (Classical.choose h) t else Z

lemma rieszFlowTrue_eq_of_trajectory {α : ℝ} (hα : 1 < α) {N : ℕ} (hN : 2 ≤ N)
    {Z : Config N} {γ : ℝ → Config N} (hγ : IsRieszTrajectory α Z γ) (t : ℝ) :
    rieszFlowTrue α N t Z = γ t := by
  classical
  have h : ∃ γ : ℝ → Config N, IsRieszTrajectory α Z γ := ⟨γ, hγ⟩
  unfold rieszFlowTrue
  rw [dif_pos h]
  have hspec : IsRieszTrajectory α Z (Classical.choose h) := Classical.choose_spec h
  rw [rieszTrajectory_unique hα hN hspec hγ]

lemma rieszFlowTrue_zero {α : ℝ} (hα : 1 < α) {N : ℕ} (hN : 2 ≤ N) (Z : Config N) :
    rieszFlowTrue α N 0 Z = Z := by
  classical
  unfold rieszFlowTrue
  by_cases h : ∃ γ : ℝ → Config N, IsRieszTrajectory α Z γ
  · rw [dif_pos h]
    exact (Classical.choose_spec h).1
  · rw [dif_neg h]

lemma rieszFlowTrue_deriv {α : ℝ} (hα : 1 < α) {N : ℕ} (hN : 2 ≤ N)
    {Z : Config N} (hZ : IsCollisionFree Z) (t : ℝ) :
    HasDerivAt (fun s => rieszFlowTrue α N s Z)
      (rieszParticleField α (rieszFlowTrue α N t Z)) t := by
  obtain ⟨γ, hγ⟩ := exists_rieszTrajectory hα hN hZ
  have hfun : (fun s => rieszFlowTrue α N s Z) = γ := funext fun s =>
    rieszFlowTrue_eq_of_trajectory hα hN hγ s
  rw [hfun, rieszFlowTrue_eq_of_trajectory hα hN hγ t]
  exact hγ.2.2 t

lemma rieszFlowTrue_preserves {α : ℝ} (hα : 1 < α) {N : ℕ} (hN : 2 ≤ N)
    {Z : Config N} (hZ : IsCollisionFree Z) (t : ℝ) :
    IsCollisionFree (rieszFlowTrue α N t Z) := by
  obtain ⟨γ, hγ⟩ := exists_rieszTrajectory hα hN hZ
  rw [rieszFlowTrue_eq_of_trajectory hα hN hγ t]
  exact hγ.2.1 t

lemma rieszFlowTrue_add {α : ℝ} (hα : 1 < α) {N : ℕ} (hN : 2 ≤ N)
    {Z : Config N} (hZ : IsCollisionFree Z) (s t : ℝ) :
    rieszFlowTrue α N (s + t) Z =
      rieszFlowTrue α N s (rieszFlowTrue α N t Z) := by
  obtain ⟨γ, hγ⟩ := exists_rieszTrajectory hα hN hZ
  have hshift : IsRieszTrajectory α (rieszFlowTrue α N t Z) (fun r => γ (r + t)) := by
    refine ⟨?_, fun r => hγ.2.1 (r + t), fun r => ?_⟩
    · change γ (0 + t) = rieszFlowTrue α N t Z
      rw [zero_add, rieszFlowTrue_eq_of_trajectory hα hN hγ t]
    · simpa [Function.comp_def] using (hγ.2.2 (r + t)).comp_add_const r t
  rw [rieszFlowTrue_eq_of_trajectory hα hN hshift s,
    ← rieszFlowTrue_eq_of_trajectory hα hN hγ (s + t)]

/-! ## Measurability of the true flow via regularized approximations -/

noncomputable def regApprox (α : ℝ) (hα : 1 < α) (N : ℕ) (n : ℕ) (t : ℝ) (Z : Config N) :
    Config N := by
  classical
  exact if IsCollisionFree Z then regFlowExt α hα n N t Z else Z

lemma regApprox_of_collisionFree {α : ℝ} (hα : 1 < α) {N : ℕ} {Z : Config N}
    (hZ : IsCollisionFree Z) (n : ℕ) (t : ℝ) :
    regApprox α hα N n t Z = regFlowExt α hα n N t Z := by
  classical
  unfold regApprox
  exact if_pos hZ

lemma regApprox_of_not_collisionFree {α : ℝ} (hα : 1 < α) {N : ℕ} {Z : Config N}
    (hZ : ¬ IsCollisionFree Z) (n : ℕ) (t : ℝ) :
    regApprox α hα N n t Z = Z := by
  classical
  unfold regApprox
  exact if_neg hZ

lemma tendsto_regFlowExt_rieszFlowTrue {α : ℝ} (hα : 1 < α) {N : ℕ} (hN : 2 ≤ N)
    (t : ℝ) (Z : Config N) :
    Tendsto (fun n : ℕ => regApprox α hα N n t Z) atTop
      (𝓝 (rieszFlowTrue α N t Z)) := by
  by_cases hZ : IsCollisionFree Z
  · have hbpos : 0 < (2 * (N : ℝ) * (α - 1) * rieszEnergy α N Z) ^ (1 / (1 - α) : ℝ) := by
      apply Real.rpow_pos_of_pos
      have hepos := rieszEnergy_pos hα hN hZ
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      positivity
    obtain ⟨n0, hn0⟩ := rseq_lt_of_pos hbpos
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop n0] with n hn
    have hrn : rseq n < (2 * (N : ℝ) * (α - 1) * rieszEnergy α N Z) ^ (1 / (1 - α) : ℝ) := by
      have hle : rseq n ≤ rseq n0 := by
        unfold rseq
        apply one_div_le_one_div_of_le (by positivity)
        have : (n0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      exact lt_of_le_of_lt hle hn0
    have htraj : IsRieszTrajectory α Z (fun s => regFlowExt α hα n N s Z) :=
      ⟨regFlowExt_zero α hα n N Z,
       fun s => regFlowExt_isCollisionFree hα hN n hZ hrn s,
       fun s => regFlowExt_true_deriv hα hN n hZ hrn s⟩
    rw [regApprox_of_collisionFree hα hZ]
    exact rieszFlowTrue_eq_of_trajectory hα hN htraj t
  · have hno : ¬ ∃ γ : ℝ → Config N, IsRieszTrajectory α Z γ := by
      rintro ⟨γ, hγ⟩
      exact hZ (by rw [← hγ.1]; exact hγ.2.1 0)
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards with n
    rw [regApprox_of_not_collisionFree hα hZ]
    unfold rieszFlowTrue
    rw [dif_neg hno]

lemma rieszFlowTrue_measurable {α : ℝ} (hα : 1 < α) {N : ℕ} (hN : 2 ≤ N) (t : ℝ) :
    Measurable (rieszFlowTrue α N t) := by
  classical
  let G : ℕ → Config N → Config N := fun n => regApprox α hα N n t
  have hG : ∀ n, Measurable (G n) := by
    intro n
    have h : Measurable (fun Z : Config N =>
        if IsCollisionFree Z then regFlowExt α hα n N t Z else Z) :=
      Measurable.ite (p := fun Z : Config N => IsCollisionFree Z)
        ((isOpen_isCollisionFree N).measurableSet)
        (regFlowExt_measurable α hα n N t) measurable_id
    convert h using 1
    funext Z
    change regApprox α hα N n t Z =
      (if IsCollisionFree Z then regFlowExt α hα n N t Z else Z)
    unfold regApprox
    rfl
  refine measurable_of_tendsto_metrizable (f := G) hG ?_
  apply tendsto_pi_nhds.mpr
  intro Z
  exact tendsto_regFlowExt_rieszFlowTrue hα hN t Z

/-! ## Volume preservation of the true flow -/

lemma config_volume_isAddHaarMeasure (N : ℕ) :
    (volume : Measure (Config N)).IsAddHaarMeasure := by
  haveI : (volume : Measure Pos).IsAddHaarMeasure := inferInstance
  haveI : (volume : Measure Phase).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure Pos) (volume : Measure Pos)
  exact Measure.pi.isAddHaarMeasure (fun _ : Fin N => (volume : Measure Phase))

lemma G_measurePreserving {α : ℝ} (hα : 1 < α) {N : ℕ} (n : ℕ) (t : ℝ) :
    MeasurePreserving (regApprox α hα N n t)
      (volume : Measure (Config N)) volume := by
  classical
  let h : Config N → Config N := regApprox α hα N n t
  let g : Config N → Config N := fun Z => regFlowExt α hα n N t Z
  have hhmeas : Measurable h := by
    have hm : Measurable (fun Z : Config N =>
        if IsCollisionFree Z then regFlowExt α hα n N t Z else Z) :=
      Measurable.ite (p := fun Z : Config N => IsCollisionFree Z)
        ((isOpen_isCollisionFree N).measurableSet)
        (regFlowExt_measurable α hα n N t) measurable_id
    convert hm using 1
    funext Z
    change regApprox α hα N n t Z =
      (if IsCollisionFree Z then regFlowExt α hα n N t Z else Z)
    unfold regApprox
    rfl
  have hgmeas : Measurable g := regFlowExt_measurable α hα n N t
  have hgmp : MeasurePreserving g volume volume := regFlowExt_measurePreserving α hα n N t
  have hnull : volume (collisionSet N) = 0 := volume_collisionSet_eq_zero N
  refine ⟨hhmeas, ?_⟩
  ext U hU
  rw [Measure.map_apply hhmeas hU]
  have hgEq : volume (g ⁻¹' U) = volume U := hgmp.measure_preimage hU.nullMeasurableSet
  rw [← hgEq]
  have hΔ1 : h ⁻¹' U ⊆ g ⁻¹' U ∪ collisionSet N := by
    intro Z hZ
    by_cases hc : Z ∈ collisionSet N
    · exact Or.inr hc
    · left
      have hcf : IsCollisionFree Z := (isCollisionFree_iff_not_mem_collisionSet Z).mpr hc
      have : h Z = g Z := by
        change regApprox α hα N n t Z = regFlowExt α hα n N t Z
        exact regApprox_of_collisionFree hα hcf n t
      rw [Set.mem_preimage] at hZ ⊢
      rwa [this] at hZ
  have hΔ2 : g ⁻¹' U ⊆ h ⁻¹' U ∪ collisionSet N := by
    intro Z hZ
    by_cases hc : Z ∈ collisionSet N
    · exact Or.inr hc
    · left
      have hcf : IsCollisionFree Z := (isCollisionFree_iff_not_mem_collisionSet Z).mpr hc
      have : h Z = g Z := by
        change regApprox α hα N n t Z = regFlowExt α hα n N t Z
        exact regApprox_of_collisionFree hα hcf n t
      rw [Set.mem_preimage] at hZ ⊢
      rwa [← this] at hZ
  apply le_antisymm
  · calc volume (h ⁻¹' U) ≤ volume (g ⁻¹' U ∪ collisionSet N) := measure_mono hΔ1
      _ ≤ volume (g ⁻¹' U) + volume (collisionSet N) := measure_union_le _ _
      _ = volume (g ⁻¹' U) := by rw [hnull, add_zero]
  · calc volume (g ⁻¹' U) ≤ volume (h ⁻¹' U ∪ collisionSet N) := measure_mono hΔ2
      _ ≤ volume (h ⁻¹' U) + volume (collisionSet N) := measure_union_le _ _
      _ = volume (h ⁻¹' U) := by rw [hnull, add_zero]

/-- Fatou step: a pointwise limit of measure-preserving maps does not increase preimages
of open sets. -/
lemma measure_preimage_le_of_tendsto_seq {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X)
    (f : ℕ → X → X) (g : X → X) (hfm : ∀ n, Measurable (f n))
    (hf : ∀ n {U : Set X}, IsOpen U → μ (f n ⁻¹' U) = μ U)
    (hg : Measurable g)
    (hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    {U : Set X} (hU : IsOpen U) : μ (g ⁻¹' U) ≤ μ U := by
  have hmeas : ∀ n, Measurable ((f n ⁻¹' U).indicator (1 : X → ENNReal)) := fun n =>
    measurable_one.indicator (hfm n hU.measurableSet)
  calc μ (g ⁻¹' U) = ∫⁻ x, (g ⁻¹' U).indicator (1 : X → ENNReal) x ∂μ :=
        (lintegral_indicator_one (hg hU.measurableSet)).symm
    _ ≤ ∫⁻ x, liminf (fun n => (f n ⁻¹' U).indicator (1 : X → ENNReal) x) atTop ∂μ := by
        refine lintegral_mono fun x => ?_
        by_cases hx : g x ∈ U
        · have hev : ∀ᶠ n in atTop, f n x ∈ U := (hlim x).eventually (hU.mem_nhds hx)
          have : (g ⁻¹' U).indicator (1 : X → ENNReal) x = 1 := by simp [hx]
          rw [this]
          refine le_liminf_of_le (by isBoundedDefault) ?_
          filter_upwards [hev] with n hn
          simp [hn]
        · have : (g ⁻¹' U).indicator (1 : X → ENNReal) x = 0 := by simp [hx]
          rw [this]; exact zero_le
    _ ≤ liminf (fun n => ∫⁻ x, (f n ⁻¹' U).indicator (1 : X → ENNReal) x ∂μ) atTop :=
        lintegral_liminf_le hmeas
    _ = μ U := by
        have : ∀ n, ∫⁻ x, (f n ⁻¹' U).indicator (1 : X → ENNReal) x ∂μ = μ U := fun n => by
          rw [lintegral_indicator_one (hfm n hU.measurableSet)]
          exact hf n hU
        simp_rw [this]
        exact liminf_const _

lemma measurePreserving_of_open_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
    [(volume : Measure X).IsAddHaarMeasure] {f : X → X} (hf : Measurable f)
    (hopen : ∀ V : Set X, IsOpen V → volume (f ⁻¹' V) = volume V) :
    MeasurePreserving f (volume : Measure X) volume := by
  refine ⟨hf, ?_⟩
  refine Measure.ext_of_generateFrom_of_iUnion {U : Set X | IsOpen U}
    (fun n : ℕ => Metric.ball (0 : X) n)
    (BorelSpace.measurable_eq) isPiSystem_isOpen ?_ (fun n => Metric.isOpen_ball) ?_ ?_
  · refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    exact ⟨n, by simpa using hn⟩
  · intro n
    rw [Measure.map_apply hf Metric.isOpen_ball.measurableSet, hopen _ Metric.isOpen_ball]
    exact (Metric.isBounded_ball.measure_lt_top).ne
  · intro U hU
    rw [Measure.map_apply hf hU.measurableSet, hopen _ hU]

lemma rieszFlowTrue_continuousAt {α : ℝ} (hα : 1 < α) {N : ℕ} (hN : 2 ≤ N)
    {Z : Config N} (hZ : IsCollisionFree Z) (t : ℝ) :
    ContinuousAt (fun Z : Config N => rieszFlowTrue α N t Z) Z := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hEpos : 0 < rieszEnergy α N Z := rieszEnergy_pos hα hN hZ
  have hbpos : 0 < (2 * (N : ℝ) * (α - 1) * rieszEnergy α N Z) ^ (1 / (1 - α) : ℝ) := by
    apply Real.rpow_pos_of_pos; positivity
  obtain ⟨n, hn⟩ := rseq_lt_of_pos hbpos
  let W : Set (Config N) := {Z' | IsCollisionFree Z' ∧
    rseq n < (2 * (N : ℝ) * (α - 1) * rieszEnergy α N Z') ^ (1 / (1 - α) : ℝ)}
  have hZW : Z ∈ W := ⟨hZ, hn⟩
  have hWopen : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    rintro Z' ⟨hZ'cf, hZ'lt⟩
    have hcontE : ContinuousAt (fun Z : Config N => rieszEnergy α N Z) Z' :=
      continuousAt_rieszEnergy hZ'cf
    have hbase : ContinuousAt (fun Z : Config N =>
        2 * (N : ℝ) * (α - 1) * rieszEnergy α N Z) Z' :=
      continuousAt_const.mul hcontE
    have hbase_ne : 2 * (N : ℝ) * (α - 1) * rieszEnergy α N Z' ≠ 0 := by
      have hepos := rieszEnergy_pos hα hN hZ'cf
      positivity
    have hcontSep : ContinuousAt (fun Z : Config N =>
        (2 * (N : ℝ) * (α - 1) * rieszEnergy α N Z) ^ (1 / (1 - α) : ℝ)) Z' :=
      hbase.rpow_const (Or.inl hbase_ne)
    have h1 : ∀ᶠ Z'' in 𝓝 Z', rseq n <
        (2 * (N : ℝ) * (α - 1) * rieszEnergy α N Z'') ^ (1 / (1 - α) : ℝ) :=
      hcontSep.eventually (lt_mem_nhds hZ'lt)
    have h2 : ∀ᶠ Z'' in 𝓝 Z', IsCollisionFree Z'' :=
      (isOpen_isCollisionFree N).mem_nhds hZ'cf
    filter_upwards [h1, h2] with Z'' h1' h2'
    exact ⟨h2', h1'⟩
  have heq_on : (fun Z' => rieszFlowTrue α N t Z') =ᶠ[𝓝 Z]
      (fun Z' => regFlowExt α hα n N t Z') := by
    filter_upwards [hWopen.mem_nhds hZW] with Z' hZ'
    have htraj : IsRieszTrajectory α Z' (fun s => regFlowExt α hα n N s Z') :=
      ⟨regFlowExt_zero α hα n N Z',
       fun s => regFlowExt_isCollisionFree hα hN n hZ'.1 hZ'.2 s,
       fun s => regFlowExt_true_deriv hα hN n hZ'.1 hZ'.2 s⟩
    exact rieszFlowTrue_eq_of_trajectory hα hN htraj t
  have hcontΦ : ContinuousAt (fun Z' => regFlowExt α hα n N t Z') Z :=
    ((regFlowExt_continuous α hα n N).comp
      (continuous_const.prodMk continuous_id)).continuousAt
  exact hcontΦ.congr_of_eventuallyEq heq_on

lemma rieszFlowTrue_continuousOn {α : ℝ} (hα : 1 < α) {N : ℕ} (hN : 2 ≤ N) (t : ℝ) :
    ContinuousOn (fun Z : Config N => rieszFlowTrue α N t Z) {Z | IsCollisionFree Z} :=
  fun Z hZ => (rieszFlowTrue_continuousAt hα hN hZ t).continuousWithinAt

lemma rieszFlowTrue_neg_comp {α : ℝ} (hα : 1 < α) {N : ℕ} (hN : 2 ≤ N)
    {Z : Config N} (hZ : IsCollisionFree Z) (t : ℝ) :
    rieszFlowTrue α N (-t) (rieszFlowTrue α N t Z) = Z := by
  have h := rieszFlowTrue_add hα hN hZ (-t) t
  rw [neg_add_cancel, rieszFlowTrue_zero hα hN Z] at h
  exact h.symm

lemma rieszFlowTrue_measurePreserving {α : ℝ} (hα : 1 < α) {N : ℕ} (hN : 2 ≤ N) (t : ℝ) :
    MeasurePreserving (rieszFlowTrue α N t) (volume : Measure (Config N)) volume := by
  classical
  haveI : (volume : Measure (Config N)).IsAddHaarMeasure := config_volume_isAddHaarMeasure N
  have hmeas : Measurable (rieszFlowTrue α N t) := rieszFlowTrue_measurable hα hN t
  have hlimit : ∀ Z : Config N, Tendsto (fun n : ℕ => regApprox α hα N n t Z) atTop
      (𝓝 (rieszFlowTrue α N t Z)) :=
    fun Z => tendsto_regFlowExt_rieszFlowTrue hα hN t Z
  have hGopen : ∀ (s : ℝ) (n : ℕ) {U : Set (Config N)}, IsOpen U →
      volume (regApprox α hα N n s ⁻¹' U) = volume U := by
    intro s n U hU
    exact (G_measurePreserving hα n s).measure_preimage hU.measurableSet.nullMeasurableSet
  have hle_of : ∀ (s : ℝ) {V : Set (Config N)}, IsOpen V →
      volume ((rieszFlowTrue α N s) ⁻¹' V) ≤ volume V := by
    intro s V hV
    exact measure_preimage_le_of_tendsto_seq volume
      (fun n => regApprox α hα N n s)
      (rieszFlowTrue α N s)
      (fun n => by
        have h : Measurable (fun Z : Config N =>
            if IsCollisionFree Z then regFlowExt α hα n N s Z else Z) :=
          Measurable.ite (p := fun Z : Config N => IsCollisionFree Z)
            ((isOpen_isCollisionFree N).measurableSet)
            (regFlowExt_measurable α hα n N s) measurable_id
        convert h using 1
        funext Z
        change regApprox α hα N n s Z =
          (if IsCollisionFree Z then regFlowExt α hα n N s Z else Z)
        unfold regApprox
        rfl)
      (fun n => hGopen s n)
      (rieszFlowTrue_measurable hα hN s)
      (fun Z => tendsto_regFlowExt_rieszFlowTrue hα hN s Z) hV
  have hle : ∀ {V : Set (Config N)}, IsOpen V →
      volume ((rieszFlowTrue α N t) ⁻¹' V) ≤ volume V := fun hV => hle_of t hV
  have hopen : ∀ V : Set (Config N), IsOpen V →
      volume ((rieszFlowTrue α N t) ⁻¹' V) = volume V := by
    intro V hV
    refine le_antisymm (hle hV) ?_
    have hCopen : IsOpen {Z : Config N | IsCollisionFree Z} := isOpen_isCollisionFree N
    have hOopen : IsOpen ({Z : Config N | IsCollisionFree Z} ∩
        (rieszFlowTrue α N t) ⁻¹' V) :=
      (rieszFlowTrue_continuousOn hα hN t).isOpen_inter_preimage hCopen hV
    have hle_neg := hle_of (-t) hOopen
    have hVsub : V ⊆ (rieszFlowTrue α N (-t)) ⁻¹'
        ({Z : Config N | IsCollisionFree Z} ∩ (rieszFlowTrue α N t) ⁻¹' V) ∪ collisionSet N := by
      intro z hzV
      by_cases hzc : z ∈ collisionSet N
      · exact Or.inr hzc
      · left
        have hzcf : IsCollisionFree z := (isCollisionFree_iff_not_mem_collisionSet z).mpr hzc
        let y := rieszFlowTrue α N (-t) z
        have hycf : IsCollisionFree y := rieszFlowTrue_preserves hα hN hzcf (-t)
        have hsty : rieszFlowTrue α N t y = z := by
          have h := rieszFlowTrue_add hα hN hzcf t (-t)
          rw [add_neg_cancel, rieszFlowTrue_zero hα hN z] at h
          exact h.symm
        refine ⟨hycf, ?_⟩
        change rieszFlowTrue α N (-t) z ∈ (rieszFlowTrue α N t) ⁻¹' V
        rw [Set.mem_preimage, hsty]
        exact hzV
    have hVle : volume V ≤ volume ((rieszFlowTrue α N t) ⁻¹' V) := by
      have h1 : volume V ≤ volume ((rieszFlowTrue α N (-t)) ⁻¹'
          ({Z : Config N | IsCollisionFree Z} ∩ (rieszFlowTrue α N t) ⁻¹' V) ∪ collisionSet N) :=
        measure_mono hVsub
      have h2 : volume ((rieszFlowTrue α N (-t)) ⁻¹'
          ({Z : Config N | IsCollisionFree Z} ∩ (rieszFlowTrue α N t) ⁻¹' V) ∪ collisionSet N)
          ≤ volume ((rieszFlowTrue α N (-t)) ⁻¹'
            ({Z : Config N | IsCollisionFree Z} ∩ (rieszFlowTrue α N t) ⁻¹' V)) := by
        refine (measure_union_le _ _).trans ?_
        rw [volume_collisionSet_eq_zero N, add_zero]
      have h3 : volume ((rieszFlowTrue α N (-t)) ⁻¹'
            ({Z : Config N | IsCollisionFree Z} ∩ (rieszFlowTrue α N t) ⁻¹' V))
          ≤ volume ({Z : Config N | IsCollisionFree Z} ∩ (rieszFlowTrue α N t) ⁻¹' V) :=
        hle_of (-t) hOopen
      have h4 : volume ({Z : Config N | IsCollisionFree Z} ∩ (rieszFlowTrue α N t) ⁻¹' V)
          ≤ volume ((rieszFlowTrue α N t) ⁻¹' V) := measure_mono (fun Z hZ => hZ.2)
      exact h1.trans (h2.trans (h3.trans h4))
    exact hVle
  exact measurePreserving_of_open_eq hmeas hopen

/-! ## The free flow for `N ≤ 1` and the final theorem -/

/-- The free flow `(x, v) ↦ (x + t v, v)`. -/
noncomputable def freeFlow (N : ℕ) (t : ℝ) (Z : Config N) : Config N :=
  fun i => (configPosition Z i + t • configVelocity Z i, configVelocity Z i)

lemma freeFlow_zero (N : ℕ) (Z : Config N) : freeFlow N 0 Z = Z := by
  funext i
  apply Prod.ext
  · simp [freeFlow, configPosition]
    rfl
  · simp [freeFlow, configVelocity]
    rfl

lemma freeFlow_continuous (N : ℕ) (t : ℝ) : Continuous (freeFlow N t) := by
  refine continuous_pi fun i => ?_
  have h1 : Continuous (fun Z : Config N => configPosition Z i) :=
    continuous_fst.comp (continuous_apply i)
  have h2 : Continuous (fun Z : Config N => configVelocity Z i) :=
    continuous_snd.comp (continuous_apply i)
  have h3 : Continuous (fun Z : Config N => t • configVelocity Z i) :=
    (Continuous.const_smul h2 t)
  exact Continuous.prodMk (h1.add h3) h2

lemma freeFlow_measurable (N : ℕ) (t : ℝ) : Measurable (freeFlow N t) :=
  (freeFlow_continuous N t).measurable

lemma freeFlow_deriv {α : ℝ} {N : ℕ} (hN : N ≤ 1) (t : ℝ) (Z : Config N) :
    HasDerivAt (fun s : ℝ => freeFlow N s Z)
      (rieszParticleField α (freeFlow N t Z)) t := by
  rw [hasDerivAt_pi]
  intro i
  have h1 : HasDerivAt (fun s : ℝ => configPosition Z i + s • configVelocity Z i)
      (configVelocity Z i) t := by
    have h := ((hasDerivAt_id t).smul_const (configVelocity Z i)).const_add
      (configPosition Z i)
    simpa using h
  have h2 : HasDerivAt (fun _ : ℝ => configVelocity Z i) (0 : Pos) t :=
    hasDerivAt_const t (configVelocity Z i)
  have hpair := h1.prodMk h2
  have hfield : rieszParticleField α (freeFlow N t Z) i =
      (configVelocity Z i, (0 : Pos)) := by
    apply Prod.ext
    · rfl
    · simp [rieszParticleField, rieszAcceleration_eq_zero_of_le_one hN]
  rw [hfield]
  exact hpair

lemma freeFlow_preserves_collisionFree {N : ℕ} (hN : N ≤ 1) (t : ℝ) (Z : Config N) :
    IsCollisionFree (freeFlow N t Z) := by
  rw [isCollisionFree_iff_not_mem_collisionSet, collisionSet_eq_empty_of_le_one (N := N) hN]
  simp

lemma freeFlow_add (N : ℕ) (s t : ℝ) (Z : Config N) :
    freeFlow N (s + t) Z = freeFlow N s (freeFlow N t Z) := by
  funext i
  apply Prod.ext
  · show configPosition Z i + (s + t) • configVelocity Z i =
      configPosition (freeFlow N t Z) i + s • configVelocity (freeFlow N t Z) i
    have hx : configPosition (freeFlow N t Z) i =
        configPosition Z i + t • configVelocity Z i := rfl
    have hv : configVelocity (freeFlow N t Z) i = configVelocity Z i := rfl
    rw [hx, hv, add_smul]
    abel
  · show configVelocity Z i = configVelocity (freeFlow N t Z) i
    rfl

lemma freeFlow_measurePreserving (N : ℕ) (t : ℝ) :
    MeasurePreserving (freeFlow N t) (volume : Measure (Config N)) volume := by
  haveI : (volume : Measure Pos).IsAddHaarMeasure := inferInstance
  haveI : (volume : Measure (Fin N → Pos)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin N => (volume : Measure Pos))
  set e := MeasurableEquiv.arrowProdEquivProdArrow Pos Pos (Fin N) with he
  have hmp : MeasurePreserving e (volume : Measure (Config N))
      (volume : Measure ((Fin N → Pos) × (Fin N → Pos))) :=
    measurePreserving_arrowProdEquivProdArrow Pos Pos (Fin N) (fun _ => volume) (fun _ => volume)
  have hshear : MeasurePreserving (CoulombCutoff.xShear (E := Fin N → Pos) t)
      (volume : Measure ((Fin N → Pos) × (Fin N → Pos))) volume :=
    CoulombCutoff.measurePreserving_xShear t
  have hfun : freeFlow N t = fun Z => e.symm (CoulombCutoff.xShear t (e Z)) := by
    funext Z i
    apply Prod.ext
    · rfl
    · rfl
  rw [hfun]
  exact (hmp.symm e).comp (hshear.comp hmp)

theorem freeFlow_fields {α : ℝ} (N : ℕ) (hN : N ≤ 1) :
    (∀ Z, freeFlow N 0 Z = Z) ∧
    (∀ t, Measurable (freeFlow N t)) ∧
    (∀ (t : ℝ) (Z : Config N), IsCollisionFree Z →
      HasDerivAt (fun s : ℝ => freeFlow N s Z) (rieszParticleField α (freeFlow N t Z)) t) ∧
    (∀ (t : ℝ) (Z : Config N), IsCollisionFree Z → IsCollisionFree (freeFlow N t Z)) ∧
    (∀ (s t : ℝ) (Z : Config N), IsCollisionFree Z →
      freeFlow N (s + t) Z = freeFlow N s (freeFlow N t Z)) ∧
    (∀ t : ℝ, MeasurePreserving (freeFlow N t)
      ((volume : Measure (Config N)).restrict (collisionSet N)ᶜ)
      ((volume : Measure (Config N)).restrict (collisionSet N)ᶜ)) := by
  refine ⟨fun Z => freeFlow_zero N Z, fun t => freeFlow_measurable N t,
    fun t Z _ => freeFlow_deriv hN t Z,
    fun t Z _ => freeFlow_preserves_collisionFree hN t Z,
    fun s t Z _ => freeFlow_add N s t Z, fun t => ?_⟩
  rw [restrict_collisionSet_compl_eq_volume N]
  exact freeFlow_measurePreserving N t

theorem rieszFlowTrue_fields {α : ℝ} (hα : 1 < α) {N : ℕ} (hN : 2 ≤ N) :
    (∀ Z, rieszFlowTrue α N 0 Z = Z) ∧
    (∀ t, Measurable (rieszFlowTrue α N t)) ∧
    (∀ (t : ℝ) (Z : Config N), IsCollisionFree Z →
      HasDerivAt (fun s : ℝ => rieszFlowTrue α N s Z)
        (rieszParticleField α (rieszFlowTrue α N t Z)) t) ∧
    (∀ (t : ℝ) (Z : Config N), IsCollisionFree Z →
      IsCollisionFree (rieszFlowTrue α N t Z)) ∧
    (∀ (s t : ℝ) (Z : Config N), IsCollisionFree Z →
      rieszFlowTrue α N (s + t) Z = rieszFlowTrue α N s (rieszFlowTrue α N t Z)) ∧
    (∀ t : ℝ, MeasurePreserving (rieszFlowTrue α N t)
      ((volume : Measure (Config N)).restrict (collisionSet N)ᶜ)
      ((volume : Measure (Config N)).restrict (collisionSet N)ᶜ)) := by
  refine ⟨fun Z => rieszFlowTrue_zero hα hN Z, fun t => rieszFlowTrue_measurable hα hN t,
    fun t Z hZ => rieszFlowTrue_deriv hα hN hZ t,
    fun t Z hZ => rieszFlowTrue_preserves hα hN hZ t,
    fun s t Z hZ => rieszFlowTrue_add hα hN hZ s t, fun t => ?_⟩
  rw [restrict_collisionSet_compl_eq_volume N]
  exact rieszFlowTrue_measurePreserving hα hN t

/-- Data-level form of `exists_rieszParticleFlow`, importing only `Setting.Prelude` and
Part A infrastructure, so `Setting/ParticleFlow.lean` can import this module and assemble
`IsRieszParticleFlow`. -/
theorem exists_rieszData (α : ℝ) (hα : IsRieszExponent α) (N : ℕ) :
    ∃ S : ℝ → Config N → Config N,
      (∀ Z, S 0 Z = Z) ∧
      (∀ t, Measurable (S t)) ∧
      (∀ (t : ℝ) (Z : Config N), IsCollisionFree Z →
        HasDerivAt (fun s : ℝ => S s Z) (rieszParticleField α (S t Z)) t) ∧
      (∀ (t : ℝ) (Z : Config N), IsCollisionFree Z → IsCollisionFree (S t Z)) ∧
      (∀ (s t : ℝ) (Z : Config N), IsCollisionFree Z → S (s + t) Z = S s (S t Z)) ∧
      (∀ t : ℝ, MeasurePreserving (S t)
        ((volume : Measure (Config N)).restrict (collisionSet N)ᶜ)
        ((volume : Measure (Config N)).restrict (collisionSet N)ᶜ)) := by
  by_cases hN : N ≤ 1
  · exact ⟨freeFlow N, freeFlow_fields N hN⟩
  · have hN2 : 2 ≤ N := by omega
    exact ⟨rieszFlowTrue α N, rieszFlowTrue_fields hα.1 hN2⟩

end RieszChaos.ProofsB
