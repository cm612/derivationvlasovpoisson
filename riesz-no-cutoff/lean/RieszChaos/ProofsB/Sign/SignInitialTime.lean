module

public import RieszChaos.ProofsB.Sign.SignPotential
public import RieszChaos.ProofsB.DensityBounds
public import RieszChaos.Proofs.RegKernelVelocity
public import RieszChaos.Proofs.BeMomentsPair
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# The initial-time (`u = 0`) single-block estimate

`predictedPath ... 0 Z = Z k` for every `n`, so at offset `0` the block
integrand depends only on the two initial marks.  This module starts the
proof of the `r = 1`, `u = 0` case by reducing it to an integration by parts
against the potential `predictionPotential`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology BigOperators InnerProductSpace

namespace RieszChaos

/-- The single-block integrand at offset `0` (initial marks `z,z'`). -/
noncomputable def initialPairL (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ)
    (f : ℝ → Phase → ℝ) (s : ℝ) (z z' : Phase) : ℝ :=
  ⟪velocityScore f s z - velocityScore f s z',
      predictionForce α χ row N (position z - position z')⟫_ℝ *
    (1 - χ (‖velocity z - velocity z'‖ / signW row N))

lemma measurable_initialPairL {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) :
    Measurable (fun p : Phase × Phase => initialPairL α χ row N f s p.1 p.2) := by
  have hscore : Measurable (fun z : Phase => velocityScore f s z) :=
    measurable_velocityScore_of_strongProfile hf hs
  have hforce : Measurable (fun Y : Pos => predictionForce α χ row N Y) :=
    measurable_predictionForce hχ row N hN
  unfold initialPairL
  have hψ1 : Measurable (fun p : Phase × Phase => velocityScore f s p.1) :=
    hscore.comp measurable_fst
  have hψ2 : Measurable (fun p : Phase × Phase => velocityScore f s p.2) :=
    hscore.comp measurable_snd
  have hdiff : Measurable (fun p : Phase × Phase =>
      (velocityScore f s p.1 : Pos) - velocityScore f s p.2) := hψ1.sub hψ2
  have hp1 : Measurable (fun p : Phase × Phase => position p.1) :=
    measurable_fst.comp measurable_fst
  have hp2 : Measurable (fun p : Phase × Phase => position p.2) :=
    measurable_fst.comp measurable_snd
  have hpos : Measurable (fun p : Phase × Phase =>
      (position p.1 : Pos) - position p.2) := hp1.sub hp2
  have hF : Measurable (fun p : Phase × Phase =>
      predictionForce α χ row N (position p.1 - position p.2)) := hforce.comp hpos
  have hinner : Measurable (fun p : Phase × Phase =>
      ⟪velocityScore f s p.1 - velocityScore f s p.2,
        predictionForce α χ row N (position p.1 - position p.2)⟫_ℝ) :=
    Measurable.inner hdiff hF
  have hv1 : Measurable (fun p : Phase × Phase => velocity p.1) :=
    measurable_snd.comp measurable_fst
  have hv2 : Measurable (fun p : Phase × Phase => velocity p.2) :=
    measurable_snd.comp measurable_snd
  have hvel : Measurable (fun p : Phase × Phase =>
      (velocity p.1 : Pos) - velocity p.2) := hv1.sub hv2
  have hvelnorm : Measurable (fun p : Phase × Phase =>
      ‖velocity p.1 - velocity p.2‖) :=
    (measurable_norm (α := Pos)).comp hvel
  have hw : 0 < signW row N := signW_pos row hN
  have hcutχ : Measurable (fun p : Phase × Phase =>
      χ (‖velocity p.1 - velocity p.2‖ / signW row N)) := by
    have heq : (fun p : Phase × Phase =>
        χ (‖velocity p.1 - velocity p.2‖ / signW row N)) =
        fun p : Phase × Phase =>
          smoothExtend χ (‖velocity p.1 - velocity p.2‖ / signW row N) := by
      funext p
      exact (smoothExtend_eq_chi_of_nonneg hχ
        (div_nonneg (norm_nonneg _) hw.le)).symm
    rw [heq]
    exact (contDiff_smoothExtend hχ).continuous.measurable.comp
      (hvelnorm.div_const (signW row N))
  exact hinner.mul (measurable_const.sub hcutχ)

/-- At zero offset the explicit predicted path returns the initial mark. -/
lemma predictionL_zero_eq_initialPairL {α T : ℝ} {f : ℝ → Phase → ℝ}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (row : ScalesRow) {χ : ℝ → ℝ} (n : ℕ) {N : ℕ} (i j : Fin N) (Z : Config N) :
    predictionL row χ flow n s i j 0 Z =
      initialPairL α χ row N f s (Z i) (Z j) := by
  dsimp only [predictionL, initialPairL]
  rw [predictedPath_zero flow.characteristic hs χ row n N i j i Z,
    predictedPath_zero flow.characteristic hs χ row n N i j j Z]
  simp only [add_zero]

lemma signBlock_value_pair_zero {α T : ℝ} {f : ℝ → Phase → ℝ}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (row : ScalesRow) {χ : ℝ → ℝ} (n : ℕ) {N : ℕ} (i j : Fin N) (hij : i ≠ j)
    (Z : Config N) :
    SignBlock.value row χ flow n (SignBlock.pair i j hij) s 0 Z =
      initialPairL α χ row N f s (Z i) (Z j) := by
  simpa [SignBlock.value] using predictionL_zero_eq_initialPairL (flow := flow) hs row (χ := χ) n i j Z


/-- The phase-space direction corresponding to the `k`-th spatial coordinate. -/
noncomputable def phaseDirection (k : Fin 3) : Phase := (sureBasis k, (0 : Pos))

/-- The `k`-th scalar component of the initial-time vector field. -/
noncomputable def initialScalarField (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ)
    (f : ℝ → Phase → ℝ) (s : ℝ) (zi : Phase) (k : Fin 3) (z' : Phase) : ℝ :=
  f s zi * f s z' *
    (1 - χ (‖velocity zi - velocity z'‖ / signW row N)) *
    ((velocityScore f s zi : Fin 3 → ℝ) k - (velocityScore f s z' : Fin 3 → ℝ) k)

lemma differentiableAt_f_of_strongProfile {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T) (z : Phase) :
    DifferentiableAt ℝ (f s) z := by
  have hC2 : ContDiff ℝ 2 (f s) := (hf.toBaseProfile.toC2).contDiff_two s hs
  exact (hC2.differentiable (by norm_num)) z

lemma differentiableAt_velocityScore_of_strongProfile {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T) (z : Phase) :
    DifferentiableAt ℝ (fun z' : Phase => velocityScore f s z') z :=
  (RieszChaos.Proofs.rk_velocityScore_hasFDerivAt
    ((hf.toBaseProfile.toC2).contDiff_two s hs)
    (fun w => (hf.toBaseProfile.toC2).positive s hs w) z).differentiableAt

lemma differentiableAt_velocityScore_coord_of_strongProfile {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (k : Fin 3) (z : Phase) :
    DifferentiableAt ℝ (fun z' : Phase =>
      (velocityScore f s z' : Fin 3 → ℝ) k) z := by
  have hVS := differentiableAt_velocityScore_of_strongProfile hf hs z
  have hproj : DifferentiableAt ℝ (EuclideanSpace.proj (𝕜 := ℝ) k)
      (velocityScore f s z) :=
    (ContinuousLinearMap.differentiable (EuclideanSpace.proj (𝕜 := ℝ) k)).differentiableAt
  simpa [Function.comp_def] using hproj.comp z hVS

lemma norm_fderiv_velocityScore_le_of_strongProfile {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase,
      ‖fderiv ℝ (fun z' : Phase => velocityScore f s z') z‖ ≤ C := by
  obtain ⟨L, hL0, hL⟩ := hf.toBaseProfile.score_boundedLipschitz.lipschitz
  have hLfixed : ∀ z z' : Phase,
      ‖velocityScore f s z - velocityScore f s z'‖ ≤ L * phaseDist z z' :=
    fun z z' => hL s hs z z'
  refine ⟨2 * L, by positivity, fun z => ?_⟩
  exact RieszChaos.Proofs.rk_velocityScore_fderiv_bound hLfixed hL0 z

/-- Differentiability in the velocity of the smooth cutoff applied to a relative
velocity. -/
lemma differentiableAt_smoothCutoff_comp_norm {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {w : ℝ} (hw : 0 < w) (a v : Pos) :
    DifferentiableAt ℝ (fun v' : Pos => smoothExtend χ (‖a - v'‖ / w)) v := by
  by_cases hzero : a - v = 0
  · have hcont : Continuous (fun v' : Pos => ‖a - v'‖ / w) :=
      (continuous_norm.comp (continuous_const.sub continuous_id)).div_const w
    have hval : ‖a - v‖ / w = 0 := by simp [hzero]
    have hlim : Tendsto (fun v' : Pos => ‖a - v'‖ / w) (𝓝 v) (𝓝 (0 : ℝ)) := by
      have h := (hcont.continuousAt (x := v)).tendsto
      simpa [hval] using h
    have hev : ∀ᶠ v' : Pos in 𝓝 v, ‖a - v'‖ / w < 1 :=
      hlim.eventually (Iio_mem_nhds zero_lt_one)
    have hEq : (fun v' : Pos => smoothExtend χ (‖a - v'‖ / w)) =ᶠ[𝓝 v] (fun _ => (1 : ℝ)) := by
      filter_upwards [hev] with v' hv'
      exact smoothExtend_eq_one hχ hv'
    exact (differentiableAt_const (1 : ℝ)).congr_of_eventuallyEq hEq
  · have hnorm : DifferentiableAt ℝ (fun z : Pos => ‖z‖) (a - v) :=
      (hasFDerivAt_norm_of_ne_zero hzero).differentiableAt
    have hlin : DifferentiableAt ℝ (fun v' : Pos => a - v') v :=
      (differentiableAt_const a).sub differentiableAt_id
    have hratio : DifferentiableAt ℝ (fun v' : Pos => ‖a - v'‖ / w) v := by
      have h1 : DifferentiableAt ℝ (fun v' : Pos => ‖a - v'‖) v := by
        simpa [Function.comp_def] using hnorm.comp v hlin
      simpa [div_eq_mul_inv, mul_comm] using h1.const_mul (w⁻¹)
    have hsm : DifferentiableAt ℝ (smoothExtend χ) (‖a - v‖ / w) :=
      ((contDiff_smoothExtend hχ).differentiable (by simp)) _
    simpa [Function.comp_def] using hsm.comp v hratio

lemma differentiableAt_phaseCutoff {α T : ℝ} {f : ℝ → Phase → ℝ}
    (_hf : StrongProfile α T f) {s : ℝ} (_hs : s ∈ profileTimeInterval T)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    (zi : Phase) (z' : Phase) :
    DifferentiableAt ℝ (fun z : Phase =>
      1 - χ (‖velocity zi - velocity z‖ / signW row N)) z' := by
  have hw : 0 < signW row N := signW_pos row hN
  have hcutVel : DifferentiableAt ℝ (fun v : Pos =>
      smoothExtend χ (‖velocity zi - v‖ / signW row N)) (velocity z') :=
    differentiableAt_smoothCutoff_comp_norm hχ hw (velocity zi) (velocity z')
  have hlin : DifferentiableAt ℝ (fun z : Phase => velocity z) z' :=
    (hasFDerivAt_snd (E := Pos) (F := Pos) (p := z')).differentiableAt
  have hcomp : DifferentiableAt ℝ (fun z : Phase =>
      smoothExtend χ (‖velocity zi - velocity z‖ / signW row N)) z' := by
    have h := hcutVel.comp z' hlin
    simpa [Function.comp_def] using h
  have heq : (fun z : Phase =>
      1 - χ (‖velocity zi - velocity z‖ / signW row N)) =
      fun z : Phase =>
        1 - smoothExtend χ (‖velocity zi - velocity z‖ / signW row N) := by
    funext z
    rw [smoothExtend_eq_chi_of_nonneg hχ
      (div_nonneg (norm_nonneg (velocity zi - velocity z)) hw.le)]
  rw [heq]
  exact (differentiableAt_const (1 : ℝ)).sub hcomp

lemma differentiableAt_initialScalarField {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    (zi : Phase) (k : Fin 3) (z' : Phase) :
    DifferentiableAt ℝ (fun z : Phase =>
      initialScalarField α χ row N f s zi k z) z' := by
  have hA : DifferentiableAt ℝ (fun _ : Phase => f s zi) z' := differentiableAt_const _
  have hB : DifferentiableAt ℝ (fun z : Phase => f s z) z' :=
    differentiableAt_f_of_strongProfile hf hs z'
  have hAB : DifferentiableAt ℝ (fun z : Phase => f s zi * f s z) z' := hA.mul hB
  have hcut := differentiableAt_phaseCutoff hf hs hχ row hN zi z'
  have hD : DifferentiableAt ℝ (fun z : Phase =>
      (velocityScore f s zi : Fin 3 → ℝ) k -
        (velocityScore f s z : Fin 3 → ℝ) k) z' :=
    (differentiableAt_const _).sub
      (differentiableAt_velocityScore_coord_of_strongProfile hf hs k z')
  have hprod := (hAB.mul hcut).mul hD
  have hfun : (fun z : Phase => initialScalarField α χ row N f s zi k z) =
      ((fun z : Phase => f s zi * f s z) * (fun z : Phase => 1 - χ (‖velocity zi - velocity z‖ / signW row N)) *
        (fun z : Phase => (velocityScore f s zi : Fin 3 → ℝ) k -
          (velocityScore f s z : Fin 3 → ℝ) k)) := by
    funext z
    rfl
  rw [hfun]
  exact hprod

lemma fderiv_phaseCutoff_phaseDirection {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    (zi : Phase) (k : Fin 3) (z' : Phase) :
    fderiv ℝ (fun z : Phase =>
      1 - χ (‖velocity zi - velocity z‖ / signW row N)) z' (phaseDirection k) = 0 := by
  have hw : 0 < signW row N := signW_pos row hN
  have hcutVel : DifferentiableAt ℝ (fun v : Pos => smoothExtend χ (‖velocity zi - v‖ / signW row N))
      (velocity z') :=
    differentiableAt_smoothCutoff_comp_norm hχ hw (velocity zi) (velocity z')
  have hlin : DifferentiableAt ℝ (fun z : Phase => velocity z) z' :=
    (hasFDerivAt_snd (E := Pos) (F := Pos) (p := z')).differentiableAt
  have hcomp : DifferentiableAt ℝ (fun z : Phase =>
      smoothExtend χ (‖velocity zi - velocity z‖ / signW row N)) z' := by
    have h := hcutVel.comp z' hlin
    simpa [Function.comp_def] using h
  have heq : (fun z : Phase =>
      1 - χ (‖velocity zi - velocity z‖ / signW row N)) =
      fun z : Phase =>
        1 - smoothExtend χ (‖velocity zi - velocity z‖ / signW row N) := by
    funext z
    rw [smoothExtend_eq_chi_of_nonneg hχ
      (div_nonneg (norm_nonneg (velocity zi - velocity z)) hw.le)]
  rw [heq]
  have hderiv : fderiv ℝ (fun z : Phase =>
      1 - smoothExtend χ (‖velocity zi - velocity z‖ / signW row N)) z' =
      -(fderiv ℝ (fun z : Phase =>
        smoothExtend χ (‖velocity zi - velocity z‖ / signW row N)) z') := by
    have hfun_sub : (fun z : Phase =>
        1 - smoothExtend χ (‖velocity zi - velocity z‖ / signW row N)) =
        (fun _ : Phase => (1 : ℝ)) -
          (fun z : Phase => smoothExtend χ (‖velocity zi - velocity z‖ / signW row N)) := by
      funext z
      rfl
    rw [hfun_sub]
    have h := ((hasFDerivAt_const (1 : ℝ) z').sub hcomp.hasFDerivAt).fderiv
    simpa using h
  rw [hderiv]
  have hcomp_fderiv : fderiv ℝ (fun z : Phase =>
      smoothExtend χ (‖velocity zi - velocity z‖ / signW row N)) z' =
      (fderiv ℝ (fun v : Pos => smoothExtend χ (‖velocity zi - v‖ / signW row N))
        (velocity z')).comp (ContinuousLinearMap.snd ℝ Pos Pos) :=
    (hcutVel.hasFDerivAt.comp z' (hasFDerivAt_snd (E := Pos) (F := Pos) (p := z'))).fderiv
  rw [hcomp_fderiv]
  simp [phaseDirection]


lemma differentiableAt_mul_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c d : E → ℝ} {x : E} (hc : DifferentiableAt ℝ c x) (hd : DifferentiableAt ℝ d x) :
    DifferentiableAt ℝ (fun y => c y * d y) x := by
  have h := hc.mul hd
  convert h using 1

lemma norm_fderiv_mul_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c d : E → ℝ} {x : E} (hc : DifferentiableAt ℝ c x) (hd : DifferentiableAt ℝ d x) (v : E) :
    ‖fderiv ℝ (fun y => c y * d y) x v‖ ≤
      |c x| * ‖fderiv ℝ d x v‖ + |d x| * ‖fderiv ℝ c x v‖ := by
  have h := (hc.hasFDerivAt.mul hd.hasFDerivAt)
  have hfun : (fun y => c y * d y) = c * d := by funext y; rfl
  rw [hfun, h.fderiv]
  change ‖c x * fderiv ℝ d x v + d x * fderiv ℝ c x v‖ ≤ _
  calc ‖c x * fderiv ℝ d x v + d x * fderiv ℝ c x v‖
      ≤ ‖c x * fderiv ℝ d x v‖ + ‖d x * fderiv ℝ c x v‖ := norm_add_le _ _
    _ = |c x| * ‖fderiv ℝ d x v‖ + |d x| * ‖fderiv ℝ c x v‖ := by
        simp [Real.norm_eq_abs]

lemma norm_phaseDirection (k : Fin 3) : ‖phaseDirection k‖ = 1 := by
  unfold phaseDirection sureBasis
  rw [Prod.norm_def]
  simp [PiLp.norm_single]

lemma abs_apply_le_norm (v : Pos) (k : Fin 3) : |(v : Fin 3 → ℝ) k| ≤ ‖v‖ := by
  have h := PiLp.norm_apply_le v k
  simpa [Real.norm_eq_abs] using h

lemma norm_fderiv_velocityScore_coord_le {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {C : ℝ} (hC : ∀ z : Phase,
      ‖fderiv ℝ (fun z' : Phase => velocityScore f s z') z‖ ≤ C)
    (k : Fin 3) (z : Phase) :
    ‖fderiv ℝ (fun z' : Phase => (velocityScore f s z' : Fin 3 → ℝ) k) z‖ ≤ C := by
  have hVS := differentiableAt_velocityScore_of_strongProfile hf hs z
  let proj : Pos →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) k
  have hcomp := (ContinuousLinearMap.hasFDerivAt proj).comp z hVS.hasFDerivAt
  have hfun : (fun z' : Phase => (velocityScore f s z' : Fin 3 → ℝ) k) =
      proj ∘ (fun z' : Phase => velocityScore f s z') := by
    funext z'
    rfl
  have hderiv : fderiv ℝ (fun z' : Phase =>
      (velocityScore f s z' : Fin 3 → ℝ) k) z = proj.comp (fderiv ℝ (fun z' => velocityScore f s z') z) := by
    rw [hfun]
    exact hcomp.fderiv
  rw [hderiv]
  have hproj_norm : ‖proj‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
    intro v
    rw [one_mul]
    simpa [proj, Real.norm_eq_abs] using abs_apply_le_norm v k
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (by
      have hle : ‖proj‖ * ‖fderiv ℝ (fun z' : Phase => velocityScore f s z') z‖ ≤ 1 * C :=
        mul_le_mul hproj_norm (hC z) (norm_nonneg _) zero_le_one
      simpa using hle)

lemma norm_fderiv_initialScalarField_phaseDirection_le {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    (zi : Phase) (k : Fin 3) (z' : Phase)
    {Cψ Cψ' : ℝ}
    (hψ : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Cψ)
    (hψ' : ∀ z : Phase,
      ‖fderiv ℝ (fun z' : Phase => (velocityScore f s z' : Fin 3 → ℝ) k) z‖ ≤ Cψ') :
    ‖fderiv ℝ (fun z : Phase => initialScalarField α χ row N f s zi k z) z'
        (phaseDirection k)‖ ≤
      |f s zi| * (Cψ' * |f s z'| + 2 * Cψ * ‖fderiv ℝ (f s) z'‖) := by
  let v : Phase := phaseDirection k
  let A : Phase → ℝ := fun _ => f s zi
  let B : Phase → ℝ := fun z => f s z
  let C : Phase → ℝ := fun z => 1 - χ (‖velocity zi - velocity z‖ / signW row N)
  let D : Phase → ℝ := fun z => (velocityScore f s zi : Fin 3 → ℝ) k -
    (velocityScore f s z : Fin 3 → ℝ) k
  have hA : DifferentiableAt ℝ A z' := differentiableAt_const _
  have hB : DifferentiableAt ℝ B z' := differentiableAt_f_of_strongProfile hf hs z'
  have hC : DifferentiableAt ℝ C z' := differentiableAt_phaseCutoff hf hs hχ row hN zi z'
  have hD : DifferentiableAt ℝ D z' :=
    (differentiableAt_const _).sub
      (differentiableAt_velocityScore_coord_of_strongProfile hf hs k z')
  have hAB : DifferentiableAt ℝ (fun z => A z * B z) z' := differentiableAt_mul_fun hA hB
  have hABC : DifferentiableAt ℝ (fun z => A z * B z * C z) z' :=
    differentiableAt_mul_fun hAB hC
  have hS : DifferentiableAt ℝ (fun z => A z * B z * C z * D z) z' :=
    differentiableAt_mul_fun hABC hD
  show ‖fderiv ℝ (fun z : Phase => A z * B z * C z * D z) z' v‖ ≤ _
  have hCderiv : fderiv ℝ C z' v = 0 :=
    fderiv_phaseCutoff_phaseDirection hf hs hχ row hN zi k z'
  have hC1 : |C z'| ≤ 1 := by
    have hw : 0 < signW row N := signW_pos row hN
    have hb := smoothCutoff_nonneg_le_one hχ
      (div_nonneg (norm_nonneg (velocity zi - velocity z')) hw.le)
    exact abs_le.mpr ⟨by linarith [hb.1, hb.2], by linarith [hb.1, hb.2]⟩
  have hBderiv : ‖fderiv ℝ B z' v‖ ≤ ‖fderiv ℝ (f s) z'‖ := by
    calc ‖fderiv ℝ B z' v‖ ≤ ‖fderiv ℝ B z'‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ B z'‖ := by rw [norm_phaseDirection k, mul_one]
  have hAB_bound : ‖fderiv ℝ (fun z : Phase => A z * B z) z' v‖ ≤
      |f s zi| * ‖fderiv ℝ (f s) z'‖ := by
    have h := norm_fderiv_mul_apply_le (c := A) (d := B) hA hB v
    have hconst : fderiv ℝ A z' v = 0 := by simp [A]
    rw [hconst, norm_zero, mul_zero, add_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left hBderiv (abs_nonneg _))
  have hABC_bound : ‖fderiv ℝ (fun z : Phase => A z * B z * C z) z' v‖ ≤
      |f s zi| * ‖fderiv ℝ (f s) z'‖ := by
    have h := norm_fderiv_mul_apply_le (c := fun z : Phase => A z * B z) (d := C) hAB hC v
    rw [hCderiv, norm_zero, mul_zero, zero_add] at h
    exact h.trans (by
      calc |C z'| * ‖fderiv ℝ (fun z : Phase => A z * B z) z' v‖
          ≤ 1 * (|f s zi| * ‖fderiv ℝ (f s) z'‖) :=
            mul_le_mul hC1 hAB_bound (norm_nonneg _) zero_le_one
        _ = |f s zi| * ‖fderiv ℝ (f s) z'‖ := one_mul _)
  have hD_bound : ‖fderiv ℝ D z' v‖ ≤ Cψ' := by
    have hdiff : fderiv ℝ D z' v =
        -(fderiv ℝ (fun z : Phase => (velocityScore f s z : Fin 3 → ℝ) k) z' v) := by
      have hfun2 : D = (fun _ : Phase => (velocityScore f s zi : Fin 3 → ℝ) k) -
          (fun z : Phase => (velocityScore f s z : Fin 3 → ℝ) k) := by
        funext z; rfl
      have hh := (hasFDerivAt_const ((velocityScore f s zi : Fin 3 → ℝ) k) z').sub
        (differentiableAt_velocityScore_coord_of_strongProfile hf hs k z').hasFDerivAt
      have hfderiv := hh.fderiv
      rw [hfun2, hfderiv]
      simp
    rw [hdiff, norm_neg]
    calc ‖fderiv ℝ (fun z : Phase => (velocityScore f s z : Fin 3 → ℝ) k) z' v‖
        ≤ ‖fderiv ℝ (fun z : Phase => (velocityScore f s z : Fin 3 → ℝ) k) z'‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (fun z : Phase => (velocityScore f s z : Fin 3 → ℝ) k) z'‖ := by
            rw [norm_phaseDirection k, mul_one]
      _ ≤ Cψ' := hψ' z'
  have hABCval : |A z' * B z' * C z'| ≤ |f s zi| * |f s z'| := by
    change |f s zi * f s z' * (1 - χ (‖velocity zi - velocity z'‖ / signW row N))| ≤ _
    rw [abs_mul, abs_mul]
    have h : |f s zi| * |f s z'| * |C z'| ≤ |f s zi| * |f s z'| * 1 :=
      mul_le_mul_of_nonneg_left hC1 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    simpa [C] using h
  have hDval : |D z'| ≤ 2 * Cψ := by
    change |(velocityScore f s zi : Fin 3 → ℝ) k - (velocityScore f s z' : Fin 3 → ℝ) k| ≤ _
    calc |(velocityScore f s zi : Fin 3 → ℝ) k - (velocityScore f s z' : Fin 3 → ℝ) k|
        ≤ |(velocityScore f s zi : Fin 3 → ℝ) k| + |(velocityScore f s z' : Fin 3 → ℝ) k| :=
            abs_sub _ _
      _ ≤ ‖velocityScore f s zi‖ + ‖velocityScore f s z'‖ := by
            gcongr
            · exact abs_apply_le_norm (velocityScore f s zi) k
            · exact abs_apply_le_norm (velocityScore f s z') k
      _ ≤ Cψ + Cψ := add_le_add (hψ zi) (hψ z')
      _ = 2 * Cψ := by ring
  have hSbound := norm_fderiv_mul_apply_le
    (c := fun z : Phase => A z * B z * C z) (d := D) hABC hD v
  have hCψ0 : 0 ≤ Cψ := le_trans (norm_nonneg _) (hψ zi)
  have hCψ'0 : 0 ≤ Cψ' := le_trans (norm_nonneg _) (hψ' zi)
  have hterm1 : |A z' * B z' * C z'| * ‖fderiv ℝ D z' v‖ ≤
      |f s zi| * (Cψ' * |f s z'|) := by
    calc |A z' * B z' * C z'| * ‖fderiv ℝ D z' v‖
        ≤ (|f s zi| * |f s z'|) * Cψ' :=
          mul_le_mul hABCval hD_bound (norm_nonneg _)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = |f s zi| * (Cψ' * |f s z'|) := by ring
  have hterm2 : |D z'| * ‖fderiv ℝ (fun z : Phase => A z * B z * C z) z' v‖ ≤
      |f s zi| * (2 * Cψ * ‖fderiv ℝ (f s) z'‖) := by
    have h1 : |D z'| ≤ 2 * Cψ := hDval
    have h2 : ‖fderiv ℝ (fun z : Phase => A z * B z * C z) z' v‖ ≤
        |f s zi| * ‖fderiv ℝ (f s) z'‖ := hABC_bound
    have := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    nlinarith [abs_nonneg (f s zi), abs_nonneg (f s z'), hCψ0, norm_nonneg (fderiv ℝ (f s) z')]
  calc ‖fderiv ℝ (fun z : Phase => A z * B z * C z * D z) z' v‖
      ≤ |A z' * B z' * C z'| * ‖fderiv ℝ D z' v‖ +
          |D z'| * ‖fderiv ℝ (fun z : Phase => A z * B z * C z) z' v‖ := hSbound
    _ ≤ |f s zi| * (Cψ' * |f s z'|) + |f s zi| * (2 * Cψ * ‖fderiv ℝ (f s) z'‖) :=
        add_le_add hterm1 hterm2
    _ = |f s zi| * (Cψ' * |f s z'| + 2 * Cψ * ‖fderiv ℝ (f s) z'‖) := by ring

end RieszChaos
