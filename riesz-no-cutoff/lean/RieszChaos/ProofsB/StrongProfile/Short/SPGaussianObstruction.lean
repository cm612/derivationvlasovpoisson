module

public import RieszChaos.ProofsB.StrongProfile.Short.SPDatumDecay
public import RieszChaos.ProofsB.StrongProfile.SFFieldMap
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Obstruction to the Gaussian datum for `StrongProfile`

The short-time solution `spTransDens E` has `f 0 = spDatum`, the Gaussian
datum `π^{-3} exp(-|x|²-|v|²)`.  Its velocity score is `-2v`, which is
unbounded at infinity, and `log spDatum = const - |z|²` has unbounded first
derivative.  Consequently the two remaining profile properties
`UniformBoundedLipschitzScore` and `UniformLogDerivativeBounds` fail at
`t = 0` for this witness, independently of any smoothness of `E`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace ContDiff

namespace RieszChaos.I1

open RieszChaos

lemma hasFDerivAt_phaseNormSq (z : Phase) :
    HasFDerivAt phaseNormSq (spDQ z) z := by
  have h1 : HasFDerivAt (fun w : Phase => ‖w.1‖ ^ 2)
      ((2 : ℕ) • ((innerSL ℝ z.1).comp (ContinuousLinearMap.fst ℝ Pos Pos))) z :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := Pos) (F := Pos) (p := z)).norm_sq
  have h2 : HasFDerivAt (fun w : Phase => ‖w.2‖ ^ 2)
      ((2 : ℕ) • ((innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ Pos Pos))) z :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := Pos) (F := Pos) (p := z)).norm_sq
  change HasFDerivAt (fun w : Phase => ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) (spDQ z) z
  change HasFDerivAt (fun w : Phase => ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)
    ((2 : ℕ) • ((innerSL ℝ z.1).comp (ContinuousLinearMap.fst ℝ Pos Pos)) +
      (2 : ℕ) • ((innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ Pos Pos))) z
  exact h1.add h2

lemma log_spDatum_eq (z : Phase) :
    Real.log (spDatum z) =
      Real.log ((Real.pi ^ (3 : ℝ))⁻¹) - phaseNormSq z := by
  have hc : ((Real.pi ^ (3 : ℝ))⁻¹) ≠ 0 := by positivity
  unfold spDatum spRaw phaseNormSq
  rw [Real.log_mul hc (Real.exp_pos _).ne', Real.log_exp]
  ring

lemma hasFDerivAt_log_spDatum (z : Phase) :
    HasFDerivAt (fun z : Phase => Real.log (spDatum z)) (-spDQ z) z := by
  have hfun : (fun z : Phase => Real.log (spDatum z)) =
      fun z : Phase => Real.log ((Real.pi ^ (3 : ℝ))⁻¹) - phaseNormSq z := by
    funext z
    exact log_spDatum_eq z
  rw [hfun]
  have h := (hasFDerivAt_phaseNormSq z).const_sub (Real.log ((Real.pi ^ (3 : ℝ))⁻¹))
  simpa using h

lemma hasGradientAt_log_spDatum_vel (x v : Pos) :
    HasGradientAt (fun w : Pos => Real.log (spDatum (x, w))) ((-2 : ℝ) • v) v := by
  have hlog := hasFDerivAt_log_spDatum (x, v)
  have hslice : HasFDerivAt (fun w : Pos => (x, w))
      (ContinuousLinearMap.inr ℝ Pos Pos) v :=
    hasFDerivAt_prodMk_right x v
  have hcomp := hlog.comp v hslice
  have hcomp' : HasFDerivAt (fun w : Pos => Real.log (spDatum (x, w)))
      ((-spDQ (x, v)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) v := by
    simpa [Function.comp_def] using hcomp
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hcomp' using 1
  ext w
  simp [spDQ, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply,
    ContinuousLinearMap.comp_apply]

lemma velocityScore_spDatum (x v : Pos) :
    velocityScore (fun _ : ℝ => spDatum) 0 (x, v) = (-2 : ℝ) • v := by
  have hpos : 0 < spDatum (x, v) := spDatum_pos (x, v)
  rw [velocityScore_of_pos _ 0 (x, v) hpos]
  exact (hasGradientAt_log_spDatum_vel x v).gradient

/-- A unit vector of `Pos`. -/
noncomputable def spUnitPos : Pos := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

lemma spUnitPos_norm : ‖spUnitPos‖ = 1 := by
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)
  have h := horth.1 (0 : Fin 3)
  simp [spUnitPos]

lemma not_uniformBoundedLipschitzScore_of_eq_spDatum {T : ℝ} {f : ℝ → Phase → ℝ}
    (h0 : (0 : ℝ) ∈ profileTimeInterval T) (hf0 : f 0 = spDatum) :
    ¬ UniformBoundedLipschitzScore T f := by
  intro h
  obtain ⟨C, hC0, hCb⟩ := h.bounded
  let r : ℝ := max C 0 + 1
  have hrpos : 0 < r := by positivity
  let z : Phase := ((0 : Pos), r • spUnitPos)
  have hb := hCb 0 h0 z
  have hvfun : velocityScore f 0 = velocityScore (fun _ : ℝ => spDatum) 0 := by
    funext z'
    simp [velocityScore, hf0]
  have hv : velocityScore f 0 z = (-2 : ℝ) • (r • spUnitPos) := by
    rw [hvfun]
    simpa [z] using velocityScore_spDatum 0 (r • spUnitPos)
  rw [hv] at hb
  have hnorm : ‖(-2 : ℝ) • (r • spUnitPos)‖ = 2 * r := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0), abs_of_pos hrpos, spUnitPos_norm]
    ring
  rw [hnorm] at hb
  have hCr : C < r := by
    have hCmax : C ≤ max C 0 := le_max_left _ _
    dsimp [r]
    linarith
  nlinarith

lemma not_uniformLogDerivativeBounds_of_eq_spDatum {T : ℝ} {f : ℝ → Phase → ℝ}
    (h0 : (0 : ℝ) ∈ profileTimeInterval T) (hf0 : f 0 = spDatum) :
    ¬ UniformLogDerivativeBounds T f := by
  intro h
  obtain ⟨C, hC0, hCb⟩ := h.bound 1 (by norm_num)
  let r : ℝ := max C 0 + 1
  have hrpos : 0 < r := by positivity
  let z : Phase := ((0 : Pos), r • spUnitPos)
  have hb := hCb 0 h0 z
  have hlogfun : (fun z' : Phase => Real.log (f 0 z')) =
      fun z' : Phase => Real.log (spDatum z') := by rw [hf0]
  rw [hlogfun] at hb
  rw [norm_iteratedFDeriv_one] at hb
  have hfd : fderiv ℝ (fun z' : Phase => Real.log (spDatum z')) z = -spDQ z := by
    exact (hasFDerivAt_log_spDatum z).fderiv
  rw [hfd, norm_neg] at hb
  -- lower bound on `‖spDQ z‖`
  let w : Phase := ((0 : Pos), spUnitPos)
  have hw_norm : ‖w‖ = 1 := by
    simp [w, Prod.norm_def, spUnitPos_norm]
  have happly : spDQ z w = 2 * r := by
    simp [z, w, spDQ, innerSL_apply_apply]
    rw [spUnitPos_norm]
    norm_num
  have hle := ContinuousLinearMap.le_opNorm (spDQ z) w
  rw [happly, hw_norm, mul_one, Real.norm_eq_abs] at hle
  have hCr : C < r := by
    have hCmax : C ≤ max C 0 := le_max_left _ _
    dsimp [r]
    linarith
  have h2 : 2 * r ≤ C := by
    calc 2 * r = |2 * r| := by rw [abs_of_pos (by positivity)]
      _ ≤ ‖spDQ z‖ := hle
      _ ≤ C := hb
  nlinarith

lemma spTransDens_zero_eq_spDatum {E : ℝ → Pos → Pos}
    (hφ : CoulombCutoff.IsTimeDepFlow (spVF E) (spFlow E)) :
    spTransDens E 0 = spDatum := by
  funext z
  simp [spTransDens, hφ.self]

theorem not_uniformBoundedLipschitzScore_spTransDens {E : ℝ → Pos → Pos} {T : ℝ}
    (hφ : CoulombCutoff.IsTimeDepFlow (spVF E) (spFlow E))
    (h0 : (0 : ℝ) ∈ profileTimeInterval T) :
    ¬ UniformBoundedLipschitzScore T (spTransDens E) :=
  not_uniformBoundedLipschitzScore_of_eq_spDatum h0 (spTransDens_zero_eq_spDatum hφ)

theorem not_uniformLogDerivativeBounds_spTransDens {E : ℝ → Pos → Pos} {T : ℝ}
    (hφ : CoulombCutoff.IsTimeDepFlow (spVF E) (spFlow E))
    (h0 : (0 : ℝ) ∈ profileTimeInterval T) :
    ¬ UniformLogDerivativeBounds T (spTransDens E) :=
  not_uniformLogDerivativeBounds_of_eq_spDatum h0 (spTransDens_zero_eq_spDatum hφ)

end RieszChaos.I1
