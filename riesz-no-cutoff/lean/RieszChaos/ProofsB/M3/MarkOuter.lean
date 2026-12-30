module

public import RieszChaos.ProofsB.M3.MarkLift
public import RieszChaos.ProofsB.M3.MarkUniform
public import RieszChaos.ProofsB.Mid.MidOuterM3Rows
public import RieszChaos.ProofsB.Mid.MidScalarDerivativeCenter
public import RieszChaos.ProofsB.Mid.MidPrimitiveCenterExact
public import RieszChaos.ProofsB.Mid.MidRieszCenter

@[expose] public section

namespace RieszChaos.ProofsB
set_option synthInstance.maxSize 256
set_option maxSynthPendingDepth 8

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

variable {K : Set ℝ} {sc : ℝ → MidScales}
    (scData : ShellMidScaleData K sc) {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    (hd : ∀ z ∈ K, (sc z).d ≤ 2 - α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame α T f Φ)
    (hp : ∃ C ≥ 0, ∀ r h s, 0 < r → r ≤ h → h ≤ 1 → s ∈ Icc 0 T →
      mthree_primitive_jets (shlP T h α χ r f Φ s)
        (mthree_moment_envelope α C r h Φ s) (2 * (h/r)))

include scData hf hα hα2 hd hχ hΦ hp

set_option maxHeartbeats 720000 in
/-- The outer rows use the same moment estimates and the exact centring
of the unshifted primitive. -/
theorem mthree_outer_conditional (sourceJ : Bool) :
    MidOuterM3Rows (K := K) sc α T f Φ χ sourceJ := by
  intro η hη
  obtain ⟨Q, hQ, h⟩ := mthree_mark_uniform_conditional scData hf hα hα2 hd hχ hΦ hp hη
  refine ⟨4 * Q, by positivity, h.mono ?_⟩
  intro N hN z hz s hs
  obtain ⟨hr, hrh, E, hjets, hrows⟩ := hN z hz s hs
  let μ := vlasovMeasure f s
  have hQ' : 0 ≤ Q * (N : ℝ) ^ η := by positivity
  have hh := hr.trans_le hrh
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, hs.2.trans (by linarith)⟩
  let _ : IsProbabilityMeasure μ := msh_mass hf hΦ hs'
  have hcenter (i : Phase) :
      ∫ j, shlP T ((sc z).h N) α χ ((sc z).r N) f Φ s i j ∂μ = 0 :=
    mid_primitive_center_exact hα hf hΦ hχ hr hh hs' i
  dsimp only at hjets ⊢
  generalize shlP T ((sc z).h N) α χ ((sc z).r N) f Φ s = p at hjets hcenter ⊢
  have hR : ‖midRieszCLM‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro D
    rw [mid_riesz_norm, one_mul]
  obtain ⟨hgC, hgm, hHm, hMm, hB, hj⟩ :=
    mthree_mark_lift_conditional hjets hrows hQ' hr hh.le midRieszCLM hR sourceJ
  obtain ⟨h₀C, h₀gm, h₀Hm, _, ⟨B,D,hB0,hD,h₀gb,h₀Hb,_⟩, h₀j⟩ :=
    mthree_mark_lift_conditional hjets hrows hQ' hr hh.le
      (ContinuousLinearMap.id ℝ (Pos →L[ℝ] ℝ)) ContinuousLinearMap.norm_id_le false
  simp only [ContinuousLinearMap.id_apply] at h₀gm h₀Hm h₀gb h₀Hb h₀j
  have hpreg (x : Pos) (j : Phase) : ContDiff ℝ 3 (fun v : Pos => p (x,v) j) :=
    (hjets.2.2 x j.1).1.comp (contDiff_id.prodMk contDiff_const)
  have hpreg' (x : Pos) (i : Phase) : ContDiff ℝ 3 (fun v : Pos => p i (x,v)) :=
    (hjets.2.2 i.1 x).1.comp (contDiff_const.prodMk contDiff_id)
  have h₁gm := (mthree_marked_measurable hjets.1 (fun x y => (hjets.2.2 x y).1) true).1
  obtain ⟨hpm, ⟨P,hP,hPp⟩, _⟩ := hjets
  refine ⟨hgm, hgC, hHm, hMm, hB, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl i
    apply mid_riesz_center (μ := μ) (midMarkedGradient p false i)
      (h₀gm.comp (measurable_const.prodMk measurable_id)) (h₀gb i)
    exact mid_scalar_derivative_center (μ := μ) (fun v j => p (i.1,v) j)
      (fun v => hpm.comp (measurable_const.prodMk measurable_id))
      (fun v j => by simpa only [Real.norm_eq_abs] using (hPp (i.1,v) j).1)
      (fun v j => (hpreg i.1 j).differentiable (by norm_num) v)
      (fun v => by
        simpa only [Function.comp_def, Function.uncurry, midMarkedGradient, Bool.false_eq_true,
          ite_false, id_eq] using
          (h₀gm.comp ((measurable_const (a := (i.1,v))).prodMk measurable_id)))
      (fun v j => h₀gb (i.1,v) j)
      (fun v => hcenter (i.1,v)) i.2
  · simpa only [mul_assoc] using hj.grad_square
  · simpa only [mul_assoc] using hj.hess_square
  · simpa only [mul_assoc] using hj.third_square
  · simpa only [mul_assoc] using hj.third_column
  · rintro rfl
    obtain ⟨B', _, hB', _, hgb', _, _⟩ := hB
    refine ⟨hpm, fun x j => (hpreg x j).of_le (by norm_num),
      fun x i => (hpreg' x i).differentiable (by norm_num), h₀gm, h₁gm, h₀Hm, ?_, ?_, ?_⟩
    · refine ⟨P, B + B', B, hP, add_nonneg hB0 hB', hB0,
        fun i j => (hPp i j).1, ?_, ?_, h₀Hb⟩
      · exact fun i j => (h₀gb i j).trans (le_add_of_nonneg_right hB')
      · intro i j
        simpa only [mid_riesz_norm, midMarkedGradient, ite_true] using (hgb' i j).trans (le_add_of_nonneg_left hB0)
    · simpa only [mul_assoc, midMarkedGradient, Bool.false_eq_true, ite_false] using h₀j.grad_mass
    · simpa only [mul_assoc, midM1, midMarkedGradient, Bool.false_eq_true, ite_false] using h₀j.hess_mass

end RieszChaos.ProofsB
