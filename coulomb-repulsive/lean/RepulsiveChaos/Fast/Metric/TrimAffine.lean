module
public import RepulsiveChaos.Fast.Metric.FrameTail
public import RepulsiveChaos.Fast.Metric.Defs
public import RepulsiveChaos.Fast.Count.Basic

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set

theorem fast_frameWeight_far (V : Pos) (b : Frame) :
    velocityWeight (V-frameVec b) ≤ Real.exp (‖V‖-‖frameVec b‖) := by
  unfold velocityWeight
  apply Real.exp_le_exp.mpr
  have hh : ‖V-frameVec b‖ ≤ Real.sqrt (1+‖V-frameVec b‖^2) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt (by positivity)]
    linarith
  linarith [norm_sub_norm_le (frameVec b) V,norm_sub_rev (frameVec b) V]

theorem trim_scaledV_norm {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H τ : ℝ) (hH : speedScale p H) (ht : τ/H ∈ Icc 0 p.T) (i : Fin n) :
    ‖scaledV a H τ i‖ ≤ (p.N:ℝ)^p.D := by
  have hH1 := hH.choose_spec.2.1
  have hHp : 0 < H := by linarith
  have hT := ha.valid.2.2.1
  have hcount : 0 ≤ (p.k:ℝ) := by positivity
  have hpoly := ha.polyBound (τ/H) ht i i
  have hR : 0 ≤ relR a (τ/H) i i := norm_nonneg _
  have hv : ‖a.v (τ/H) i‖ ≤ (p.N:ℝ)^p.D := by linarith
  unfold scaledV
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hHp.le)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hH1)).trans hv

theorem trim_excursion_integral_le_two {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d) (H : ℝ)
    (b : Frame) (φ : Space (d+1) → ℝ) (hφ : AdmissibleTest φ) (i j : Fin n) (e : ℝ × ℝ) :
    (∫ u in Icc (0:ℝ) 1, ‖excursionVector a P H e.2 b φ i j u-excursionVector a P H e.1 b φ i j u‖) ≤ 2 := by
  let F : ℝ → ℝ := fun u => ‖excursionVector a P H e.2 b φ i j u-excursionVector a P H e.1 b φ i j u‖
  let μ : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)
  haveI : IsFiniteMeasure μ := ⟨by simp [μ,Real.volume_Icc]⟩
  have hbound (u : ℝ) : ‖F u‖ ≤ 2 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    have h2 := FastProofs.excursionVector_norm_le_one a P H e.2 b φ hφ i j u
    have h1 := FastProofs.excursionVector_norm_le_one a P H e.1 b φ hφ i j u
    exact (norm_sub_le _ _).trans (by linarith)
  have h := norm_integral_le_of_norm_le_const (μ:=μ) (Filter.Eventually.of_forall hbound)
  have hv : μ.real univ=1 := by simp [μ,measureReal_def,Real.volume_Icc]
  rw [hv,mul_one,Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

/-- M5.6, with the necessary physical endpoint membership. Only the first endpoint
is needed because the weight is the minimum of the two. -/
theorem excursionAffine_trim :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
    ∀ (P : CoordinateProj d) (H : ℝ), speedScale p H → ∀ (c : FrameTests d), c.Valid →
    ∀ (i j : Fin n) (e : ℝ × ℝ), e.1/H ∈ Icc 0 p.T →
      excursionAffine a P H c i j e ≤ excursionAffine a P H (trimFrames p c) i j e +
      2 * C₃ * (1 + (p.N : ℝ) ^ (p.D + 2)) ^ 2 * Real.exp ((p.N : ℝ) ^ p.D - (p.N : ℝ) ^ (p.D + 2)) := by
  obtain ⟨C,hC,h⟩ := frame_tail_sum
  refine ⟨C,hC,?_⟩
  intro n d p a ha P H hH c hc i j e ht
  classical
  let R := (p.N:ℝ)^(p.D+2)
  let A := (p.N:ℝ)^p.D
  have hR : 0 ≤ R := by positivity
  have hV : ‖scaledV a H e.1 i‖ ≤ A := trim_scaledV_norm p a ha H e.1 hH ht i
  have hf (b : Frame) (hb : b ∈ c.frames) :
      min (frameChi a H e.1 b i) (frameChi a H e.2 b i) *
        (∫ u in Icc 0 1, ‖excursionVector a P H e.2 b (c.test b) i j u -
          excursionVector a P H e.1 b (c.test b) i j u‖) ≤
      2*Real.exp A * Real.exp (-‖frameVec b‖) := by
    have hw : frameChi a H e.1 b i ≤ Real.exp (A-‖frameVec b‖) :=
      (fast_frameWeight_far _ _).trans (Real.exp_le_exp.mpr (by linarith))
    have hinn : 0 ≤ (∫ u in Icc (0:ℝ) 1, ‖excursionVector a P H e.2 b (c.test b) i j u -
      excursionVector a P H e.1 b (c.test b) i j u‖) := integral_nonneg (fun _ => norm_nonneg _)
    have hint := trim_excursion_integral_le_two a P H b (c.test b) (hc b hb) i j e
    calc
      _ ≤ Real.exp (A-‖frameVec b‖)*2 :=
        mul_le_mul ((min_le_left _ _).trans hw) hint hinn (Real.exp_nonneg _)
      _ = _ := by rw [sub_eq_add_neg,Real.exp_add]; ring
  unfold excursionAffine
  let F (b : Frame) := min (frameChi a H e.1 b i) (frameChi a H e.2 b i) *
        (∫ u in Icc (0:ℝ) 1, ‖excursionVector a P H e.2 b (c.test b) i j u -
          excursionVector a P H e.1 b (c.test b) i j u‖)
  change (∑ b ∈ c.frames,F b) ≤ (∑ b ∈ c.frames.filter (fun b => ‖frameVec b‖≤R),F b)+_
  rw [← Finset.sum_filter_add_sum_filter_not c.frames (fun b => ‖frameVec b‖≤R) F]
  apply add_le_add_right
  simp only [not_le]
  calc
    _ ≤ ∑ b ∈ c.frames.filter (fun b => R<‖frameVec b‖),2*Real.exp A*Real.exp (-‖frameVec b‖) :=
      Finset.sum_le_sum (fun b hb => hf b (Finset.mem_filter.mp hb).1)
    _ ≤ 2*Real.exp A*(C*(1+R)^2*Real.exp (-R)) := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (h c.frames R hR) (by positivity)
    _ = _ := by
      change _ = 2*C*(1+R)^2*Real.exp (A-R)
      rw [sub_eq_add_neg,Real.exp_add]
      ring

end RepulsiveChaos
