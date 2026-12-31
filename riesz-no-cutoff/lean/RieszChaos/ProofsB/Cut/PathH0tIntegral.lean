module

public import RieszChaos.ProofsB.Cut.MovingUpdate

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The indefinite integral preserves a pointwise parameter majorant for
the value and derivative over a unit window. -/
theorem cut_path_integral_jet (f : ℝ → E → Y)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) {u : ℝ} (hu : u ∈ Icc 0 1)
    (x : E) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h0 : ∀ t ∈ Icc 0 u, ‖f t x‖ ≤ A)
    (h1 : ∀ t ∈ Icc 0 u, ‖fderiv ℝ (f t) x‖ ≤ B) :
    (‖∫ t in (0:ℝ)..u, f t x‖ ≤ A) ∧
    ‖fderiv ℝ (fun p : ℝ × E => ∫ t in (0:ℝ)..p.1, f t p.2) (u,x)‖ ≤ A + B := by
  have hd (t : ℝ) : Differentiable ℝ (f t) :=
    (hf.comp (contDiff_const (c := t) |>.prodMk contDiff_id)).differentiable (by norm_num)
  have hf' : ContDiff ℝ 1 (Function.uncurry (fun (p : ℝ × E) y => f p.1 y)) :=
    hf.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have hj := (hf'.fderiv (g := Prod.snd) (n := 0) contDiff_snd (by norm_num)).continuous
  obtain ⟨_,hder⟩ := cut_moving_vector f hf.continuous hd hj
  have hv : ‖∫ t in (0:ℝ)..u, f t x‖ ≤ A := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := A) ?_).trans ?_
    · rw [uIoc_of_le hu.1]
      exact fun t ht => h0 t ⟨ht.1.le,ht.2⟩
    · rw [sub_zero,abs_of_nonneg hu.1]
      exact mul_le_of_le_one_right hA hu.2
  have hD : ‖∫ t in (0:ℝ)..u, fderiv ℝ (f t) x‖ ≤ B := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) ?_).trans ?_
    · rw [uIoc_of_le hu.1]
      exact fun t ht => h1 t ⟨ht.1.le,ht.2⟩
    · rw [sub_zero,abs_of_nonneg hu.1]
      exact mul_le_of_le_one_right hB hu.2
  refine ⟨hv,?_⟩
  rw [(hder (u,x)).fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hA hB)
  intro p
  let L := ∫ t in (0:ℝ)..u, fderiv ℝ (f t) x
  change ‖p.1 • f u x + L p.2‖ ≤ (A+B)*‖p‖
  have hfst : ‖p.1‖ ≤ ‖p‖ := le_max_left ..
  have hsnd : ‖p.2‖ ≤ ‖p‖ := le_max_right ..
  calc
    ‖p.1 • f u x + L p.2‖ ≤ ‖p.1‖ * ‖f u x‖ + ‖L p.2‖ := by
      simpa only [norm_smul] using norm_add_le (p.1 • f u x) (L p.2)
    _ ≤ ‖p‖ * A + B * ‖p‖ := by
      refine add_le_add (mul_le_mul hfst (h0 u ⟨hu.1,le_rfl⟩) (norm_nonneg _) (norm_nonneg _)) ?_
      exact (L.le_opNorm _).trans (mul_le_mul hD hsnd (norm_nonneg _) hB)
    _ = (A+B)*‖p‖ := by ring

end RieszChaos.ProofsB
