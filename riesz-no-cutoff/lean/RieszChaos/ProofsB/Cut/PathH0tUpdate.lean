module

public import RieszChaos.ProofsB.Cut.PathH0tIntegral

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A finite linear force envelope and parameter jet pass through a
single Picard update. -/
theorem cut_path_update_jet (f : ℝ → E → Pos) (z : E → Phase)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hz : ContDiff ℝ 1 z)
    {u : ℝ} (hu : u ∈ Icc 0 1) (x : E) {A B L M : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hf₀ : ∀ t ∈ Icc 0 u, ‖f t x‖ ≤ A)
    (hf₁ : ∀ t ∈ Icc 0 u, ‖fderiv ℝ (f t) x‖ ≤ B)
    (hz₀ : ‖z x‖ ≤ L) (hz₁ : ‖fderiv ℝ z x‖ ≤ M) :
    let U := fun p : ℝ × E => integralUpdate (fun t => f t p.2) (z p.2) p.1
    ‖U (u,x)‖ ≤ 2*L+A ∧ ‖fderiv ℝ U (u,x)‖ ≤ 2*M+L+A+B := by
  intro U
  let v := fun t y => velocity (z y) + ∫ r in (0:ℝ)..t, f r y
  have hvcd : ContDiff ℝ 1 (Function.uncurry v) :=
    (hz.comp contDiff_snd).snd.add (cut_moving_smooth f hf)
  have hpx : ‖position (z x)‖ ≤ L := (le_max_left ..).trans hz₀
  have hvx : ‖velocity (z x)‖ ≤ L := (le_max_right ..).trans hz₀
  have hzD := (hz.differentiable (by norm_num) x).hasFDerivAt
  have hv₀ (t : ℝ) (ht : t ∈ Icc 0 u) : ‖v t x‖ ≤ L+A := by
    have ht' : t ∈ Icc 0 1 := ⟨ht.1,ht.2.trans hu.2⟩
    obtain ⟨hg,_⟩ := cut_path_integral_jet f hf ht' x hA hB
      (fun r hr => hf₀ r ⟨hr.1,hr.2.trans ht.2⟩)
      (fun r hr => hf₁ r ⟨hr.1,hr.2.trans ht.2⟩)
    exact (norm_add_le _ _).trans (add_le_add hvx hg)
  have hv₁ (t : ℝ) (ht : t ∈ Icc 0 u) : ‖fderiv ℝ (v t) x‖ ≤ M+B := by
    have hd (r : ℝ) : Differentiable ℝ (f r) :=
      (hf.comp (contDiff_const (c := r) |>.prodMk contDiff_id)).differentiable (by norm_num)
    have hf' : ContDiff ℝ 1 (Function.uncurry (fun (p : ℝ × E) y => f p.1 y)) :=
      hf.comp (contDiff_fst.fst.prodMk contDiff_snd)
    have hj := (hf'.fderiv (g := Prod.snd) (n := 0) contDiff_snd (by norm_num)).continuous
    have hg := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
      (μ := volume) (𝕜 := ℝ) (E := Pos) (H := E) (f := fun y r => f r y)
      (x₀ := x) (a := 0) (b := t) (u := univ) Filter.univ_mem
      ((hf.continuous.comp (continuous_snd.prodMk continuous_fst)).continuousOn)
      (fun r _ => (hd r).differentiableOn)
      ((hj.comp (continuous_snd.prodMk continuous_fst)).continuousOn)
    have hb : ‖∫ r in (0:ℝ)..t, fderiv ℝ (f r) x‖ ≤ B := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) ?_).trans ?_
      · rw [uIoc_of_le ht.1]
        exact fun r hr => hf₁ r ⟨hr.1.le,hr.2.trans ht.2⟩
      · rw [sub_zero,abs_of_nonneg ht.1]
        exact mul_le_of_le_one_right hB (ht.2.trans hu.2)
    have hDv : HasFDerivAt (v t) _ x := hzD.snd.add hg
    rw [hDv.fderiv]
    refine (norm_add_le _ _).trans (add_le_add ?_ hb)
    apply ContinuousLinearMap.opNorm_le_bound _ hM
    intro w
    exact (le_max_right ..).trans ((fderiv ℝ z x).le_opNorm w |>.trans
      (mul_le_mul_of_nonneg_right hz₁ (norm_nonneg _)))
  obtain ⟨hIv,hID⟩ := cut_path_integral_jet v hvcd hu x (add_nonneg hL hA)
    (add_nonneg hM hB) hv₀ hv₁
  have hpD := (hzD.comp (u,x) hasFDerivAt_snd).fst
  have hqD := (hzD.comp (u,x) hasFDerivAt_snd).snd
  have hvf := (cut_moving_smooth f hf).differentiable (by norm_num) (u,x)
  have hvv := (cut_moving_smooth v hvcd).differentiable (by norm_num) (u,x)
  have hDv := hpD.add hvv.hasFDerivAt
  have hDq := hqD.add hvf.hasFDerivAt
  have hDU : HasFDerivAt U _ (u,x) := hDv.prodMk hDq
  refine ⟨?_,?_⟩
  · change max ‖position (z x) + ∫ t in (0:ℝ)..u,v t x‖ ‖v u x‖ ≤ _
    exact max_le ((norm_add_le _ _).trans ((add_le_add hpx hIv).trans (by linarith)))
      ((hv₀ u ⟨hu.1,le_rfl⟩).trans (by linarith))
  · obtain ⟨_,hFD⟩ := cut_path_integral_jet f hf hu x hA hB hf₀ hf₁
    rw [hDU.fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    have hZ (a : E) : ‖fderiv ℝ z x a‖ ≤ M * ‖a‖ :=
      ((fderiv ℝ z x).le_opNorm a).trans (mul_le_mul_of_nonneg_right hz₁ (norm_nonneg _))
    have hZ' : ‖fderiv ℝ z x w.2‖ ≤ M * ‖w‖ :=
      (hZ _).trans (mul_le_mul_of_nonneg_left (le_max_right ..) hM)
    have hD₁ := ((fderiv ℝ (fun p : ℝ × E => ∫ t in (0:ℝ)..p.1,v t p.2) (u,x)).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right hID (norm_nonneg w))
    have hD₂ := ((fderiv ℝ (fun p : ℝ × E => ∫ t in (0:ℝ)..p.1,f t p.2) (u,x)).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right hFD (norm_nonneg w))
    rw [Prod.norm_def]
    apply max_le
    · change ‖(fderiv ℝ z x w.2).1 + _‖ ≤ _
      exact (norm_add_le _ _).trans ((add_le_add ((le_max_left ..).trans hZ') hD₁).trans (by ring_nf; rfl))
    · change ‖(fderiv ℝ z x w.2).2 + _‖ ≤ _
      exact (norm_add_le _ _).trans ((add_le_add ((le_max_right ..).trans hZ') hD₂).trans
        (by nlinarith only [mul_nonneg (add_nonneg hM hL) (norm_nonneg w)]))

end RieszChaos.ProofsB
