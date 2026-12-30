module

public import RieszChaos.ProofsB.Mid.MidShiftDensity

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Set
set_option backward.isDefEq.respectTransparency false

/-- Strong logarithmic regularity gives a density increment relative to
the unshifted density, uniformly on unit phase shifts. No absolute
velocity bound or lower bound on the density is needed. -/
theorem mid_density_difference {α T : ℝ} {f : ℝ→Phase→ℝ} (h : StrongProfile α T f) :
    ∃ C : ℝ,0≤C ∧ ∀ s∈profileTimeInterval T,∀ z z' : Phase,‖z'-z‖≤1→
      |f s z'-f s z|≤C*f s z*‖z'-z‖ := by
  obtain ⟨M,hM,hder⟩ := h.strong_log_derivatives.bound 1 (by decide)
  refine ⟨M*Real.exp M,by positivity,?_⟩
  intro s hs z z' hzz
  let G := fun q : Phase=>Real.log (f s q)
  have hG : Differentiable ℝ G := (h.toBaseProfile.log_contDiff s hs).differentiable (by simp)
  have hnorm (q : Phase) : ‖fderiv ℝ G q‖≤M := by
    rw [←norm_iteratedFDeriv_one]
    exact hder s hs q
  have hratio (q : Phase) (hq : q∈Metric.closedBall z 1) : f s q≤Real.exp M*f s z := by
    have H := convex_univ.norm_image_sub_le_of_norm_fderiv_le (f:=G) (fun q _=>hG q)
      (fun q _=>hnorm q) (show z∈(univ : Set Phase) from trivial) (show q∈(univ : Set Phase) from trivial)
    have hq' : ‖q-z‖≤1 := by simpa [Metric.mem_closedBall,dist_eq_norm] using hq
    rw [Real.norm_eq_abs] at H
    have H' : Real.log (f s q)≤M+Real.log (f s z) := by
      dsimp [G] at H
      linarith [le_abs_self (Real.log (f s q)-Real.log (f s z)),mul_le_of_le_one_right hM hq']
    have he := Real.exp_le_exp.mpr H'
    rwa [Real.exp_add,Real.exp_log (h.positive s hs _),Real.exp_log (h.positive s hs _)] at he
  have hdf (q : Phase) : HasFDerivAt (f s) (f s q • fderiv ℝ G q) q := by
    have H := (hG q).hasFDerivAt.exp
    have he : (fun q=>Real.exp (G q))=f s := by
      funext q
      exact Real.exp_log (h.positive s hs q)
    rw [he] at H
    simpa only [G,Real.exp_log (h.positive s hs q)] using H
  have hbd (q : Phase) (hq : q∈Metric.closedBall z 1) :
      ‖fderiv ℝ (f s) q‖≤M*Real.exp M*f s z := by
    rw [(hdf q).fderiv,norm_smul,Real.norm_eq_abs,abs_of_pos (h.positive s hs q)]
    exact (mul_le_mul (hratio q hq) (hnorm q) (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (h.positive s hs z).le)).trans_eq (by ring)
  have H := (convex_closedBall z 1).norm_image_sub_le_of_norm_fderiv_le
    (fun q _=>(hdf q).differentiableAt) hbd (Metric.mem_closedBall_self (by norm_num))
    (by simpa [Metric.mem_closedBall,dist_eq_norm] using hzz)
  simpa only [Real.norm_eq_abs] using H

end RieszChaos.ProofsB
