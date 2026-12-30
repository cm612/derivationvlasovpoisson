module

public import RieszChaos.ProofsB.ZeroSub.ZscBoundedLift
public import RieszChaos.ProofsB.ZeroSub.ZsbPositive

/-! # Convergence of bounded-kernel lifts for the canonical mixture -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace RieszChaos.ProofsB

theorem zsc_mixture_density_limit {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : FlatProfile α T f) (g : Phase → ℝ) (t : ℝ) (z : Phase) :
    Tendsto (fun n => zsbF hα hf g n t z) atTop (𝓝 (f t z)) := by
  have h₁ : Tendsto (fun n => 1 - zovEta n) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub zsb_eta_zero
  simpa only [zsbF, zlgF, one_mul, zero_mul, add_zero] using
    (h₁.mul_const (f t z)).add (zsb_eta_zero.mul_const (zlgG hα hf g t z))

theorem zsc_mixture_bounded_lift {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : FlatProfile α T f) {g : Phase → ℝ} (hg : ZlgEnvelope f g)
    {K : Phase → Phase → ℝ} (hm : Measurable (Function.uncurry K))
    {M : ℝ} (hM : 0 ≤ M) (hK : ∀ x y, ‖K x y‖ ≤ M) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      eLpNorm (zsbLift (zsbF hα hf g n 0) K - zsbLift (f 0) K) 2 volume ≤ ENNReal.ofReal ε :=
  zsc_bounded_lift hf (zsb_family hα hf hg) (zsc_mixture_density_limit hα hf g 0) hm hM hK

#print axioms zsc_mixture_density_limit
#print axioms zsc_mixture_bounded_lift

end RieszChaos.ProofsB
