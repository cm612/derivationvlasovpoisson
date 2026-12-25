module

public import RieszChaos.ProofsB.Mid.MidPairVelocityReg
public import RieszChaos.ProofsB.ShlDefs

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- Actual primitive slice regularity and fixed-cutoff derivative
bound, via opaque pair adapter. -/
theorem mid_primitive_reg_bound {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {r : ℝ} (hr : 0<r) :
    ∃ C : ℝ,0≤C ∧ ∀ s∈Icc 0 T,∀ h : ℝ,0<h→h≤1→
      let p := shlP T h α χ r f Φ s
      (∀ x : Pos,∀ j : Phase,Differentiable ℝ (fun v : Pos=>p (x,v) j)) ∧
      Measurable (Function.uncurry p) ∧
      Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>p (q.1.1,v) q.2) q.1.2) ∧
      (∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2‖≤C*h) := by
  obtain ⟨C,hC,H⟩ := mid_primitive_direction_bound hα hbase hframe hχ hr
  refine ⟨C,hC,?_⟩
  intro s hs h hh hh1
  dsimp only
  generalize hpEq : shlP T h α χ r f Φ s = p
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  let β := shellSymmetrisedKernel α χ r f
  have hβc := msh_shell_continuousOn hα hbase hχ hr
  have hβd : ∀ t∈profileTimeInterval T,∀ q : Phase×Phase,DifferentiableAt ℝ (fun w : Phase×Phase=>β t w.1 w.2) q := fun t ht q=>msh_shell_differentiableAt hα hbase hχ hr ht q
  have hβpg := msh_shell_fderiv_continuousOn hα hbase hχ hr
  have hp : Differentiable ℝ (Function.uncurry p) := by
    rw [←hpEq]
    change Differentiable ℝ (fun q : Phase×Phase=>micTriKernel T h β Φ s q.1 q.2)
    exact fun q=>msh_micTri_differentiableAt hbase.hT hframe hh hβc hβd hβpg hs' q
  have hb (i j : Phase) (v : Pos) : ‖fderiv ℝ (Function.uncurry p) (i,j) ((0,v),0)‖≤C*h*‖v‖ := by
    rw [←hpEq]
    exact H s hs h hh hh1 i j v
  exact mid_pair_velocity_reg p hp (mul_nonneg hC hh.le) hb

end RieszChaos.ProofsB
