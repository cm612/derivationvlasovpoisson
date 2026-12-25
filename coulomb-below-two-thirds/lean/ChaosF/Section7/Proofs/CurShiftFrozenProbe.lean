module
public import ChaosF.Section6.Proofs.ProbeStabilityBase
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Arbitrary frozen translation in a single offset probe. The
anti-Lipschitz bound uses the reference flow's position drift; the
frozen translation cancels in the difference of the two probes. -/
theorem cur_shift_frozen_probe_anti {F : Pred} {N : ℕ} (s t : ℝ) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf : ℝ) (hF : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf*scTau N)≤2) (hτ : 2*scTau N≤1/2)
    (ht : t∈Icc s F.θ) (z : Phase) (u : Pos) (x y : Pos) :
    scRf N*‖x-y‖/2≤‖((F.E.φ t s (z.1-scRf N • x,z.2)).1+u)-
      ((F.E.φ t s (z.1-scRf N • y,z.2)).1+u)‖ := by
  have hN := hF.two
  have hR : 0<scRf N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _
  let Z : Config N := fun _=>(z.1-scRf N • x,z.2)
  let Z' : Config N := fun _=>(z.1-scRf N • y,z.2)
  have hD (i : Fin N) : ‖Z i-Z' i‖=scRf N*‖x-y‖ := by
    change ‖(z.1-scRf N • x-(z.1-scRf N • y),z.2-z.2)‖=_
    rw [sub_self,show z.1-scRf N • x-(z.1-scRf N • y)= -(scRf N • (x-y)) by rw [smul_sub]; abel,
      Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),norm_neg,norm_smul,Real.norm_of_nonneg hR.le]
  let i : Fin N := ⟨0,by omega⟩
  have H := probe_position_drift s Z Z' P Bs T pad Cf cf (scRf N*‖x-y‖) hF hexp
    (by positivity) (fun i=>(hD i).le) i t ht
  change ‖((F.E.φ t s (Z i)).1-(F.E.φ t s (Z' i)).1)-((Z i).1-(Z' i).1)‖≤_ at H
  have h := norm_sub_le ((F.E.φ t s (Z i)).1-(F.E.φ t s (Z' i)).1)
    (((F.E.φ t s (Z i)).1-(F.E.φ t s (Z' i)).1)-((Z i).1-(Z' i).1))
  rw [sub_sub_cancel] at h
  have h' : ‖(Z i).1-(Z' i).1‖=scRf N*‖x-y‖ := by
    change ‖z.1-scRf N • x-(z.1-scRf N • y)‖=_
    rw [show z.1-scRf N • x-(z.1-scRf N • y)= -(scRf N • (x-y)) by rw [smul_sub]; abel,norm_neg,norm_smul,Real.norm_of_nonneg hR.le]
  rw [h'] at h
  rw [add_sub_add_right_eq_sub]
  change scRf N*‖x-y‖/2≤‖(F.E.φ t s (Z i)).1-(F.E.φ t s (Z' i)).1‖
  nlinarith only [h,H,mul_le_mul_of_nonneg_right hτ (show 0≤scRf N*‖x-y‖ by positivity)]

/-- The fixed-time frozen position probe has cubic volume. No
smoothness or independence of the frozen translation is needed
beyond being fixed as the offset varies. -/
theorem cur_shift_frozen_probe_volume {F : Pred} {N : ℕ} (s t : ℝ) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf : ℝ) (hF : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf*scTau N)≤2) (hτ : 2*scTau N≤1/2)
    (ht : t∈Icc s F.θ) (z : Phase) (u : Pos) (r : ℝ) (hr : 0≤r) :
    volume {x : Pos | ‖(F.E.φ t s (z.1-scRf N • x,z.2)).1+u‖≤r}≤
      ENNReal.ofReal ((4*Real.pi/3)*(4*r/scRf N)^3) := by
  let S := {x : Pos | ‖(F.E.φ t s (z.1-scRf N • x,z.2)).1+u‖≤r}
  change volume S≤_
  by_cases hS : S.Nonempty
  swap
  · rw [show S=∅ from Set.not_nonempty_iff_eq_empty.mp hS,measure_empty]
    exact bot_le
  obtain ⟨y,hy⟩ := hS
  have hR : 0<scRf N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N from by have := hF.two; omega)) _
  have hsub : S⊆Metric.closedBall y (4*r/scRf N) := by
    intro x hx
    have H := cur_shift_frozen_probe_anti s t P Bs T pad Cf cf hF hexp hτ ht z u x y
    have H' := norm_sub_le ((F.E.φ t s (z.1-scRf N • x,z.2)).1+u) ((F.E.φ t s (z.1-scRf N • y,z.2)).1+u)
    change ‖(F.E.φ t s (z.1-scRf N • x,z.2)).1+u‖≤r at hx
    change ‖(F.E.φ t s (z.1-scRf N • y,z.2)).1+u‖≤r at hy
    rw [Metric.mem_closedBall,dist_eq_norm,le_div_iff₀ hR]
    linarith
  refine (measure_mono hsub).trans_eq ?_
  rw [EuclideanSpace.volume_closedBall_fin_three,←ENNReal.ofReal_pow (by positivity)]
  rw [←ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end ChaosF.Proofs
