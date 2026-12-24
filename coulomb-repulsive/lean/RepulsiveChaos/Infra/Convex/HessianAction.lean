module

public import RepulsiveChaos.Infra.Convex.DensityHessian
public import RepulsiveChaos.Infra.Convex.SmoothApprox
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Agreement of the slope expansions and positivity of the smooth Hessian. -/
@[expose] public section
namespace RepulsiveChaos.ConvexProof

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ENNReal InnerProductSpace

def SlopeExpansion {d : ℕ} (φ : Space d → ℝ) (x ξ : Space d)
    (L : Space d →L[ℝ] Space d) : Prop :=
  ∀ ε > 0, ∃ r > 0, ∀ y, ‖y-x‖ ≤ r →
    ∀ ζ ∈ supportSlopes φ y, ‖ζ-ξ-L (y-x)‖ ≤ ε * ‖y-x‖

theorem slopeExpansion_unique {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ)
    {x ξ ξ' : Space d} {L L' : Space d →L[ℝ] Space d}
    (h : SlopeExpansion φ x ξ L) (h' : SlopeExpansion φ x ξ' L') : L = L' := by
  obtain ⟨ζ,hζ⟩ := (supportSlopes_compact hφ x).1
  have center {w : Space d} {A : Space d →L[ℝ] Space d} (hw : SlopeExpansion φ x w A) :
      ζ = w := by
    obtain ⟨r,hr,hb⟩ := hw 1 zero_lt_one
    have hz := hb x (by simpa using hr.le) ζ hζ
    simpa [norm_le_zero_iff, sub_eq_zero] using hz
  have eξ : ξ = ξ' := (center h).symm.trans (center h')
  subst ξ'
  apply ContinuousLinearMap.ext
  intro v
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  by_contra hn
  have hp : 0 < ‖L v-L' v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
  let ε := ‖L v-L' v‖ / (4*(‖v‖+1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨r,hr,hb⟩ := h ε hε
  obtain ⟨s,hs,hb'⟩ := h' ε hε
  let t := min r s / (‖v‖+1)
  have ht : 0 < t := div_pos (lt_min hr hs) (by positivity)
  let y := x+t • v
  have hd : y-x = t • v := by simp [y]
  have hnorm : ‖y-x‖ ≤ min r s := by
    rw [hd, norm_smul, Real.norm_of_nonneg ht.le]
    calc
      t*‖v‖ ≤ t*(‖v‖+1) := by gcongr; linarith
      _ = min r s := div_mul_cancel₀ _ (by positivity)
  obtain ⟨η,hη⟩ := (supportSlopes_compact hφ y).1
  have hu := hb y (hnorm.trans (min_le_left _ _)) η hη
  have hu' := hb' y (hnorm.trans (min_le_right _ _)) η hη
  have H : ‖L (y-x)-L' (y-x)‖ ≤ 2*ε*‖y-x‖ := by
    rw [show L (y-x)-L' (y-x) = (η-ξ-L' (y-x))-(η-ξ-L (y-x)) by abel]
    exact (norm_sub_le _ _).trans (by linarith)
  rw [hd, map_smul, map_smul, ← smul_sub, norm_smul, norm_smul, Real.norm_of_nonneg ht.le,
    mul_left_comm (2*ε) t] at H
  have H' := le_of_mul_le_mul_left H ht
  have hεid : ε*(4*(‖v‖+1)) = ‖L v-L' v‖ := div_mul_cancel₀ _ (by positivity)
  nlinarith only [H', hεid, hε, norm_nonneg v]

private theorem slope_eq_gradient {d : ℕ} {φ : Space d → ℝ} {x ζ : Space d}
    (hx : DifferentiableAt ℝ φ x) (hζ : ζ ∈ supportSlopes φ x) : ζ = gradient φ x := by
  let F (y : Space d) := φ y - inner ℝ ζ y
  have hm : IsMinOn F univ x := by
    intro y _
    have h := hζ y
    rw [inner_sub_right] at h
    dsimp [F]
    linarith
  have hf : HasFDerivAt F (fderiv ℝ φ x-innerSL ℝ ζ) x :=
    hx.hasFDerivAt.sub (innerSL ℝ ζ).hasFDerivAt
  have hD := sub_eq_zero.mp ((hm.isLocalMin univ_mem).hasFDerivAt_eq_zero hf)
  unfold gradient
  rw [hD]
  change ζ = (toDual ℝ (Space d)).symm ((toDual ℝ (Space d)) ζ)
  rw [LinearIsometryEquiv.symm_apply_apply]

theorem smooth_hessian_psd_ae {d : ℕ} {φ : Space d → ℝ} (hφ : AdmissibleTest φ) :
    ∀ᵐ x ∂(volume : Measure (Space d)), PSD (hessianMatrix φ x) := by
  have hc : ContDiff ℝ 2 φ := hφ.2.1.of_le (by norm_num)
  have hcg := contDiff_gradient_one hc
  filter_upwards [subgradient_ae_first_order φ hφ.1] with x hx
  obtain ⟨ξ,L,_,hL,he⟩ := hx
  have hD : SlopeExpansion φ x (gradient φ x) (fderiv ℝ (gradient φ) x) := by
    have hd := (hcg.differentiable one_ne_zero x).hasFDerivAt
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hd
    intro ε hε
    obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff_ball.mp (hd hε)
    refine ⟨r/2,by positivity, fun y hy ζ hζ => ?_⟩
    rw [slope_eq_gradient (hc.differentiable (by norm_num) y) hζ]
    have hball : y-x ∈ Metric.ball (0 : Space d) r := by
      rw [Metric.mem_ball,dist_zero_right]
      linarith
    simpa [show x+(y-x) = y by abel] using hb _ hball
  have hEq := slopeExpansion_unique hφ.1 he hD
  unfold hessianMatrix
  rw [← hEq]
  exact mapMatrix_posSemidef L hL

end RepulsiveChaos.ConvexProof
