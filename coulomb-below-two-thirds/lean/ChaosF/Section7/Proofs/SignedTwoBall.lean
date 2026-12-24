module

public import ChaosF.Section7.Proofs.TwoVisitFlow
public import ChaosF.Section6.Proofs.CoarseMass

@[expose] public section
namespace ChaosF.S7

open MeasureTheory Set ChaosF.Proofs
open scoped ENNReal

/-- Spatial two-time kernel for arbitrary centres, with no velocity
cutoff. Combining the marginal and secant bounds gives the regularized
inverse cube used when the two time intervals have disjoint interiors. -/
theorem signed_two_ball_kernel {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad Cf cf f) {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {a t u : ℝ} (ha : a ∈ paddedWindow T pad) (ht : t ∈ paddedWindow T pad)
    (hu : u ∈ paddedWindow T pad) (htu : t ≤ u) (hsmall : Cf*(u-t)^2 ≤ 1/4)
    (μ : Measure Phase) (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw f a)
    (x y : Pos) (r R : ℝ) (hr : 0 < r) (hR : 0 < R) :
    μ {z | ‖(φ t a z).1-x‖ ≤ r ∧ ‖(φ u a z).1-y‖ ≤ R} ≤
      ENNReal.ofReal (8*K*(coarseMassK Cf cf+4096*Cf*RepulsiveChaos.spatialBallConstant^2)*
        (min r R)^3*(max r R)^3*(max r R+(u-t))^(-3:ℝ)) := by
  let A : Set Phase := {z | ‖(φ t a z).1-x‖ ≤ r ∧ ‖(φ u a z).1-y‖ ≤ R}
  let M := max r R
  let m := min r R
  let C := coarseMassK Cf cf+4096*Cf*RepulsiveChaos.spatialBallConstant^2
  have hsmallR : 0 < m := lt_min hr hR
  have hbigR : 0 < M := hr.trans_le (le_max_left _ _)
  have hC1 : 0 ≤ coarseMassK Cf cf := coarseMassK_nonneg Cf cf hf.C_pos.le
  have hC2 : 0 ≤ 4096*Cf*RepulsiveChaos.spatialBallConstant^2 := by
    have := hf.C_pos
    positivity
  have hC : 0 ≤ C := add_nonneg hC1 hC2
  have hsingle : μ A ≤ ENNReal.ofReal (K*C*m^3) := by
    have ht' := coarse_one_mass hf hφ ha ht μ K hK hμ x r hr
    have hu' := coarse_one_mass hf hφ ha hu μ K hK hμ y R hR
    rcases le_total r R with hh | hh
    · rw [show m=r from min_eq_left hh]
      refine (measure_mono (show A ⊆ {z | ‖x-(φ t a z).1‖ ≤ r} from fun z hz => by
        have hzz : ‖(φ t a z).1-x‖ ≤ r := hz.1
        simpa only [Set.mem_ofPred_eq,norm_sub_rev] using hzz)).trans (ht'.trans ?_)
      apply ENNReal.ofReal_le_ofReal
      gcongr
      unfold C
      linarith
    · rw [show m=R from min_eq_right hh]
      refine (measure_mono (show A ⊆ {z | ‖y-(φ u a z).1‖ ≤ R} from fun z hz => by
        have hzz : ‖(φ u a z).1-y‖ ≤ R := hz.2
        simpa only [Set.mem_ofPred_eq,norm_sub_rev] using hzz)).trans (hu'.trans ?_)
      apply ENNReal.ofReal_le_ofReal
      gcongr
      unfold C
      linarith
  let d := u-t
  have hd : 0 ≤ d := sub_nonneg.mpr htu
  have hMd : 0 < M+d := by positivity
  change μ A ≤ ENNReal.ofReal (8*K*C*m^3*M^3*(M+d)^(-3:ℝ))
  rw [Real.rpow_neg hMd.le]
  norm_num
  by_cases hle : d ≤ M
  · refine hsingle.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [←div_eq_mul_inv]
    apply (le_div_iff₀ (show 0 < (M+d)^3 by positivity)).mpr
    calc
      _ ≤ (K*C*m^3)*(2*M)^3 := by gcongr; linarith
      _ = _ := by ring
  · have hlt : M < d := lt_of_not_ge hle
    have hd' : 0 < d := hbigR.trans hlt
    have hm (t : ℝ) (ht : t ∈ paddedWindow T pad) (s : ℝ) (hs : s ∈ paddedWindow T pad) :=
      (coarse_reference_transport hf hφ ht hs).2
    have hv := visit_joint_positions hf.toRepulsive hφ hm ha ht hu (sub_pos.mp hd')
      hsmall x y hr hR
    have hmr : (r*R)^3 = m^3*M^3 := by
      rcases le_total r R with hh | hh
      · simp only [m,M,min_eq_left hh,max_eq_right hh,mul_pow]
      · simp only [m,M,min_eq_right hh,max_eq_left hh,mul_pow,mul_comm]
    refine (hμ A).trans ?_
    rw [Measure.smul_apply]
    change ENNReal.ofReal K * (RepulsiveChaos.markLaw f a) A ≤ _
    refine (mul_le_mul_of_nonneg_left hv bot_le).trans ?_
    rw [←ENNReal.ofReal_mul hK]
    apply ENNReal.ofReal_le_ofReal
    change K*(4096*Cf*RepulsiveChaos.spatialBallConstant^2*((r*R)^3/d^3)) ≤ _
    rw [hmr,←div_eq_mul_inv]
    calc
      _ = (K*(4096*Cf*RepulsiveChaos.spatialBallConstant^2))*(m^3*M^3/d^3) := by ring
      _ ≤ K*C*(m^3*M^3/d^3) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hC1) hK) (by positivity)
      _ = K*C*m^3*M^3/d^3 := by ring
      _ ≤ _ := by
        apply (div_le_div_iff₀ (show 0 < d^3 by positivity)
          (show 0 < (M+d)^3 by positivity)).mpr
        calc
          _ ≤ (K*C*m^3*M^3)*(2*d)^3 := by gcongr; linarith
          _ = _ := by ring

end ChaosF.S7
