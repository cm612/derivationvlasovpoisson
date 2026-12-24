module
public import ChaosF.Section6.Proofs.PiAdd
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace

theorem restore_core_scaling (ζ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (x : Pos) :
    coreForce ζ ε x = ε^(-(2:ℝ)) • coreForce ζ 1 (ε⁻¹ • x) := by
  by_cases hx : x = 0
  · subst x
    simp [coreForce]
  have hx' : ε⁻¹ • x ≠ 0 := smul_ne_zero (inv_ne_zero hε.ne') hx
  have hn : ‖ε⁻¹ • x‖=‖x‖/ε := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hε.le),div_eq_inv_mul]
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [coreForce,coreForce,if_neg hx,if_neg hx',hn,div_one,Real.one_rpow,one_mul]
  simp only [smul_smul]
  congr 1
  rw [div_eq_mul_inv]
  field_simp [hε.ne',hnx] <;> ring

theorem restore_core_contDiffAt {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε)
    {x : Pos} (hx : x ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) (coreForce ζ ε) x := by
  have hn := norm_pos_iff.mpr hx
  have hnorm : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Pos => ‖z‖) x := contDiffAt_norm ℝ hx
  have hr : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Pos => ‖z‖/ε) x :=
    hnorm.div contDiffAt_const hε.ne'
  have hζp : ContDiffAt ℝ (⊤ : ℕ∞) ζ (‖x‖/ε) :=
    hζ.smooth.contDiffAt (Ici_mem_nhds (div_pos hn hε))
  have hc : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Pos => ζ (‖z‖/ε)) x := hζp.comp x hr
  have hp : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Pos => coreProfile ζ (‖z‖/ε)) x := by
    unfold coreProfile
    exact (hc.mul (hr.rpow_const_of_ne (div_ne_zero hn.ne' hε.ne'))).add
      ((contDiffAt_const.sub hc).mul (hr.rpow_const_of_ne (div_ne_zero hn.ne' hε.ne')))
  have hh : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun z : Pos => (ε^(-(2:ℝ))*coreProfile ζ (‖z‖/ε)) • (‖z‖⁻¹ • z)) x :=
    (contDiffAt_const.mul hp).smul ((hnorm.inv hn.ne').smul contDiffAt_id)
  apply hh.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hx] with y hy
  simp only [coreForce,if_neg hy]

theorem restore_core_inner_norm {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε)
    {x : Pos} (h : ‖x‖/ε ≤ 3/4) :
    ‖coreForce ζ ε x‖ = ε^(-(2:ℝ))*(‖x‖/ε)^(1-sigmaStar) := by
  by_cases hx : x = 0
  · subst x
    simp [coreForce,Real.zero_rpow (by norm_num [sigmaStar,eta] : 1-sigmaStar ≠ 0)]
  have hn := norm_pos_iff.mpr hx
  rw [coreForce,if_neg hx,coreProfile,hζ.one_of_le _ (div_nonneg hn.le hε.le) h]
  simp only [one_mul,sub_self,zero_mul,add_zero,norm_smul,norm_inv,norm_norm]
  rw [Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne',mul_one]

end ChaosF.S6
