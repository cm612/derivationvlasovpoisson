module

public import ChaosF.Section6.Proofs.RestoreCoreRegular
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
namespace ChaosF.S7
open Set Metric CoulombCutoff
open scoped NNReal Topology

/-- Each spatial derivative lowers the degree of a homogeneous field
by one. The origin is excluded from the differentiability hypotheses. -/
theorem signed_incr_restore_homogeneous_jets {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : Pos → E) (p : ℝ)
    (hf : ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) f {x | x ≠ 0})
    (hfhom : ∀ (t : ℝ), 0 < t → ∀ x ≠ 0, f (t • x)=t^p • f x)
    (j : ℕ) (t : ℝ) (ht : 0 < t) (x : Pos) (hx : x ≠ 0) :
    ‖iteratedFDeriv ℝ j f (t • x)‖ = t^(p-(j:ℝ))*‖iteratedFDeriv ℝ j f x‖ := by
  let U : Set Pos := {y | y ≠ 0}
  have hU : IsOpen U := isOpen_ne
  let g : Pos →L[ℝ] Pos := t • ContinuousLinearMap.id ℝ Pos
  have hg (y : Pos) : g y=t • y := rfl
  have hpre : g ⁻¹' U=U := by ext y; simp [U,hg,ht.ne']
  have hxU : x ∈ U := hx
  have hgxU : g x ∈ U := smul_ne_zero ht.ne' hx
  have hcomp := g.iteratedFDerivWithin_comp_right hf hU.uniqueDiffOn
    (by rw [hpre]; exact hU.uniqueDiffOn) hgxU (i:=j) (hi:=by simp)
  rw [hpre] at hcomp
  have hEq : EqOn (f ∘ g) (fun y => t^p • f y) U := by
    intro y hy
    exact hfhom t ht y hy
  have he := iteratedFDerivWithin_congr (𝕜:=ℝ) hEq hxU j
  have hs : iteratedFDerivWithin ℝ j (fun y => t^p • f y) U x =
      t^p • iteratedFDerivWithin ℝ j f U x := by
    rw [show (fun y => t^p • f y) = t^p • f from rfl]
    exact iteratedFDerivWithin_const_smul_apply ((hf x hxU).of_le (by simp))
      hU.uniqueDiffOn hxU
  have key : (iteratedFDerivWithin ℝ j f U (g x)).compContinuousLinearMap (fun _ => g) =
      t^p • iteratedFDerivWithin ℝ j f U x := by rw [←hcomp,he,hs]
  rw [iteratedFDerivWithin_of_isOpen j hU hgxU,iteratedFDerivWithin_of_isOpen j hU hxU,hg] at key
  let P := iteratedFDeriv ℝ j f (t • x)
  let Q := iteratedFDeriv ℝ j f x
  have hkey : P = (t^p*(t^j)⁻¹) • Q := by
    refine ContinuousMultilinearMap.ext fun v => ?_
    have h := congrArg (fun F => F v) key
    change P.compContinuousLinearMap (fun _ => g) v = (t^p • Q) v at h
    have htN : P.compContinuousLinearMap (fun _ => g) v=t^j • P v := by
      simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply,hg,
        Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
          P.map_smul_univ (fun _ : Fin j => t) v
    rw [htN] at h
    calc
      P v = (t^j)⁻¹ • (t^j • P v) := by
        rw [smul_smul,inv_mul_cancel₀ (pow_ne_zero j ht.ne'),one_smul]
      _ = (t^p*(t^j)⁻¹) • Q v := by rw [h, ContinuousMultilinearMap.smul_apply,smul_smul,mul_comm]
  change ‖P‖ = _
  rw [hkey,norm_smul,Real.norm_of_nonneg (by positivity),←Real.rpow_natCast,
    ←Real.rpow_neg ht.le,←Real.rpow_add ht,sub_eq_add_neg]

/-- Unit-sphere compactness gives the sharp radial power for every
derivative of a homogeneous field. -/
theorem signed_incr_restore_homogeneous_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : Pos → E) (p : ℝ)
    (hf : ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) f {x | x ≠ 0})
    (hfhom : ∀ (t : ℝ), 0 < t → ∀ x ≠ 0, f (t • x)=t^p • f x)
    (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Pos, x ≠ 0 →
      ‖iteratedFDeriv ℝ j f x‖ ≤ C*‖x‖^(p-(j:ℝ)) := by
  have hC : ContinuousOn (iteratedFDeriv ℝ j f) (sphere (0:Pos) 1) := by
    intro x hx
    have hnorm : ‖x‖=1 := by simpa [mem_sphere,dist_zero_right] using hx
    have hx₀ : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; norm_num)
    have hAt := (hf x hx₀).contDiffAt (isOpen_ne.mem_nhds hx₀)
    exact (hAt.continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_sphere _ _).exists_bound_of_continuousOn hC
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro x hx
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let y := ‖x‖⁻¹ • x
  have hy : ‖y‖=1 := by
    unfold y
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hr.ne']
  have hy₀ : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy]; norm_num)
  have hxy : ‖x‖ • y=x := by unfold y; rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  calc
    _ = ‖x‖^(p-(j:ℝ))*‖iteratedFDeriv ℝ j f y‖ := by
      simpa only [hxy] using signed_incr_restore_homogeneous_jets f p hf hfhom j ‖x‖ hr y hy₀
    _ ≤ _ := by
      rw [mul_comm (max C 0)]
      exact mul_le_mul_of_nonneg_left ((hC y (by simpa [mem_sphere,dist_zero_right] using hy)).trans
        (le_max_left _ _)) (by positivity)

/-- The radial powers in the inner and outer portions of the regularized
Coulomb force have derivative order `p + 1 - j`. -/
theorem signed_incr_restore_radial_power_jets (p : ℝ) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Pos, x ≠ 0 →
      ‖iteratedFDeriv ℝ j (fun y : Pos => ‖y‖^p • y) x‖ ≤ C*‖x‖^(p+1-(j:ℝ)) := by
  refine signed_incr_restore_homogeneous_bound (fun y : Pos => ‖y‖^p • y) (p+1) ?_ ?_ j
  · intro x hx
    have hx₀ : x ≠ 0 := hx
    exact (((contDiffAt_norm ℝ hx₀).rpow_const_of_ne (norm_ne_zero_iff.mpr hx₀)).smul
      contDiffAt_id).contDiffWithinAt
  · intro t ht x hx
    simp only [norm_smul,Real.norm_of_nonneg ht.le,Real.mul_rpow ht.le (norm_nonneg x),
      smul_smul,Real.rpow_add ht,Real.rpow_one]
    rw [show t^p*‖x‖^p*t=t^p*t*‖x‖^p by ring]

/-- The norm derivatives on the unit transition annulus have a
radius-independent constant after accounting for their homogeneity. -/
theorem signed_incr_restore_norm_jets (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Pos, x ≠ 0 →
      ‖iteratedFDeriv ℝ j (fun y : Pos => ‖y‖) x‖ ≤ C*‖x‖^((1:ℝ)-(j:ℝ)) := by
  refine signed_incr_restore_homogeneous_bound (fun y : Pos => ‖y‖) 1 ?_ ?_ j
  · intro x hx
    exact (contDiffAt_norm ℝ (show x ≠ 0 from hx)).contDiffWithinAt
  · intro t ht x hx
    rw [norm_smul,Real.norm_of_nonneg ht.le,Real.rpow_one,smul_eq_mul]

end ChaosF.S7
