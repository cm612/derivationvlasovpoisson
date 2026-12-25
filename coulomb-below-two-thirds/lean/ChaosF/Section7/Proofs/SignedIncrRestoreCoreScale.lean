module

public import ChaosF.Section7.Proofs.SignedIncrRestoreCoreUnitJets

@[expose] public section
namespace ChaosF.S7
open Set Metric CoulombCutoff S6
open scoped Topology

/-- Spatial jets through a dilation of the source and a scalar
multiplication of the output, on the punctured domain. -/
private theorem signed_incr_restore_dilation_norm (f : Pos → Pos)
    (hf : ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) f {x | x ≠ 0})
    (j : ℕ) (t c : ℝ) (ht : 0 < t) (hc : 0 ≤ c) (x : Pos) (hx : x ≠ 0) :
    ‖iteratedFDeriv ℝ j (fun y => c • f (t • y)) x‖ =
      c*t^j*‖iteratedFDeriv ℝ j f (t • x)‖ := by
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
  change iteratedFDerivWithin ℝ j (f ∘ g) U x =
    (iteratedFDerivWithin ℝ j f U (g x)).compContinuousLinearMap (fun _ => g) at hcomp
  rw [iteratedFDerivWithin_of_isOpen j hU hxU,iteratedFDerivWithin_of_isOpen j hU hgxU,hg] at hcomp
  let P := iteratedFDeriv ℝ j f (t • x)
  have hs : P.compContinuousLinearMap (fun _ => g)=t^j • P := by
    refine ContinuousMultilinearMap.ext fun v => ?_
    simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply,hg,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin,ContinuousMultilinearMap.smul_apply] using
      P.map_smul_univ (fun _ : Fin j => t) v
  have hAt : ContDiffAt ℝ (j:ℕ) (f ∘ g) x :=
    (((hf (g x) hgxU).contDiffAt (hU.mem_nhds hgxU)).of_le (by simp)).comp x g.contDiff.contDiffAt
  change ‖iteratedFDeriv ℝ j (fun y => c • (f ∘ g) y) x‖ = _
  rw [iteratedFDeriv_const_smul_apply' hAt,hcomp,hs,norm_smul,norm_smul,
    Real.norm_of_nonneg hc,Real.norm_of_nonneg (pow_nonneg ht.le _),mul_assoc]

/-- Uniform core derivative bounds at the physical smoothing scale. -/
theorem signed_incr_restore_core_scaled_jets (Cf : ℝ) (hCf : 0 ≤ Cf) (j : ℕ) (hj : j ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ζ : ℝ → ℝ), Cutoff ζ → CutoffBound Cf ζ →
      ∀ ε : ℝ, 0 < ε → ∀ x : Pos, x ≠ 0 →
      ‖iteratedFDeriv ℝ j (coreForce ζ ε) x‖ ≤
        C*((max ε ‖x‖)^(2+j))⁻¹*(1+(ε/‖x‖)^(sigmaStar+(j:ℝ)-1)) := by
  obtain ⟨C,hC,hunit⟩ := signed_incr_restore_core_unit_jets Cf hCf j hj
  refine ⟨C,hC,?_⟩
  intro ζ hζ hζB ε hε x hx
  let y := ε⁻¹ • x
  have hy : y ≠ 0 := smul_ne_zero (inv_ne_zero hε.ne') hx
  have hr := norm_pos_iff.mpr hx
  have hunitSmooth : ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) (coreForce ζ 1) {z | z ≠ 0} :=
    fun z hz => (restore_core_contDiffAt hζ one_pos hz).contDiffWithinAt
  have hEq : coreForce ζ ε = fun z => ε^(-(2:ℝ)) • coreForce ζ 1 (ε⁻¹ • z) :=
    funext (restore_core_scaling ζ hε)
  rw [hEq,signed_incr_restore_dilation_norm (coreForce ζ 1) hunitSmooth j _ _
    (inv_pos.mpr hε) (Real.rpow_nonneg hε.le _) x hx]
  change ε^(-(2:ℝ))*(ε⁻¹)^j*‖iteratedFDeriv ℝ j (coreForce ζ 1) y‖ ≤ _
  have hN : ‖y‖=‖x‖/ε := by
    unfold y
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hε.le),div_eq_inv_mul]
  have hmax : max 1 ‖y‖ = max ε ‖x‖/ε := by rw [hN,←max_div_div_right hε.le,div_self hε.ne']
  have hi : ‖y‖⁻¹=ε/‖x‖ := by rw [hN,inv_div]
  refine (mul_le_mul_of_nonneg_left (hunit ζ hζ hζB y hy) (by positivity)).trans_eq ?_
  rw [hmax,hi,div_pow,inv_div,Real.rpow_neg hε.le,Real.rpow_two,inv_pow]
  have hS : (ε^2)⁻¹*(ε^j)⁻¹*ε^(2+j)=1 := by
    rw [pow_add,←mul_inv,inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ hε.ne') (pow_ne_zero _ hε.ne'))]
  calc
    _ = ((ε^2)⁻¹*(ε^j)⁻¹*ε^(2+j))*
      (C*((max ε ‖x‖)^(2+j))⁻¹*(1+(ε/‖x‖)^(sigmaStar+(j:ℝ)-1))) := by
        rw [div_eq_mul_inv]
        ring
    _ = _ := by rw [hS,one_mul]

end ChaosF.S7
