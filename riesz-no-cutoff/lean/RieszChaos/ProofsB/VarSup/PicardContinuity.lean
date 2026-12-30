module

public import RieszChaos.ProofsB.VarSup.ScoreDirection

/-! # Parameter continuity of the velocity score -/

@[expose] public section

namespace RieszChaos.ProofsB

open Set
open scoped InnerProductSpace

private theorem varSup_phase_direction_continuous {ell : ℕ} {a A : ℝ}
    {f : ParameterSpace ell → Phase → ℝ}
    (hval : ∀ y, ContinuousOn (fun η => f η y) (doubledParameterBox a ell))
    (hc : ∀ η ∈ doubledParameterBox a ell, ContDiff ℝ 2 (f η))
    (h2 : ∀ η ∈ doubledParameterBox a ell, ∀ y, ‖iteratedFDeriv ℝ 2 (f η) y‖ ≤ A)
    (z w : Phase) :
    Continuous (fun η : doubledParameterBox a ell => fderiv ℝ (f η) z w) := by
  let X := doubledParameterBox a ell
  let F (s : ℝ) (η : X) := f η (z + s • w)
  let G (s : ℝ) (η : X) := fderiv ℝ (f η) (z + s • w) w
  have hF (s : ℝ) : Continuous (F s) :=
    continuousOn_iff_continuous_domRestrict.mp (hval _)
  have hG (s : ℝ) (η : X) : HasDerivAt (fun u => F u η) (G s η) s := by
    have hpath : HasDerivAt (fun u : ℝ => z + u • w) w s := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id s).smul_const w).const_add z
    exact (((hc η η.property).differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s hpath
  have hLip (s : ℝ) (η : X) : |G s η - G 0 η| ≤ (max A 0 * ‖w‖ ^ 2) * |s| := by
    have hd (y : Phase) : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 (f η)) y :=
      (hc η η.property).contDiffAt.differentiableAt_iteratedFDeriv (by norm_num)
    have hL := (convex_univ : Convex ℝ (univ : Set Phase)).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hd y) (fun y _ => by rw [norm_fderiv_iteratedFDeriv]; exact (h2 η η.property y).trans (le_max_left A 0))
      (mem_univ z) (mem_univ (z + s • w))
    let v : Fin 1 → Phase := fun _ => w
    have he := (iteratedFDeriv ℝ 1 (f η) (z + s • w) -
      iteratedFDeriv ℝ 1 (f η) z).le_opNorm v
    rw [sub_apply, iteratedFDeriv_one_apply, iteratedFDeriv_one_apply] at he
    simp only [v, Fin.prod_univ_one] at he
    have hb := he.trans (mul_le_mul_of_nonneg_right hL (norm_nonneg w))
    simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hb
    simpa only [G, zero_smul, add_zero] using hb.trans_eq (by ring)
  have h := varSup_uniform_parameter_derivative F G (by norm_num : 0 < (1 : ℝ))
    (by positivity : 0 ≤ max A 0 * ‖w‖ ^ 2) (fun s _ => hF s)
    (fun s _ η => hG s η) (fun s _ η => hLip s η)
  simpa only [G, zero_smul, add_zero] using h

theorem varSup_velocity_param_continuous {ell : ℕ} {a D A t : ℝ}
    {g : ParameterSpace ell → ℝ → Phase → ℝ}
    (hp : ∀ η ∈ doubledParameterBox a ell, ∀ z, 0 < g η t z)
    (hc : ∀ η ∈ doubledParameterBox a ell, ContDiff ℝ 2 (g η t))
    (h2 : ∀ η ∈ doubledParameterBox a ell, ∀ z, ‖iteratedFDeriv ℝ 2 (g η t) z‖ ≤ A)
    (hj : VarSupLogJets (fun η => g η t) a D) (z : Phase) :
    ContinuousOn (fun η => velocityScore (g η) t z) (doubledParameterBox a ell) := by
  let X := doubledParameterBox a ell
  have hval (y : Phase) : ContinuousOn (fun η => g η t y) X :=
    (Real.continuous_exp.comp_continuousOn (hj y).1.continuousOn).congr (fun η hη => (Real.exp_log (hp η hη y)).symm)
  rw [continuousOn_iff_continuous_domRestrict]
  have hcoord (i : Fin 3) : Continuous (fun η : X => velocityScore (g η) t z i) := by
    let w : Pos := EuclideanSpace.single i 1
    have hd := varSup_phase_direction_continuous hval hc h2 z (0, w)
    have hpos : ∀ η : X, g η t z ≠ 0 := fun η => (hp η η.property z).ne'
    have hv : Continuous (fun η : X => g η t z) :=
      continuousOn_iff_continuous_domRestrict.mp (hval z)
    refine (hd.div hv hpos).congr fun η => ?_
    have hφ : HasFDerivAt (fun u : Pos => (z.1, u)) (ContinuousLinearMap.inr ℝ Pos Pos) z.2 :=
      hasFDerivAt_prodMk_right z.1 z.2
    have hphase := ((hc η η.property).differentiable (by simp) (z.1, z.2)).hasFDerivAt
    have hg : HasFDerivAt (fun u : Pos => g η t (z.1, u))
        ((fderiv ℝ (g η t) (z.1, z.2)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) z.2 :=
      hphase.comp z.2 hφ
    have hlog := hg.log (by simpa using hpos η)
    unfold velocityScore gradient
    rw [ite_eq_right (hpos η), hlog.fderiv]
    have he : ⟪(InnerProductSpace.toDual ℝ Pos).symm
        ((g η t (z.1, z.2))⁻¹ • (fderiv ℝ (g η t) (z.1, z.2)).comp
          (ContinuousLinearMap.inr ℝ Pos Pos)), w⟫_ℝ =
        fderiv ℝ (g η t) z (0, w) / g η t z := by
      rw [InnerProductSpace.toDual_symm_apply]
      change (g η t z)⁻¹ * fderiv ℝ (g η t) z (0, w) = _
      rw [div_eq_mul_inv, mul_comm]
    simpa [w, EuclideanSpace.inner_single_right] using he.symm
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp
    (continuous_pi hcoord)

end RieszChaos.ProofsB
