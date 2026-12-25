module

public import ChaosF.Section7.Proofs.SignedIncrNormalizedRowJets
public import ChaosF.Section7.Proofs.SignedIncrRowFreezeVelocity

@[expose] public section
namespace ChaosF.S7
open Set Metric S6
open scoped NNReal

noncomputable def signedIncrNormalizedRow (φ : ℝ → ℝ) (rf rv v : ℝ) (z : Pos) : ℝ :=
  (1+‖z‖^2)^(-(3/2:ℝ))+
    (φ (‖z‖/rf)+(1-φ (‖z‖/rf))*φ (‖z‖/rv)*v)*(1+‖z‖^2)^(-(1:ℝ))

/-- Exact physical scaling of the velocity-frozen row integrand. -/
theorem signed_incr_row_normalized_eq (F : Pred) (N : ℕ) (x v : Pos)
    (hR : 0<scRf N) (hf : 0<scYf N) (hv : 0<scYv N) :
    let R := scRf N
    signedRowDensity F N x v = (R^3)⁻¹*signedIncrNormalizedRow F.P.φ
      (scYf N/R) (scYv N/R) (F.P.φ (‖v‖/scUv N)) (R⁻¹ • x) := by
  let R := scRf N
  let z := R⁻¹ • x
  have hR' : 0<R := hR
  have hz : ‖z‖=‖x‖/R := by unfold z; rw [norm_smul,norm_inv,Real.norm_of_nonneg hR.le,div_eq_mul_inv,mul_comm]
  have hNf : ‖z‖/(scYf N/R)=‖x‖/scYf N := by rw [hz]; field_simp [hR'.ne',hf.ne'] <;> ring
  have hNv : ‖z‖/(scYv N/R)=‖x‖/scYv N := by rw [hz]; field_simp [hR'.ne',hv.ne'] <;> ring
  have hN : R^2+‖x‖^2=R^2*(1+‖z‖^2) := by rw [hz]; field_simp [hR'.ne']<;> ring
  have hb : 0 < 1+‖z‖^2 := by positivity
  have hr : (R^2)^((3:ℝ)/2)=R^3 := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hR.le,←Real.rpow_natCast]
    congr 1
    norm_num
  change ((R^2+‖x‖^2)^(3/2:ℝ))⁻¹+F.Psi N x v/(R*(R^2+‖x‖^2)) =
    (R^3)⁻¹*signedIncrNormalizedRow F.P.φ (scYf N/R) (scYv N/R) (F.P.φ (‖v‖/scUv N)) z
  unfold signedIncrNormalizedRow Pred.Psi
  rw [hN,Real.mul_rpow (sq_nonneg R) hb.le,hr,hNf,hNv,
    Real.rpow_neg hb.le,Real.rpow_neg_one,mul_inv]
  field_simp [hR'.ne',hb.ne',(Real.rpow_pos_of_pos hb (3/2)).ne']
  <;> ring

/-- Replacing a row's actual spatial path by a nearby affine path
pays the distance in mesh units, against the inverse-cube row only. -/
theorem signed_incr_affine_row_spatial_error (P : Prof) (hP : P.Ok) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Pred} {N : ℕ}, F.P=P →
      ∀ x y X v : Pos, 0<scRf N → scRf N ≤ scYf N → scRf N ≤ scYv N →
      ‖x-X‖ ≤ B*scRf N → ‖y-X‖ ≤ B*scRf N →
      |signedRowDensity F N x v-signedRowDensity F N y v| ≤ C*(‖x-y‖/scRf N)*((scRf N+‖X‖)^3)⁻¹ := by
  obtain ⟨C,hC,hjets⟩ := signed_incr_normalized_row_jets P.φ hP.φ B hB
  refine ⟨C,hC,?_⟩
  intro F N hP' x y X v hR hRf hRv hx hy
  let R := scRf N
  have hR' : 0<R := hR
  let x' := R⁻¹ • x
  let y' := R⁻¹ • y
  let X' := R⁻¹ • X
  let W := (1+‖X'‖)^(-(3:ℝ))
  let K := signedIncrNormalizedRow P.φ (scYf N/R) (scYv N/R) (P.φ (‖v‖/scUv N))
  have h₁ : 1 ≤ scYf N/R := (one_le_div hR).2 hRf
  have h₂ : 1 ≤ scYv N/R := (one_le_div hR).2 hRv
  obtain ⟨hK,hKj⟩ := hjets _ _ _ h₁ h₂ (hP.φ.range _)
  have hnorm (z w : Pos) :
      ‖R⁻¹ • z-R⁻¹ • w‖ = ‖z-w‖/R := by
    rw [←smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le),div_eq_mul_inv,mul_comm]
  have hx' : x' ∈ closedBall X' B := by
    apply mem_closedBall.mpr
    rw [dist_eq_norm,hnorm]
    exact (div_le_iff₀ hR).2 hx
  have hy' : y' ∈ closedBall X' B := by
    apply mem_closedBall.mpr
    rw [dist_eq_norm,hnorm]
    exact (div_le_iff₀ hR).2 hy
  have hKd (z : Pos) (hz : z ∈ closedBall X' B) : ‖fderiv ℝ K z‖ ≤ C*W := by
    have hh := hKj z X' (mem_closedBall.mp hz) 1 (by norm_num) (by norm_num)
    rw [norm_iteratedFDeriv_one] at hh
    exact hh
  have hfd (z : Pos) : HasFDerivAt K (fderiv ℝ K z) z := (hK.differentiable (by norm_num) z).hasFDerivAt
  have hLip := (convex_closedBall X' B).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hfd z).hasFDerivWithinAt) hKd hy' hx'
  have hxe : signedRowDensity F N x v=(R^3)⁻¹*K x' := by
    simpa only [hP'] using signed_incr_row_normalized_eq F N x v hR (hR.trans_le hRf) (hR.trans_le hRv)
  have hye : signedRowDensity F N y v=(R^3)⁻¹*K y' := by
    simpa only [hP'] using signed_incr_row_normalized_eq F N y v hR (hR.trans_le hRf) (hR.trans_le hRv)
  have hk : |K x'-K y'| ≤ C*W*(‖x-y‖/R) := by
    rw [hnorm] at hLip
    exact hLip
  have hW : W=(R^3)*((R+‖X‖)^3)⁻¹ := by
    unfold W X'
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le),Real.rpow_neg (by positivity)]
    change ((1 + R⁻¹ * ‖X‖) ^ 3)⁻¹ = R^3 * ((R+‖X‖)^3)⁻¹
    have he : 1+R⁻¹*‖X‖=(R+‖X‖)/R := by
      rw [add_div,div_self hR'.ne',div_eq_mul_inv,mul_comm ‖X‖]
    rw [he]
    rw [show ((R+‖X‖)/R)^(3:ℝ)=((R+‖X‖)/R)^3 from Real.rpow_natCast _ 3]
    rw [div_pow,inv_div,div_eq_mul_inv]
  rw [hxe,hye,←mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (R^3)⁻¹)]
  exact (mul_le_mul_of_nonneg_left hk (by positivity)).trans_eq (by
    rw [hW]
    field_simp [hR'.ne']
    <;> ring)

end ChaosF.S7
