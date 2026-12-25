module

public import ChaosF.Section7.Proofs.SignedIncrAffineIntegralJets
public import ChaosF.Section7.Proofs.SignedIncrAffineRow
public import ChaosF.Section7.Proofs.SignedIncrAffineRowKernel
public import ChaosF.Section6.Proofs.XvalMeas

@[expose] public section
namespace ChaosF.S7
open Set Metric MeasureTheory S6 ChaosF.Proofs
open scoped ContDiff

/-- The affine row has the required two offset derivatives, bounded by
the physical inverse-cube row even though the values have a
slower tail. -/
theorem signed_incr_affine_lrow_jets (P : Prof) (hP : P.Ok) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N)
    (ξ : Fin N → Pos) (hξ : ∀ k, ‖ξ k‖ ≤ 1) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup s P Bs T pad Cf cf N)
    (hR : 0<scRf N) (hf : scRf N ≤ scYf N) (hv : scRf N ≤ scYv N)
    (e i k : Fin N),
    let G := fun x => signedIncrAffineLrow (F:=F) s Zh (Function.update ξ e x) i k
    ContDiffOn ℝ 2 G (ball (0:Pos) 3) ∧
      ∀ x ∈ ball (0:Pos) 3, ∀ j : ℕ, 1 ≤ j → j ≤ 2 →
        ‖iteratedFDeriv ℝ j G x‖ ≤ C*F.Bw s Zh (Icc F.α F.θ) i k := by
  obtain ⟨C,hC,hJ⟩ := signed_incr_affine_integral_jets P.φ hP.φ 5 (by norm_num)
  refine ⟨C,hC,?_⟩
  intro F N s Zh ξ hξ Bs T pad Cf cf h hR hf hv e i k
  let R := scRf N
  let J := Icc F.α F.θ
  let μ := (volume : Measure ℝ).restrict J
  let X := fun t => R⁻¹ • (xvRel (F:=F) s i k (Zh,t)).1
  let q : ℝ := (if k=e then 1 else 0)-(if i=e then 1 else 0)
  let d := (if k=e then 0 else ξ k)-(if i=e then 0 else ξ i)
  let v := P.φ (‖(F.rel s Zh i k F.α).2‖/scUv N)
  let K := signedIncrNormalizedRow P.φ (scYf N/R) (scYv N/R) v
  let H := fun x : Pos => ∫ t,K (q • x+(X t+d)) ∂μ
  let A := (charge N*scTau N)*(R^3)⁻¹
  have hA : 0 ≤ A := by unfold A charge scTau powScale; positivity
  have hq : |q| ≤ 1 := by unfold q; split_ifs <;> norm_num
  have hd : ‖d‖ ≤ 2 := by
    unfold d
    refine (norm_sub_le _ _).trans ?_
    split_ifs <;> (try simp only [norm_zero]) <;> linarith [hξ k,hξ i]
  have hqd (x : Pos) (hx : x ∈ ball (0:Pos) 3) : ‖q • x+d‖ ≤ 5 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    have hx' : ‖x‖ ≤ 3 := (by simpa [mem_ball,dist_zero_right] using hx : ‖x‖<3).le
    have hh := (mul_le_of_le_one_left (norm_nonneg x) hq).trans hx'
    linarith
  haveI : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hXm : Measurable X := ((xv_rel_meas s i k P Bs T pad Cf cf h).fst.comp
    (measurable_const.prodMk measurable_id)).const_smul R⁻¹
  have hrf : 1 ≤ scYf N/R := (one_le_div hR).2 hf
  have hrv : 1 ≤ scYv N/R := (one_le_div hR).2 hv
  obtain ⟨hH,hHd⟩ := hJ _ _ v hrf hrv (hP.φ.range _) μ X hXm q hq d hqd
  have hXe (t : ℝ) (ht : t ∈ J) :
      X t=R⁻¹ • (F.rel s Zh i k t).1 := by
    unfold X
    rw [xv_rel_eq s i k (Zh,t) ⟨h.ok.start.trans ht.1,ht.2.trans h.ok.stop⟩]
  have hqd' (x : Pos) :
      q • x+d=Function.update ξ e x k-Function.update ξ e x i := by
    unfold q d
    by_cases hk : k=e <;> by_cases hi : i=e <;>
      simp [hk,hi,Function.update_of_ne] <;> abel
  have hP' : F.P.φ=P.φ := congrArg Prof.φ h.prof
  have hRe (x : Pos) (t : ℝ) (ht : t ∈ J) :
      signedRowDensity F N ((F.rel s Zh i k t).1+R •
        (Function.update ξ e x k-Function.update ξ e x i)) (F.rel s Zh i k F.α).2 =
      (R^3)⁻¹*K (q • x+(X t+d)) := by
    rw [signed_incr_row_normalized_eq F N _ _ hR (hR.trans_le hf) (hR.trans_le hv)]
    rw [hP',hXe t ht,smul_add,smul_smul,inv_mul_cancel₀ hR.ne',one_smul,←hqd' x]
    congr 2
    abel
  have hE : (fun x => signedIncrAffineLrow (F:=F) s Zh (Function.update ξ e x) i k) =
      fun x => A • H x := by
    funext x
    unfold signedIncrAffineLrow
    change (charge N*scTau N)*(∫ t in F.α..F.θ,
      signedRowDensity F N ((F.rel s Zh i k t).1+R •
        (Function.update ξ e x k-Function.update ξ e x i)) (F.rel s Zh i k F.α).2) =
      ((charge N*scTau N)*(R^3)⁻¹)*(∫ t,K (q • x+(X t+d)) ∂μ)
    rw [intervalIntegral.integral_of_le h.ok.order,←integral_Icc_eq_integral_Ioc]
    conv_rhs => rw [mul_assoc,←integral_const_mul]
    exact congrArg ((charge N*scTau N)*·) (setIntegral_congr_fun measurableSet_Icc (hRe x))
  have hW (t : ℝ) (ht : t ∈ J) :
      (R^3)⁻¹*(1+‖X t‖)^(-(3:ℝ)) = ((R+‖(F.rel s Zh i k t).1‖)^3)⁻¹ := by
    rw [hXe t ht,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le),Real.rpow_neg (by positivity)]
    let y := ‖(F.rel s Zh i k t).1‖
    change (R^3)⁻¹*((1+R⁻¹*y)^(3:ℝ))⁻¹=((R+y)^3)⁻¹
    have he : 1+R⁻¹*y=(R+y)/R := by rw [add_div,div_self hR.ne',div_eq_mul_inv,mul_comm y]
    rw [he,show ((R+y)/R)^(3:ℝ)=((R+y)/R)^3 from Real.rpow_natCast _ 3,
      div_pow,inv_div,div_eq_mul_inv,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hR.ne'),one_mul]
  have hPaid : A*(∫ t, (1+‖X t‖)^(-(3:ℝ)) ∂μ) = F.Bw s Zh J i k := by
    unfold A Pred.Bw
    rw [mul_assoc,←integral_const_mul]
    congr 1
    exact setIntegral_congr_fun measurableSet_Icc hW
  dsimp only
  rw [hE]
  refine ⟨hH.const_smul A,?_⟩
  intro x hx j hj hj'
  have hCj : ContDiffAt ℝ (j:ℕ) H x := (hH.of_le (by exact_mod_cast hj')).contDiffAt (isOpen_ball.mem_nhds hx)
  rw [iteratedFDeriv_const_smul_apply' hCj,norm_smul,Real.norm_of_nonneg hA]
  exact (mul_le_mul_of_nonneg_left (hHd x hx j hj hj') hA).trans_eq
    (by rw [←hPaid]; ring)

end ChaosF.S7
