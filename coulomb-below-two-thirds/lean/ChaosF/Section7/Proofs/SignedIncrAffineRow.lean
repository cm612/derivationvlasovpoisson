module

public import ChaosF.Section7.Proofs.SignedIncrAffineRowKernel
public import ChaosF.Section7.Proofs.SignedIncrMarkerPathError
public import ChaosF.Section7.Proofs.SignedIncrWeightedJet
public import ChaosF.Section7.Proofs.SignedIncrMeasurableJets

@[expose] public section
namespace ChaosF.S7
open Set Metric MeasureTheory S6 ChaosF.Proofs
open scoped NNReal ContDiff

/-- The row with launch-affine reference positions and coarse velocity
in the switch. Both replacements are paid before differentiating. -/
noncomputable def signedIncrAffineLrow {F : Pred} {N : ℕ} (s : ℝ)
    (Zh : Config N) (ξ : Fin N → Pos) (i k : Fin N) : ℝ :=
  charge N*scTau N*∫ t in F.α..F.θ,
    signedRowDensity F N ((F.rel s Zh i k t).1+scRf N • (ξ k-ξ i)) (F.rel s Zh i k F.α).2

theorem signed_incr_affine_lrow_compare (P : Prof) (hP : P.Ok) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N)
    (ξ : Fin N → Pos) (hξ : ∀ k, ‖ξ k‖ ≤ 1) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup s P Bs T pad Cf cf N) (K : ℝ≥0) (hK : LipschitzWith K F.P.φ)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
    (hR : 0<scRf N) (hf : scRf N ≤ scYf N) (hy : scRf N ≤ scYv N)
    (hu : 0<scUv N) (i k : Fin N),
    |F.Lrow s (shift Zh ξ) i k-signedIncrAffineLrow (F:=F) s Zh ξ i k| ≤ (1400*(K:ℝ)*(scYv N/scUv N)+C*(4*Cf*scTau N^2))*F.Bw s Zh (Icc F.α F.θ) i k := by
  obtain ⟨C,hC,hc⟩ := signed_incr_affine_row_spatial_error P hP 4 (by norm_num)
  refine ⟨C,hC,?_⟩
  intro F N s Zh ξ hξ Bs T pad Cf cf h K hK hexp hR hf hy hu i k
  let R := scRf N
  let J := Icc F.α F.θ
  let Z := shift Zh ξ
  let X := fun t => (F.rel s Zh i k t).1
  let Y := fun t => (F.rel s Z i k t).1
  let Y' := fun t => X t+R • (ξ k-ξ i)
  let V := (F.rel s Zh i k F.α).2
  let v := (F.rel s Z i k F.α).2
  let W := fun t => ((R+‖X t‖)^3)⁻¹
  let A := 1400*(K:ℝ)*(scYv N/scUv N)+C*(4*Cf*scTau N^2)
  have hCf : 0 ≤ Cf := h.env.data.C_pos.le
  have hYv : 0 ≤ scYv N := by unfold scYv powScale; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  have hpF : F.P.Ok := h.prof.symm ▸ hP
  have hv : ‖v-V‖ ≤ 4*R := (norm_snd_le _).trans
    (nc_shift_bound s P Bs T pad Cf cf h hexp Zh ξ hξ i k F.α
      ⟨le_rfl,h.ok.order⟩)
  have hXc : ContinuousOn X J := (guard_rel_cont s Zh P Bs T pad Cf cf h i k).fst
  have hYc : ContinuousOn Y J := (guard_rel_cont s Z P Bs T pad Cf cf h i k).fst
  have hYc' : ContinuousOn Y' J := hXc.add continuousOn_const
  have h₁ := ((signed_row_density_continuous F hpF N hR v).comp_continuousOn hYc).integrableOn_Icc (μ:=volume)
  have h₂ := ((signed_row_density_continuous F hpF N hR V).comp_continuousOn hYc').integrableOn_Icc (μ:=volume)
  have hW : IntegrableOn W J := guard_B_int s Zh P Bs T pad Cf cf h i k hR
  have hpt (t : ℝ) (ht : t ∈ J) :
      ‖signedRowDensity F N (Y t) v-signedRowDensity F N (Y' t) V‖ ≤ A*W t := by
    have ht' : t ∈ Icc F.α F.θ := ht
    have hYx : ‖Y t-X t‖ ≤ 4*R := (norm_fst_le _).trans
      (nc_shift_bound s P Bs T pad Cf cf h hexp Zh ξ hξ i k t ht')
    have hYx' : ‖Y' t-X t‖ ≤ 4*R := by
      unfold Y'
      rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hR.le]
      have hh : ‖ξ k-ξ i‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hξ i,hξ k])
      exact (mul_le_mul_of_nonneg_left hh hR.le).trans (by change R*2 ≤ 4*R; linarith [hR.le])
    have hdist : ‖Y t-Y' t‖ ≤ 4*Cf*R*scTau N^2 := by
      have hwin : |t-s| ≤ scTau N := abs_le.mpr ⟨by linarith [h.ok.length,h.mem.2,ht.1],by linarith [h.ok.length,h.mem.1,ht.2]⟩
      have hb (l : Fin N) :
          ‖(F.path s Z l t).1-(F.path s Zh l t).1-(-(R • ξ l))‖ ≤ 2*Cf*R*scTau N^2 := by
        have hh := signed_incr_launch_translation s t P Bs T pad Cf cf h hexp ht' (Zh l) (-(R • ξ l))
        change ‖(F.path s Z l t).1-(F.path s Zh l t).1-(-(R • ξ l))‖ ≤ _ at hh
        have hnorm : ‖-(R • ξ l)‖ ≤ R := by
          rw [norm_neg,norm_smul,Real.norm_of_nonneg hR.le]
          exact mul_le_of_le_one_right hR.le (hξ l)
        exact hh.trans (mul_le_mul (mul_le_mul_of_nonneg_left hnorm (by positivity))
          (pow_le_pow_left₀ (abs_nonneg _) hwin 2) (by positivity) (by positivity))
      have he : Y t-Y' t=
          ((F.path s Z i t).1-(F.path s Zh i t).1-(-(R • ξ i)))-
          ((F.path s Z k t).1-(F.path s Zh k t).1-(-(R • ξ k))) := by
        simp only [Y,Y',X,Pred.rel,Prod.fst_sub,smul_sub]
        abel
      rw [he]
      exact (norm_sub_le _ _).trans ((add_le_add (hb i) (hb k)).trans_eq (by ring))
    have hd : ‖Y t-Y' t‖/R ≤ 4*Cf*scTau N^2 :=
      (div_le_iff₀ hR).2 (hdist.trans_eq (by ring))
    rw [Real.norm_eq_abs]
    have ht₁ := signed_incr_row_freeze_velocity_density F hpF K hK hR hy hu _ _ _ _ hYx hv
    have ht₂ := hc h.prof (Y t) (Y' t) (X t) V hR hf hy hYx hYx'
    have hsum := (abs_sub_le (signedRowDensity F N (Y t) v)
      (signedRowDensity F N (Y t) V) (signedRowDensity F N (Y' t) V)).trans
      (add_le_add ht₁ (ht₂.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hC) (by positivity))))
    exact hsum.trans_eq (by unfold A W; ring)
  unfold Pred.Lrow signedIncrAffineLrow Pred.Bw
  rw [intervalIntegral.integral_of_le h.ok.order,intervalIntegral.integral_of_le h.ok.order,
    ←integral_Icc_eq_integral_Ioc,←integral_Icc_eq_integral_Ioc]
  change |(charge N*scTau N)*(∫ t in J,signedRowDensity F N (Y t) v)-
      (charge N*scTau N)*(∫ t in J,signedRowDensity F N (Y' t) V)| ≤ A*((charge N*scTau N)*(∫ t in J,W t))
  have hq : 0 ≤ charge N*scTau N := by unfold charge scTau powScale; positivity
  have hi₁ : Integrable (fun t => signedRowDensity F N (Y t) v) (volume.restrict J) := h₁
  have hi₂ : Integrable (fun t => signedRowDensity F N (Y' t) V) (volume.restrict J) := h₂
  have hsub : (∫ t in J,signedRowDensity F N (Y t) v-signedRowDensity F N (Y' t) V) =
      (∫ t in J,signedRowDensity F N (Y t) v)-(∫ t in J,signedRowDensity F N (Y' t) V) :=
    integral_sub hi₁ hi₂
  rw [←mul_sub,←hsub,abs_mul,abs_of_nonneg hq]
  have hb := norm_integral_le_of_norm_le (hW.const_mul A) (f := fun t =>
      signedRowDensity F N (Y t) v-signedRowDensity F N (Y' t) V) (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hpt t ht)
  change |∫ t in J,signedRowDensity F N (Y t) v-signedRowDensity F N (Y' t) V| ≤
    ∫ t in J,A*W t at hb
  refine (mul_le_mul_of_nonneg_left hb hq).trans_eq ?_
  rw [integral_const_mul]
  ring

end ChaosF.S7
