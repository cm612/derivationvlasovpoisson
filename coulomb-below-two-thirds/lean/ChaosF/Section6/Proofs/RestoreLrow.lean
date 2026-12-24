module

public import ChaosF.Section6.Proofs.RestoreRowKernel
public import ChaosF.Section6.Proofs.GuardIntegrals

@[expose] public section
namespace ChaosF.S6

open Set MeasureTheory ChaosF.Proofs
open scoped NNReal
set_option backward.isDefEq.respectTransparency false

private noncomputable def restoreRowFn {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N)
    (i k : Fin N) (u : ℝ) : ℝ :=
  let R := scRf N
  let x := (F.rel s Z i k u).1
  let v := (F.rel s Z i k F.α).2
  ((R^2+‖x‖^2)^(3/2:ℝ))⁻¹ + F.Psi N x v*(R*(R^2+‖x‖^2))⁻¹

private theorem restore_row_integrable {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hP : F.P.Ok) (i k : Fin N) (hR : 0 < scRf N) :
    IntegrableOn (restoreRowFn (F:=F) s Z i k) (Icc F.α F.θ) := by
  let J := Icc F.α F.θ
  let x (u : ℝ) := (F.rel s Z i k u).1
  let v := (F.rel s Z i k F.α).2
  let R := scRf N
  let a (u : ℝ) := F.P.φ (‖x u‖/scYf N)
  let b (u : ℝ) := F.P.φ (‖x u‖/scYv N)
  let c := F.P.φ (‖v‖/scUv N)
  let r (u : ℝ) := R^2+‖x u‖^2
  have hx : ContinuousOn x J := (guard_rel_cont s Z P Bs T pad Cf cf h i k).fst
  have hr : ContinuousOn r J := continuousOn_const.add (hx.norm.pow 2)
  have hpos (u : ℝ) : 0 < r u := by unfold r R; positivity
  have hφ := hP.φ.smooth.continuous
  have ha : ContinuousOn a J := hφ.comp_continuousOn (hx.norm.div_const _)
  have hb : ContinuousOn b J := hφ.comp_continuousOn (hx.norm.div_const _)
  have hψ : ContinuousOn (fun u => F.Psi N (x u) v) J := by
    change ContinuousOn (fun u => a u+(1-a u)*b u*c) J
    exact ha.add (((continuousOn_const.sub ha).mul hb).mul continuousOn_const)
  have hH : ContinuousOn (fun u => ((r u)^(3/2:ℝ))⁻¹) J := by
    apply ContinuousOn.inv₀ (hr.rpow_const (fun u _ => Or.inl (hpos u).ne'))
    exact fun u _ => (Real.rpow_pos_of_pos (hpos u) _).ne'
  have hG : ContinuousOn (fun u => (R*r u)⁻¹) J :=
    (continuousOn_const.mul hr).inv₀ (fun u _ => (mul_pos hR (hpos u)).ne')
  exact (hH.add (hψ.mul hG)).integrableOn_Icc

theorem restore_Lrow_price {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N)
    (ξ ξ' : Fin N → Pos) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hP : F.P.Ok) {L : ℝ≥0} (hL : LipschitzWith L F.P.φ)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2)
    (hξ : ∀ l, ‖ξ l‖ ≤ 1) (hξ' : ∀ l, ‖ξ' l‖ ≤ 1) (i k : Fin N)
    (hR : 0 < scRf N) (hτ : 0 < scTau N)
    (hRf : scRf N ≤ scYf N) (hRv : scRf N ≤ scYv N) (hVU : scYv N ≤ scUv N) :
    |F.Lrow s (shift Zh ξ) i k - F.Lrow s (shift Zh ξ') i k| ≤
      (162000+8400*(L:ℝ))*F.Bw s Zh (Icc F.α F.θ) i k := by
  let Z := shift Zh ξ
  let Z' := shift Zh ξ'
  let f := restoreRowFn (F:=F) s Z i k
  let g := restoreRowFn (F:=F) s Z' i k
  let J := Icc F.α F.θ
  let R := scRf N
  let b (u : ℝ) := ((R+‖(F.rel s Zh i k u).1‖)^3)⁻¹
  let C := 162000+8400*(L:ℝ)
  let q := charge N*scTau N
  have hq : 0 ≤ q := by unfold q charge; positivity
  have hf : IntegrableOn f J := restore_row_integrable s Z P Bs T pad Cf cf h hP i k hR
  have hg : IntegrableOn g J := restore_row_integrable s Z' P Bs T pad Cf cf h hP i k hR
  have hb : IntegrableOn b J := guard_B_int s Zh P Bs T pad Cf cf h i k hR
  have hpt (u : ℝ) (hu : u ∈ J) : |f u-g u| ≤ C*b u := by
    have hx := (norm_fst_le _).trans (nc_shift_bound s P Bs T pad Cf cf h hexp Zh ξ hξ i k u hu)
    have hy := (norm_fst_le _).trans (nc_shift_bound s P Bs T pad Cf cf h hexp Zh ξ' hξ' i k u hu)
    have hV (η : Fin N → Pos) (hη : ∀ l, ‖η l‖ ≤ 1) :
        |‖(F.rel s (shift Zh η) i k F.α).2‖-‖(F.rel s Zh i k F.α).2‖| ≤ 4*R :=
      (abs_norm_sub_norm_le _ _).trans ((norm_snd_le _).trans
        (nc_shift_bound s P Bs T pad Cf cf h hexp Zh η hη i k F.α ⟨le_rfl,h.ok.order⟩))
    have hv : |‖(F.rel s Z i k F.α).2‖-‖(F.rel s Z' i k F.α).2‖| ≤ 8*R := by
      have h₁ := hV ξ hξ
      have h₂ := hV ξ' hξ'
      have hh := abs_sub_le ‖(F.rel s Z i k F.α).2‖ ‖(F.rel s Zh i k F.α).2‖ ‖(F.rel s Z' i k F.α).2‖
      rw [abs_sub_comm ‖(F.rel s Zh i k F.α).2‖ ‖(F.rel s Z' i k F.α).2‖] at hh
      linarith
    exact restore_row_kernel_diff F hP hL R _ _ _ _ _ hR hRf hRv hVU hx hy hv
  have hI : |(∫ u in J,f u)-(∫ u in J,g u)| ≤ C*∫ u in J,b u := by
    rw [←integral_sub hf hg,←integral_const_mul]
    calc
      _ ≤ ∫ u in J, |f u-g u| := by rw [←Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ _ := setIntegral_mono_on (hf.sub hg).abs (hb.const_mul C) measurableSet_Icc hpt
  have he (Z₀ : Config N) : F.Lrow s Z₀ i k = q*∫ u in J, restoreRowFn (F := F) s Z₀ i k u := by
    unfold Pred.Lrow
    rw [intervalIntegral.integral_of_le h.ok.order,←integral_Icc_eq_integral_Ioc]
    simp only [q,J,restoreRowFn,div_eq_mul_inv]
  rw [he,he]
  change |q*(∫ u in J,f u)-q*(∫ u in J,g u)| ≤ _
  rw [←mul_sub,abs_mul,abs_of_nonneg hq]
  exact (mul_le_mul_of_nonneg_left hI hq).trans_eq (by unfold Pred.Bw C b R J q; ring)

end ChaosF.S6
