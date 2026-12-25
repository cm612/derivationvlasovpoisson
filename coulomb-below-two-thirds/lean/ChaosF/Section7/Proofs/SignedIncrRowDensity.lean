module

public import ChaosF.Section7.Proofs.SignedIncrGateRowSum

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs

/-- The scalar integrand of the selection row on one actual array. -/
noncomputable def signedRowDensity (F : Pred) (N : ℕ) (x v : Pos) : ℝ :=
  let R := scRf N
  ((R^2+‖x‖^2)^(3/2:ℝ))⁻¹+F.Psi N x v/(R*(R^2+‖x‖^2))

theorem signed_row_density_nonneg (F : Pred) (hP : F.P.Ok) (N : ℕ)
    (hR : 0< scRf N) (x v : Pos) : 0 ≤ signedRowDensity F N x v := by
  unfold signedRowDensity
  exact add_nonneg (by positivity) (div_nonneg (guard_psi_bounds F N hP _ _).1 (by positivity))

theorem signed_row_density_continuous (F : Pred) (hP : F.P.Ok) (N : ℕ)
    (hR : 0< scRf N) (v : Pos) : Continuous (fun x => signedRowDensity F N x v) := by
  let R := scRf N
  have hR' : 0< R := hR
  have hφ (d : ℝ) : Continuous (fun x : Pos => F.P.φ (‖x‖/d)) :=
    hP.φ.smooth.continuous.comp (continuous_norm.div_const d)
  have hψ : Continuous (fun x : Pos => F.Psi N x v) := by
    unfold Pred.Psi
    exact (hφ _).add (((continuous_const.sub (hφ _)).mul (hφ _)).mul continuous_const)
  have hy : Continuous (fun x : Pos => R^2+‖x‖^2) := continuous_const.add (continuous_norm.pow 2)
  have hnum : Continuous (fun x : Pos => ((R^2+‖x‖^2)^(3/2:ℝ))⁻¹) :=
    (hy.rpow_const (fun _ => Or.inr (by norm_num))).inv₀
      (fun _ => (Real.rpow_pos_of_pos (by positivity) _).ne')
  exact hnum.add (hψ.div (continuous_const.mul hy) (fun _ => by positivity))

/-- Uniform comparison of the full coarse inverse-cubic row with
the full selection row of any admissible array. -/
theorem signed_incr_fullBw_le_Lrow {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N)
    (ξ : Fin N → Pos) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2) (hξ : ∀ l, ‖ξ l‖≤1)
    (hR : 0< scRf N) (i k : Fin N) :
    F.Bw s Zh (Icc F.α F.θ) i k ≤ 125*F.Lrow s (shift Zh ξ) i k := by
  let Z := shift Zh ξ
  let I := Icc F.α F.θ
  let R := scRf N
  let x := fun u => (F.rel s Z i k u).1
  let X := fun u => (F.rel s Zh i k u).1
  let v := (F.rel s Z i k F.α).2
  let f := fun u => signedRowDensity F N (x u) v
  let B := fun u => ((R+‖X u‖)^3)⁻¹
  have hq : 0 ≤ charge N*scTau N := by unfold charge scTau powScale; positivity
  have hxc : ContinuousOn x I := (guard_rel_cont s Z P Bs T pad Cf cf h i k).fst
  have hfc : ContinuousOn f I := (signed_row_density_continuous F hP N hR v).comp_continuousOn hxc
  have hfi : IntegrableOn f I := hfc.integrableOn_Icc (μ:=volume)
  have hBi : IntegrableOn B I := guard_B_int s Zh P Bs T pad Cf cf h i k hR
  have hpt (u : ℝ) (hu : u∈I) : B u ≤ 125*f u := by
    have hh := (norm_fst_le _).trans (nc_shift_bound s P Bs T pad Cf cf h hexp Zh ξ hξ i k u hu)
    have hclose : ‖X u-x u‖ ≤ 4*R := by rw [norm_sub_rev]; exact hh
    refine (guard_inv_cube_compare R hR (X u) (x u) hclose).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact (signed_incr_cube_below_row R ‖x u‖ hR (norm_nonneg _)).trans
      (le_add_of_nonneg_right (div_nonneg (guard_psi_bounds F N hP _ _).1 (by positivity)))
  have hh := setIntegral_mono_on hBi (hfi.const_mul 125) measurableSet_Icc hpt
  unfold Pred.Bw Pred.Lrow
  rw [intervalIntegral.integral_of_le h.ok.order,←integral_Icc_eq_integral_Ioc]
  change charge N*scTau N*(∫ u in I,B u) ≤ 125*(charge N*scTau N*(∫ u in I,f u))
  exact (mul_le_mul_of_nonneg_left hh hq).trans_eq (by rw [integral_const_mul]; ring)

theorem signed_incr_coarse_row_sum {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N)
    (ξ : Fin N → Pos) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf A Λ : ℝ)
    (h : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok)
    (S : Finset (Fin N)) (hS : F.Coarse s Zh A Λ S) (i j : Fin N) (hi : i∈S)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2) (hξ : ∀ k, ‖ξ k‖ ≤ 1)
    (hR : 0< scRf N) (hτ : 0< scTau N)
    (hf : 4*scRf N ≤ 2*scYf N) (hy : 4*scRf N ≤ 2*scYv N) (hu : 4*scRf N ≤ 2*scUv N)
    (hm : 0 < F.mult s (shift Zh ξ) i j) :
    (∑ k∈(Finset.univ.erase i).erase j,F.Bw s Zh (Icc F.α F.θ) i k) ≤
      (125000/gz 2 N)*Λ := by
  have h₁ := signed_incr_gate_Lrow_sum s Zh ξ P Bs T pad Cf cf A Λ h hP S hS i j hi
    hexp hξ hR hτ hf hy hu hm
  refine (Finset.sum_le_sum (fun k _ => signed_incr_fullBw_le_Lrow s Zh ξ P Bs T pad Cf cf
    h hP hexp hξ hR i k)).trans ?_
  rw [←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left h₁ (by norm_num)).trans_eq (by ring)

end ChaosF.S7
