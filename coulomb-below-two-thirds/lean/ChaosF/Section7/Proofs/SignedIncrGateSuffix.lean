module

public import ChaosF.Section7.Proofs.SignedIncrUncappedRow
public import ChaosF.Section6.Proofs.PiAdd

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs

/-- Positivity at one admissible offset configuration forces the
coarse suffix rows to be uncapped, uniformly in the other freezings. -/
theorem signed_incr_uncapped_from_gate {F : Pred} {N : ℕ} (L : Restart N) (Zh : Config N)
    (ξ₀ : Fin N → Pos) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) (hP : F.P.Ok) {Λ : ℝ} (hL : L.Ok F Λ)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2) (hξ₀ : ∀ l, ‖ξ₀ l‖ ≤ 1)
    (hR : 0 < scRf N) (hΓ : 250/gz 2 N ≤ 1) (i j : Fin N)
    (hm : 0<F.mult L.I.a (shift Zh ξ₀) i j)
    (k : Fin N) (hk : k∈(Finset.univ.erase i).erase j) :
    F.Bw L.I.a Zh (Icc L.I.b L.T') i k ≤ 1 ∧ F.Bw L.I.a Zh (Icc L.I.b L.T') j k ≤ 1 := by
  let s := L.I.a
  let Z := shift Zh ξ₀
  let J := Icc L.I.b L.T'
  let I := Icc F.α F.θ
  let R := scRf N
  have hJ : J ⊆ I := signed_suffix_subset hL
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 2) h.two
  have hq : 0 ≤ charge N*scTau N := by unfold charge scTau powScale; positivity
  have hs : s∈Icc 0 F.E.T := ⟨h.ok.start.trans h.mem.1,h.mem.2.trans h.ok.stop⟩
  have comp (i : Fin N) :
      F.Bw s Zh J i k ≤ 125*F.Lrow s Z i k := by
    let x := fun u => (F.rel s Z i k u).1
    let X := fun u => (F.rel s Zh i k u).1
    let v := (F.rel s Z i k F.α).2
    let f := fun u => ((R^2+‖x u‖^2)^(3/2:ℝ))⁻¹ + F.Psi N (x u) v/(R*(R^2+‖x u‖^2))
    let B := fun u => ((R+‖X u‖)^3)⁻¹
    have hxc : ContinuousOn x I :=
      ((pi_path_cont s Z pad Cf cf h.env hs h.ok.start h.ok.stop i).sub
        (pi_path_cont s Z pad Cf cf h.env hs h.ok.start h.ok.stop k)).fst
    have hnc := hxc.norm
    have hφ (d : ℝ) : ContinuousOn (fun u => F.P.φ (‖x u‖/d)) I :=
      hP.φ.smooth.continuous.comp_continuousOn (hnc.div_const d)
    have hψ : ContinuousOn (fun u => F.Psi N (x u) v) I := by
      unfold Pred.Psi
      exact (hφ _).add (((continuousOn_const.sub (hφ _)).mul (hφ _)).mul continuousOn_const)
    have hy : ContinuousOn (fun u => R^2+‖x u‖^2) I := continuousOn_const.add (hnc.pow 2)
    have hnum : ContinuousOn (fun u => ((R^2+‖x u‖^2)^(3/2:ℝ))⁻¹) I :=
      (hy.rpow_const (fun _ _ => Or.inr (by norm_num))).inv₀
        (fun u _ => (Real.rpow_pos_of_pos (by positivity) _).ne')
    have hfc : ContinuousOn f I :=
      hnum.add (hψ.div (continuousOn_const.mul hy) (fun u _ => by positivity))
    have hfi : IntegrableOn f I := hfc.integrableOn_Icc (μ:=volume)
    have h125 : IntegrableOn (fun u => 125*f u) I := hfi.const_mul 125
    have hBi : IntegrableOn B I := guard_B_int s Zh P Bs T pad Cf cf h i k hR
    have hf₀ (u : ℝ) : 0≤f u := by
      unfold f
      exact add_nonneg (by positivity) (div_nonneg (guard_psi_bounds F N hP _ _).1 (by positivity))
    have hpt (u : ℝ) (hu : u∈J) : B u ≤ 125*f u := by
      have hh := (norm_fst_le _).trans (nc_shift_bound s P Bs T pad Cf cf h hexp Zh ξ₀ hξ₀ i k u (hJ hu))
      have hclose : ‖X u-x u‖ ≤ 4*R := by rw [norm_sub_rev]; exact hh
      exact (guard_inv_cube_compare R hR (X u) (x u) hclose).trans
        (mul_le_mul_of_nonneg_left ((signed_incr_cube_below_row R ‖x u‖ hR (norm_nonneg _)).trans
          (le_add_of_nonneg_right (div_nonneg (guard_psi_bounds F N hP _ _).1 (by positivity)))) (by norm_num))
    have hh := setIntegral_mono_on (hBi.mono_set hJ) (h125.mono_set hJ)
      measurableSet_Icc hpt
    have hhh := setIntegral_mono_set h125
      (ae_of_all _ fun u => mul_nonneg (by norm_num) (hf₀ u)) (ae_of_all _ fun u hu => hJ hu)
    unfold Pred.Bw Pred.Lrow
    rw [intervalIntegral.integral_of_le h.ok.order,←integral_Icc_eq_integral_Ioc]
    change charge N*scTau N*(∫ u in J,B u) ≤ 125*(charge N*scTau N*(∫ u in I,f u))
    exact (mul_le_mul_of_nonneg_left (hh.trans hhh) hq).trans_eq (by rw [integral_const_mul]; ring)
  obtain ⟨h₁,h₂⟩ := signed_incr_mult_row s Z hP hn i j k hk hm
  have hf (l : Fin N) (hl : F.Lrow s Z l k < 2/gz 2 N) : F.Bw s Zh J l k ≤ 1 := by
    refine (comp l).trans ((mul_le_mul_of_nonneg_left hl.le (by norm_num)).trans ?_)
    convert hΓ using 1 <;> ring
  exact ⟨hf i h₁,hf j h₂⟩

end ChaosF.S7
