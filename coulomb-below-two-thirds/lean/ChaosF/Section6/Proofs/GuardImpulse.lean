module
public import ChaosF.Section6.Proofs.GuardKernel
public import ChaosF.Section6.Proofs.GuardIntegrals

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset
open ChaosF.S6
set_option backward.isDefEq.respectTransparency false

theorem guard_integral_majorant (α θ s t : ℝ) (hα : α ≤ s) (hst : s ≤ t) (ht : t ≤ θ)
    (g : ℝ → Pos) (m : ℝ → ℝ) (hm : IntegrableOn m (Icc α θ) volume)
    (hn : ∀ u, 0 ≤ m u) (hpt : ∀ u ∈ Icc s t, ‖g u‖ ≤ m u) :
    ‖∫ u in s..t, g u‖ ≤ ∫ u in Icc α θ,m u := by
  rw [intervalIntegral.integral_of_le hst,←integral_Icc_eq_integral_Ioc]
  have hsub := Icc_subset_Icc hα ht
  calc
    _  ≤  ∫ u in Icc s t, ‖g u‖ := norm_integral_le_integral_norm _
    _  ≤  ∫ u in Icc s t,m u := integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      (hm.mono_set hsub) ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ hpt))
    _  ≤  _ := setIntegral_mono_set hm (ae_of_all _ hn) (ae_of_all _ fun _ hu => hsub hu)

theorem guard_shift_acc_integral {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N) (ξ : Fin N → Pos) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
    (hξ : ∀ l, ‖ξ l‖ ≤ 1) (i j : Fin N) (hR : 0 < scRf N) (hτ : 0 < scTau N)
    (t : ℝ) (ht : t ∈ Icc s F.θ) :
    scTau N*‖∫ u in s..t, F.acc s (shift Zh ξ) i j u-F.acc s Zh i j u‖ ≤ 
      500*max 0 (Bs 1)*scRf N*(∑ k ∈ (Finset.univ.erase i).erase j,F.Bw s Zh (Icc F.α F.θ) i k)+2*Cf*scRf N*scTau N^2 := by
  let U := (Finset.univ.erase i).erase j
  let B := fun k u => ((scRf N+‖(F.rel s Zh i k u).1‖)^3)⁻¹
  let c := 500*max 0 (Bs 1)*scRf N*charge N
  let m := fun u => c*∑ k ∈ U,B k u + 2*Cf*scRf N
  have hCf := h.env.data.C_pos
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hiB (k : Fin N) : IntegrableOn (B k) (Icc F.α F.θ) := guard_B_int s Zh P Bs T pad Cf cf h i k hR
  have hiS : IntegrableOn (fun u => ∑ k ∈ U,B k u) (Icc F.α F.θ) := integrable_finsetSum _ fun k _ => hiB k
  have hm : IntegrableOn m (Icc F.α F.θ) := (hiS.const_mul c).add (integrableOn_const measure_Icc_lt_top.ne)
  have hn (u : ℝ) : 0 ≤ m u := by unfold m c B; positivity
  have hpt (u : ℝ) (hu : u ∈ Icc s t) : ‖F.acc s (shift Zh ξ) i j u-F.acc s Zh i j u‖ ≤ m u := by
    have hu' : u ∈ Icc F.α F.θ := ⟨h.mem.1.trans hu.1,hu.2.trans ht.2⟩
    have hw : u ∈ paddedWindow F.E.T pad := ⟨by linarith [h.ok.start,hu'.1,h.env.data.pad_pos],by linarith [h.ok.stop,hu'.2,h.env.data.pad_pos]⟩
    have hfield := sp_E_lip F.E.T pad Cf cf F.E.f h.env.data u hw (F.path s (shift Zh ξ) i u).1 (F.path s Zh i u).1
    have hfield' := hfield.trans (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans (guard_single_shift s P Bs T pad Cf cf h hexp Zh ξ hξ i u hu')) hCf.le)
    have hker (k : Fin N) : ‖F.KR (F.rel s (shift Zh ξ) i k u).1-F.KR (F.rel s Zh i k u).1‖ ≤ 
        500*max 0 (Bs 1)*scRf N*B k u :=
      guard_KR_difference h.ok.trunc hR _ _ ((norm_fst_le _).trans (nc_shift_bound s P Bs T pad Cf cf h hexp Zh ξ hξ i k u hu'))
    unfold Pred.acc
    rw [sub_sub_sub_comm,←smul_sub,←Finset.sum_sub_distrib]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg hq]
    refine (add_le_add (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hker k)) hq) hfield').trans_eq ?_
    unfold m c
    rw [←Finset.mul_sum]
    ring
  have hbound := guard_integral_majorant F.α F.θ s t h.mem.1 ht.1 ht.2 _ m hm hn hpt
  have he : (∫ u in Icc F.α F.θ, m u) =
      c*(∑ k ∈ U,∫ u in Icc F.α F.θ,B k u)+ (2*Cf*scRf N)*(F.θ-F.α) := by
    unfold m
    rw [integral_add (hiS.const_mul c) (integrableOn_const measure_Icc_lt_top.ne),integral_const_mul,integral_finsetSum _ (fun k _ => hiB k)]
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le h.ok.order,intervalIntegral.integral_const]
    simp [smul_eq_mul,mul_comm]
  rw [he] at hbound
  refine (mul_le_mul_of_nonneg_left hbound hτ.le).trans ?_
  unfold Pred.Bw
  simp_rw [← Finset.mul_sum]
  unfold c
  have hl := mul_le_mul_of_nonneg_left h.ok.length (show 0 ≤ 2*Cf*scRf N*scTau N by positivity)
  nlinarith only [hl]

theorem guard_near_integral {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok)
    (i j : Fin N) (hR : 0 < scRf N) (hτ : 0 < scTau N)
    (hf : 4*scRf N ≤ 2*scYf N) (hy : 4*scRf N ≤ 2*scYv N) (hu : 4*scRf N ≤ 2*scUv N)
    (t : ℝ) (ht : t ∈ Icc s F.θ) :
    scTau N*‖∫ u in s..t, charge N • ∑ k ∈ (Finset.univ.erase i).erase j,
      F.Psi N (F.rel s Z i k u).1 (F.rel s Z i k F.α).2 • F.KR (F.rel s Z i k u).1‖ ≤ 
      4*max 0 (Bs 0)*(∑ k ∈ (Finset.univ.erase i).erase j,F.Cw s Z (Icc F.α F.θ) i k) := by
  let U := (Finset.univ.erase i).erase j
  let C := fun k u => Pred.Xi N (F.rel s Z i k u).1 (F.rel s Z i k F.α).2/(scRf N+‖(F.rel s Z i k u).1‖)^2
  let M := fun u => 4*max 0 (Bs 0)*charge N * ∑ k ∈ U,C k u
  have hn0 : 0 < N := lt_of_lt_of_le (by decide : 0 < 2) h.two
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hiC (k : Fin N) : IntegrableOn (C k) (Icc F.α F.θ) := guard_C_int s Z P Bs T pad Cf cf h i k hR
  have hiS : IntegrableOn (fun u => ∑ k ∈ U,C k u) (Icc F.α F.θ) := integrable_finsetSum _ fun k _ => hiC k
  have hm : IntegrableOn M (Icc F.α F.θ) := hiS.const_mul _
  have hCn (k : Fin N) (u : ℝ) : 0 ≤ C k u := div_nonneg (guard_Xi_bounds N _ _).1 (sq_nonneg _)
  have hn (u : ℝ) : 0 ≤ M u := by unfold M; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => hCn k u)
  have hpt (u : ℝ) (hut : u ∈ Icc s t) : ‖charge N • ∑ k ∈ U,
      F.Psi N (F.rel s Z i k u).1 (F.rel s Z i k F.α).2 • F.KR (F.rel s Z i k u).1‖ ≤ M u := by
    have hh (k : Fin N) : ‖F.Psi N (F.rel s Z i k u).1 (F.rel s Z i k F.α).2 • F.KR (F.rel s Z i k u).1‖ ≤ 4*max 0 (Bs 0)*C k u := by
      let x := (F.rel s Z i k u).1
      let v := (F.rel s Z i k F.α).2
      have hp0 := (guard_psi_bounds F N hP x v).1
      have hpsi : F.Psi N x v ≤ Pred.Xi N x v :=
        guard_psi_le_Xi F N hP hn0 x v x v (by simp; positivity) (by simp; positivity) hf hy hu
      rw [norm_smul,Real.norm_of_nonneg hp0]
      have hK := guard_KR_norm h.ok.trunc hR x
      -- actual denominator is (R+|x|)^2, no 4 loss
      have hC0 := hCn k u
      calc
        _  ≤  Pred.Xi N x v*(max 0 (Bs 0)/(scRf N+‖x‖)^2) :=
          mul_le_mul hpsi hK (norm_nonneg _) (guard_Xi_bounds N _ _).1
        _ = max 0 (Bs 0)*C k u := by unfold C x v; ring
        _  ≤  _ := by nlinarith [mul_nonneg (le_max_left 0 (Bs 0)) hC0]
    rw [norm_smul,Real.norm_of_nonneg hq]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => hh k)) hq).trans_eq ?_
    unfold M
    rw [←Finset.mul_sum]
    ring
  have hh := guard_integral_majorant F.α F.θ s t h.mem.1 ht.1 ht.2 _ M hm hn hpt
  have he : (∫ u in Icc F.α F.θ, M u)=4*max 0 (Bs 0)*charge N*(∑ k ∈ U,∫ u in Icc F.α F.θ,C k u) := by
    unfold M
    rw [integral_const_mul,integral_finsetSum _ (fun k _ => hiC k)]
  rw [he] at hh
  refine (mul_le_mul_of_nonneg_left hh hτ.le).trans_eq ?_
  unfold Pred.Cw
  simp_rw [←Finset.mul_sum]
  ring

end ChaosF.Proofs
