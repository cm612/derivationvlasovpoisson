module
public import ChaosF.Section6.Proofs.GuardWeights

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset
open ChaosF.S6
set_option backward.isDefEq.respectTransparency false

theorem guard_rel_cont {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (i k : Fin N) :
    ContinuousOn (F.rel s Z i k) (Icc F.α F.θ) :=
  (pi_path_cont s Z pad Cf cf h.env ⟨h.ok.start.trans h.mem.1,h.mem.2.trans h.ok.stop⟩ h.ok.start h.ok.stop i).sub
    (pi_path_cont s Z pad Cf cf h.env ⟨h.ok.start.trans h.mem.1,h.mem.2.trans h.ok.stop⟩ h.ok.start h.ok.stop k)

theorem guard_B_int {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (i k : Fin N) (hR : 0 < scRf N) :
    IntegrableOn (fun u => ((scRf N+‖(F.rel s Z i k u).1‖)^3)⁻¹) (Icc F.α F.θ) volume :=
  (((continuousOn_const.add (guard_rel_cont s Z P Bs T pad Cf cf h i k).fst.norm).pow 3).inv₀
    (fun t ht => pow_ne_zero _ (add_pos_of_pos_of_nonneg hR (norm_nonneg _)).ne')).integrableOn_Icc

theorem guard_C_int {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (i k : Fin N) (hR : 0 < scRf N) :
    IntegrableOn (fun u => Pred.Xi N (F.rel s Z i k u).1 (F.rel s Z i k F.α).2 / (scRf N+‖(F.rel s Z i k u).1‖)^2) (Icc F.α F.θ) volume := by
  classical
  let x := fun u => (xvRel (F := F) s i k (Z,u)).1
  have hx : Measurable x := ((xv_rel_meas s i k P Bs T pad Cf cf h).comp (measurable_const.prodMk measurable_id)).fst
  let v := (F.rel s Z i k F.α).2
  let f := fun u => Pred.Xi N (x u) v / (scRf N+‖x u‖)^2
  have hXi : Measurable (fun u => Pred.Xi N (x u) v) := by
    unfold Pred.Xi
    exact (Measurable.ite (measurableSet_le hx.norm measurable_const) measurable_const measurable_const).add
      (Measurable.ite ((measurableSet_le hx.norm (measurable_const : Measurable fun _ : ℝ => 4*scYv N)).inter (measurableSet_le (measurable_const : Measurable fun _ : ℝ => ‖v‖) (measurable_const : Measurable fun _ : ℝ => 4*scUv N))) measurable_const measurable_const)
  have hm : Measurable f := hXi.div ((measurable_const.add hx.norm).pow_const 2)
  have hbound (u : ℝ) : ‖f u‖ ≤ 2/(scRf N)^2 := by
    unfold f
    rw [Real.norm_of_nonneg (div_nonneg (guard_Xi_bounds N _ _).1 (sq_nonneg _))]
    exact (div_le_div_of_nonneg_right (guard_Xi_bounds N _ _).2 (by positivity)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hR.le (by linarith [norm_nonneg (x u)]) 2))
  have hi : IntegrableOn f (Icc F.α F.θ) volume :=
    (integrableOn_const (C := 2/(scRf N)^2) (measure_Icc_lt_top.ne)).mono' hm.aestronglyMeasurable (ae_of_all _ hbound)
  apply hi.congr_fun _ measurableSet_Icc
  intro t ht
  have he : xvRel s i k (Z,t)=F.rel s Z i k t := xv_rel_eq s i k (Z,t) ⟨h.ok.start.trans ht.1,ht.2.trans h.ok.stop⟩
  unfold f x v
  rw [he]

theorem guard_beta_bound {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N) (ξ : Fin N → Pos) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
    (hξ : ∀ l, ‖ξ l‖ ≤ 1) (i j : Fin N) (hR : 0 < scRf N) (hτ : 0 < scTau N) :
    F.beta s (shift Zh ξ) i j  ≤  125*∑ k ∈ (Finset.univ.erase i).erase j,F.Bw s Zh (Icc F.α F.θ) i k := by
  unfold Pred.beta
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  have hq : 0 ≤ charge N*scTau N := by unfold charge; positivity
  have hB := guard_B_int s Zh P Bs T pad Cf cf h i k hR
  have hm : (∫ u in s..F.θ, ((scRf N+‖(F.rel s (shift Zh ξ) i k u).1‖)^3)⁻¹)  ≤ 
      125*(∫ u in Icc F.α F.θ, ((scRf N+‖(F.rel s Zh i k u).1‖)^3)⁻¹) := by
    rw [intervalIntegral.integral_of_le h.mem.2,←integral_Icc_eq_integral_Ioc,←integral_const_mul]
    have hsub : Icc s F.θ ⊆ Icc F.α F.θ := Icc_subset_Icc h.mem.1 le_rfl
    have hBi : IntegrableOn (fun u => 125*((scRf N+‖(F.rel s Zh i k u).1‖)^3)⁻¹) (Icc F.α F.θ) := hB.const_mul 125
    calc
      _  ≤  ∫ u in Icc s F.θ, 125*((scRf N+‖(F.rel s Zh i k u).1‖)^3)⁻¹ := by
        apply setIntegral_mono_on ( (guard_B_int s (shift Zh ξ) P Bs T pad Cf cf h i k hR).mono_set hsub) (hBi.mono_set hsub) measurableSet_Icc
        intro u hu
        exact guard_inv_cube_compare _ hR _ _ ((norm_fst_le _).trans (nc_shift_bound s P Bs T pad Cf cf h hexp Zh ξ hξ i k u (hsub hu)))
      _  ≤  _ := setIntegral_mono_set hBi (ae_of_all _ fun _ => by positivity) (ae_of_all _ fun _ hu => hsub hu)
  unfold Pred.Bw
  exact (mul_le_mul_of_nonneg_left hm hq).trans_eq (by ring)

theorem guard_Lrow_bound {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N) (ξ : Fin N → Pos) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2) (hξ : ∀ l, ‖ξ l‖ ≤ 1) (i k : Fin N) (hR : 0 < scRf N) (hτ : 0 < scTau N)
    (hf : 4*scRf N ≤ 2*scYf N) (hy : 4*scRf N ≤ 2*scYv N) (hu : 4*scRf N ≤ 2*scUv N) :
    F.Lrow s (shift Zh ξ) i k  ≤ 
      1000*F.Bw s Zh (Icc F.α F.θ) i k + 1000/scRf N * F.Cw s Zh (Icc F.α F.θ) i k := by
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 2) h.two
  have hq : 0 ≤ charge N*scTau N := by unfold charge; positivity
  let B := fun u => ((scRf N+‖(F.rel s Zh i k u).1‖)^3)⁻¹
  let C := fun u => Pred.Xi N (F.rel s Zh i k u).1 (F.rel s Zh i k F.α).2 / (scRf N+‖(F.rel s Zh i k u).1‖)^2
  let f := fun u => (((scRf N^2+‖(F.rel s (shift Zh ξ) i k u).1‖^2)^(3/2:ℝ))⁻¹ +
    F.Psi N (F.rel s (shift Zh ξ) i k u).1 (F.rel s (shift Zh ξ) i k F.α).2 /
    (scRf N*(scRf N^2+‖(F.rel s (shift Zh ξ) i k u).1‖^2)))
  have hB := guard_B_int s Zh P Bs T pad Cf cf h i k hR
  have hC := guard_C_int s Zh P Bs T pad Cf cf h i k hR
  have hiB : IntegrableOn (fun u => 1000*B u) (Icc F.α F.θ) := hB.const_mul _
  have hiC : IntegrableOn (fun u => 1000/scRf N*C u) (Icc F.α F.θ) := hC.const_mul _
  have hnon (u : ℝ) : 0 ≤ f u := by
    unfold f
    exact add_nonneg (by positivity) (div_nonneg (guard_psi_bounds F N hP _ _).1 (by positivity))
  have hp (u : ℝ) (hut : u ∈ Icc F.α F.θ) :
    f u ≤ 1000*B u+1000/scRf N*C u := by
    exact guard_L_integrand F N hP hn _ _ _ _
      ((norm_fst_le _).trans (nc_shift_bound s P Bs T pad Cf cf h hexp Zh ξ hξ i k u hut))
      ((norm_snd_le _).trans (nc_shift_bound s P Bs T pad Cf cf h hexp Zh ξ hξ i k F.α ⟨le_rfl,h.ok.order⟩)) hf hy hu
  have hh := integral_mono_of_nonneg (ae_of_all (volume.restrict (Icc F.α F.θ)) hnon) (hiB.add hiC)
    ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ hp))
  unfold Pred.Lrow Pred.Bw Pred.Cw
  rw [intervalIntegral.integral_of_le h.ok.order,←integral_Icc_eq_integral_Ioc]
  change charge N*scTau N*(∫ u in Icc F.α F.θ, f u) ≤ 1000*(charge N*scTau N*(∫ u in Icc F.α F.θ, B u)) +
    1000/scRf N*(charge N*scTau N*(∫ u in Icc F.α F.θ, C u))
  refine (mul_le_mul_of_nonneg_left hh hq).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hiB hiC,integral_const_mul,integral_const_mul]
  ring

end ChaosF.Proofs
