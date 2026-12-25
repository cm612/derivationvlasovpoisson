module

public import ChaosF.Section7.Proofs.OutOMatKernel
public import ChaosF.Section4.Proofs.RatioDwell

@[expose] public section
namespace ChaosF.Proofs

open Set MeasureTheory S6 S7

theorem out_o_mat_gap_price {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
    (Λ : ℝ) (S₀ : Finset (Fin N)) (hq : 0 ≤ charge N)
    (hZ₀ : 0 < scZ0 N) (hlist : RList F L b Z Λ S₀)
    (i j : Fin N) (hi : i ∈ S₀) (hj : j ∈ S₀) (hij : i ≠ j)
    (hr : rr L ≤ L.I.pr F.E b (Z i) (Z j)) :
    L.I.pb F.E b (Z i) (Z j) ≤ charge N / scZ0 N := by
  exact div_le_div_of_nonneg_left hq hZ₀ (by
    simpa only [Step.pu,max_comm] using hlist.gap i hi j hj hij _ hr le_rfl)

set_option maxHeartbeats 500000 in
theorem out_o_mat_gap_kernel {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
    {pad Cf cf Λ : ℝ} (hE : F.E.Good pad Cf cf) (ht : L.I.InTime F.E.T)
    (hN : 2 ≤ N) (hO : L.Outer) (hsm₁ : Cf*L.I.h ≤ 1/16) (hsm₂ : Cf*L.I.h^2 ≤ 1/16)
    (S₀ : Finset (Fin N)) (hlist : RList F L b Z Λ S₀)
    (i j : Fin N) (hi : i ∈ S₀) (hj : j ∈ S₀) (hij : i ≠ j) :
    L.I.h^2 * L.I.Bker F.E b (rr L) (Z i) (Z j) ≤ 16*powScale (-10000) N := by
  let I := L.I
  let x := Z i
  let z := Z j
  let r := rr L
  let y := max r (I.pr F.E b x z)
  let u := max ‖x.2-z.2‖ (y/I.h)
  let ρ (t : ℝ) := max r ‖(I.path F.E b t x).1-(I.path F.E b t z).1‖
  let k (t : ℝ) := max I.a (min t I.b)
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hq : 0 ≤ charge N := inv_nonneg.mpr hn.le
  have hs : I.Scales := Or.inr (Or.inl ⟨hO.1,hO.2.1⟩)
  obtain ⟨hh,hh₁,_,_,_⟩ := miss_step_scales I hN hs
  have hr : 0 < r := by
    change 0 < rr L
    rw [out_o_mat_radius hn L hO]
    exact Real.rpow_pos_of_pos hn _
  have hεr : F.E.ε N ≤ r := by
    change (N : ℝ)^(-F.E.β) ≤ rr L
    rw [out_o_mat_radius hn L hO]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith [hE.beta.1])
  have hy : 0 < y := hr.trans_le (le_max_left _ _)
  have hu : 0 < u := (div_pos hy hh).trans_le (le_max_right _ _)
  have hgapPrice : scZ0 N ≤ y*u := by
    simpa only [u,max_comm ‖x.2-z.2‖] using hlist.gap i hi j hj hij y (le_max_left _ _) (le_max_right _ _)
  have hZ₀ : 0 < scZ0 N := by unfold scZ0 scrr dPlus sch1 scLam powScale charge; positivity
  obtain ⟨_,huOld,hmin,_,hgap⟩ := ratio_time_gap_speed I F.E hE ht hN hh hh₁ hsm₁ hsm₂ b x z
  have hrho (t : ℝ) : ratioRho I F.E b x z t ≤ ρ t := max_le (hεr.trans (le_max_left _ _)) (le_max_right _ _)
  have hmin' (t : ℝ) (hm : t ∈ Icc I.a I.b) : y ≤ ρ t :=
    max_le (le_max_left _ _) ((hmin t hm).trans (hrho t))
  have hgap' (t : ℝ) (hm : t ∈ Icc I.a I.b) (s : ℝ) (hs : s ∈ Icc I.a I.b) :
      |t-s| ≤ 2*(ρ t+ρ s)/u := by
    by_cases hslow : ‖x.2-z.2‖ ≤ y/I.h
    · have hb : |t-s| ≤ I.h := abs_le.mpr ⟨by linarith [hm.1,hs.2,ht.length],by linarith [hm.2,hs.1,ht.length]⟩
      unfold u
      rw [max_eq_right hslow]
      refine hb.trans ((le_div_iff₀ (div_pos hy hh)).mpr ?_)
      rw [mul_div_cancel₀ _ hh.ne']
      linarith [hmin' t hm,hmin' s hs]
    · have hv : y/I.h ≤ ‖x.2-z.2‖ := le_of_lt (lt_of_not_ge hslow)
      have hpr : I.pr F.E b x z / I.h ≤ ‖x.2-z.2‖ :=
        (div_le_div_of_nonneg_right (le_max_right _ _) hh.le).trans hv
      have heu : I.pu F.E b x z = u := by simp [Step.pu,u,max_eq_left hpr,max_eq_left hv]
      rw [←heu]
      refine (hgap t hm s hs).trans (div_le_div_of_nonneg_right ?_ huOld.le)
      linarith [hrho t,hrho s]
  have hρ : ContinuousOn ρ (Icc I.a I.b) :=
    continuousOn_const.sup' ((ratio_path_cont I F.E hE ht b x).fst.sub
      (ratio_path_cont I F.E hE ht b z).fst).norm
  have hkm (t : ℝ) : k t ∈ Icc I.a I.b := ⟨le_max_left _ _,max_le ht.order (min_le_right _ _)⟩
  have hke (t : ℝ) (hm : t ∈ Icc I.a I.b) : k t = t := by simp [k,min_eq_left hm.2,max_eq_right hm.1]
  have hρk : Continuous (ρ ∘ k) :=
    hρ.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hkm
  obtain ⟨U,hU⟩ := (isCompact_Icc.image_of_continuousOn hρ).bddAbove
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt (U/y) (by norm_num : (1 : ℝ) < 2)
  have hmax (t : ℝ) : (ρ ∘ k) t < (2:ℝ)^J*y :=
    (hU ⟨k t,hkm t,rfl⟩).trans_lt ((div_lt_iff₀ hy).mp hJ)
  have hd := (ratio_real_dwell_bounds I.a I.b u 2 (charge N) y hu (by norm_num) hq hy J
      (ρ ∘ k) hρk (fun t => hy.trans_le (hmin' _ (hkm t)))
      (fun t _ => hmin' _ (hkm t)) (fun t _ => hmax t) (fun t hm s hs => by
        simpa only [Function.comp_apply,hke t hm,hke s hs] using hgap' t hm s hs)).1
  have he : (∫ v in Icc I.a I.b,charge N/(ρ v)^2) = ∫ v in Icc I.a I.b,charge N/((ρ ∘ k) v)^2 := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t hm
    change charge N / (ρ t)^2 = charge N / (ρ (k t))^2
    rw [hke t hm]
  rw [←he] at hd
  have hpos (t : ℝ) : 0 < ρ t := hr.trans_le (le_max_left _ _)
  have hcube : (∫ t in Icc I.a I.b, charge N/(ρ t)^3) ≤ r⁻¹ * (∫ t in Icc I.a I.b, charge N/(ρ t)^2) := by
    rw [←integral_const_mul]
    apply setIntegral_mono_on
    · exact (continuousOn_const.div (hρ.pow 3) (fun t _ => pow_ne_zero _ (hpos t).ne')).integrableOn_compact isCompact_Icc
    · exact (continuousOn_const.mul (continuousOn_const.div (hρ.pow 2)
        (fun t _ => pow_ne_zero _ (hpos t).ne'))).integrableOn_compact isCompact_Icc
    · exact measurableSet_Icc
    · intro t hm
      rw [pow_succ,div_mul_eq_div_div,div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hr (le_max_left _ _)) (div_nonneg hq (sq_nonneg _))
  have hB : I.h^2*I.Bker F.E b r x z = I.h*(∫ t in Icc I.a I.b,charge N/(ρ t)^3) := by
    unfold Step.Bker
    rw [intervalIntegral.integral_of_le ht.order,←integral_Icc_eq_integral_Ioc]
    simp only [ρ,div_eq_mul_inv,integral_const_mul]
    field_simp [hh.ne'] <;> rfl
  change I.h^2*I.Bker F.E b r x z ≤ _
  rw [hB]
  calc
    _ ≤ I.h * (r⁻¹ * (16 * charge N/(y*u))) := by
      exact mul_le_mul_of_nonneg_left (hcube.trans (mul_le_mul_of_nonneg_left (by convert hd using 1 <;> ring) (inv_nonneg.mpr hr.le))) hh.le
    _ ≤ I.h * (r⁻¹ * (16 * charge N/scZ0 N)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) hZ₀ hgapPrice) (inv_nonneg.mpr hr.le)) hh.le
    _ = _ := by
      have hr' : r = scrr N := by unfold r rr scrr; rw [hO.1]
      have hγ : 0 < powScale (-10000) N := Real.rpow_pos_of_pos hn _
      have hqc : 0 < charge N := inv_pos.mpr hn
      rw [scZ0,←hr',←hO.1]
      change L.I.h * _ = _
      field_simp [hr.ne',hh.ne',hγ.ne',hqc.ne']
      exact div_self hh.ne'

end ChaosF.Proofs
