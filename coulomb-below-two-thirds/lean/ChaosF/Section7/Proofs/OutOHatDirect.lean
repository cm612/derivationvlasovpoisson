module

public import ChaosF.Section7.Proofs.OutOHatDirectSum
public import ChaosF.Section7.Proofs.OutOGDirect
public import ChaosF.Section7.Proofs.OutODrowPoint
public import ChaosF.Section7.Proofs.OutOUnitSum

/-! # The direct term of the translated repeated exterior estimate -/

@[expose] public section
namespace ChaosF.Proofs

open S6 S7 Set Classical

private theorem out_o_hat_direct_one_event (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ)
    (T pad Cf cf κ a : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    arr_hat_On P Bs T pad Cf cf a χ fun F L Z y _ C _ _ S =>
      out_o_hat_DBox F L Z S → out_o_hat_DB F L Z y κ C S (n:=0) (fun _ => 1) 1 := by
  intro Cl ml Ct mt
  obtain ⟨C,hC,m,n,ht⟩ := out_o_hat_direct_class P hP Bs T pad Cf cf κ a χ hχ hκ ha 0
  refine ⟨C,1,hC,one_pos,m,n,?_⟩
  intro F N L hn h ho
  refine arr_hat_mono (ht F N L hn h ⟨_,ho⟩ _ _ (arr_direct_one _ _)) ?_
  intro Zh ξ hZ Z S₀ _ _
  obtain ⟨O,hO,hret⟩ := hZ
  exact ⟨O,hO,fun S hS hbox => hret S (fun i hi => (Finset.mem_sdiff.mp (hS hi)).2) hbox ho.2.1⟩

private theorem out_o_hat_direct_three_event (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ)
    (T pad Cf cf κ a : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    arr_hat_On P Bs T pad Cf cf a χ fun F L Z y _ A _ _ S =>
      out_o_hat_DBox F L Z S → ∃ C ∈ Ioc 0 A, ∃ X ∈ Ioc 0 A,
        out_o_hat_DB F L Z y κ C S (n:=1)
          (fun w => min 1 (coarseB F L.nn L.I.a (w 0) (w 2))) (X*scTau L.nn^2) := by
  intro Cl ml Ct mt
  obtain ⟨C,hC,m,n,ht⟩ := out_o_hat_direct_class P hP Bs T pad Cf cf κ a χ hχ hκ ha 1
  obtain ⟨R,hR,n',hm⟩ := arr_direct_third P Bs T pad Cf cf
  refine ⟨C+R,1,by positivity,one_pos,m+1,n+n',?_⟩
  intro F N L hn h ho
  refine arr_hat_mono (ht F N L (by omega) h ⟨_,ho⟩ _ _ (hm F N _ (by omega) h)) ?_
  intro Zh ξ hZ Z S₀ _ _
  obtain ⟨O,hO,hret⟩ := hZ
  have hlog := st_logScale_one h.two
  have h₁ : C*logScale N^m ≤ (C+R)*logScale N^(m+1) :=
    mul_le_mul (le_add_of_nonneg_right hR.le) (pow_le_pow_right₀ hlog (by omega))
      (by positivity) (by positivity)
  have h₂ : R*logScale N ≤ (C+R)*logScale N^(m+1) := by
    rw [pow_succ]
    exact mul_le_mul (le_add_of_nonneg_left hC.le)
      (le_mul_of_one_le_left (zero_le_one.trans hlog) (one_le_pow₀ hlog)) (by positivity) (by positivity)
  refine ⟨O,hO.trans (mul_le_mul_of_nonneg_right h₁ (Real.rpow_nonneg (Nat.cast_nonneg _) _)),?_⟩
  intro S hS hbox
  exact ⟨_,⟨by positivity,h₁⟩,_,⟨by positivity,h₂⟩,
    hret S (fun i hi => (Finset.mem_sdiff.mp (hS hi)).2) hbox ho.2.1⟩

theorem out_o_hat_dsum (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    arr_hat_On P Bs T pad Cf cf a χ fun F L Z y _ A _ _ S =>
      ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn),
      ∑ i ∈ S, ∑ j ∈ S.erase i,
        Ww F L false Z y κ z (Icc L.I.b L.T') i j * out_o_direct F L false Z i j *
          ∑ k ∈ (S.erase i).erase j, Tw F L false Z (Icc F.α F.θ) i k ≤ A * scTau L.nn ^ 2 := by
  obtain ⟨n,hwin⟩ := arr_window_setup P Bs T pad Cf cf
  have hd := out_o_hat_data P hP Bs T pad Cf cf κ (a+1+1+1) χ hχ hκ (by linarith)
  have hb := out_o_hat_lift (χ:=χ) hP
    (arr_light_rows P Bs T pad Cf cf (2*(a+1+1+1)) (by linarith))
  have hr := out_o_hat_lift (χ:=χ) hP
    (arr_tube_data P hP Bs T pad Cf cf κ (2*(a+1+1)) hκ (by linarith))
  have hp := out_o_hat_direct_one_event P hP Bs T pad Cf cf κ (a+1+1) χ hχ hκ (by linarith)
  have ht := out_o_hat_direct_three_event P hP Bs T pad Cf cf κ (a+1+1) χ hχ hκ (by linarith)
  refine out_o_hat_raise (out_o_hat_collect (out_o_hat_collect (out_o_hat_collect hd hb) hr)
    (out_o_hat_collect hp ht)) 14 4 0 n (by norm_num) ?_
  intro N hN F L Z y Λ A B c S₀ S h ho _ hA _ hpoly hdata z hz
  obtain ⟨⟨U,hU,_,_,⟨V,hV,_,_,⟨R,hR,_,_,hr⟩,J,hJ,_,_,hv⟩,B₀,hB₀,_,_,hb⟩,
    Y,hY,_,_,⟨C,hC,_,_,hc⟩,K,hK,_,_,ht⟩ := hdata
  have ho' : ∃ D, L.Ok F D := ⟨_,ho.choose_spec.1⟩
  have houter := ho.choose_spec.2.1
  have hw := hwin N hN F _ h
  have hrad := out_o_radius hw ho' houter hb
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos
    (by exact_mod_cast (show 0 < N by have := h.two; omega) : (0:ℝ) < N) _
  have hbn (i j : Fin N) : 0 ≤ out_o_direct F L false Z i j :=
    div_nonneg (by unfold charge; positivity)
      (mul_nonneg (((Real.rpow_nonneg (Nat.cast_nonneg _) _).trans
        (out_o_G_rr h.two L houter)).trans (le_max_left _ _)) (norm_nonneg _))
  obtain ⟨D,hD,X,hX,hx⟩ := ht hr.spd
  have h₁ := out_o_hat_direct_light F L Z y S κ z R C hz hw.short hr hrad (hc hr.spd)
  have h₂ := out_o_hat_direct_heavy F L Z y S κ z R J D (X*scTau N^2) hz hτ hr hv hrad hx
  refine (out_o_hat_direct_split F L Z y S κ z J hτ hv hbn).trans
    ((add_le_add (mul_le_mul_of_nonneg_right h₁ (mul_nonneg hJ.1.le (sq_nonneg _))) h₂).trans ?_)
  rw [pow_zero,mul_one] at hpoly
  exact (arr_direct_scale ⟨hR.1,hR.2.trans (hV.2.trans hU.2)⟩ ⟨hJ.1,hJ.2.trans (hV.2.trans hU.2)⟩
    ⟨hC.1,hC.2.trans hY.2⟩ ⟨hD.1,hD.2.trans (hK.2.trans hY.2)⟩
    ⟨hX.1,hX.2.trans (hK.2.trans hY.2)⟩).trans
      (mul_le_mul_of_nonneg_right hpoly (sq_nonneg _))

theorem out_o_hat_gfirst (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    arr_hat_On P Bs T pad Cf cf a χ fun F L Z y _ A _ _ S =>
      ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn),
        out_o_sum F L false Z y κ z S
          (fun i j _ => out_o_G F L false (Z i) (Z j)) ≤ A * scTau L.nn^2 := by
  obtain ⟨n,hd⟩ := out_o_G_direct P hP Bs T pad Cf cf κ
  refine out_o_hat_raise (out_o_hat_dsum P hP Bs T pad Cf cf κ a χ hχ hκ ha) 100 1 0 n (by norm_num) ?_
  intro N hn F L Z y Λ A B _ S₀ S h ho _ _ _ hpoly hdata z hz
  rw [pow_zero,pow_one,mul_one] at hpoly
  obtain ⟨K,hok,houter,_,_⟩ := ho
  have hI : L.I.InTime F.E.T :=
    ⟨h.ok.start.trans hok.start,hok.order,hok.suffix.trans (hok.stop.trans h.ok.stop),hok.len⟩
  have hR : 0 < scRf N := Real.rpow_pos_of_pos
    (Nat.cast_pos.mpr (show 0 < N by have := h.two; omega)) _
  have hg := (out_o_G_bounds F L false h.env hI (hR.trans_le (out_o_G_rr h.two L houter))).2
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (hdata z hz)
    (show (0:ℝ) ≤ 100 by norm_num)).trans ?_)
  · unfold out_o_sum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hf : Fine F L false Z y κ z (Icc L.I.b L.T') i j
    · -- The projection bound uses only the lower speed bound from this visit.
      have hspeed : Fine F L false Z (ypos F L false Z) κ (‖ypos F L false Z i j L.I.b‖ / κ)
          (Icc L.I.b L.T') i j := by
        refine ⟨hf.1,hf.2.1,L.I.b,⟨le_rfl,hok.suffix⟩,?_⟩
        have hκ' : κ ≠ 0 := by linarith
        rw [mul_div_cancel₀ _ hκ']
      have hgj : out_o_G F L false (Z i) (Z j) ≤ 100*out_o_direct F L false Z i j :=
        hd F N L false hn h ⟨_,hok⟩ houter Z i j _ hspeed
      rw [← Finset.sum_mul]
      have hm := mul_le_mul
        (Finset.sum_le_sum (s := (S.erase i).erase j) fun k _ => out_o_unit_tw_le (b := false) Z h ⟨_,hok⟩ i k)
        hgj (hg (Z i) (Z j)).1 (Finset.sum_nonneg fun k _ => out_o_tw_nonneg ..)
      exact (mul_le_mul_of_nonneg_left hm (out_o_W_nonneg F L false Z _ _ _ i j)).trans_eq (by ring)
    · simp only [Ww,ite_eq_right hf,zero_mul,mul_zero,le_refl]
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hpoly]) (sq_nonneg _)

end ChaosF.Proofs
