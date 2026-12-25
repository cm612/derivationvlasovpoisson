module
public import ChaosF.Section7.Proofs.OutOMatFiveGrid
public import ChaosF.Section7.Proofs.MatrixMasterConstants
public import ChaosF.Section7.Proofs.ArrTubeRows
public import ChaosF.Section6.Proofs.CurrentStepGeometry
public import ChaosF.Section7.Proofs.ArrRaise

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

theorem out_o_mat_five_cost_nonneg {N : ℕ} (hN : 2 ≤ N) (F : Pred) (L : Restart N)
    (hO : L.Outer) : 0 ≤ out_o_mat_five_cost F L := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hr : 0≤rr L := (out_o_mat_radius hn L hO) ▸ Real.rpow_nonneg hn.le _
  have hh : 0≤L.I.h := by rw [hO.1]; exact Real.rpow_nonneg hn.le _
  have hp : 0 ≤ likelihoodScale N := Real.rpow_nonneg hn.le _
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg hn.le _
  have hq : 0 ≤ charge N := inv_nonneg.mpr hn.le
  exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hn.le (pow_nonneg hτ _)) hh) hr)
    (mul_nonneg (mul_nonneg hp (div_nonneg hq (sq_nonneg _))) (Real.sqrt_nonneg _))

set_option maxHeartbeats 750000 in
theorem out_o_mat_five_one_test (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf κ a : ℝ)
    (hκ : 1≤κ) (ha : 0<a) (third : Bool) :
    OnArray P Bs T pad Cf cf a fun F L b Z Λ A _ S₀ S=>L.Outer→RList F L b Z Λ S₀→
      ∀ z∈Icc (F.E.ε L.nn) (scRho L.nn),
        out_o_mat_five_sum F L b third Z κ z S₀ S≤A*out_o_mat_five_cost F L := by
  have hκ₀ : 0<κ := zero_lt_one.trans_le hκ
  obtain ⟨Cg,hCg,mg,Ng,hgrid⟩ := out_o_mat_five_grid P Bs T pad Cf cf κ (a+1) hκ₀ (by linarith) third
  obtain ⟨Ns,hsc⟩ := stg_pair_scales P Bs T pad Cf cf κ
  refine tasm_onArray2 P hP Bs T pad Cf cf a ha _ ?_
  intro Cl ml Ct mt C₀ m₀ hC₀
  let Cab := 1+|Cl|+|Ct|+C₀+Cg
  let mK := ml+mt+m₀+mg
  let D := 36*(a+32)*(5*(2*Real.exp 1+10))
  let E := 4*((1+2*Real.exp 1)+100*(a+32))
  let C := (D+E)*Cab^4
  let m := 4*mK+2
  have hCab : 1≤Cab := by unfold Cab; linarith [abs_nonneg Cl,abs_nonneg Ct,hC₀,hCg]
  have hD : 0<D := by unfold D; positivity
  have hE : 0<E := by unfold E; positivity
  have hC : 0<C := by unfold C; positivity [zero_lt_one.trans_le hCab]
  refine ⟨C,1,hC,one_pos,m,Ng+Ns+2,?_⟩
  intro F N L b hN hF hL
  have hp₀ : 0≤likelihoodScale N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hlog₀ : 0≤logScale N := zero_le_one.trans (prc_logScale_ge_one hF.two)
  have hempty : (0:ℝ)≤C*logScale N^m*likelihoodScale N := by positivity
  by_cases houter : L.Outer
  swap
  · refine ⟨univ,⟨MeasurableSet.univ,by simp⟩,?_⟩
    intro Z hZ S₀ hprices hB
    refine ⟨∅, by simpa using hempty,?_⟩
    intro S S' _ _ _ _ _ _ hO
    exact (houter hO).elim
  obtain ⟨hpad,_,_,hκρ⟩ := hsc F N (L.I.from' b) (by omega) hF
  obtain ⟨G,hG,hRet⟩ := hgrid F N L b _ (by omega) hF hL houter hpad
  refine ⟨G,hG,?_⟩
  intro Z hZ S₀ hprices hB
  let Λ := Ct*logScale N^mt
  by_cases hl : RList F L b Z Λ S₀
  swap
  · refine ⟨∅, by simpa using hempty,?_⟩
    intro S S' _ _ _ _ _ _ _ hR
    exact (hl hR).elim
  let l := logScale N
  let K := Cab*l^mK
  have hlog : 1≤l := prc_logScale_ge_one hF.two
  have hK : 1≤K := one_le_mul_of_one_le_of_one_le hCab (one_le_pow₀ hlog)
  have hK₀ : 0≤K := zero_le_one.trans hK
  have hh : 0<L.I.h := by
    have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by have := hF.two; omega)
    rw [houter.1]
    exact Real.rpow_pos_of_pos hn _
  have hsmall (c : ℝ) (m' : ℕ) (hc : c ≤ Cab) (hm' : m'≤mK) : c*l^m'≤K :=
    matrix_poly_bound c Cab l m' mK hc (zero_le_one.trans hCab) hlog hm'
  have hClK : Cl*l^ml≤K := hsmall Cl ml (by unfold Cab; linarith [le_abs_self Cl,abs_nonneg Ct]) (by unfold mK; omega)
  have hΛK : Λ≤K := hsmall Ct mt (by unfold Cab; linarith [le_abs_self Ct,abs_nonneg Cl]) (by unfold mK; omega)
  have hC₀K : C₀*l^m₀≤K := hsmall C₀ m₀ (by unfold Cab; linarith [abs_nonneg Cl,abs_nonneg Ct]) (by unfold mK; omega)
  have hCgK : Cg*l^mg≤K := hsmall Cg mg (by unfold Cab; linarith [abs_nonneg Cl,abs_nonneg Ct]) (by unfold mK; omega)
  have htime : L.I.InTime F.E.T := ⟨hF.ok.start.trans hL.start,hL.order,hL.suffix.trans (hL.stop.trans hF.ok.stop),hL.len⟩
  obtain ⟨_,hBK,_,_⟩ := out_o_mat_kernel F L b hF.env htime hF.two hL houter
  have hcap (i : Fin N) (hi : i∈S₀) : ∑ j∈S₀.erase i,min 1 (L.I.Bker F.E b (rr L) (Z i) (Z j))≤K :=
    ((Finset.sum_le_sum fun j _=>le_add_of_nonneg_right (le_min zero_le_one (hBK _ _).1)).trans (hl.capped i hi)).trans hΛK
  have hp := current_prices_mono L.I F.E b S₀ Z _ K hClK hh.le hprices
  obtain ⟨O,hcard,hgood⟩ := hRet Z hZ S₀ K hK₀ hp hcap
  have hceil : 1+(⌈K⌉₊:ℝ)≤3*K := by linarith [(Nat.ceil_lt_add_one hK₀).le]
  have hK4 : K≤K^4 := by simpa using (pow_le_pow_right₀ hK (show 1≤4 by decide))
  have hK24 : K^2≤K^4 := pow_le_pow_right₀ hK (by decide)
  have hpow : K^4*l^2 = Cab^4*logScale N^m := by
    unfold K m
    rw [mul_pow,←pow_mul,Nat.mul_comm mK 4,pow_add]
    ring
  have hFinal : (D+E)*(K^4*l^2) = C*logScale N^m := by rw [hpow]; unfold C; ring
  refine ⟨O,?_,?_⟩
  · refine hcard.trans ?_
    have hd : out_o_mat_grid_del (a+1) K l (likelihoodScale N) ≤ D*(K^2*l^2)*likelihoodScale N := by
      calc
        _ ≤ 4*(a+1+31)*(3*K)^2*(5*(2*Real.exp 1+10))*l^2*likelihoodScale N := by
          unfold out_o_mat_grid_del
          gcongr
        _ = _ := by unfold D; ring
    refine hd.trans (mul_le_mul_of_nonneg_right ?_ hp₀)
    rw [←hFinal]
    exact mul_le_mul (le_add_of_nonneg_right hE.le) (mul_le_mul_of_nonneg_right hK24 (sq_nonneg _))
      (by positivity) (add_nonneg hD.le hE.le)
  intro S S' hS hSO hSS hCo A hA _ _
  have hFine (z : ℝ) (hz : z∈Icc (F.E.ε N) (scRho N)) (i : Fin N) (hi : i∈S) :
      (((S.erase i).filter (Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i)).card:ℝ)≤K :=
    (matrix_fine_degree_coarse F L b Z P Bs T pad Cf cf κ z _ _ hF hL hκ₀.le hκρ hz.2 S S' hSS hCo i hi).trans hC₀K
  have hTr (i : Fin N) (hi : i∈S) : ∑ k∈S.erase i,Tw F L b Z (Icc F.α F.θ) i k≤K :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase _ (Finset.subset_univ _))
      (fun j _ _=>out_o_tw_nonneg ..)).trans
        (((arr_tube_rows_of_coarse hF.two F L b Z _ S S' hSS hCo).1 i hi).trans hC₀K)
  intro z hz
  have H := hgood S (fun i hi=>Finset.mem_sdiff.mpr ⟨hS hi,hSO i hi⟩) K hK₀ hFine hTr z hz
  refine H.trans (mul_le_mul_of_nonneg_right ((le_trans ?_ hA)) (out_o_mat_five_cost_nonneg hF.two F L houter))
  rw [←hFinal]
  calc
    _ ≤ 4*((1+2*Real.exp 1)*K+100*(a+32)*K^2*K^2*l^2) := by
      unfold matrixGridK
      rw [show a+1+31=a+32 by ring]
      gcongr
    _ = 4*((1+2*Real.exp 1)*K+100*(a+32)*(K^4*l^2)) := by ring
    _ ≤ E*(K^4*l^2) := by
      have hK' : K ≤ K^4*l^2 := hK4.trans (le_mul_of_one_le_right (pow_nonneg hK₀ _) (one_le_pow₀ hlog))
      have ht := mul_le_mul_of_nonneg_left hK' (show 0≤1+2*Real.exp 1 by positivity)
      unfold E
      refine (mul_le_mul_of_nonneg_left (add_le_add_left ht _) (show 0≤(4:ℝ) by norm_num)).trans_eq ?_
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD.le) (by positivity)

theorem out_o_mat_five_test (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf κ a : ℝ)
    (hκ : 1≤κ) (ha : 0<a) :
    OnArray P Bs T pad Cf cf a fun F L b Z Λ A _ S₀ S=>L.Outer→RList F L b Z Λ S₀→
      ∀ z∈Icc (F.E.ε L.nn) (scRho L.nn),∀ third : Bool,
        out_o_mat_five_sum F L b third Z κ z S₀ S≤A*out_o_mat_five_cost F L := by
  have hf := out_o_mat_five_one_test P hP Bs T pad Cf cf κ (a+1) hκ (by linarith) false
  have ht := out_o_mat_five_one_test P hP Bs T pad Cf cf κ (a+1) hκ (by linarith) true
  refine arr_raise (arr_collect hf ht) 1 1 0 0 (by norm_num) ?_
  intro N _ F L b Z Λ A B _ S₀ S hF _ _ _ hab _ h hO hl z hz third
  obtain ⟨⟨Af,hAf,_,_,hfalse⟩,At,hAt,_,_,htrue⟩ := h
  have hp := out_o_mat_five_cost_nonneg hF.two F L hO
  cases third
  · exact (hfalse hO hl z hz).trans (mul_le_mul_of_nonneg_right (hAf.2.trans hab) hp)
  · exact (htrue hO hl z hz).trans (mul_le_mul_of_nonneg_right (hAt.2.trans hab) hp)

end ChaosF.Proofs
