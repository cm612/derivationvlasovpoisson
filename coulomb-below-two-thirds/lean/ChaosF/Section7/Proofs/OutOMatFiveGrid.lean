module

public import ChaosF.Section7.Proofs.OutOMatFiveLocal
public import ChaosF.Section7.Proofs.MatrixGridSelect

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

noncomputable def out_o_mat_grid_del (a K l p : ℝ) :=
  4*(a+31)*(1+(⌈K⌉₊:ℝ))^2*(5*(2*Real.exp 1+10))*l^2*p

set_option maxHeartbeats 750000 in
theorem out_o_mat_five_grid (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf κ a : ℝ)
    (hκ : 0<κ) (ha : 0<a) (third : Bool) :
    ∃ C : ℝ,0<C ∧ ∃ m N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool)
      (Λ : ℝ),N₀≤N→F.Setup (L.I.from' back) P Bs T pad Cf cf N→L.Ok F Λ→
      L.Outer→scTau N≤pad/2→
      ∃ G : Set (Config N),SampleGood a 1 (productLaw F.E.f (L.I.from' back) N) G ∧
        ∀ Z∈G,∀ (S₀ : Finset (Fin N)) (Λ₀ : ℝ),0≤Λ₀→L.I.Prices F.E back Λ₀ S₀ Z→
        (∀ i∈S₀,∑ l∈S₀.erase i,min 1 (L.I.Bker F.E back (rr L) (Z i) (Z l))≤Λ₀)→
        ∃ O : Finset (Fin N),(O.card:ℝ)≤out_o_mat_grid_del a Λ₀ (logScale N) (likelihoodScale N) ∧
        ∀ S⊆S₀\O,∀ Λ₁ : ℝ,0≤Λ₁→
          (∀ z∈Icc (F.E.ε N) (scRho N),∀ i∈S,
            (((S.erase i).filter (Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i)).card:ℝ)≤Λ₁)→
          (∀ i∈S,∑ j∈S.erase i,Tw F L back Z (Icc F.α F.θ) i j≤Λ₁)→
          ∀ z∈Icc (F.E.ε N) (scRho N),
            out_o_mat_five_sum F L back third Z κ z S₀ S ≤
              matrixGridK N a (C*logScale N^m) Λ₀ Λ₁ * out_o_mat_five_cost F L := by
  obtain ⟨Ch,hCh,mh,Nh,hheavy⟩ := out_o_mat_five_heavy_event P Bs T pad Cf cf κ hκ
  obtain ⟨Cl,hCl,ml,Nl,hlight⟩ := out_o_mat_five_event P Bs T pad Cf cf κ hκ
  let C := (2*Real.exp 1+10)*Ch+Cl
  let m := mh+ml
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,m,Nh+Nl,?_⟩
  intro F N L back Λ hN hF hL hO_ hpad
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by have := hF.two; omega)
  have hlog := prc_logScale_ge_one hF.two
  have hp₀ : 0<likelihoodScale N := Real.rpow_pos_of_pos hn _
  have hr : 0<rr L := (out_o_mat_radius hn L hO_) ▸ Real.rpow_pos_of_pos hn _
  have hh : 0<L.I.h := by rw [hO_.1]; exact Real.rpow_pos_of_pos hn _
  obtain ⟨R,hR,hRvalid,hRcover⟩ := matrix_radius_grid N hF.two F.E hF.env.beta
  let A := C*logScale N^m
  have hA : 0≤A := by unfold A; positivity
  have hscale : 0≤N*scTau N^3*L.I.h*rr L :=
    mul_nonneg (mul_nonneg (mul_nonneg hn.le (pow_nonneg (Real.rpow_nonneg hn.le _) _)) hh.le) hr.le
  have hAh : (2*Real.exp 1+10)*(Ch*logScale N^mh)≤A := by
    rw [←mul_assoc]
    apply mul_le_mul _ (pow_le_pow_right₀ hlog (by unfold m; omega)) (by positivity) hC.le
    unfold C
    linarith
  have hAl : Cl*logScale N^ml≤A := by
    apply mul_le_mul _ (pow_le_pow_right₀ hlog (by unfold m; omega)) (by positivity) hC.le
    unfold C
    linarith [show 0≤(2*Real.exp 1+10)*Ch by positivity]
  let μ := productLaw F.E.f (L.I.from' back) N
  let Q (k : ℕ) (z : ℝ) (Z : Config N) := out_o_mat_raw_heavy F L back third κ z A k Z ∧
    out_o_mat_raw_light F L back third κ z A k Z
  have hQ (k : ℕ) (hk : 1≤k) (z : ℝ) (hz : z∈R) :
      ∃ G : Set (Config N),MeasurableSet G ∧ μ Gᶜ≤ENNReal.ofReal (6*Real.exp (-(k:ℝ))) ∧
        ∀ Z∈G,Q k z Z := by
    obtain ⟨H,hm,hp,hH⟩ := hheavy F N L back third Λ (by omega) hF hL hO_ hpad z (hRvalid z hz) k hk
    obtain ⟨J,jm,jp,hJ⟩ := hlight F N L back third Λ (by omega) hF hL hO_ hpad z (hRvalid z hz) k hk
    refine ⟨H∩J,hm.inter jm,?_ ,?_⟩
    · rw [Set.compl_inter]
      refine (measure_union_le _ _).trans ((add_le_add hp jp).trans ?_)
      rw [←ENNReal.ofReal_add (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))]
      exact ENNReal.ofReal_le_ofReal (by linarith [Real.exp_pos (-(k:ℝ))])
    intro Z hZ
    refine ⟨?_,?_⟩
    · intro S₀ Λ₀ hprices hcap
      obtain ⟨O,hO,hOgood⟩ := hH Z hZ.1 S₀ Λ₀ hprices hcap
      exact ⟨O,hO,fun S hS=>(hOgood S hS).trans
        (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hAh hscale)⟩
    · intro w hw B hB hW
      exact (hJ Z hZ.2 w hw B hB hW).trans
        (add_le_add_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAl hscale) (show 0 ≤ 2 * Real.exp 1 by positivity)) _)
  obtain ⟨k,hk,hkmax,G,hG,hG'⟩ := matrix_grid_confidence hF.two a ha R hR μ Q hQ
  refine ⟨G,hG,?_⟩
  intro Z hZ S₀ Λ₀ hΛ₀ hprices hcap
  let B := (1+(⌈Λ₀⌉₊:ℝ))^2*(5*(2*Real.exp 1+10)*k)
  have hB : 0≤B := by unfold B; positivity
  let E (z : ℝ) (O : Finset (Fin N)) :=
    ∀ S⊆S₀\O,∀ Λ₁ : ℝ,0≤Λ₁→
      (∀ i∈S,(((S.erase i).filter (Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i)).card:ℝ)≤Λ₁)→
      (∀ i∈S,∑ j∈S.erase i,Tw F L back Z (Icc F.α F.θ) i j≤Λ₁)→
      out_o_mat_five_sum F L back third Z κ z S₀ S ≤ matrixSelectK N k A Λ₀ Λ₁ * out_o_mat_five_cost F L
  have hE (z : ℝ) (hz : z∈R) : ∃ O : Finset (Fin N),(O.card:ℝ)≤B ∧ E z O := by
    obtain ⟨O,hcard,hMass⟩ := (hG' Z hZ z hz).1 S₀ Λ₀ hprices hcap
    refine ⟨O,hcard,fun S hS Λ₁ hΛ₁ hFine hTr=>?_⟩
    exact out_o_mat_five_local F L back third Z P Bs T pad Cf cf Λ κ z A Λ₀ Λ₁ k hF hL hO_ hpad
      (hRvalid z hz) hA hΛ₀ hΛ₁ S₀ S (fun i hi=>(Finset.mem_sdiff.mp (hS hi)).1)
      hprices hcap hFine hTr (hG' Z hZ z hz).2 (hMass S hS)
  obtain ⟨O,hO,hdel⟩ := matrix_grid_deletion R B E hE
  refine ⟨O,?_,?_⟩
  · have hB' : B≤(1+(⌈Λ₀⌉₊:ℝ))^2*(5*(2*Real.exp 1+10)*((a+31)*likelihoodScale N*logScale N)) := by
      unfold B
      gcongr
    exact hO.trans ((mul_le_mul hR hB' hB (by positivity)).trans_eq (by unfold out_o_mat_grid_del; ring))
  intro S hS Λ₁ hΛ₁ hFine hTr z hz
  obtain ⟨y,hy,hzy,hyz⟩ := hRcover z hz
  obtain ⟨D,hDO,hD⟩ := hdel y hy
  have hSD : S⊆S₀\D := fun i hi=>Finset.mem_sdiff.mpr
    ⟨(Finset.mem_sdiff.mp (hS hi)).1,fun hd=>(Finset.mem_sdiff.mp (hS hi)).2 (hDO hd)⟩
  have Hy := hD S hSD Λ₁ hΛ₁ (hFine y (hRvalid y hy)) hTr
  have hz₀ : 0<z := (Real.rpow_pos_of_pos hn _).trans_le hz.1
  have hw := matrix_W_radius F L back Z κ z y hκ.le hz₀ hzy hyz
  have ht i j : 0≤Tw F L back Z (Icc F.α F.θ) i j := out_o_tw_nonneg ..
  have htime : L.I.InTime F.E.T := ⟨hF.ok.start.trans hL.start,hL.order,hL.suffix.trans (hL.stop.trans hF.ok.stop),hL.len⟩
  obtain ⟨_,hBK,_,_⟩ := out_o_mat_kernel F L back hF.env htime hF.two hL hO_
  let X (i j k : Fin N) := ∑ l∈((S₀.erase i).erase j).erase k,∑ n∈(((S₀.erase i).erase j).erase k).erase l,
    L.I.Bker F.E back (rr L) (Z (if third then k else i)) (Z l)*out_o_mat_near F L back (Z l) (Z n)
  have hX (i j k : Fin N) : 0≤X i j k :=
    Finset.sum_nonneg fun l _=> Finset.sum_nonneg fun n _=>mul_nonneg (hBK _ _).1 (out_o_mat_near_nonneg F L back _ _)
  have H := matrix_triple_weight_mono S _ _ (Tw F L back Z (Icc F.α F.θ)) X ht hX 4 hw
  change out_o_mat_five_sum F L back third Z κ z S₀ S≤4*out_o_mat_five_sum F L back third Z κ y S₀ S at H
  refine H.trans ((mul_le_mul_of_nonneg_left Hy (by norm_num)).trans ?_)
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (add_nonneg hscale (by unfold charge; positivity))
  unfold matrixSelectK matrixGridK
  have hk' : (k:ℝ)/likelihoodScale N≤(a+31)*logScale N :=
    (div_le_iff₀ hp₀).mpr (hkmax.trans_eq (by ring))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add_right
  calc
    _=100*Λ₁^2*Λ₀^2*logScale N*((k:ℝ)/likelihoodScale N) := by ring
    _≤_ := (mul_le_mul_of_nonneg_left hk' (by positivity)).trans_eq (by ring)

end ChaosF.Proofs
