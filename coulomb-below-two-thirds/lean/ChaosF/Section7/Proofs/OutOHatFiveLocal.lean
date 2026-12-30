module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.OutOHatFiveHeavy
public import ChaosF.Section7.Proofs.OutOHatFiveLight
public import ChaosF.Section7.Proofs.OutOHatFiveSelected
public import ChaosF.Section7.Proofs.MatrixProbeBoundsMono

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

def out_o_hat_raw_light {N : ℕ} (F : Pred) (L : Restart N) (third : Bool) (χ : ℝ→ℝ) (κ z A B₀ : ℝ) (k : ℕ) (p : Config N×(Fin N→Pos)) : Prop :=
  ∀ w : (Fin 5→Fin N)→ℝ,(∀ a,0≤w a ∧ w a≤1)→∀ J : ℝ,0≤J→
    (∀ i,∑ a∈Finset.univ.filter (fun a=>i∈Finset.univ.image a),w a*out_o_hat_five_actual F L third χ κ z B₀ a p≤J)→
    ∑ a,w a*out_o_hat_five_actual F L third χ κ z B₀ a p≤2*Real.exp 1*(A*(N*scTau N^3*L.I.h*rr L))+2*(k:ℝ)*5*J


set_option maxHeartbeats 750000 in
theorem out_o_hat_five_local {N : ℕ} (F : Pred) (L : Restart N) (third : Bool) (χ : ℝ→ℝ) (Zh : Config N) (ξ : Fin N→Pos) (B₀ : ℝ)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ κ z A Λ₀ Λ₁ : ℝ) (k : ℕ)
    (hF : F.Setup (L.I.a) P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hO : L.Outer) (hpad : scTau N≤pad/2) (hz : z∈Icc (F.E.ε N) (scRho N))
    (hA : 0≤A) (hΛ₀ : 0≤Λ₀) (hΛ₁ : 0≤Λ₁)
    (hξ : ∀ i,‖ξ i‖≤1) (Z : Config N := shift Zh ξ) (hZ : Z = shift Zh ξ := by rfl)
    (S₀ S : Finset (Fin N)) (hS : S⊆S₀) (hp : L.I.Prices F.E false Λ₀ S₀ Z)
    (hcap : ∀ i∈S₀,∑ l∈S₀.erase i,min 1 (L.I.Bker F.E false (rr L) (Z i) (Z l))≤Λ₀)
    (hFine : ∀ i∈S,(((S.erase i).filter (Fine F L false Z (arr_hat_y F L χ Zh Z) κ z (Icc L.I.b L.T') i)).card:ℝ)≤Λ₁)
    (hTr : ∀ i∈S,∑ j∈S.erase i,Tw F L false Z (Icc F.α F.θ) i j≤Λ₁)
    (hMask : ∀ i∈S,∀ j∈S,Fine F L false Z (arr_hat_y F L χ Zh Z) κ z (Icc L.I.b L.T') i j →
      hatMatrixMask F L B₀ j i Zh)
    (hLight : out_o_hat_raw_light F L third χ κ z A B₀ k (Zh,ξ))
    (hHeavy : ∑ a∈Finset.univ.filter (fun a : Fin 5→Fin N=>
      (∀ q,a q∈S₀) ∧ a 0∈S ∧ a 1∈S ∧ a 2∈S ∧
      (a (if third then 2 else 0)≠a 3 ∧ 1<L.I.Bker F.E false (rr L) (Z (a (if third then 2 else 0))) (Z (a 3))) ∧
      (a 3≠a 4 ∧ L.I.pr F.E false (Z (a 3)) (Z (a 4)) ≤ rr L)),
        out_o_hat_five_actual F L third χ κ z B₀ a (Zh,ξ)≤A*(N*scTau N^3*L.I.h*rr L)) :
    out_o_hat_five_sum F L third Z (arr_hat_y F L χ Zh Z) κ z S₀ S ≤
      matrixSelectK N k A Λ₀ Λ₁ * out_o_mat_five_cost F L := by
  subst Z
  let Z := shift Zh ξ
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by have := hF.two; omega)
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hε : 0<F.E.ε N := Real.rpow_pos_of_pos hn _
  have hq : 0≤charge N := by unfold charge; positivity
  have hp₀ : 0<likelihoodScale N := Real.rpow_pos_of_pos hn _
  have hlog := prc_logScale_ge_one hF.two
  obtain ⟨ht,hth,_,_,_,_⟩ := pth_prop_time hF.two L hL.level
  have hh := ht.trans_le hth
  have hdp : 0<rr L := (out_o_mat_radius hn L hO) ▸ Real.rpow_pos_of_pos hn _
  let μ := RepulsiveChaos.markLaw F.E.f (L.I.a)
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hF.env.data.toDensData (L.I.a)
    ⟨by linarith [hF.ok.start,hF.mem.1,hF.env.data.pad_pos],by linarith [hF.ok.stop,hF.mem.2,hF.env.data.pad_pos]⟩).1
  obtain ⟨_,hΘ,_⟩ := matrix_theta_facts (L.I.a) P Bs T pad Cf cf hF hpad (μ:=μ) rfl
  have htime : L.I.InTime F.E.T := ⟨hF.ok.start.trans hL.start,hL.order,hL.suffix.trans (hL.stop.trans hF.ok.stop),hL.len⟩
  obtain ⟨_,hB,_,_⟩ := out_o_mat_kernel F L false hF.env htime hF.two hL hO
  have hnear := out_o_mat_near_nonneg F L false
  have hU5 (a : Fin 5→Fin N) : 0≤out_o_hat_five_actual F L third χ κ z B₀ a (Zh,ξ) := by
    unfold out_o_hat_five_actual hatMatrixProbeTuple
    split_ifs
    · apply mul_nonneg (div_nonneg hq (sq_nonneg _))
      unfold out_o_mat_five_aux matrixFiveWeight
      split_ifs <;> first | exact mul_nonneg (mul_nonneg (hΘ _ _) (hB _ _).1) (hnear _ _) | exact le_rfl
    · exact le_rfl
  have Hl := out_o_hat_five_light_bound F L third χ Zh ξ B₀ P Bs T pad Cf cf Λ κ z hF hL hpad hO S₀ S hS Z rfl
    Λ₀ Λ₁ (A*(N*scTau N^3*L.I.h*rr L)) k hΛ₀ hΛ₁ (by positivity) (by positivity)
    hp hcap hFine hTr hLight
  have H := out_o_hat_five_selected F L third χ Zh ξ κ z B₀ S₀ S hξ hMask hp hS hU5
  refine H.trans ((add_le_add Hl hHeavy).trans ?_)
  change _ ≤ matrixSelectK N k A Λ₀ Λ₁ * out_o_mat_five_cost F L
  have hprice : charge N/z^2≤charge N/(F.E.ε N)^2 :=
    div_le_div_of_nonneg_left hq (sq_pos_of_pos hε) (pow_le_pow_left₀ hε.le hz.1 2)
  let x := N*scTau N^3*L.I.h*rr L
  let t := Real.sqrt (L.I.h/likelihoodScale N)
  let qz := charge N/z^2
  let qe := charge N/(F.E.ε N)^2
  let K := 100*(k:ℝ)*Λ₁^2*Λ₀^2*logScale N
  have hx : 0≤x := by unfold x; positivity
  have ht : 0≤t := Real.sqrt_nonneg _
  have hqe : 0≤qe := by unfold qe; positivity
  have hK : 0≤K := by unfold K; positivity
  have hC : 0≤(1+2*Real.exp 1)*A := by positivity
  have hscalar : 2*Real.exp 1*(A*x)+2*(k:ℝ)*5*(5*(Λ₁*qz)*Λ₁*Λ₀*(Λ₀*(2*logScale N*t)))+A*x≤
      matrixSelectK N k A Λ₀ Λ₁*(x+likelihoodScale N*qe*t) := by
    calc
      _=(1+2*Real.exp 1)*A*x+K*qz*t := by unfold K; ring
      _≤(1+2*Real.exp 1)*A*x+K*qe*t := add_le_add_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprice hK) ht) _
      _=(1+2*Real.exp 1)*A*x+(K/likelihoodScale N)*(likelihoodScale N*qe*t) := by field_simp [hp₀.ne']
      _≤_ := by
        unfold matrixSelectK K
        have H1 := mul_nonneg hC (show 0≤likelihoodScale N*qe*t by positivity)
        have H2 := mul_nonneg (show 0≤(100*(k:ℝ)*Λ₁^2*Λ₀^2*logScale N)/likelihoodScale N by positivity) hx
        nlinarith only [H1,H2]
  exact hscalar

end ChaosF.Proofs
