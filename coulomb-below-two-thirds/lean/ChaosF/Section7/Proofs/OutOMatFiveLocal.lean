module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.OutOMatFiveHeavy
public import ChaosF.Section7.Proofs.OutOMatFiveSelected
public import ChaosF.Section7.Proofs.MatrixProbeBoundsMono

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

def out_o_mat_raw_heavy {N : ℕ} (F : Pred) (L : Restart N) (back third : Bool) (κ z A : ℝ) (k : ℕ) (Z : Config N) : Prop :=
  ∀ (S₀ : Finset (Fin N)) (Λ₀ : ℝ),L.I.Prices F.E back Λ₀ S₀ Z→
    (∀ i∈S₀,∑ l∈S₀.erase i,min 1 (L.I.Bker F.E back (rr L) (Z i) (Z l))≤Λ₀)→
    ∃ O : Finset (Fin N),(O.card:ℝ)≤(1+(⌈Λ₀⌉₊:ℝ))^2*(5*(2*Real.exp 1+10)*k) ∧
      ∀ S⊆S₀\O,
      ∑ a∈Finset.univ.filter (fun a : Fin 5→Fin N=>
        (∀ q,a q∈S₀) ∧ a 0∈S ∧ a 1∈S ∧ a 2∈S ∧
        (a (if third then 2 else 0)≠a 3 ∧ 1<L.I.Bker F.E back (rr L) (Z (a (if third then 2 else 0))) (Z (a 3))) ∧
        (a 3≠a 4 ∧ L.I.pr F.E back (Z (a 3)) (Z (a 4)) ≤ rr L)),
        out_o_mat_five_actual F L back third κ z a Z≤A*(N*scTau N^3*L.I.h*rr L)

def out_o_mat_raw_light {N : ℕ} (F : Pred) (L : Restart N) (back third : Bool) (κ z A : ℝ) (k : ℕ) (Z : Config N) : Prop :=
  ∀ w : (Fin 5→Fin N)→ℝ,(∀ a,0≤w a ∧ w a≤1)→∀ J : ℝ,0≤J→
    (∀ i,∑ a∈Finset.univ.filter (fun a=>i∈Finset.univ.image a),w a*out_o_mat_five_actual F L back third κ z a Z≤J)→
    ∑ a,w a*out_o_mat_five_actual F L back third κ z a Z≤2*Real.exp 1*(A*(N*scTau N^3*L.I.h*rr L))+2*(k:ℝ)*5*J


noncomputable def out_o_mat_five_sum {N : ℕ} (F : Pred) (L : Restart N) (b third : Bool)
    (Z : Config N) (κ z : ℝ) (S₀ S : Finset (Fin N)) :=
  matrixTripleSum S (fun i j=>Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j)
    (Tw F L b Z (Icc F.α F.θ))
    (fun i j k=>∑ l∈((S₀.erase i).erase j).erase k,∑ n∈(((S₀.erase i).erase j).erase k).erase l,
      L.I.Bker F.E b (rr L) (Z (if third then k else i)) (Z l)*out_o_mat_near F L b (Z l) (Z n))

noncomputable def out_o_mat_five_cost {N : ℕ} (F : Pred) (L : Restart N) :=
  N*scTau N^3*L.I.h*rr L+likelihoodScale N*(charge N/(F.E.ε N)^2)*Real.sqrt (L.I.h/likelihoodScale N)

set_option maxHeartbeats 750000 in
theorem out_o_mat_five_local {N : ℕ} (F : Pred) (L : Restart N) (back third : Bool) (Z : Config N)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ κ z A Λ₀ Λ₁ : ℝ) (k : ℕ)
    (hF : F.Setup (L.I.from' back) P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hO : L.Outer) (hpad : scTau N≤pad/2) (hz : z∈Icc (F.E.ε N) (scRho N))
    (hA : 0≤A) (hΛ₀ : 0≤Λ₀) (hΛ₁ : 0≤Λ₁)
    (S₀ S : Finset (Fin N)) (hS : S⊆S₀) (hp : L.I.Prices F.E back Λ₀ S₀ Z)
    (hcap : ∀ i∈S₀,∑ l∈S₀.erase i,min 1 (L.I.Bker F.E back (rr L) (Z i) (Z l))≤Λ₀)
    (hFine : ∀ i∈S,(((S.erase i).filter (Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i)).card:ℝ)≤Λ₁)
    (hTr : ∀ i∈S,∑ j∈S.erase i,Tw F L back Z (Icc F.α F.θ) i j≤Λ₁)
    (hLight : out_o_mat_raw_light F L back third κ z A k Z)
    (hHeavy : ∑ a∈Finset.univ.filter (fun a : Fin 5→Fin N=>
      (∀ q,a q∈S₀) ∧ a 0∈S ∧ a 1∈S ∧ a 2∈S ∧
      (a (if third then 2 else 0)≠a 3 ∧ 1<L.I.Bker F.E back (rr L) (Z (a (if third then 2 else 0))) (Z (a 3))) ∧
      (a 3≠a 4 ∧ L.I.pr F.E back (Z (a 3)) (Z (a 4)) ≤ rr L)),
        out_o_mat_five_actual F L back third κ z a Z≤A*(N*scTau N^3*L.I.h*rr L)) :
    out_o_mat_five_sum F L back third Z κ z S₀ S ≤
      matrixSelectK N k A Λ₀ Λ₁ * out_o_mat_five_cost F L := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by have := hF.two; omega)
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hε : 0<F.E.ε N := Real.rpow_pos_of_pos hn _
  have hq : 0≤charge N := by unfold charge; positivity
  have hp₀ : 0<likelihoodScale N := Real.rpow_pos_of_pos hn _
  have hlog := prc_logScale_ge_one hF.two
  obtain ⟨ht,hth,_,_,_,_⟩ := pth_prop_time hF.two L hL.level
  have hh := ht.trans_le hth
  have hdp : 0<rr L := (out_o_mat_radius hn L hO) ▸ Real.rpow_pos_of_pos hn _
  let μ := RepulsiveChaos.markLaw F.E.f (L.I.from' back)
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hF.env.data.toDensData (L.I.from' back)
    ⟨by linarith [hF.ok.start,hF.mem.1,hF.env.data.pad_pos],by linarith [hF.ok.stop,hF.mem.2,hF.env.data.pad_pos]⟩).1
  obtain ⟨_,hΘ,_⟩ := matrix_theta_facts (L.I.from' back) P Bs T pad Cf cf hF hpad (μ:=μ) rfl
  have htime : L.I.InTime F.E.T := ⟨hF.ok.start.trans hL.start,hL.order,hL.suffix.trans (hL.stop.trans hF.ok.stop),hL.len⟩
  obtain ⟨_,hB,_,_⟩ := out_o_mat_kernel F L back hF.env htime hF.two hL hO
  have hnear := out_o_mat_near_nonneg F L back
  have hU5 (a : Fin 5→Fin N) : 0≤out_o_mat_five_actual F L back third κ z a Z := by
    unfold out_o_mat_five_actual matrixProbeTuple
    split_ifs
    · apply mul_nonneg (div_nonneg hq (sq_nonneg _))
      unfold out_o_mat_five_aux matrixFiveWeight
      split_ifs <;> first | exact mul_nonneg (mul_nonneg (hΘ _ _) (hB _ _).1) (hnear _ _) | exact le_rfl
    · exact le_rfl
  have Hl := out_o_mat_five_light_bound F L back third P Bs T pad Cf cf Λ κ z hF hL hpad hO Z S₀ S hS
    Λ₀ Λ₁ (A*(N*scTau N^3*L.I.h*rr L)) k hΛ₀ hΛ₁ (by positivity) (by positivity)
    hp hcap hFine hTr hLight
  have H := out_o_mat_five_selected F L back third Z κ z S₀ S hp hS hU5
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
