module
public import ChaosF.Section7.Proofs.MatrixCombineBounds

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory S6 S7 Classical
set_option backward.isDefEq.respectTransparency false

/-- The normalized matrix inputs, all on the same retained list.
These are the exact deterministic quantities supplied by the tests. -/
structure MatrixBounds {N : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (κ z A : ℝ) (S₀ S : Finset (Fin N)) : Prop where
  triple : matrixTripleSum S (fun i j=>Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j)
      (Tw F L back Z (Icc F.α F.θ)) (fun _ _ _=>1)≤A*(N*scTau N^3)
  four : matrixTripleSum S (fun i j=>Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j)
      (Tw F L back Z (Icc F.α F.θ))
      (fun i j k=>∑ l∈((S₀.erase i).erase j).erase k,bn F L back Z S₀ j l)≤A*(N*scTau N^3*L.I.h*dPlus L.I.h N)
  five : ∀ third : Bool,matrixTripleSum S (fun i j=>Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j)
      (Tw F L back Z (Icc F.α F.θ))
      (fun i j k=>∑ l∈((S₀.erase i).erase j).erase k,∑ n∈(((S₀.erase i).erase j).erase k).erase l,
        L.I.Bker F.E back L.I.d (Z (if third then k else i)) (Z l)*bn F L back Z S₀ l n)≤
      A*(N*scTau N^3*L.I.h*dPlus L.I.h N+
        likelihoodScale N*(charge N/(F.E.ε N)^2)*Real.sqrt (L.I.h/likelihoodScale N))
  near : matrixTripleSum S (fun i j=>Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j)
      (Tw F L back Z (Icc F.α F.θ))
      (fun i j k=>∑ l∈((S₀.erase i).erase j).erase k,(bn F L back Z S₀ i l+bn F L back Z S₀ k l))≤A*(N*scTau N^3*L.sq)
  repeated : matrixTripleSum S (fun i j=>Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j)
      (Tw F L back Z (Icc F.α F.θ)) (fun i j k=>bn F L back Z S₀ i k+bn F L back Z S₀ j k)≤
      A*(N*scTau N*(charge N*scTau N+charge N*scTau N*L.I.h/scRf N))
  direct : matrixTripleSum S (fun i j=>Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j)
      (Tw F L back Z (Icc F.α F.θ)) (fun i j _=>bn F L back Z S₀ i j)≤
      A*(scTau N^2+N*scRdir N*(charge N/(F.E.ε N*scBf N)))

set_option maxHeartbeats 800000 in
theorem matrix_deterministic {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N)
    (κ z Λ Λ₀ A : ℝ) (hΛ : 0≤Λ) (hΛ₀ : 0≤Λ₀) (hA : 0≤A)
    (S₀ S : Finset (Fin N)) (hS : S⊆S₀) (hp : L.I.Prices F.E back Λ₀ S₀ Z)
    (hN : 2≤N) (hβ : BetaRange F.E.β) {ΛL : ℝ} (hL : L.Ok F ΛL)
    (hB : ∀ i j,0≤L.I.Bker F.E back L.I.d (Z i) (Z j) ∧ L.I.Bker F.E back L.I.d (Z i) (Z j)≤charge N/L.I.d^3)
    (hcap : ∀ i,∑ j∈S₀.erase i,min 1 (L.I.Bker F.E back L.I.d (Z i) (Z j))≤Λ₀)
    (hT : ∀ i j,0≤Tw F L back Z (Icc F.α F.θ) i j)
    (hdata : MatrixBounds F L back Z κ z A S₀ S) (sl : Fin N→ℝ) (hsl : DevBound F L back Z Λ S₀ sl) :
    let M := charge N/L.I.d^3
    let lead := N*scTau N^3*(L.I.h^3*M*(L.I.h+a0 L.I.d N))
    let small := tiny L (1/5000)/scTau N
    matrixTripleSum S (fun i j=>Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j)
      (Tw F L back Z (Icc F.α F.θ)) (fun i _ k=>matT F L back Z L.I.d S₀ sl i+matT F L back Z L.I.d S₀ sl k)≤
      (100*(1+Λ)*(1+Λ₀)*A)*(lead+small) := by
  intro M lead small
  obtain ⟨ht,hth,_,_,_,_⟩ := pth_prop_time hN L hL.level
  have hh : 0<L.I.h := ht.trans_le hth
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hM := (matrix_cap_bounds hN L hL.level).1
  have hM₀ : 0≤M := zero_le_one.trans hM
  have ha0 : 0≤a0 L.I.d N := by unfold a0 scD likelihoodScale charge; positivity
  have hlead : 0≤lead := by unfold lead; positivity
  have hsmall : 0≤small := by unfold small tiny likelihoodScale; positivity
  let W := fun i j=>Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j
  let T := Tw F L back Z (Icc F.α F.θ)
  let D := bn F L back Z S₀
  let R := fun i=>∑ n,D i n
  let B := fun i j=>L.I.Bker F.E back L.I.d (Z i) (Z j)
  let V := fun i j k=>R i+R j+R k
  let X := fun (third : Bool) i j k=>∑ l∈((S₀.erase i).erase j).erase k,∑ n∈(((S₀.erase i).erase j).erase k).erase l,
    B (if third then k else i) l*D l n
  let C := L.I.h*(L.I.h+a0 L.I.d N)
  have hC : 0≤C := by unfold C; positivity
  have hW (i j : Fin N) : 0≤W i j := by unfold W Ww; split_ifs <;> first | exact div_nonneg (by unfold charge; positivity) (sq_nonneg _) | exact le_rfl
  have hD (i j : Fin N) : 0≤D i j := matrix_bn_nonneg F L back Z S₀ hp hh hL.order i j
  have hR (i : Fin N) : 0≤R i := Finset.sum_nonneg fun _ _=>hD _ _
  have hfixcoef : 1+2*(M*Λ₀)≤(1+2*Λ₀)*M := by nlinarith only [hM]
  have hnearcoef : 1+M*Λ₀+2*M≤(3+Λ₀)*M := by linarith only [hM]
  have hpoint (third : Bool) : matrixTripleSum S W T (fun i _ k=>matT F L back Z L.I.d S₀ sl (if third then k else i))≤
      L.I.h^2*Λ*((1+2*Λ₀)*M*C*matrixTripleSum S W T (fun _ _ _=>1)+
      (3+Λ₀)*M*matrixTripleSum S W T V+matrixTripleSum S W T (X third)) := by
    have H := matrix_triple_sum_mono S W T hW hT
      (fun i _ k=>matT F L back Z L.I.d S₀ sl (if third then k else i))
      (fun i j k=>L.I.h^2*Λ*((1+2*Λ₀)*M*C+((3+Λ₀)*M)*V i j k+X third i j k)) (by
        intro i hi j hj k hk
        obtain ⟨hji,hjS⟩ := Finset.mem_erase.mp hj
        obtain ⟨hkj,hk'⟩ := Finset.mem_erase.mp hk
        obtain ⟨hki,hkS⟩ := Finset.mem_erase.mp hk'
        have Hp := matrix_pointwise_actual F L back Z S₀ Λ Λ₀ hΛ hΛ₀ hp hh hL.order hM hB hcap ha0 sl hsl
          i j k (hS hi) (hS hjS) (hS hkS) hji.symm hki.symm hkj.symm third
        refine Hp.trans ?_
        change L.I.h^2*Λ*((1+2*(M*Λ₀))*C+(1+M*Λ₀+2*M)*V i j k+X third i j k)≤_
        exact mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add
          (mul_le_mul_of_nonneg_right hfixcoef hC)
          (mul_le_mul_of_nonneg_right hnearcoef (show 0≤V i j k from add_nonneg (add_nonneg (hR i) (hR j)) (hR k)))) _) (by positivity))
    rw [matrix_triple_sum_scale,matrix_triple_sum_add,matrix_triple_sum_add,matrix_triple_sum_one,matrix_triple_sum_scale] at H
    exact H
  have hRscaled := matrix_triple_near_scaled hN L hL.level F.E.β hβ S₀ S hS W T D (matrix_bn_diag F L back Z S₀)
    (matrix_bn_symm F L back Z S₀ hp) (matrix_bn_row F L back Z S₀) A hA
    hdata.near hdata.four hdata.repeated hdata.direct
  change L.I.h^2*M*matrixTripleSum S W T V≤A*(lead+9*small) at hRscaled
  have htr := hdata.triple
  change matrixTripleSum S W T (fun _ _ _=>1)≤A*(N*scTau N^3) at htr
  have hfixed := mul_le_mul_of_nonneg_left htr (show 0≤L.I.h^2*M*C by positivity)
  have hfixed' : L.I.h^2*M*C*matrixTripleSum S W T (fun _ _ _=>1)≤A*lead := by
    unfold lead C
    convert hfixed using 1 <;> ring
  have hfive (b : Bool) : L.I.h^2*matrixTripleSum S W T (X b)≤A*(lead+small) :=
    matrix_five_scaled hN L hL.level F.E.β hβ A _ hA (hdata.five b)
  have hsum (b : Bool) : matrixTripleSum S W T (fun i _ k=>matT F L back Z L.I.d S₀ sl (if b then k else i))≤
      Λ*A*((5+3*Λ₀)*lead+(28+9*Λ₀)*small) := by
    have H₁ := mul_le_mul_of_nonneg_left hfixed' (show 0≤Λ*(1+2*Λ₀) by positivity)
    have H₂ := mul_le_mul_of_nonneg_left hRscaled (show 0≤Λ*(3+Λ₀) by positivity)
    have H₃ := mul_le_mul_of_nonneg_left (hfive b) hΛ
    exact (hpoint b).trans (by nlinarith only [H₁,H₂,H₃])
  have h1 := hsum false
  have h2 := hsum true
  simp only [Bool.false_eq_true,ite_false] at h1
  simp only [ite_true] at h2
  change matrixTripleSum S W T (fun i _ k=>matT F L back Z L.I.d S₀ sl i+matT F L back Z L.I.d S₀ sl k)≤_
  rw [matrix_triple_sum_add]
  refine (add_le_add h1 h2).trans ?_
  have H₁ : 2*Λ*(5+3*Λ₀)≤100*(1+Λ)*(1+Λ₀) := by nlinarith [mul_nonneg hΛ hΛ₀]
  have H₂ : 2*Λ*(28+9*Λ₀)≤100*(1+Λ)*(1+Λ₀) := by nlinarith [mul_nonneg hΛ hΛ₀]
  have E₁ := mul_le_mul_of_nonneg_right H₁ (show 0≤A*lead by positivity)
  have E₂ := mul_le_mul_of_nonneg_right H₂ (show 0≤A*small by positivity)
  nlinarith only [E₁,E₂]

end ChaosF.Proofs
