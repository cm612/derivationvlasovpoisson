module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.HatMatrixLocalMat
public import ChaosF.Section7.Proofs.ArrTubesTest

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory S6 S7 Classical
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 800000 in
/-- Collect the uniform deterministic inputs after the common deletion.
All three sources of constants are dominated by K. -/
theorem hat_matrix_local_data {N : ℕ} (F : Pred) (L : Restart N) (Z : Config N) (Y : Fin N→Fin N→ℝ→Pos)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf κ a : ℝ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) {ΛL : ℝ} (hL : L.Ok F ΛL)
    (hN : 3≤N) (hpad : scTau N≤pad/2) (hsm : 32*Cf*scTau N≤scBf N) (hlog : 10≤Real.log N)
    (hκ : 0≤κ) (hκρ : κ*scRho N≤scRf N) (ha : 0<a)
    (K Λ Λ₀ Agrid C₀ Cbdy Coef : ℝ) (m₀ : ℕ)
    (hK : 1≤K) (hΛ₀ : 0≤Λ₀) (hΛ₀K : Λ₀≤K) (hgrid : 0≤Agrid) (hgridK : Agrid≤K)
    (hC₀K : C₀*logScale N^m₀≤K) (hCbdy : 0≤Cbdy) (hCbdyK : Cbdy≤K)
    (S₀ S S' Obdy : Finset (Fin N)) (hS : S⊆S₀) (hSS : S⊆S') (hSO : ∀ i∈S,i∉Obdy)
    (hp : L.I.Prices F.E false Λ₀ S₀ Z) (hCo : F.Coarse L.I.a Z 20 (C₀*logScale N^m₀) S')
    (hTubes : ∀ i∈S,∑ j∈Finset.univ.erase i,Tw F L false Z (Icc F.α F.θ) i j≤K)
    (hOld : HatMatrixPrior F L Z Y κ K S₀ S)
    (hGrid : (∀ z∈Icc (F.E.ε N) (scRho N),∀ i∈S,(((S.erase i).filter (Fine F L false Z Y κ z (Icc L.I.b L.T') i)).card:ℝ)≤K)→
      (∀ i∈S,∑ j∈S.erase i,Tw F L false Z (Icc F.α F.θ) i j≤K)→
      ∀ z∈Icc (F.E.ε N) (scRho N),HatMatrixProbeBounds F L false Z Y κ z (matrixGridK N a Agrid Λ₀ K) S₀ S)
    (hFine : ∀ z∈Icc (F.E.ε N) (scRho N),∀ i∈S,
      (((S.erase i).filter (Fine F L false Z Y κ z (Icc L.I.b L.T') i)).card:ℝ)≤K)
    (hSmallIncl : ∀ z∈Icc (F.E.ε N) (scRho N),∀ i∈S,∀ j∈S,L.I.pr F.E false (Z i) (Z j)≤scRdir N→
      Fine F L false Z Y κ z (Icc L.I.b L.T') i j→Fine F L false Z (ypos F L false Z) (κ+1) z (Icc L.I.b L.T') i j)
    (hκ'ρ : (κ+1)*scRho N≤scRf N)
    (hcount : ∀ y∈Icc (scRdir N) (scRf N),∀ u∈Icc (scBf N/4) (4*Real.log N^2),
      ∀ z∈Icc (F.E.ε N) (scRho N),∀ A : Finset (Fin 2→Fin N),
      (∀ τ∈A,Function.Injective τ ∧ (∀ i,τ i∉Obdy) ∧
        u≤spd F L false Z (τ 0) (τ 1) ∧ spd F L false Z (τ 0) (τ 1)≤2*u ∧
        L.I.pr F.E false (Z (τ 0)) (Z (τ 1))≤y ∧
        Fine F L false Z (ypos F L false Z) (κ+1) z (Icc L.I.b L.T') (τ 0) (τ 1))→
      (∃ (Λ' : ℝ) (S' : Finset (Fin N)),F.Coarse L.I.a Z 20 Λ' S' ∧ ∀ τ∈A,∀ i,τ i∈S')→
      ∀ D : ℕ,(∀ v,(A.filter fun τ=>∃ i,τ i=v).card≤D)→
      (A.card:ℝ)≤Cbdy*(N:ℝ)^2*y*z*min y z*u^3*D)
    (hcap : ∀ i,∑ l∈S₀.erase i,min 1 (L.I.Bker F.E false L.I.d (Z i) (Z l))≤Λ₀)
    (hΛK : Λ≤K)
    (hCoef : 400*matrixBigK a*K^6*logScale N^7≤Coef)
    (hCoef' : 400*matrixBigK a*K^6*logScale N^7≤(N:ℝ)^(1/10000:ℝ))
    (hKCoef : K≤Coef) :
    ∀ z∈Icc (F.E.ε N) (scRho N),∀ sl : Fin N→ℝ,DevBound F L false Z Λ S₀ sl→
      ∑ i∈S,∑ j∈S.erase i,Ww F L false Z Y κ z (Icc L.I.b L.T') i j*
        ∑ k∈(S.erase i).erase j,Tw F L false Z (Icc F.α F.θ) i k*(matT F L false Z L.I.d S₀ sl i+matT F L false Z L.I.d S₀ sl k)≤
      Coef*(N*scTau N^3*(L.I.h^3*(charge N/L.I.d^3)*(L.I.h+a0 L.I.d N)))+tiny L (1/10000)/scTau N := by
  obtain ⟨ht,hth,_,_,_,_⟩ := pth_prop_time hF.two L hL.level
  have hh : 0<L.I.h := ht.trans_le hth
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hK₀ : 0≤K := zero_le_one.trans hK
  have hlog₁ := prc_logScale_ge_one hF.two
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hq : 0≤charge N := by unfold charge; positivity
  have hRdir : 0<scRdir N := by unfold scRdir scRf powScale; positivity
  let μ := RepulsiveChaos.markLaw F.E.f L.I.a
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hF.env.data.toDensData L.I.a
    ⟨by linarith [hF.ok.start,hF.mem.1,hF.env.data.pad_pos],by linarith [hF.ok.stop,hF.mem.2,hF.env.data.pad_pos]⟩).1
  obtain ⟨_,hT,_⟩ := matrix_theta_facts L.I.a P Bs T pad Cf cf hF hpad (μ:=μ) rfl
  obtain ⟨_,hBK,_,_⟩ := matrix_step_kernel_facts L false P Bs T pad Cf cf ΛL hF hL hpad (μ:=μ) rfl
  have hT₀ (i j : Fin N) : 0≤Tw F L false Z (Icc F.α F.θ) i j := hT _ _
  have hTr (i : Fin N) (hi : i∈S) : ∑ j∈S.erase i,Tw F L false Z (Icc F.α F.θ) i j≤K := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _=>hT₀ _ _)).trans (hTubes i hi)
    exact Finset.erase_subset_erase _ (Finset.subset_univ _)
  let A := matrixBigK a*K^4*logScale N^7
  have hA : 0≤A := by unfold A; positivity [matrix_bigk_pos a ha]
  obtain ⟨hKA,hgridA,hsmallA⟩ := matrix_big_bounds hF.two a K Λ₀ Agrid ha hK hΛ₀ hΛ₀K hgrid hgridK
  have hdata (z : ℝ) (hz : z∈Icc (F.E.ε N) (scRho N)) : HatMatrixBounds F L false Z Y κ z A S₀ S := by
    have hW (i j : Fin N) : 0≤Ww F L false Z Y κ z (Icc L.I.b L.T') i j := by
      unfold Ww; split_ifs <;> positivity
    have hD (i j : Fin N) : 0≤bn F L false Z S₀ i j := matrix_bn_nonneg F L false Z S₀ hp hh hL.order i j
    have hsmall := matrix_small_partner_weight F L false Z P Bs T pad Cf cf (κ+1) z ΛL C₀ Cbdy m₀ hF hL hN hpad hsm hlog (by positivity) hκ'ρ hz hCbdy
      S S' Obdy hSS hSO hCo (fun i hi=>hp.speed i (hS hi)) hcount
    have hcompare : (∑ i∈S,∑ j∈S.erase i,(if L.I.pr F.E false (Z i) (Z j)≤scRdir N then
        Ww F L false Z Y κ z (Icc L.I.b L.T') i j else 0)) ≤
        ∑ i∈S,∑ j∈S.erase i,(if L.I.pr F.E false (Z i) (Z j)≤scRdir N then
        Ww F L false Z (ypos F L false Z) (κ+1) z (Icc L.I.b L.T') i j else 0) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      by_cases hpr : L.I.pr F.E false (Z i) (Z j)≤scRdir N
      · rw [ite_eq_left hpr,ite_eq_left hpr]
        unfold Ww
        by_cases hf : Fine F L false Z Y κ z (Icc L.I.b L.T') i j
        · rw [ite_eq_left hf,ite_eq_left (hSmallIncl z hz i hi j (Finset.mem_of_mem_erase hj) hpr hf)]
        · rw [ite_eq_right hf]
          split_ifs <;> positivity
      · rw [ite_eq_right hpr,ite_eq_right hpr]
    have hsmall := hcompare.trans hsmall
    have hsmall' := hsmall.trans (mul_le_mul_of_nonneg_right
      (matrix_small_weight_coeff N hF.two K Cbdy (C₀*logScale N^m₀) hK hCbdy hCbdyK hC₀K) (by positivity))
    have Hsmall := hat_matrix_small_direct_sum F L false Z Y P Bs T pad Cf cf κ z ΛL ((3584*K^2*logScale N^7)*(N*scRdir N)) K hF hL
      hN hpad hsm hlog S₀ S (fun i hi=>hp.speed i (hS hi)) hK₀ hT₀ hTr hsmall'
    exact hat_matrix_prepare_bounds F L Z Y κ z K _ _ A S₀ S hF.two hh hW hT₀ hD
      hKA hgridA hsmallA hz (hGrid hFine hTr z hz) hOld (Hsmall.trans_eq (by ring))
  have hcoef : 100*(1+Λ)*(1+Λ₀)*A≤400*matrixBigK a*K^6*logScale N^7 := by
    have H1 : 1+Λ≤2*K := by linarith
    have H2 : 1+Λ₀≤2*K := by linarith
    have H := mul_le_mul H1 H2 (by positivity) (by positivity)
    have H' := mul_le_mul_of_nonneg_right H (show 0≤100*A by positivity)
    unfold A at H' ⊢
    nlinarith only [H']
  exact hat_matrix_local_final F L Z Y κ Λ Λ₀ Coef A S₀ S hS hF.two hF.env.beta hL hΛ₀ hA hp
    (fun i j=>hBK (Z i) (Z j)) hcap hT₀ (hcoef.trans hCoef) (hcoef.trans hCoef') hdata

end ChaosF.Proofs
