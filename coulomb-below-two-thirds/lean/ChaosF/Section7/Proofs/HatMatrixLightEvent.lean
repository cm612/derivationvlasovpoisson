module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.HatMatrixHeavyEvent
public import ChaosF.Section7.Proofs.MatrixLightRows
public import ChaosF.Section7.Proofs.MatrixHeavyEvent

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

theorem hat_matrix_fine_weight_row {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ→ℝ)
    (p : Config N×(Fin N→Pos)) (κ z Λ : ℝ) (S : Finset (Fin N)) (i : Fin N)
    (h : (((S.erase i).filter (Fine F L false (shift p.1 p.2) (hatMatrixY F L χ p) κ z (Icc L.I.b L.T') i)).card:ℝ)≤Λ) :
    ∑ j∈S.erase i,Ww F L false (shift p.1 p.2) (hatMatrixY F L χ p) κ z (Icc L.I.b L.T') i j≤Λ*(charge N/z^2) := by
  unfold Ww
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right h (div_nonneg (by unfold charge; positivity) (sq_nonneg _))

set_option maxHeartbeats 800000 in
/-- Fixed-radius light five-label estimate from the actual weighted event.
Only weighted row caps are required, so both dense and sparse encounter
shells are treated together; the additive incidence budget is explicit. -/
theorem hat_matrix_five_light_bound {N : ℕ} (F : Pred) (L : Restart N) (third : Bool) (χ : ℝ→ℝ)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ κ z B₀ : ℝ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hpad : scTau N≤pad/2) (p : Config N×(Fin N→Pos)) (S₀ S : Finset (Fin N)) (hS : S⊆S₀)
    (Λ₀ Λ₁ A₀ k : ℝ) (hΛ₀ : 0≤Λ₀) (hΛ₁ : 0≤Λ₁) (hA₀ : 0≤A₀) (hk : 0≤k)
    (hprices : L.I.Prices F.E false Λ₀ S₀ (shift p.1 p.2))
    (hcap : ∀ i∈S₀,∑ l∈S₀.erase i,min 1 (L.I.Bker F.E false L.I.d ((shift p.1 p.2) i) ((shift p.1 p.2) l))≤Λ₀)
    (hFine : ∀ i∈S,(((S.erase i).filter (Fine F L false (shift p.1 p.2) (hatMatrixY F L χ p) κ z (Icc L.I.b L.T') i)).card:ℝ)≤Λ₁)
    (hTr : ∀ i∈S,∑ j∈S.erase i,Tw F L false (shift p.1 p.2) (Icc F.α F.θ) i j≤Λ₁)
    (hG : ∀ w : (Fin 5→Fin N)→ℝ,(∀ a,0≤w a ∧ w a≤1)→∀ J : ℝ,0≤J→
      (∀ i,∑ a∈Finset.univ.filter (fun a=>i∈Finset.univ.image a),
        w a*hatMatrixFiveActual F L third χ κ z B₀ a p≤J)→
      ∑ a,w a*hatMatrixFiveActual F L third χ κ z B₀ a p≤2*Real.exp 1*A₀+2*k*5*J) :
    ∑ a∈Finset.univ.filter (fun a : Fin 5→Fin N=>
      (∀ q,a q∈S₀) ∧ a 0∈S ∧ a 1∈S ∧ a 2∈S ∧
      (a (if third then 2 else 0)≠a 3 ∧ L.I.Bker F.E false L.I.d ((shift p.1 p.2) (a (if third then 2 else 0))) ((shift p.1 p.2) (a 3))≤1) ∧
      (a 3≠a 4 ∧ L.I.near F.E false ((shift p.1 p.2) (a 3)) ((shift p.1 p.2) (a 4)))),
      hatMatrixFiveActual F L third χ κ z B₀ a p≤
      2*Real.exp 1*A₀+2*k*5*(5*(Λ₁*(charge N/z^2))*Λ₁*Λ₀*(Λ₀*(2*logScale N*Real.sqrt (L.I.h/likelihoodScale N)))) := by
  classical
  let back := false
  let Z := shift p.1 p.2
  let μ := RepulsiveChaos.markLaw F.E.f L.I.a
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hF.env.data.toDensData L.I.a
    ⟨by linarith [hF.ok.start,hF.mem.1,hF.env.data.pad_pos],by linarith [hF.ok.stop,hF.mem.2,hF.env.data.pad_pos]⟩).1
  obtain ⟨_,hB₀,hBsym,_⟩ := matrix_step_kernel_facts L back P Bs T pad Cf cf Λ hF hL hpad (μ:=μ) rfl
  obtain ⟨_,hT₀,_⟩ := matrix_theta_facts (L.I.from' back) P Bs T pad Cf cf hF hpad (μ:=μ) rfl
  obtain ⟨ht,hth,_,_,_,_⟩ := pth_prop_time hF.two L hL.level
  have hh := ht.trans_le hth
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by have := hF.two; omega)
  have hp : 0<likelihoodScale N := Real.rpow_pos_of_pos hn _
  have hlog := prc_logScale_ge_one hF.two
  have hq : 0≤charge N := by unfold charge; positivity
  let a := Λ₁*(charge N/z^2)
  let b := Λ₁
  let c := Λ₀
  let d := Λ₀*(2*logScale N*Real.sqrt (L.I.h/likelihoodScale N))
  have ha : 0≤a := mul_nonneg hΛ₁ (div_nonneg hq (sq_nonneg _))
  have hd : 0≤d := by unfold d; positivity
  let W := fun i j=>Ww F L back Z (hatMatrixY F L χ p) κ z (Icc L.I.b L.T') i j
  let Θ := fun i j=>matrixTheta F N (L.I.from' back) (Z i) (Z j)
  let B := fun i j=>if L.I.Bker F.E back L.I.d (Z i) (Z j)≤1 then L.I.Bker F.E back L.I.d (Z i) (Z j) else 0
  let D := fun i j=>matrixNearPrice L.I F.E back (Z i) (Z j)
  have hW (i j : Fin N) : 0≤W i j := by unfold W Ww; split_ifs <;> positivity
  have hΘ (i j : Fin N) : 0≤Θ i j := hT₀ _ _
  have hB (i j : Fin N) : 0≤B i j := by unfold B; split_ifs <;> first | exact (hB₀ _ _).1 | exact le_rfl
  have hD (i j : Fin N) : 0≤D i j := matrix_near_price_nonneg L.I F.E back hh hL.order _ _
  have hsW (i j : Fin N) : W i j=W j i := hat_matrix_fine_weight_symm F L χ p κ z i j
  have hsΘ (i j : Fin N) : Θ i j=Θ j i := matrix_theta_symm F N _ _ _
  have hsB (i j : Fin N) : B i j=B j i := by unfold B; simp only [hBsym (Z i) (Z j)]
  have hsD (i j : Fin N) : D i j=D j i := matrix_near_symm L.I F.E back _ _
  have hWrow (i : Fin N) (hi : i∈S) : ∑ j∈S.erase i,W i j≤a :=
    hat_matrix_fine_weight_row F L χ p κ z Λ₁ S i (hFine i hi)
  have hΘrow (i : Fin N) (hi : i∈S) : ∑ j∈S.erase i,Θ i j≤b := by
    simp_rw [Θ,←matrix_theta_eq L back Z]
    exact hTr i hi
  have hBrow (i : Fin N) (hi : i∈S₀) : ∑ j∈S₀.erase i,B i j≤c := by
    refine (Finset.sum_le_sum fun j _=>?_).trans (hcap i hi)
    unfold B
    split_ifs with h
    · rw [min_eq_right h]
    · exact le_min zero_le_one (hB₀ _ _).1
  have hDrow (i : Fin N) (hi : i∈S₀) : ∑ j∈S₀.erase i,D i j≤d :=
    matrix_near_row F L back Z S₀ Λ₀ hΛ₀ hF.two hL hprices i hi
  let W' := matrixRowMask S W
  let Θ' := matrixRowMask S Θ
  let B' := matrixRowMask S₀ B
  let D' := matrixRowMask S₀ D
  have hW' := matrix_mask_nonneg S W hW
  have hΘ' := matrix_mask_nonneg S Θ hΘ
  have hB' := matrix_mask_nonneg S₀ B hB
  have hD' := matrix_mask_nonneg S₀ D hD
  have hWr := matrix_mask_row S W a ha hWrow
  have hΘr := matrix_mask_row S Θ b hΛ₁ hΘrow
  have hBr := matrix_mask_row S₀ B c hΛ₀ hBrow
  have hDr := matrix_mask_row S₀ D d hd hDrow
  have hWc (j : Fin N) : ∑ i,W' i j≤a := by
    calc
      _ = ∑ i,W' j i := Finset.sum_congr rfl fun i _=>matrix_mask_symm S W hsW i j
      _ ≤ _ := hWr j
  have hΘc (j : Fin N) : ∑ i,Θ' i j≤b := by
    calc
      _ = ∑ i,Θ' j i := Finset.sum_congr rfl fun i _=>matrix_mask_symm S Θ hsΘ i j
      _ ≤ _ := hΘr j
  have hBc (j : Fin N) : ∑ i,B' i j≤c := by
    calc
      _ = ∑ i,B' j i := Finset.sum_congr rfl fun i _=>matrix_mask_symm S₀ B hsB i j
      _ ≤ _ := hBr j
  have hDc (j : Fin N) : ∑ i,D' i j≤d := by
    calc
      _ = ∑ i,D' j i := Finset.sum_congr rfl fun i _=>matrix_mask_symm S₀ D hsD i j
      _ ≤ _ := hDr j
  let Good := fun a : Fin 5→Fin N=>(∀ q,a q∈S₀) ∧ a 0∈S ∧ a 1∈S ∧ a 2∈S ∧
    (a (if third then 2 else 0)≠a 3 ∧ L.I.Bker F.E back L.I.d (Z (a (if third then 2 else 0))) (Z (a 3))≤1) ∧
    (a 3≠a 4 ∧ L.I.near F.E back (Z (a 3)) (Z (a 4)))
  let w := fun a : Fin 5→Fin N=>if Good a then (1:ℝ) else 0
  have hw (a : Fin 5→Fin N) : 0≤w a ∧ w a≤1 := by unfold w; split_ifs <;> norm_num
  let U := fun a : Fin 5→Fin N=>hatMatrixFiveActual F L third χ κ z B₀ a p
  have hdom (t : Fin 5→Fin N) : w t*U t≤W' (t 0) (t 1)*Θ' (t 0) (t 2)*
      B' (t (if third then 2 else 0)) (t 3)*D' (t 3) (t 4) := by
    have hpos : 0≤W' (t 0) (t 1)*Θ' (t 0) (t 2)*B' (t (if third then 2 else 0)) (t 3)*D' (t 3) (t 4) :=
      mul_nonneg (mul_nonneg (mul_nonneg (hW' _ _) (hΘ' _ _)) (hB' _ _)) (hD' _ _)
    by_cases hg : Good t
    swap
    · simp only [w,hg,ite_false,zero_mul]; exact hpos
    simp only [w,hg,ite_true,one_mul,U,hatMatrixFiveActual,hatMatrixProbeTuple]
    by_cases hif : hatMatrixTupleEvent F L χ (κ*z) (fun a=>hatMatrixMask F L B₀ (a 1) (a 0)) t p
    swap
    · rw [ite_eq_right hif]; exact hpos
    rw [ite_eq_left hif]
    have hf : Fine F L false Z (hatMatrixY F L χ p) κ z (Icc L.I.b L.T') (t 0) (t 1) := (hat_matrix_fine_iff F L χ p κ z (t 0) (t 1)).mp hif.2.2.2
    obtain ⟨hS₀,h0,h1,h2,hBgood,hDgood⟩ := hg
    have hr : t (if third then 2 else 0)∈S₀ := hS₀ _
    have h01 : t 1∈S.erase (t 0) := Finset.mem_erase.mpr ⟨fun h=> (by decide : (1:Fin 5)≠0) (hif.1 h),h1⟩
    have h02 : t 2∈S.erase (t 0) := Finset.mem_erase.mpr ⟨fun h=> (by decide : (2:Fin 5)≠0) (hif.1 h),h2⟩
    have h3 : t 3∈S₀.erase (t (if third then 2 else 0)) := Finset.mem_erase.mpr ⟨Ne.symm hBgood.1,hS₀ _⟩
    have h4 : t 4∈S₀.erase (t 3) := Finset.mem_erase.mpr ⟨Ne.symm hDgood.1,hS₀ _⟩
    have hs0 := hprices.speed (t 0) (hS h0)
    have hs1 := hprices.speed (t 1) (hS h1)
    have hw_eq : W' (t 0) (t 1)=charge N/z^2 := by
      unfold W' matrixRowMask
      rw [ite_eq_left ⟨h0,h01⟩]
      unfold W Ww
      rw [ite_eq_left hf]
    have hθ_eq : Θ' (t 0) (t 2)=Θ (t 0) (t 2) := by
      unfold Θ' matrixRowMask
      rw [ite_eq_left ⟨h0,h02⟩]
    have hb_eq : B' (t (if third then 2 else 0)) (t 3)=L.I.Bker F.E back L.I.d (Z (t (if third then 2 else 0))) (Z (t 3)) := by
      change (if t (if third then 2 else 0)∈S₀ ∧ t 3∈S₀.erase (t (if third then 2 else 0)) then B (t (if third then 2 else 0)) (t 3) else 0)=_
      rw [ite_eq_left ⟨hr,h3⟩]
      unfold B
      rw [ite_eq_left hBgood.2]
    have hd_eq : D' (t 3) (t 4)=D (t 3) (t 4) := by
      unfold D' matrixRowMask
      rw [ite_eq_left ⟨hS₀ _,h4⟩]
    rw [hw_eq,hθ_eq,hb_eq,hd_eq]
    unfold hatMatrixActualWeight matrixFiveAux
    change charge N/z^2*matrixFiveWeight (logScale N^2) (matrixTheta F N (L.I.from' back)) (L.I.Bker F.E back L.I.d) (matrixNearPrice L.I F.E back) third (fun r=>Z (t r))≤_
    unfold matrixFiveWeight
    rw [ite_eq_left ⟨hs0,hs1⟩]
    change charge N/z^2*(Θ (t 0) (t 2)*L.I.Bker F.E back L.I.d (Z (t (if third then 2 else 0))) (Z (t 3))*D (t 3) (t 4))≤_
    ring_nf
    exact le_rfl
  have J₀ : 0≤5*a*b*c*d := by unfold a b c d; positivity
  have hinc (i : Fin N) : ∑ t∈Finset.univ.filter (fun t=>i∈Finset.univ.image t),w t*U t≤5*a*b*c*d :=
    (Finset.sum_le_sum fun t _=>hdom t).trans
      (matrix_light_incidence W' Θ' B' D' a b c d ha hΛ₁ hΛ₀ hd hW' hΘ' hB' hD' hWr hWc hΘr hΘc hBr hBc hDr hDc third i)
  have H := hG w hw (5*a*b*c*d) J₀ hinc
  have he (t : Fin 5→Fin N) : w t*U t=if Good t then U t else 0 := by unfold w; split_ifs <;> simp
  change (∑ t,w t*U t)≤_ at H
  simp_rw [he] at H
  rw [←Finset.sum_filter] at H
  exact H

end ChaosF.Proofs
