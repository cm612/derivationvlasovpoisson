module

public import ChaosF.Section7.Proofs.HatPropNearPointwise
public import ChaosF.Section7.Proofs.W1NearFinishArray

/-! # Frozen-list and common-deletion bookkeeping for the translated near clause -/

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory ChaosF.S6 ChaosF.S7 Classical

set_option maxHeartbeats 750000 in
theorem w2_hat_near_finish_after_tests {N K : ℕ}
    (F : Pred) (L : Restart N) (back : Bool) (Z : Config N) (Yhat : Fin N → Fin N → ℝ → Pos)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ)
    (hF : F.Setup (L.I.from' back) P Bs T pad Cf cf N)
    (Λn : ℝ) (hL : L.Ok F Λn) (κ s : ℝ) (hκ : 0≤κ) (hSet : W1NearSetup F L κ pad Cf K s)
    (S₀ : Finset (Fin N)) (hPr : L.I.Prices F.E back Λn S₀ Z)
    (M A₀ Av Au Ap Aj Aco Bfin : ℝ)
    (hM : 1≤M) (hA₀ : 0≤A₀) (hA₀M : A₀≤M) (hAvM : Av≤M) (hAuM : Au≤M) (hApM : Ap≤M)
    (hAjM : Aj≤M) (hAcoM : Aco≤M) (hΛnM : Λn≤M)
    (D : ℕ) (hD1 : 1≤D) (hDM : M≤D) (hDV : 20+16*logScale N^2≤D)
    (hDC : 2*(12*logScale N^2*(1+A₀)*(1+M))≤D)
    (hDP : 2*Λn*logScale N≤4*(D:ℝ))
    (hDfin : (34359738368:ℝ)*logScale N^4*(D:ℝ)^5≤Bfin)
    (hOmax : (2+M)*M+4*M≤Bfin)
    (hbox : logScale N^2≤(N:ℝ)^3)
    (Oe Ov Ou Op Oj : Finset (Fin N))
    (hOe : (Oe.card:ℝ)≤A₀*likelihoodScale N)
    (hOv : (Ov.card:ℝ)≤Av*likelihoodScale N)
    (hOu : (Ou.card:ℝ)≤Au*likelihoodScale N)
    (hOp : (Op.card:ℝ)≤Ap*likelihoodScale N)
    (hOj : (Oj.card:ℝ)≤Aj*likelihoodScale N)
    (hAdj : ∀ z≤scRho N,∀ i∉Oj,∀ j∉Oj,Fine F L back Z Yhat κ z (Icc L.I.b L.T') i j →
      (F.cgraph (L.I.from' back) Z 20).Adj i j)
    (E : W2NearEvent F L back Z Yhat K s κ A₀ Oe)
    (hVS : ∀ S⊆S₀\Ov,w2NearVisit F L back Z Yhat κ Av S)
    (hUS : ∀ S⊆S₀\Ou,w2NearWeighted F L back Z Yhat κ Au S)
    (hPS : ∀ S⊆S₀\Op,∀ i∈S,‖(Z i).1‖≤logScale N^2)
    (hvMono : ∀ {S : Finset (Fin N)},0≤L.I.h→Av≤M→w2NearVisit F L back Z Yhat κ Av S→w2NearVisit F L back Z Yhat κ M S)
    (huMono : ∀ {S : Finset (Fin N)},0≤L.I.h→Au≤M→w2NearWeighted F L back Z Yhat κ Au S→w2NearWeighted F L back Z Yhat κ M S) :
    ∃ O : Finset (Fin N),(O.card:ℝ)≤Bfin*likelihoodScale N ∧
      ∀ S S' : Finset (Fin N),S⊆S₀→(∀ i∈S,i∉O)→S⊆S'→F.Coarse (L.I.from' back) Z 20 Aco S'→
      ∀ Λ₁ : ℝ,Bfin≤Λ₁→∀ z∈Icc (F.E.ε N) (scRho N),w2NearSum F L back Z Yhat S S₀ κ z≤Λ₁*((N:ℝ)*scTau N^3*L.sq) := by
  have hM₀ : 0≤M := zero_le_one.trans hM
  have hlik₀ : 0≤likelihoodScale N := by unfold likelihoodScale; positivity
  have hlik : 1≤likelihoodScale N := (tut_log_le_p N (by have := hF.two; omega)).2
  have hΛn := w1_near_price_const_nonneg F L Λn hL hSet.hh.le (by have := hSet.n200; omega)
  obtain ⟨Oe',hOe',hOeRel⟩ := mkt_removal F L back Z S₀ Oe (Λn) hΛn hPr.degree
  let O := ((Oe∪Oe')∪((Ov∪Ou)∪Op))∪Oj
  have hoE : Oe⊆O := fun i hi => mem_union_left _ (mem_union_left _ (mem_union_left _ hi))
  have hoE' : Oe'⊆O := fun i hi => mem_union_left _ (mem_union_left _ (mem_union_right _ hi))
  have hoV : Ov⊆O := fun i hi => mem_union_left _ (mem_union_right _ (mem_union_left _ (mem_union_left _ hi)))
  have hoU : Ou⊆O := fun i hi => mem_union_left _ (mem_union_right _ (mem_union_left _ (mem_union_right _ hi)))
  have hoP : Op⊆O := fun i hi => mem_union_left _ (mem_union_right _ (mem_union_right _ hi))
  have hoJ : Oj⊆O := fun i hi => mem_union_right _ hi
  have hOeM := hOe.trans (mul_le_mul_of_nonneg_right hA₀M hlik₀)
  have hOvM := hOv.trans (mul_le_mul_of_nonneg_right hAvM hlik₀)
  have hOuM := hOu.trans (mul_le_mul_of_nonneg_right hAuM hlik₀)
  have hOpM := hOp.trans (mul_le_mul_of_nonneg_right hApM hlik₀)
  have hOe'M : (Oe'.card:ℝ)≤(1+M)*(M*likelihoodScale N) :=
    hOe'.trans (mul_le_mul (by linarith) hOeM (Nat.cast_nonneg _) (by positivity))
  have hOcard : (O.card:ℝ)≤(2+M)*M*likelihoodScale N+4*M*likelihoodScale N := by
    have h₁ : ((Oe∪Oe').card:ℝ)≤(Oe.card:ℝ)+Oe'.card := by exact_mod_cast card_union_le Oe Oe'
    have h₂ : ((Ov∪Ou).card:ℝ)≤(Ov.card:ℝ)+Ou.card := by exact_mod_cast card_union_le Ov Ou
    have h₃ : (((Ov∪Ou)∪Op).card:ℝ)≤((Ov∪Ou).card:ℝ)+Op.card := by exact_mod_cast card_union_le (Ov∪Ou) Op
    have h₄ : ((((Oe∪Oe')∪((Ov∪Ou)∪Op))).card:ℝ)≤((Oe∪Oe').card:ℝ)+((Ov∪Ou)∪Op).card := by exact_mod_cast card_union_le (Oe∪Oe') ((Ov∪Ou)∪Op)
    have h₅ : (O.card:ℝ) ≤ ((((Oe∪Oe')∪((Ov∪Ou)∪Op))).card:ℝ)+Oj.card := by
      exact_mod_cast card_union_le ((Oe∪Oe')∪((Ov∪Ou)∪Op)) Oj
    have hOjM := hOj.trans (mul_le_mul_of_nonneg_right hAjM hlik₀)
    linarith only [h₁,h₂,h₃,h₄,h₅,hOeM,hOvM,hOuM,hOpM,hOjM,hOe'M]
  refine ⟨O,hOcard.trans ?_,?_⟩
  · calc
      _ = ((2+M)*M+4*M)*likelihoodScale N := by ring
      _ ≤ Bfin*likelihoodScale N := mul_le_mul_of_nonneg_right hOmax hlik₀
  intro S S' hS hSO hSS' hCo Λ₁ hΛ₁
  have hsub (D₀ : Finset (Fin N)) (hD₀ : D₀⊆O) : S⊆S₀\D₀ :=
    fun i hi=>mem_sdiff.mpr ⟨hS hi,fun hd=>hSO i hi (hD₀ hd)⟩
  have hPr' := current_prices_mono L.I F.E back S₀ Z (Λn) M hΛnM hSet.hh.le hPr
  have hV := hvMono hSet.hh.le hAvM (hVS S (hsub Ov hoV))
  have hU := huMono hSet.hh.le hAuM (hUS S (hsub Ou hoU))
  have hSpeed := hPr.speed
  have hBound (i : Fin N) (hi : i∈S) : arr_Window.Bounded N (Z i) := by
    refine ⟨?_,hSpeed i (hS hi)⟩
    rw [Prod.norm_def]
    exact max_le ((hPS S (hsub Op hoP) i hi).trans hbox) ((hSpeed i (hS hi)).trans hbox)
  have hPast := w1_near_past_budget F L back Z S₀ P Bs T pad Cf cf (Λn) hF hL hΛn hPr
  have hPast' : ∑ i∈S₀,∑ l∈S₀.erase i,bn F L back Z S₀ i l≤(D:ℝ)*N*(4*L.sq) := by
    refine hPast.trans ?_
    have hs : 0≤L.sq := Real.sqrt_nonneg _
    calc
      _ ≤ (4*(D:ℝ))*((N:ℝ)*L.sq) :=
        mul_le_mul_of_nonneg_right hDP (by positivity)
      _ = _ := by ring
  have hdet := w2_hat_near_pointwise F L back Z Yhat P Bs T pad Cf cf hF (Λn) hL κ s hκ hSet
    S₀ S Oe S' hS hBound (fun i hi h=>hSO i hi (hoE h)) (fun i hi l hne=>hOeRel i l hne (fun h=>hSO i hi (hoE' h)))
    M (Aco) (A₀) hM₀ hPr' hSS' hCo (fun z hz i hi j hj => hAdj z hz i (fun h => hSO i hi (hoJ h)) j (fun h => hSO j hj (hoJ h))) hA₀ hU hV E
    D hD1 (hA₀M.trans hDM) hDV hDC
    hDM (hAcoM.trans hDM) hPast'
  intro z hz
  have hs : 0≤L.sq := Real.sqrt_nonneg _
  have hτ : 0≤scTau N := hSet.hτ.le
  exact (hdet z hz).trans (mul_le_mul_of_nonneg_right (hDfin.trans hΛ₁) (by positivity))


end ChaosF.Proofs
