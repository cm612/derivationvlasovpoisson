module

public import ChaosF.Section7.Proofs.HatPropNearTuple

/-! # Near propagation prices in the translated classes -/

@[expose] public section
namespace ChaosF.Proofs
open Set Finset ChaosF.S6 ChaosF.S7 Classical

set_option maxHeartbeats 800000 in
/-- The sharp per-class bound for both possible past receivers. The
only large factors are explicit powers of a common logarithmic degree
and test bound D. -/
theorem w2_near_class_cost {N K : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N) (Yhat : Fin N → Fin N → ℝ → Pos)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (hF : F.Setup (L.I.from' back) P Bs T pad Cf cf N)
    (S₀ S O : Finset (Fin N)) (hS : S⊆S₀) (hBound : ∀ i∈S,arr_Window.Bounded N (Z i))
    (hD : ∀ i∈S,i∉O) (hPD : ∀ i∈S,∀ l,Ne F L back Z S₀ i l→l∉O)
    (Λ : ℝ) (hΛ : 0≤Λ) (hPr : L.I.Prices F.E back Λ S₀ Z)
    (κ z s A₀ : ℝ) (hA₀ : 0≤A₀) (hz : z∈Icc (F.E.ε N) (scRho N)) (hz₀ : 0<z)
    (hzShell : z∈shells F.E N) (hT : w2NearWeighted F L back Z Yhat κ Λ S)
    (E : W2NearEvent F L back Z Yhat K s κ A₀ O)
    (hτ : 0<scTau N) (hR : 0<scRf N) (hR2 : scRf N≤2)
    (hh : 0<L.I.h) (hd : 0<dPlus L.I.h N) (hε : 0<F.E.ε N)
    (e f : W1NearIndex K) (c : Fin 4) (hc : c=0∨c=2) (𝒮 : Finset (Fin 4→Fin N))
    (D : ℕ) (hD1 : 1≤D) (hDA : A₀≤D) (hDV : 20+16*logScale N^2≤D)
    (hDC : 2*(12*logScale N^2*(1+A₀)*(1+Λ))≤D)
    (hR₁ : ∀ i,(mkt_nf (w2NearFine F L back Z Yhat κ z S) S₀ i).card≤D)
    (hR₂ : ∀ i,(mkt_nb (w2NearFine F L back Z Yhat κ z S) S₀ i).card≤D)
    (hQ₁ : ∀ i,(mkt_nf (w1NearPastRel F L back Z S₀ s (w1NearV F L K f) (w1NearW F L K f)) S₀ i).card≤D)
    (hQ₂ : ∀ i,(mkt_nb (w1NearPastRel F L back Z S₀ s (w1NearV F L K f) (w1NearW F L K f)) S₀ i).card≤D)
    (hFine : charge N/z^2*((S ×ˢ S).filter fun e=>w2NearFine F L back Z Yhat κ z S e.1 e.2).card≤(D:ℝ)*N*scTau N)
    (hPast : charge N/(w1NearV F L K f*w1NearW F L K f)*
      ((S ×ˢ S₀).filter fun e=>w1NearPastRel F L back Z S₀ s (w1NearV F L K f) (w1NearW F L K f) e.1 e.2).card≤(D:ℝ)*N*(4*L.sq))
    (h𝒮 : ∀ x∈𝒮,Function.Injective x ∧ x 0∈S ∧ x 1∈S ∧ x 2∈S ∧ x 3∈S₀ ∧
      w2NearFine F L back Z Yhat κ z S (x 0) (x 1) ∧
      w1NearHit F L back Z (w1NearY N K e) (w1NearU N K e) (x 0) (x 2) ∧
      w1NearPastRel F L back Z S₀ s (w1NearV F L K f) (w1NearW F L K f) (x c) (x 3)) :
    let y := w1NearY N K e
    let u := w1NearU N K e
    let v := w1NearV F L K f
    let w := w1NearW F L K f
    let A := charge N/z^2
    let θ := min (charge N*scTau N/(y^2*u)) (charge N*scTau N^2/y^3)
    let B := charge N/(v*w)
    A*θ*B*𝒮.card≤32*(D:ℝ)^5*((N:ℝ)*scTau N^3*L.sq) := by
  intro y u v w A θ B
  let R := w2NearFine F L back Z Yhat κ z S
  let Q := w1NearPastRel F L back Z S₀ s v w
  let H := w1NearHit F L back Z y u
  let Y := N*arr_tube_vol N y u
  let m := (N:ℝ)*scTau N*z^2
  let lam := N*L.I.h*v^2*(w*min 1 (w^3))
  let C := 12*logScale N^2*(1+A₀)*(1+Λ)
  have hn : 0<N := by have := hF.two; omega
  have hD₀ : 0≤(D:ℝ) := Nat.cast_nonneg _
  have hD₁ : 1≤(D:ℝ) := by exact_mod_cast hD1
  obtain ⟨hy,hy2,hu,hyu,hcap⟩ := w1_near_yu_valid e hR hR2 hτ
  obtain ⟨hv,hw,hvd,hvw⟩ := w1_near_vw_valid F L f hε hh hd
  have hy0 : 0<y := hR.trans_le hy
  obtain ⟨hA,hθ,hB,hm,hY,hlam,hAm,hθY,hBlam,hvol⟩ :=
    w1_near_actual_prices L z y u v w hn hτ hh hz₀ hy0 hu hv hw hvd hcap
  have hC : 0≤C := by unfold C; positivity
  have hs : 0≤L.sq := Real.sqrt_nonneg _
  obtain ⟨hOrd,hPastTube,hFineTube⟩ := w2_near_tube_apply F L back Z Yhat P Bs T pad Cf cf hF S₀ S O hS hBound hD hPD Λ hΛ hPr
    κ z s A₀ hA₀ hz hz₀ hT E hτ hR hR2 hh hd hε e f
  have htree (d : ℕ) (hdeg : ∀ k,(𝒮.filter fun x=>∃ i,x i=k).card≤d) :
      (𝒮.card:ℝ)≤(D:ℝ)^2*((N:ℝ)*m*Y*lam)*d := by
    have h := w2_near_tree_apply F L back Z Yhat s κ A₀ z O S S₀ E hS hD hPD hF.ok.length hPr.speed e f c hc hzShell 𝒮 h𝒮 d hdeg
    have hvol' : scTau N*y^2*(u*min 1 (u^3))≤(D:ℝ)*arr_tube_vol N y u :=
      hvol.trans (mul_le_mul_of_nonneg_right hDV (arr_tube_vol_nonneg hy0.le u))
    refine h.trans ?_
    change A₀*((N:ℝ)^4*(scTau N*z^2)*(scTau N*y^2*(u*min 1 (u^3)))*(L.I.h*v^2*(w*min 1 (w^3))))*d≤_
    calc
      _ ≤ (D:ℝ)*((N:ℝ)^4*(scTau N*z^2)*((D:ℝ)*arr_tube_vol N y u)*(L.I.h*v^2*(w*min 1 (w^3))))*d := by gcongr
      _ = _ := by unfold m Y lam; ring
  have hsym : ∀ i k,H i k→H k i := w1_near_hit_symm F L back Z y u
  have hbase : 0≤(N:ℝ)*scTau N^3*L.sq := by positivity
  rcases hc with rfl|rfl
  · have htri (d : ℕ) (hdeg : ∀ k,((𝒮.image (fun x=>(![x 0,x 1,x 3] : Fin 3→Fin N))).filter fun x=>∃ i,x i=k).card≤d) :
        ((𝒮.image (fun x=>(![x 0,x 1,x 3] : Fin 3→Fin N))).card:ℝ)≤(D:ℝ)*((N:ℝ)*m*lam)*d := by
      have h := w2_near_triple_apply F L back Z Yhat s κ A₀ z O S S₀ E hS hD hPD hPr.speed f hzShell 𝒮
        (fun x hx=>by obtain ⟨hi,h₀,h₁,h₂,h₃,hr,hH,hq⟩ := h𝒮 x hx; exact ⟨hi,h₀,h₁,h₃,hr,hq⟩) d hdeg
      refine h.trans ?_
      change A₀*((N:ℝ)^3*(scTau N*z^2)*(L.I.h*v^2*(w*min 1 (w^3))))*d≤_
      calc
        _ ≤ (D:ℝ)*((N:ℝ)^3*(scTau N*z^2)*(L.I.h*v^2*(w*min 1 (w^3))))*d := by gcongr
        _ = _ := by unfold m lam; ring
    have h := w1_near_shared_regimes S S₀ hS R H Q 𝒮 (fun x hx=>by
      obtain ⟨_,h₀,h₁,h₂,h₃,hr,hh,hq⟩ := h𝒮 x hx
      exact ⟨h₀,h₁,h₂,h₃,hr,hh,hq⟩) hsym (scTau N) (4*L.sq) A θ B Y m lam C ((D:ℝ)^2) D
      hτ.le (by positivity) hA hθ hB hY hm hlam hC (sq_nonneg _) hD₀ hAm.le hθY hBlam hOrd D hDC hR₁ hR₂ hQ₁ hQ₂ htree htri
    refine h.trans ?_
    have hCD : 2*C≤(D:ℝ) := hDC
    have hDpow : (D:ℝ)^4≤(D:ℝ)^5 := by gcongr; norm_num
    calc
      _ = (24*C*(D:ℝ)^3+16*(D:ℝ)^5)*((N:ℝ)*scTau N^3*L.sq) := by ring
      _ ≤ (12*(D:ℝ)^4+16*(D:ℝ)^5)*((N:ℝ)*scTau N^3*L.sq) := by
        apply mul_le_mul_of_nonneg_right _ hbase
        nlinarith only [mul_le_mul_of_nonneg_right hCD (pow_nonneg hD₀ 3)]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hbase
        nlinarith only [hDpow,pow_nonneg hD₀ 5]
  · have h := w1_near_other_regimes S S₀ hS R H Q 𝒮 (fun x hx=>by
      obtain ⟨_,h₀,h₁,h₂,h₃,hr,hh,hq⟩ := h𝒮 x hx
      exact ⟨h₀,h₁,h₂,h₃,hr,hh,hq⟩) hsym (scTau N) (4*L.sq) A θ B Y m lam C D D ((D:ℝ)^2)
      hτ.le (by positivity) hA hθ hB hY hm hlam hC hD₀ hD₀ (sq_nonneg _) hAm.le hθY hBlam hFine hPast hFineTube hPastTube
      D hDC hR₁ hR₂ hQ₁ hQ₂ htree
    refine h.trans ?_
    have hCD : 2*C≤(D:ℝ) := hDC
    have hDpow : (D:ℝ)^2≤(D:ℝ)^5 := by gcongr; norm_num
    calc
      _ = (16*C*(D:ℝ)+16*(D:ℝ)^5)*((N:ℝ)*scTau N^3*L.sq) := by ring
      _ ≤ (8*(D:ℝ)^2+16*(D:ℝ)^5)*((N:ℝ)*scTau N^3*L.sq) := by
        apply mul_le_mul_of_nonneg_right _ hbase
        nlinarith only [mul_le_mul_of_nonneg_right hCD hD₀]
      _ ≤ _ := by apply mul_le_mul_of_nonneg_right _ hbase; linarith only [hDpow,pow_nonneg hD₀ 5]

set_option maxHeartbeats 750000 in
theorem w2_near_far_cost {N K : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N) (Yhat : Fin N → Fin N → ℝ → Pos)
    (S₀ S O : Finset (Fin N)) (hS : S⊆S₀)
    (hD : ∀ i∈S,i∉O) (hPD : ∀ i∈S,∀ l,Ne F L back Z S₀ i l→l∉O)
    (hSpeed : ∀ i∈S₀,‖(Z i).2‖≤logScale N^2)
    (κ z s A₀ : ℝ) (hA₀ : 0≤A₀) (hz₀ : 0<z) (hzShell : z∈shells F.E N)
    (E : W2NearEvent F L back Z Yhat K s κ A₀ O)
    (hn : 0<N) (hτ : 0<scTau N) (hR : 0<scRf N) (hR2 : scRf N≤2)
    (hh : 0<L.I.h) (hd : 0<dPlus L.I.h N) (hε : 0<F.E.ε N)
    (f : W1NearIndex K) (c : Fin 4) (hc : c=0∨c=2) (𝒮 : Finset (Fin 4→Fin N))
    (D : ℕ) (hD1 : 1≤D) (hDA : A₀≤D)
    (hR₁ : ∀ i,(mkt_nf (w2NearFine F L back Z Yhat κ z S) S₀ i).card≤D)
    (hR₂ : ∀ i,(mkt_nb (w2NearFine F L back Z Yhat κ z S) S₀ i).card≤D)
    (hQ₁ : ∀ i,(mkt_nf (w1NearPastRel F L back Z S₀ s (w1NearV F L K f) (w1NearW F L K f)) S₀ i).card≤D)
    (hQ₂ : ∀ i,(mkt_nb (w1NearPastRel F L back Z S₀ s (w1NearV F L K f) (w1NearW F L K f)) S₀ i).card≤D)
    (hFine : charge N/z^2*((S ×ˢ S).filter fun e=>w2NearFine F L back Z Yhat κ z S e.1 e.2).card≤(D:ℝ)*N*scTau N)
    (hPast : charge N/(w1NearV F L K f*w1NearW F L K f)*
      ((S ×ˢ S₀).filter fun e=>w1NearPastRel F L back Z S₀ s (w1NearV F L K f) (w1NearW F L K f) e.1 e.2).card≤(D:ℝ)*N*(4*L.sq))
    (h𝒮 : ∀ x∈𝒮,Function.Injective x ∧ x 0∈S ∧ x 1∈S ∧ x 2∈S ∧ x 3∈S₀ ∧
      w2NearFine F L back Z Yhat κ z S (x 0) (x 1) ∧
      w1NearPastRel F L back Z S₀ s (w1NearV F L K f) (w1NearW F L K f) (x c) (x 3)) :
    let v := w1NearV F L K f
    let w := w1NearW F L K f
    let A := charge N/z^2
    let θ := charge N*scTau N^2
    let B := charge N/(v*w)
    A*θ*B*𝒮.card≤32*(D:ℝ)^5*((N:ℝ)*scTau N^3*L.sq) := by
  intro v w A θ B
  let R := w2NearFine F L back Z Yhat κ z S
  let Q := w1NearPastRel F L back Z S₀ s v w
  let m := (N:ℝ)*scTau N*z^2
  let lam := N*L.I.h*v^2*(w*min 1 (w^3))
  have hD₀ : 0≤(D:ℝ) := Nat.cast_nonneg _
  have hD₁ : 1≤(D:ℝ) := by exact_mod_cast hD1
  obtain ⟨hy,_,hu,_,hcap⟩ := w1_near_yu_valid f hR hR2 hτ
  obtain ⟨hv,hw,hvd,hvw⟩ := w1_near_vw_valid F L f hε hh hd
  obtain ⟨hA,_,hB,hm,_,hlam,hAm,_,hBlam,_⟩ :=
    w1_near_actual_prices L z (w1NearY N K f) (w1NearU N K f) v w hn hτ hh hz₀ (hR.trans_le hy) hu hv hw hvd hcap
  have hs : 0≤L.sq := Real.sqrt_nonneg _
  have hbase : 0≤(N:ℝ)*scTau N^3*L.sq := by positivity
  rcases hc with rfl|rfl
  · let P := 𝒮.image (fun x=>(![x 0,x 1,x 3] : Fin 3→Fin N))
    have hdegP := w1_near_shared_triple_card S₀ S R Q D hR₁ hR₂ hQ₁ hQ₂ 𝒮 (fun x hx=>by
      obtain ⟨_,h₀,h₁,h₂,h₃,hr,hq⟩ := h𝒮 x hx
      refine ⟨?_ ,hr,hq⟩
      intro i
      fin_cases i
      · exact hS h₀
      · exact hS h₁
      · exact hS h₂
      · exact h₃)
    have htri := w2_near_triple_apply F L back Z Yhat s κ A₀ z O S S₀ E hS hD hPD hSpeed f hzShell 𝒮
      (fun x hx=>by obtain ⟨hi,h₀,h₁,h₂,h₃,hr,hq⟩ := h𝒮 x hx; exact ⟨hi,h₀,h₁,h₃,hr,hq⟩) _ hdegP
    have hP : (P.card:ℝ)≤(3*(D:ℝ)^3)*((N:ℝ)*m*lam) := by
      refine htri.trans ?_
      change A₀*((N:ℝ)^3*(scTau N*z^2)*(L.I.h*v^2*(w*min 1 (w^3))))*((3*D^2 : ℕ):ℝ)≤_
      calc
        _ ≤ (D:ℝ)*((N:ℝ)^3*(scTau N*z^2)*(L.I.h*v^2*(w*min 1 (w^3))))*((3*D^2 : ℕ):ℝ) := by gcongr
        _ = _ := by unfold m lam; push_cast; ring
    have h := w1_near_far_shared 𝒮 P (fun x hx=>mem_image.mpr ⟨x,hx,rfl⟩)
      A B (scTau N) (4*L.sq) m lam (3*(D:ℝ)^3) hn hA hB hτ.le (by positivity) hm hlam (by positivity) hAm.le hBlam hP
    refine h.trans ?_
    have hDpow : (D:ℝ)^3≤(D:ℝ)^5 := by gcongr; norm_num
    calc
      _ = 12*(D:ℝ)^3*((N:ℝ)*scTau N^3*L.sq) := by ring
      _ ≤ _ := by apply mul_le_mul_of_nonneg_right _ hbase; nlinarith only [hDpow,pow_nonneg hD₀ 3]
  · have h := w1_near_far_other 𝒮 ((S ×ˢ S).filter fun e=>R e.1 e.2)
      ((S ×ˢ S₀).filter fun e=>Q e.1 e.2) (fun x hx=>by
        obtain ⟨_,h₀,h₁,h₂,h₃,hr,hq⟩ := h𝒮 x hx
        exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h₀,h₁⟩,hr⟩,mem_filter.mpr ⟨mem_product.mpr ⟨h₂,h₃⟩,hq⟩⟩)
      A B (scTau N) (4*L.sq) D D hn hA hB hτ.le (by positivity) hD₀ hD₀ hFine hPast
    refine h.trans ?_
    have hDpow : (D:ℝ)^2≤(D:ℝ)^5 := by gcongr; norm_num
    calc
      _ = 4*(D:ℝ)^2*((N:ℝ)*scTau N^3*L.sq) := by ring
      _ ≤ _ := by apply mul_le_mul_of_nonneg_right _ hbase; nlinarith only [hDpow,sq_nonneg (D:ℝ)]


set_option maxHeartbeats 750000 in
theorem w2_near_sumclass_card {N K : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N) (Yhat : Fin N → Fin N → ℝ → Pos)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (hF : F.Setup (L.I.from' back) P Bs T pad Cf cf N)
    (S₀ S O : Finset (Fin N)) (hS : S⊆S₀) (hBound : ∀ i∈S,arr_Window.Bounded N (Z i))
    (hD : ∀ i∈S,i∉O) (hPD : ∀ i∈S,∀ l,Ne F L back Z S₀ i l→l∉O)
    (Λ : ℝ) (hΛ : 0≤Λ) (hPr : L.I.Prices F.E back Λ S₀ Z)
    (κ z s A₀ : ℝ) (hA₀ : 0≤A₀) (hz : z∈Icc (F.E.ε N) (scRho N)) (hz₀ : 0<z)
    (hzShell : z∈shells F.E N) (hT : w2NearWeighted F L back Z Yhat κ Λ S)
    (E : W2NearEvent F L back Z Yhat K s κ A₀ O)
    (hτ : 0<scTau N) (hR : 0<scRf N) (hR2 : scRf N≤2)
    (hh : 0<L.I.h) (hd : 0<dPlus L.I.h N) (hε : 0<F.E.ε N)
    (c : Bool) (e : W1NearSumClass K) (D : ℕ) (hD1 : 1≤D) (hDA : A₀≤D) (hDV : 20+16*logScale N^2≤D)
    (hDC : 2*(12*logScale N^2*(1+A₀)*(1+Λ))≤D)
    (hR₁ : ∀ i,(mkt_nf (w2NearFine F L back Z Yhat κ z S) S₀ i).card≤D)
    (hR₂ : ∀ i,(mkt_nb (w2NearFine F L back Z Yhat κ z S) S₀ i).card≤D)
    (hQ₁ : ∀ i,(mkt_nf (w1NearPastRel F L back Z S₀ s (w1NearV F L K e.2) (w1NearW F L K e.2)) S₀ i).card≤D)
    (hQ₂ : ∀ i,(mkt_nb (w1NearPastRel F L back Z S₀ s (w1NearV F L K e.2) (w1NearW F L K e.2)) S₀ i).card≤D)
    (hFine : charge N/z^2*((S ×ˢ S).filter fun e=>w2NearFine F L back Z Yhat κ z S e.1 e.2).card≤(D:ℝ)*N*scTau N)
    (hPast : charge N/(w1NearV F L K e.2*w1NearW F L K e.2)*
      ((S ×ˢ S₀).filter fun f=>w1NearPastRel F L back Z S₀ s (w1NearV F L K e.2) (w1NearW F L K e.2) f.1 f.2).card≤(D:ℝ)*N*(4*L.sq)) :
    (charge N/z^2)*w1NearMidPrice N K e.1*
      (charge N/(w1NearV F L K e.2*w1NearW F L K e.2))*(w2NearClassQuad F L back Z Yhat S S₀ s κ z c e).card≤
      32*(D:ℝ)^5*((N:ℝ)*scTau N^3*L.sq) := by
  let f : Fin 4 := if c then 2 else 0
  have hf : f=0∨f=2 := by cases c <;> simp [f]
  have hcast (x : Fin 4→Fin N) : x f=(if c then x 2 else x 0) := by cases c <;> rfl
  rcases e with ⟨a,b⟩
  cases a with
  | none =>
    let 𝒮 := w2NearClassQuad F L back Z Yhat S S₀ s κ z c (none,b)
    change (charge N/z^2)*(charge N*scTau N^2)*(charge N/(w1NearV F L K b*w1NearW F L K b))*𝒮.card≤_
    apply w2_near_far_cost F L back Z Yhat S₀ S O hS hD hPD hPr.speed κ z s A₀ hA₀ hz₀ hzShell E
      (by have := hF.two; omega) hτ hR hR2 hh hd hε b f hf 𝒮 D hD1 hDA hR₁ hR₂ hQ₁ hQ₂ hFine hPast
    intro x hx
    simp only [𝒮,w2NearClassQuad,mkt_quad,Finset.mem_filter,Finset.mem_univ,true_and,w1NearClassPred] at hx
    obtain ⟨hi,h₀,h₁,h₂,h₃,hr,hH,hq⟩ := hx
    exact ⟨hi,h₀,h₁,h₂,h₃,hr,by rw [hcast x]; exact hq⟩
  | some a =>
    let 𝒮 := w2NearClassQuad F L back Z Yhat S S₀ s κ z c (some a,b)
    change (charge N/z^2)*(min (charge N*scTau N/(w1NearY N K a^2*w1NearU N K a))
      (charge N*scTau N^2/(w1NearY N K a)^3))*(charge N/(w1NearV F L K b*w1NearW F L K b))*𝒮.card≤_
    apply w2_near_class_cost F L back Z Yhat P Bs T pad Cf cf hF S₀ S O hS hBound hD hPD Λ hΛ hPr
      κ z s A₀ hA₀ hz hz₀ hzShell hT E hτ hR hR2 hh hd hε a b f hf 𝒮 D hD1 hDA hDV hDC
      hR₁ hR₂ hQ₁ hQ₂ hFine hPast
    intro x hx
    simp only [𝒮,w2NearClassQuad,mkt_quad,Finset.mem_filter,Finset.mem_univ,true_and,w1NearClassPred] at hx
    obtain ⟨hi,h₀,h₁,h₂,h₃,hr,hH,hq⟩ := hx
    exact ⟨hi,h₀,h₁,h₂,h₃,hr,hH,by rw [hcast x]; exact hq⟩


end ChaosF.Proofs
