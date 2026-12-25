module
public import ChaosF.Section7.Proofs.W1HatNearClassCost
public import ChaosF.Section7.Proofs.W1HatNearFarCost
public import ChaosF.Section7.Proofs.W1HatNearSumClasses

@[expose] public section
namespace ChaosF.Proofs
open Set Finset ChaosF.S6 ChaosF.S7 Classical

set_option maxHeartbeats 750000 in
theorem w1_hat_sumclass_card {N K : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N) (PredY : Fin N→Fin N→ℝ→Pos)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (hF : F.Setup (L.I.from' back) P Bs T pad Cf cf N)
    (S₀ S O : Finset (Fin N)) (hS : S⊆S₀) (hBound : ∀ i∈S,arr_Window.Bounded N (Z i))
    (hD : ∀ i∈S,i∉O) (hPD : ∀ i∈S,∀ l,Ne F L back Z S₀ i l→l∉O)
    (Λ : ℝ) (hΛ : 0≤Λ) (hPr : L.I.Prices F.E back Λ S₀ Z)
    (κ z s A₀ : ℝ) (hA₀ : 0≤A₀) (hz : z∈Icc (F.E.ε N) (scRho N)) (hz₀ : 0<z)
    (hzShell : z∈shells F.E N) (hT : Tubes F L back Z PredY κ Λ S)
    (E : W1HatNearEvent F L back Z PredY K s κ A₀ O)
    (hτ : 0<scTau N) (hR : 0<scRf N) (hR2 : scRf N≤2)
    (hh : 0<L.I.h) (hd : 0<dPlus L.I.h N) (hε : 0<F.E.ε N)
    (c : Bool) (e : W1NearSumClass K) (D : ℕ) (hD1 : 1≤D) (hDA : A₀≤D) (hDV : 20+16*logScale N^2≤D)
    (hDC : 2*(12*logScale N^2*(1+A₀)*(1+Λ))≤D)
    (hR₁ : ∀ i,(mkt_nf (w1HatNearFine F L back Z PredY κ z S) S₀ i).card≤D)
    (hR₂ : ∀ i,(mkt_nb (w1HatNearFine F L back Z PredY κ z S) S₀ i).card≤D)
    (hQ₁ : ∀ i,(mkt_nf (w1NearPastRel F L back Z S₀ s (w1NearV F L K e.2) (w1NearW F L K e.2)) S₀ i).card≤D)
    (hQ₂ : ∀ i,(mkt_nb (w1NearPastRel F L back Z S₀ s (w1NearV F L K e.2) (w1NearW F L K e.2)) S₀ i).card≤D)
    (hFine : charge N/z^2*((S ×ˢ S).filter fun e=>w1HatNearFine F L back Z PredY κ z S e.1 e.2).card≤(D:ℝ)*N*scTau N)
    (hPast : charge N/(w1NearV F L K e.2*w1NearW F L K e.2)*
      ((S ×ˢ S₀).filter fun f=>w1NearPastRel F L back Z S₀ s (w1NearV F L K e.2) (w1NearW F L K e.2) f.1 f.2).card≤(D:ℝ)*N*(4*L.sq)) :
    (charge N/z^2)*w1NearMidPrice N K e.1*
      (charge N/(w1NearV F L K e.2*w1NearW F L K e.2))*(w1HatNearClassQuad F L back Z PredY S S₀ s κ z c e).card≤
      32*(D:ℝ)^5*((N:ℝ)*scTau N^3*L.sq) := by
  let f : Fin 4 := if c then 2 else 0
  have hf : f=0∨f=2 := by cases c <;> simp [f]
  have hcast (x : Fin 4→Fin N) : x f=(if c then x 2 else x 0) := by cases c <;> rfl
  rcases e with ⟨a,b⟩
  cases a with
  | none =>
    let 𝒮 := w1HatNearClassQuad F L back Z PredY S S₀ s κ z c (none,b)
    change (charge N/z^2)*(charge N*scTau N^2)*(charge N/(w1NearV F L K b*w1NearW F L K b))*𝒮.card≤_
    apply w1_hat_far_cost F L back Z PredY S₀ S O hS hD hPD hPr.speed κ z s A₀ hA₀ hz₀ hzShell E
      (by have := hF.two; omega) hτ hR hR2 hh hd hε b f hf 𝒮 D hD1 hDA hR₁ hR₂ hQ₁ hQ₂ hFine hPast
    intro x hx
    simp only [𝒮,w1HatNearClassQuad,mkt_quad,Finset.mem_filter,Finset.mem_univ,true_and,w1NearClassPred] at hx
    obtain ⟨hi,h₀,h₁,h₂,h₃,hr,hH,hq⟩ := hx
    exact ⟨hi,h₀,h₁,h₂,h₃,hr,by rw [hcast x]; exact hq⟩
  | some a =>
    let 𝒮 := w1HatNearClassQuad F L back Z PredY S S₀ s κ z c (some a,b)
    change (charge N/z^2)*(min (charge N*scTau N/(w1NearY N K a^2*w1NearU N K a))
      (charge N*scTau N^2/(w1NearY N K a)^3))*(charge N/(w1NearV F L K b*w1NearW F L K b))*𝒮.card≤_
    apply w1_hat_class_cost F L back Z PredY P Bs T pad Cf cf hF S₀ S O hS hBound hD hPD Λ hΛ hPr
      κ z s A₀ hA₀ hz hz₀ hzShell hT E hτ hR hR2 hh hd hε a b f hf 𝒮 D hD1 hDA hDV hDC
      hR₁ hR₂ hQ₁ hQ₂ hFine hPast
    intro x hx
    simp only [𝒮,w1HatNearClassQuad,mkt_quad,Finset.mem_filter,Finset.mem_univ,true_and,w1NearClassPred] at hx
    obtain ⟨hi,h₀,h₁,h₂,h₃,hr,hH,hq⟩ := hx
    exact ⟨hi,h₀,h₁,h₂,h₃,hr,hH,by rw [hcast x]; exact hq⟩

end ChaosF.Proofs
