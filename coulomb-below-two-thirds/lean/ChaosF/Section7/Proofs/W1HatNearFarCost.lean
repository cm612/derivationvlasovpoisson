module
public import ChaosF.Section7.Proofs.W1NearFarRegimes
public import ChaosF.Section7.Proofs.W1NearActualPrices
public import ChaosF.Section7.Proofs.W1HatNearTupleApply

@[expose] public section
namespace ChaosF.Proofs
open Set Finset ChaosF.S6 ChaosF.S7 Classical

set_option maxHeartbeats 750000 in
theorem w1_hat_far_cost {N K : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N) (PredY : Fin N→Fin N→ℝ→Pos)
    (S₀ S O : Finset (Fin N)) (hS : S⊆S₀)
    (hD : ∀ i∈S,i∉O) (hPD : ∀ i∈S,∀ l,Ne F L back Z S₀ i l→l∉O)
    (hSpeed : ∀ i∈S₀,‖(Z i).2‖≤logScale N^2)
    (κ z s A₀ : ℝ) (hA₀ : 0≤A₀) (hz₀ : 0<z) (hzShell : z∈shells F.E N)
    (E : W1HatNearEvent F L back Z PredY K s κ A₀ O)
    (hn : 0<N) (hτ : 0<scTau N) (hR : 0<scRf N) (hR2 : scRf N≤2)
    (hh : 0<L.I.h) (hd : 0<dPlus L.I.h N) (hε : 0<F.E.ε N)
    (f : W1NearIndex K) (c : Fin 4) (hc : c=0∨c=2) (𝒮 : Finset (Fin 4→Fin N))
    (D : ℕ) (hD1 : 1≤D) (hDA : A₀≤D)
    (hR₁ : ∀ i,(mkt_nf (w1HatNearFine F L back Z PredY κ z S) S₀ i).card≤D)
    (hR₂ : ∀ i,(mkt_nb (w1HatNearFine F L back Z PredY κ z S) S₀ i).card≤D)
    (hQ₁ : ∀ i,(mkt_nf (w1NearPastRel F L back Z S₀ s (w1NearV F L K f) (w1NearW F L K f)) S₀ i).card≤D)
    (hQ₂ : ∀ i,(mkt_nb (w1NearPastRel F L back Z S₀ s (w1NearV F L K f) (w1NearW F L K f)) S₀ i).card≤D)
    (hFine : charge N/z^2*((S ×ˢ S).filter fun e=>w1HatNearFine F L back Z PredY κ z S e.1 e.2).card≤(D:ℝ)*N*scTau N)
    (hPast : charge N/(w1NearV F L K f*w1NearW F L K f)*
      ((S ×ˢ S₀).filter fun e=>w1NearPastRel F L back Z S₀ s (w1NearV F L K f) (w1NearW F L K f) e.1 e.2).card≤(D:ℝ)*N*(4*L.sq))
    (h𝒮 : ∀ x∈𝒮,Function.Injective x ∧ x 0∈S ∧ x 1∈S ∧ x 2∈S ∧ x 3∈S₀ ∧
      w1HatNearFine F L back Z PredY κ z S (x 0) (x 1) ∧
      w1NearPastRel F L back Z S₀ s (w1NearV F L K f) (w1NearW F L K f) (x c) (x 3)) :
    let v := w1NearV F L K f
    let w := w1NearW F L K f
    let A := charge N/z^2
    let θ := charge N*scTau N^2
    let B := charge N/(v*w)
    A*θ*B*𝒮.card≤32*(D:ℝ)^5*((N:ℝ)*scTau N^3*L.sq) := by
  intro v w A θ B
  let R := w1HatNearFine F L back Z PredY κ z S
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
    have htri := w1_hat_triple_apply F L back Z PredY s κ A₀ z O S S₀ E hS hD hPD hSpeed f hzShell 𝒮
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

end ChaosF.Proofs
