module
public import ChaosF.Section7.Proofs.W1HatNearTupleApply

@[expose] public section
namespace ChaosF.Proofs
open Set Finset ChaosF.S6 ChaosF.S7 Classical

set_option maxHeartbeats 750000 in
theorem w1_hat_tube_apply {N K : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (PredY : Fin N→Fin N→ℝ→Pos) (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ)
    (hF : F.Setup (L.I.from' back) P Bs T pad Cf cf N)
    (S₀ S O : Finset (Fin N)) (hS : S⊆S₀) (hBound : ∀ i∈S,arr_Window.Bounded N (Z i))
    (hD : ∀ i∈S,i∉O) (hPD : ∀ i∈S,∀ l,Ne F L back Z S₀ i l→l∉O)
    (Λ : ℝ) (hΛ : 0≤Λ) (hPr : L.I.Prices F.E back Λ S₀ Z)
    (κ z s A : ℝ) (hA : 0≤A) (hz : z∈Icc (F.E.ε N) (scRho N)) (hz₀ : 0<z)
    (hT : Tubes F L back Z PredY κ Λ S)
    (E : W1HatNearEvent F L back Z PredY K s κ A O)
    (hτ : 0<scTau N) (hR : 0<scRf N) (hR2 : scRf N≤2)
    (hh : 0<L.I.h) (hd : 0<dPlus L.I.h N) (hε : 0<F.E.ε N)
    (e f : W1NearIndex K) :
    let y := w1NearY N K e
    let u := w1NearU N K e
    let v := w1NearV F L K f
    let w := w1NearW F L K f
    let H := w1NearHit F L back Z y u
    let R := w1HatNearFine F L back Z PredY κ z S
    let Q := w1NearPastRel F L back Z S₀ s v w
    let Y := (N:ℝ)*arr_tube_vol N y u
    let m := (N:ℝ)*scTau N*z^2
    let lam := (N:ℝ)*L.I.h*v^2*(w*min 1 (w^3))
    let C := 12*logScale N^2*(1+A)*(1+Λ)
    (∀ i∈S,((S.filter (H i)).card:ℝ)≤C*(1+Y)) ∧
    (∀ i∈S,(((S ×ˢ S₀).filter fun e=>H i e.1 ∧ Q e.1 e.2).card:ℝ)≤C*(1+Y*lam)) ∧
    (∀ k∈S,(((S ×ˢ S).filter fun e=>H e.1 k ∧ R e.1 e.2).card:ℝ)≤C*(1+Y*m)) := by
  intro y u v w H R Q Y m lam C
  obtain ⟨hy,hy2,hu,hyu,_⟩ := w1_near_yu_valid e hR hR2 hτ
  obtain ⟨hv,hw,_,hvw⟩ := w1_near_vw_valid F L f hε hh hd
  have hY : 0≤Y := mul_nonneg (Nat.cast_nonneg _) (arr_tube_vol_nonneg (hR.le.trans hy) _)
  have hm : 0≤m := by unfold m; positivity
  have hlam : 0≤lam := by unfold lam v w; positivity
  have hcat : ∀ W : arr_Window,W.Valid F N→
      (((Finset.univ\O).filter fun i=>arr_Window.Bounded N (Z i) ∧ W.Hit F.E (L.I.from' back) y u (Z i)).card:ℝ)≤
        A*(1+N*arr_tube_vol N y u) ∧
      ∀ k : ℕ,∀ M : Fin k→Fin 2→Fin N,Function.Injective (Function.uncurry M)→
        (∀ j,arr_Window.Bounded N (Z (M j 0)) ∧ W.Hit F.E (L.I.from' back) y u (Z (M j 0)) ∧
          w1NearPast F (L.I.from' back) s (s+L.I.h) v w (Z (M j 0)) (Z (M j 1)) ∧ ∀ i,M j i∉O)→
        (k:ℝ)≤A*(1+(N:ℝ)^2*arr_tube_vol N y u*(s+L.I.h-s)*v^2*(w*min 1 (w^3))) := by
    rw [show s+L.I.h-s=L.I.h by ring]
    exact E.cat e f
  have hvw' : v≤(s+L.I.h-s)*w := by rw [show s+L.I.h-s=L.I.h by ring]; exact hvw
  have hcounts (k : Fin N) (hk : k∈S) := w1_hat_full_tube_counts F L back Z PredY P Bs T pad Cf cf hF S₀ S O hS hBound hD hPD
    Λ hΛ hPr.degree κ z y u v w s (s+L.I.h) A hz hz₀ hy ((div_le_iff₀ hτ).mpr (by nlinarith only [hyu])) hA
    hT hcat Q (fun i j h=>⟨h.1,h.2.1⟩) hv hw (by linarith) k hk
  have hsimp : s+L.I.h-s=L.I.h := by ring
  have hsym (i k : Fin N) : H i k↔H k i := ⟨w1_near_hit_symm F L back Z y u i k,w1_near_hit_symm F L back Z y u k i⟩
  have hC₁ : 3*logScale N^2*A≤C := by
    unfold C
    nlinarith only [mul_nonneg (sq_nonneg (logScale N)) hA,
      mul_nonneg (sq_nonneg (logScale N)) hΛ,
      mul_nonneg (sq_nonneg (logScale N)) (mul_nonneg hA hΛ),sq_nonneg (logScale N)]
  have hC₂ : 12*logScale N^2*A*Λ≤C := by
    unfold C
    nlinarith only [mul_nonneg (sq_nonneg (logScale N)) hA,
      mul_nonneg (sq_nonneg (logScale N)) hΛ,sq_nonneg (logScale N)]
  have hC₃ : 3*logScale N^2*Λ≤C := by
    unfold C
    nlinarith only [mul_nonneg (sq_nonneg (logScale N)) hA,
      mul_nonneg (sq_nonneg (logScale N)) hΛ,
      mul_nonneg (sq_nonneg (logScale N)) (mul_nonneg hA hΛ),sq_nonneg (logScale N)]
  refine ⟨?_ ,?_ ,?_⟩
  · intro i hi
    have hh := (hcounts i hi).1
    have he : S.filter (H i)=S.filter (fun j=>H j i) := by ext j; simp only [mem_filter]; exact and_congr_right (fun _=>hsym _ _)
    rw [he]
    exact hh.trans (mul_le_mul_of_nonneg_right hC₁ (by positivity))
  · intro i hi
    have hh := (hcounts i hi).2.1
    rw [hsimp] at hh
    have he : ((S ×ˢ S₀).filter fun e=>H i e.1 ∧ Q e.1 e.2)=
        ((S.product S₀).filter fun e=>H e.1 i ∧ Q e.1 e.2) := by
      ext e
      simp only [mem_filter]
      exact and_congr_right (fun _=>and_congr_left' (hsym _ _))
    rw [he]
    exact hh.trans (mul_le_mul_of_nonneg_right hC₂ (by positivity))
  · intro k hk
    have hh := (hcounts k hk).2.2
    have he : ((S ×ˢ S).filter fun e=>H e.1 k ∧ R e.1 e.2)=
        ((S.product S).filter fun e=>H e.1 k ∧ Fine F L back Z PredY κ z (Icc L.I.b L.T') e.1 e.2) := by
      ext e
      simp [R,w1HatNearFine]
      tauto
    rw [he]
    exact hh.trans (mul_le_mul_of_nonneg_right hC₃ (by positivity))

end ChaosF.Proofs
