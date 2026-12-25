module
public import ChaosF.Section7.Proofs.W1HatRepeatBound
public import ChaosF.Section7.Proofs.W1HatRepeatSwap

@[expose] public section
namespace ChaosF.Proofs
open Set Finset S6 S7 Classical

theorem w1_hat_repeated_det {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
    (PredY : Fin N→Fin N→ℝ→Pos) {pad Cf cf : ℝ}
    (S₀ S : Finset (Fin N)) (κ z A B C K₀ K₁ : ℝ)
    (h : arr_WindowSetup F (L.I.from' b) N pad Cf cf) (ho : ∃ Λ,L.Ok F Λ)
    (hz : z∈Icc (F.E.ε N) (scRho N)) (hB : B∈Ioc 0 A) (hC : C∈Ioc 0 A)
    (hK₀ : K₀≤A) (hK₁ : K₁≤A)
    (hd : W1HatTubeData F L b Z PredY κ B S)
    (hp : ∀ i∈S₀,(((S₀.erase i).filter fun k=>L.I.near F.E b (Z i) (Z k)).card:ℝ)≤C)
    (hY : ∀ i j t,‖PredY i j t‖=‖PredY j i t‖)
    (h₀ : w1_hat_RepTest F L b Z PredY κ K₀ S 0)
    (h₁ : w1_hat_RepTest F L b Z PredY κ K₁ S 1) :
    ∑ i∈S,∑ j∈S.erase i,Ww F L b Z PredY κ z (Icc L.I.b L.T') i j*
      ∑ k∈(S.erase i).erase j,Tw F L b Z (Icc F.α F.θ) i k*(bn F L b Z S₀ i k+bn F L b Z S₀ j k)≤
        26*(1+A)^4*(scTau N*(scTau N+scTau N*L.I.h/scRf N)) := by
  rw [w1_hat_rep_swap F L b Z PredY S₀ S κ z hY,w1_hat_rep_index F L b Z PredY S₀ S κ z (fun i _ k=>Tw F L b Z (Icc F.α F.θ) i k),
    w1_hat_rep_index F L b Z PredY S₀ S κ z (fun _ j k=>Tw F L b Z (Icc F.α F.θ) j k)]
  have hb₀ := w1_hat_rep_bound h ho hz hB hC hK₀ hd hp 0 h₀
  have hb₁ := w1_hat_rep_bound h ho hz hB hC hK₁ hd hp 1 h₁
  refine (add_le_add hb₀ hb₁).trans_eq ?_
  ring

end ChaosF.Proofs
