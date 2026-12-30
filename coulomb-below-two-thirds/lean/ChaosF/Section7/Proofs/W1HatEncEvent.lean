module
public import ChaosF.Section7.Proofs.ArrHatGuarded
public import ChaosF.Section7.Proofs.ArrHatJoin
public import ChaosF.Section7.Proofs.W1HatGeometry

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal

theorem w1_hat_enc_event (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) :
    ∀ a : ℝ,0<a→∃ C : ℝ,0<C∧∃ m N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N),N₀≤N→
      F.Setup L.I.a P Bs T pad Cf cf N→(∃ R,OutRestart P F L R)→
      F.OffGood N L.I.a a fun Zh ξ=>
        let Z:=shift Zh ξ
        ∃ O : Finset (Fin N),(O.card:ℝ)≤C*logScale N^m*likelihoodScale N∧
          ∀ z∈Icc (F.E.ε N) (scRho N),∀ i∉O,∀ j∉O,
          Fine F L false Z (w1HatY F L χ Zh Z) κ z (Icc L.I.b L.T') i j→
          ∃ t∈Icc F.α F.θ,‖(F.rel L.I.a Z i j t).1‖≤20*scRf N := by
  intro a ha
  obtain ⟨C,hC,m,n,H⟩ := arr_hat_guarded P hP Bs T pad Cf cf κ χ hχ hκ a ha
  obtain ⟨n₁,hsc⟩ := arr_probe_scales Cf κ (by linarith) Bs
  obtain ⟨n₂,hρ⟩ := tasm_pow_le (4*κ) (-565751) (-501919) (by norm_num)
  obtain ⟨n₃,hb⟩ := tasm_pow_le 32 (-501919) (-90000) (by norm_num)
  refine ⟨C,hC,m,n+n₁+n₂+n₃,?_⟩
  intro F N L hn hF ho
  obtain ⟨Λ,hL,hRest⟩ := ho
  obtain ⟨hexp,_,_,_,_,_⟩ := hsc N (by omega) hF.two
  refine arr_hat_mono (H F N L (by omega) hF ⟨Λ,hL,hRest⟩) ?_
  intro Zh ξ h
  obtain ⟨O,hO,hξ,hg⟩ := h
  refine ⟨O,hO,?_⟩
  intro z hz i hi j hj hf
  obtain ⟨hg',hv⟩ := hg z hz.2 i hi j hj hf
  have hrR : 2*(κ*z)≤scRf N/2 := by
    have hx : 4*κ*scRho N≤scRf N := hρ N (by omega)
    linarith only [hx,mul_le_mul_of_nonneg_left hz.2 (zero_le_one.trans hκ)]
  obtain ⟨_,t,ht,_,_,hrel⟩ := arr_hat_coarse_pair hF hL hexp (hb N (by omega))
    hrR Zh ξ ξ hξ hξ j i hg' hv
  exact ⟨t,ht,hrel⟩

end ChaosF.Proofs
