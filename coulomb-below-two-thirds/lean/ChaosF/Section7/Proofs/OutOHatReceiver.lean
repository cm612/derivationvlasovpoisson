module

public import ChaosF.Section7.Proofs.OutOHatApply
public import ChaosF.Section7.Proofs.OutOReceiver

/-! # Common receiver test on the two-stage array -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7

theorem out_o_hat_receiver (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0<a)
    (R : out_o_Family) (E : ℝ) (hE : 0<E) (n : ℕ)
    (hgood : ∀ {N : ℕ}, n ≤ N → ∀ (F : Pred) (L : Restart N) (b : Bool),
      F.Setup (L.I.from' b) P Bs T pad Cf cf N → (∃ A, L.Ok F A) → L.Outer →
      ∀ Λ, out_o_Good F L b (R F L b Λ) (2*(a+1+2048+1)+1) E) :
    arr_hat_On P Bs T pad Cf cf a χ fun F L Z y Λ A _ _ S =>
      out_o_YControl F L false Z y κ S (R F L false Λ) A := by
  have hk := zero_lt_one.trans_le hκ
  obtain ⟨n',hρ⟩ := arr_probe_scales Cf κ hk Bs
  have ht := out_o_hat_data P hP Bs T pad Cf cf κ (a+1) χ hχ hκ (by linarith)
  obtain ⟨C,hC,m,n₁,he⟩ := out_o_hat_event_test P hP Bs T pad Cf cf κ (a+1) χ hχ E hE hκ (by linarith)
  have hev : arr_hat_On P Bs T pad Cf cf (a+1) χ fun F L Z y Λ M _ _ S =>
      out_o_hat_Event F L false (R F L false Λ) Z y κ M S := by
    intro Cl ml Ct mt
    refine ⟨C,1,hC,one_pos,m,n+n₁,?_⟩
    intro F N L hn h hok
    refine arr_hat_mono (he F N L (by omega) h ⟨_,hok⟩ _
      (hgood (by omega) F L false h ⟨_,hok.1⟩ hok.2.1 (Ct*logScale N^mt))) ?_
    intro Zh ξ hZ Z S₀ _ _
    obtain ⟨O,hO,hs⟩ := hZ
    exact ⟨O,hO,fun S hS => hs S (fun _ hi => (Finset.mem_sdiff.mp (hS hi)).2)⟩
  refine out_o_hat_raise (out_o_hat_collect ht hev) 768 3 0 (n+n'+3) (by norm_num) ?_
  intro N hn F L Z y Λ A B _ S₀ S h ho _ _ _ hpoly hdata
  obtain ⟨⟨Y,hy,_,_,htube⟩,M,hm,_,_,hevent⟩ := hdata
  rw [pow_zero,mul_one] at hpoly
  have hok : ∃ A, L.Ok F A := ⟨_,ho.choose_spec.1⟩
  exact out_o_hat_apply (by omega) h hok hk.le (hρ N (by omega) h.two).2.2.1 hy hm.2 hpoly htube
    hevent (fun J x => ((hgood (by omega) F L false h hok ho.choose_spec.2.1 Λ).cap J Z x).1)

end ChaosF.Proofs
