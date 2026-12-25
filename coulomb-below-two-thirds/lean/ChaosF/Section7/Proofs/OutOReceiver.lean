module

public import ChaosF.Section7.Proofs.OutOApply

/-! # Partial receiver prices chosen before the initial list -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical MeasureTheory

abbrev out_o_Family := ∀ {N : ℕ}, Pred → Restart N → Bool → ℝ → out_o_Row N

theorem out_o_receiver (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (hκ : 1 ≤ κ) (ha : 0<a) (R : out_o_Family) (E : ℝ) (hE : 0<E) (n : ℕ)
    (hgood : ∀ {N : ℕ}, n ≤ N → ∀ (F : Pred) (L : Restart N) (b : Bool),
      F.Setup (L.I.from' b) P Bs T pad Cf cf N → (∃ A, L.Ok F A) → L.Outer →
      ∀ Λ, out_o_Good F L b (R F L b Λ) (a+1+1024+1+1) E) :
    OnArray P Bs T pad Cf cf a fun F L b Z Λ A _ _ S => L.Outer →
      out_o_Control F L b Z κ S (R F L b Λ) A := by
  have hk := zero_lt_one.trans_le hκ
  obtain ⟨n',hρ⟩ := arr_probe_scales Cf κ hk Bs
  have ht := arr_tube_data P hP Bs T pad Cf cf κ (a+1) hκ (by linarith)
  obtain ⟨C,hC,m,n₁,he⟩ := out_o_event P hP Bs T pad Cf cf κ (a+1) E hE hk (by linarith)
  have hev : OnArray P Bs T pad Cf cf (a+1) fun F L b Z Λ M _ _ S =>
      L.Outer → out_o_Event F L b (R F L b Λ) Z κ M S := by
    intro Cl ml Ct mt
    refine ⟨C,1,hC,one_pos,m,n+n₁,?_⟩
    intro F N L b hn h hok
    by_cases ho : L.Outer
    · obtain ⟨G,hG,hret⟩ := he F N L b (by omega) h ⟨_,hok⟩ _
        (hgood (by omega) F L b h ⟨_,hok⟩ ho (Ct*logScale N^mt))
      refine ⟨G,hG,?_⟩
      intro Z hZ S₀ _ _
      obtain ⟨O,hO,hs⟩ := hret Z hZ
      exact ⟨O,hO,fun S hS _ => hs S (fun _ hi => (Finset.mem_sdiff.mp (hS hi)).2)⟩
    refine ⟨univ,⟨MeasurableSet.univ,by simp⟩,?_⟩
    intro Z _ S₀ _ _
    have hl := st_logScale_one h.two
    have hp : 0 ≤ likelihoodScale N := Real.rpow_nonneg (Nat.cast_nonneg _) _
    exact ⟨∅,by simp only [Finset.card_empty,Nat.cast_zero]; positivity,fun _ _ hu => (ho hu).elim⟩
  refine arr_raise (arr_collect ht hev) 768 3 0 (n+n'+3) (by norm_num) ?_
  intro N hn F L b Z Λ A B _ S₀ S h ho _ _ _ hpoly hdata houter
  obtain ⟨⟨Y,hy,_,_,htube⟩,M,hm,_,_,hevent⟩ := hdata
  rw [pow_zero,mul_one] at hpoly
  exact out_o_apply (by omega) h ho hk.le (hρ N (by omega) h.two).2.2.1 hy hm.2 hpoly htube
    (hevent houter) (fun J x => ((hgood (by omega) F L b h ho houter Λ).cap J Z x).1)

end ChaosF.Proofs
