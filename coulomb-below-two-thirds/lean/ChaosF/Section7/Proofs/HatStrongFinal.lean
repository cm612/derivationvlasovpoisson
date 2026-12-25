module

public import ChaosF.Section7.Proofs.HatStrongThird
public import ChaosF.Section7.Proofs.PthCompareSelect
public import ChaosF.Section7.Proofs.HatStrongPartner
public import ChaosF.Section7.Proofs.HatStrongBoundary
public import ChaosF.Section7.Proofs.HatStrongDirect
public import ChaosF.Section7.Proofs.HatStrongSource
public import ChaosF.Section7.Proofs.ArrHatAssembly

/-! # The combined strong-edge test on the actual translated law -/

@[expose] public section
namespace ChaosF.Proofs
open S6 S7 Set Classical

private theorem w2_hat_strong_join {P : Prof} {Bs : ℕ→ℝ} {T pad Cf cf a : ℝ} {χ : ℝ→ℝ}
    {Q R : arr_hat_Query}
    (hQ : arr_hat_On P Bs T pad Cf cf (a+1) χ Q)
    (hR : arr_hat_On P Bs T pad Cf cf (a+1) χ R)
    (hmono : ∀ {N : ℕ} (F : Pred) (L : Restart N) (Z : Config N) y Λ A B A' c d d'
      (S₀ S : Finset (Fin N)), 2 ≤ N → L.Outer →
      A ≤ A' → B ≤ A' → c ≤ d → c ≤ d' →
      Q F L Z y Λ A d S₀ S → R F L Z y Λ B d' S₀ S →
      Q F L Z y Λ A' c S₀ S ∧ R F L Z y Λ A' c S₀ S) :
    arr_hat_On P Bs T pad Cf cf a χ
      (fun F L Z y Λ A c S₀ S => Q F L Z y Λ A c S₀ S ∧ R F L Z y Λ A c S₀ S) := by
  intro Cl ml Ct mt
  obtain ⟨A,d,hA,hd,m,N₁,hp⟩ := hQ Cl ml Ct mt
  obtain ⟨B,d',hB,hd',n,N₂,hq⟩ := hR Cl ml Ct mt
  let C := A+B
  let M := max m n
  refine ⟨C,min d d',add_pos hA hB,lt_min hd hd',M,N₁+N₂,?_⟩
  intro F N L hn h ho
  have hN₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := h.two; omega)
  have hp₁ : 1 ≤ likelihoodScale N := Real.one_le_rpow hN₁ (by norm_num [eta])
  have hl := st_logScale_one h.two
  have hsum : A*logScale N^m+B*logScale N^n ≤ C*logScale N^M := by
    unfold C
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (le_max_left _ _)) hA.le)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (le_max_right _ _)) hB.le)
  refine arr_hat_mono (arr_hat_inter hp₁ (hp F N L (by omega) h ho)
    (hq F N L (by omega) h ho)) ?_
  intro Zh ξ HH
  dsimp only
  intro S₀ hprice hrow
  obtain ⟨O₁,hO₁,h₁⟩ := HH.1 S₀ hprice hrow
  obtain ⟨O₂,hO₂,h₂⟩ := HH.2 S₀ hprice hrow
  refine ⟨O₁ ∪ O₂,?_,?_⟩
  · have hcard : ((O₁ ∪ O₂).card:ℝ) ≤ (O₁.card:ℝ)+O₂.card := by exact_mod_cast Finset.card_union_le O₁ O₂
    refine (hcard.trans (add_le_add hO₁ hO₂)).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hsum (zero_le_one.trans hp₁)
  · intro S hS
    have hleft : S ⊆ S₀ \ O₁ := fun i hi => Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp (hS hi)).1, fun he => (Finset.mem_sdiff.mp (hS hi)).2 (Finset.mem_union_left _ he)⟩
    have hright : S ⊆ S₀ \ O₂ := fun i hi => Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp (hS hi)).1, fun he => (Finset.mem_sdiff.mp (hS hi)).2 (Finset.mem_union_right _ he)⟩
    have hAL : 0 ≤ A*logScale N^m := mul_nonneg hA.le (pow_nonneg (zero_le_one.trans hl) _)
    have hBL : 0 ≤ B*logScale N^n := mul_nonneg hB.le (pow_nonneg (zero_le_one.trans hl) _)
    exact hmono F L _ _ _ _ _ _ _ _ _ S₀ S h.two ho.2.1
      ((le_add_of_nonneg_right hBL).trans hsum) ((le_add_of_nonneg_left hAL).trans hsum)
      (min_le_left _ _) (min_le_right _ _) (h₁ S hleft) (h₂ S hright)


set_option maxHeartbeats 800000 in
/-- Strong-edge tests, with one deletion set and a common small exponent. -/
theorem w2_hat_strong_edges (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a) (χ : ℝ→ℝ)
    (hχ : RadialCutoff χ) :
    arr_hat_On P Bs T pad Cf cf a χ (fun F L Z y Λ A c S₀ S => StrongEdges F L false Z y κ Λ A c S₀ S) := by
  let Q₁ : arr_hat_Query := fun F L Z y Λ A c S₀ S => stg_third F L false Z y κ Λ A c S₀ S
  let Q₂ : arr_hat_Query := fun F L Z y Λ A c S₀ S => stg_partner F L false Z y κ Λ A c S₀ S
  let Q₃ : arr_hat_Query := fun F L Z y Λ A c S₀ S => stg_source F L false Z y κ Λ A c S₀ S
  let Q₄ : arr_hat_Query := fun F L Z y Λ A c S₀ S => stg_direct F L false Z y κ Λ A c S₀ S
  let Q12 : arr_hat_Query := fun F L Z y Λ A c S₀ S => Q₁ F L Z y Λ A c S₀ S ∧ Q₂ F L Z y Λ A c S₀ S
  let Q34 : arr_hat_Query := fun F L Z y Λ A c S₀ S => Q₃ F L Z y Λ A c S₀ S ∧ Q₄ F L Z y Λ A c S₀ S
  have hh {N : ℕ} (L : Restart N) (ho : L.Outer) : 0 ≤ L.I.h := by
    rw [ho.1]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h₁ : arr_hat_On P Bs T pad Cf cf (a+1+1) χ Q₁ := arr_hat_assemble hP (by linarith)
    (w2_hat_strong_third_base P hP Bs T pad Cf cf κ (a+1+1) hκ (by linarith) χ hχ)
  have h₂ : arr_hat_On P Bs T pad Cf cf (a+1+1) χ Q₂ := arr_hat_assemble hP (by linarith)
    (w2_hat_strong_partner_base P hP Bs T pad Cf cf κ (a+1+1) hκ (by linarith) χ hχ
      (w2_hat_strong_boundary P hP Bs T pad Cf cf κ (a+1+1+2) (zero_le_one.trans hκ) (by linarith) χ hχ))
  have h₃ : arr_hat_On P Bs T pad Cf cf (a+1+1) χ Q₃ := arr_hat_assemble hP (by linarith)
    (w2_hat_strong_source_base P hP Bs T pad Cf cf κ (a+1+1) hκ (by linarith) χ hχ)
  have h₄ : arr_hat_On P Bs T pad Cf cf (a+1+1) χ Q₄ := arr_hat_assemble hP (by linarith)
    (w2_hat_strong_direct_base P hP Bs T pad Cf cf κ (a+1+1) hκ (by linarith) χ hχ)
  have h12 : arr_hat_On P Bs T pad Cf cf (a+1) χ Q12 :=
    w2_hat_strong_join (Q:=Q₁) (R:=Q₂) h₁ h₂ (by
      intro N F L Z y Λ A B A' c d d' S₀ S hn hOuter _ _ hcd hcd' ht hp
      exact ⟨fun z hz => (ht z hz).trans (pth_tiny_mono hn (hh L hOuter) hcd),
        fun z hz => (hp z hz).trans (pth_tiny_mono hn (hh L hOuter) hcd')⟩)
  have h34 : arr_hat_On P Bs T pad Cf cf (a+1) χ Q34 :=
    w2_hat_strong_join (Q:=Q₃) (R:=Q₄) h₃ h₄ (by
      intro N F L Z y Λ A B A' c d d' S₀ S hn hOuter _ hb hcd _ hs hd
      exact ⟨fun z hz => (hs z hz).trans (pth_tiny_mono hn (hh L hOuter) hcd),
        fun z hz => (hd z hz).trans (mul_le_mul_of_nonneg_right hb (hh L hOuter))⟩)
  have H := w2_hat_strong_join (Q:=Q12) (R:=Q34) h12 h34 (by
    intro N F L Z y Λ A B A' c d d' S₀ S hn hOuter _ hb hcd hcd' ht hs
    exact ⟨⟨fun z hz => (ht.1 z hz).trans (pth_tiny_mono hn (hh L hOuter) hcd),
      fun z hz => (ht.2 z hz).trans (pth_tiny_mono hn (hh L hOuter) hcd)⟩,
      ⟨fun z hz => (hs.1 z hz).trans (pth_tiny_mono hn (hh L hOuter) hcd'),
        fun z hz => (hs.2 z hz).trans (mul_le_mul_of_nonneg_right hb (hh L hOuter))⟩⟩)
  intro Cl ml Ct mt
  obtain ⟨C,c,hC,hc,m,N₀,H⟩ := H Cl ml Ct mt
  refine ⟨C,c,hC,hc,m,N₀,fun F N L hn h hout => ?_⟩
  refine arr_hat_mono (H F N L hn h hout) ?_
  intro Zh ξ h
  dsimp only
  intro S₀ hp hr
  obtain ⟨O,hO,hO'⟩ := h S₀ hp hr
  refine ⟨O,hO,fun S hS => ?_⟩
  have H' := hO' S hS
  exact ⟨H'.1.1,H'.1.2,H'.2.1,H'.2.2⟩

end ChaosF.Proofs
