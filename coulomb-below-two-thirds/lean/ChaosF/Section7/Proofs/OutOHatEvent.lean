module

public import ChaosF.Section7.Proofs.OutOEvent
public import ChaosF.Section7.Proofs.OutOHatFixed
public import ChaosF.Section7.Proofs.OutOHatPalette
public import ChaosF.Section7.Proofs.ArrExtRecover

/-! # The common array event for the receiver prices -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical

open scoped ENNReal

def out_o_hat_Event {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Y : out_o_Row N)
    (Z : Config N) (y : Fin N → Fin N → ℝ → Pos) (κ A : ℝ) (S : Finset (Fin N)) : Prop :=
  ∃ C ∈ Ioc 0 A, ∃ X ∈ Ioc 0 A, ∃ (B : arr_ExtColour N → Prop)
    (D : arr_ExtColour N → Finset (Fin N)),
    (∀ c, ¬B c → out_o_hat_Fixed F L b (Y (arr_ext_J c) Z) κ C X (arr_ext_J c) (arr_ext_K c) Z y (D c)) ∧
    ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, (∑ c, if B c ∨ i ∈ D c ∨ j ∈ D c ∨ k ∈ D c
      then (1:ℝ) else 0) ≤ (Fintype.card (arr_ExtColour N):ℝ)/256

theorem out_o_hat_event_test (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (E : ℝ) (hE : 0<E) (hκ : 1 ≤ κ) (ha : 0 < a) :
    ∃ R : ℝ, 0<R ∧ ∃ m n : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), n ≤ N →
      F.Setup (L.I.from' false) P Bs T pad Cf cf N → (∃ A, OutRestart P F L A) →
      ∀ Y : out_o_Row N, out_o_Good F L false Y (2*(a+2048+1)+1) E →
        F.OffGood N L.I.a a fun Zh ξ =>
          let Z := shift Zh ξ
          ∃ O : Finset (Fin N), (O.card:ℝ) ≤ R*logScale N^m*likelihoodScale N ∧
            ∀ S : Finset (Fin N), (∀ i ∈ S, i ∉ O) →
              out_o_hat_Event F L false Y Z (arr_hat_y F L χ Zh Z) κ (R*logScale N^m) S := by
  obtain ⟨C,D,B,hC,hD,hB,m,n,hfix⟩ := out_o_hat_fixed P hP Bs T pad Cf cf κ
    (a+2048) χ hχ E hE hκ (by linarith)
  obtain ⟨_,_,n₀,hdens⟩ := offset_density_proof P hP Bs T pad Cf cf
  let R := 1024*(C+D)+D*B
  refine ⟨R,by unfold R; positivity,m+14,n+n₀,?_⟩
  intro F N L hn h ho Y hY
  obtain ⟨hhat,hprob,_⟩ := hdens F N L.I.a (by omega) h
  let l := logScale N
  have hl : 1 ≤ l := st_logScale_one h.two
  have hll := zero_lt_one.trans_le hl
  have hp := (tut_log_le_p N (by have := h.two; omega)).2
  have hp' : 0 < likelihoodScale N := zero_lt_one.trans_le hp
  have hg := out_o_hat_palette a hp hhat hprob ((C*l^m+D)*likelihoodScale N) (by positivity)
    (fun (c : arr_ExtColour N) Zh ξ => let Z := shift Zh ξ
      out_o_hat_Fixed F L false (Y (arr_ext_J c) Z) κ (C*l^m) (D*(B*l^14))
        (arr_ext_J c) (arr_ext_K c) Z (arr_hat_y F L χ Zh Z))
    (fun c => hfix F N L (by omega) h ho _ _ (by
      apply Finset.disjoint_left.mpr
      intro i hi hk
      exact Bool.false_ne_true ((Finset.mem_filter.mp hk).2.1.symm.trans (Finset.mem_filter.mp hi).2)) _
      (hY.meas _) (hY.dep _) (hY.cap _) (hY.mean _))
  refine arr_hat_mono hg ?_
  intro Zh ξ hZ
  obtain ⟨O,hO,Bad,Del,hd,hs⟩ := hZ
  have hu : 1024*(C*l^m+D) ≤ R*l^(m+14) := by
    calc
      _ ≤ 1024*(C*l^(m+14)+D*l^(m+14)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by omega)) hC.le)
          (le_mul_of_one_le_right hD.le (one_le_pow₀ hl))
      _ = 1024*(C+D)*l^(m+14) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  refine ⟨O,hO.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hu hp'.le),?_⟩
  intro S hS
  have hc : C*l^m ≤ R*l^(m+14) := by
    exact le_trans (by nlinarith [show 0 < C*l^m by positivity]) hu
  have hx : D*(B*l^14) ≤ R*l^(m+14) := by
    rw [← mul_assoc]
    exact mul_le_mul (le_add_of_nonneg_left (by positivity)) (pow_le_pow_right₀ hl (by omega))
      (by positivity) (by unfold R; positivity)
  refine ⟨_,⟨by positivity,hc⟩,_,⟨by positivity,hx⟩,Bad,Del,hd,?_⟩
  exact fun i hi j hj k hk => hs i (hS i hi)
    j (hS j hj) k (hS k hk)

end ChaosF.Proofs
