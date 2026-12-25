module

public import ChaosF.Section7.Proofs.ArrHatDefs
public import ChaosF.Section7.Proofs.ArrHatJoin
public import ChaosF.Section4.Proofs.TestedAnd
public import ChaosF.Section3.Proofs.SparseCells

/-! # Joining tests on one array -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory
open scoped ENNReal

theorem out_o_hat_join {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf a : ℝ} {χ : ℝ → ℝ} {Q R V : arr_hat_Query}
    (hQ : arr_hat_On P Bs T pad Cf cf (a+1) χ Q) (hR : arr_hat_On P Bs T pad Cf cf (a+1) χ R)
    (h : ∀ {N : ℕ}, 2 ≤ N → ∀ (F : Pred) (L : Restart N) (Z : Config N) (y : Fin N → Fin N → ℝ → Pos)
      (Λ A B C c d : ℝ) (S₀ S : Finset (Fin N)), S ⊆ S₀ → 0 ≤ L.I.h → 0 ≤ L.I.d → 0 ≤ L.h' → 0 ≤ L.ℓ → 0 < c → 0 < d →
      0 < A → 0 < B → A ≤ C → B ≤ C → Q F L Z y Λ A c S₀ S →
      R F L Z y Λ B d S₀ S → V F L Z y Λ C (min c d) S₀ S) :
    arr_hat_On P Bs T pad Cf cf a χ V := by
  classical
  intro Cl ml Ct mt
  obtain ⟨A,c,hA,hc,k,N₁,hq⟩ := hQ Cl ml Ct mt
  obtain ⟨B,d,hB,hd,l,N₂,hr⟩ := hR Cl ml Ct mt
  let m := max k l
  refine ⟨A+B,min c d,add_pos hA hB,lt_min hc hd,m,max 2 (max N₁ N₂),?_⟩
  intro F N L hN hsetup hok
  have hN₂ : 2 ≤ N := (le_max_left _ _).trans hN
  have hN₁' : N₁ ≤ N := by omega
  have hN₂' : N₂ ≤ N := by omega
  have hlog : 1 ≤ logScale N := st_logScale_one hN₂
  have hp : 1 ≤ likelihoodScale N :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [eta])
  refine arr_hat_mono (arr_hat_inter hp (hq F N L hN₁' hsetup hok)
    (hr F N L hN₂' hsetup hok)) ?_
  intro Zh ξ hZ Z S₀ hprices hBker
  obtain ⟨O₁,hO₁,hS₁⟩ := hZ.1 S₀ hprices hBker
  obtain ⟨O₂,hO₂,hS₂⟩ := hZ.2 S₀ hprices hBker
  have hLA : 0 < A*logScale N^k := mul_pos hA (pow_pos (zero_lt_one.trans_le hlog) _)
  have hLB : 0 < B*logScale N^l := mul_pos hB (pow_pos (zero_lt_one.trans_le hlog) _)
  have ha' : A*logScale N^k ≤ A*logScale N^m :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog (le_max_left _ _)) hA.le
  have hb' : B*logScale N^l ≤ B*logScale N^m :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog (le_max_right _ _)) hB.le
  have hsum : A*logScale N^k + B*logScale N^l ≤ (A+B)*logScale N^m := by
    rw [add_mul]
    exact add_le_add ha' hb'
  refine ⟨O₁ ∪ O₂, ?_, ?_⟩
  · have hcO : ((O₁ ∪ O₂).card : ℝ) ≤ O₁.card + O₂.card := by
      exact_mod_cast Finset.card_union_le O₁ O₂
    refine hcO.trans ((add_le_add hO₁ hO₂).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hsum (zero_le_one.trans hp)
  · intro S hS
    have hS₁' : S ⊆ S₀ \ O₁ := fun i hi =>
      Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hS hi)).1, fun hn =>
        (Finset.mem_sdiff.mp (hS hi)).2 (Finset.mem_union_left _ hn)⟩
    have hS₂' : S ⊆ S₀ \ O₂ := fun i hi =>
      Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hS hi)).1, fun hn =>
        (Finset.mem_sdiff.mp (hS hi)).2 (Finset.mem_union_right _ hn)⟩
    have hpos : 0 ≤ L.I.h ∧ 0 ≤ L.I.d ∧ 0 ≤ L.h' ∧ 0 ≤ L.ℓ := by
      rcases hok.1.level with ⟨h₁,h₂,h₃,h₄⟩ | ⟨h₁,h₂,h₃,h₄⟩ <;>
        rw [h₁,h₂,h₃,h₄] <;> simp only [hMark,sch1,scd1,scH,scd,scTau,powScale] <;>
        refine ⟨?_,?_,?_,?_⟩ <;> positivity
    obtain ⟨hh,hd₀,hh',hl⟩ := hpos
    exact h hN₂ F L (shift Zh ξ) (arr_hat_y F L χ Zh (shift Zh ξ)) (Ct*logScale N^mt) _ _ _ c d S₀ S
      (fun i hi => (Finset.mem_sdiff.mp (hS hi)).1) hh hd₀ hh' hl hc hd hLA hLB
      ((le_add_of_nonneg_right hLB.le).trans hsum)
      ((le_add_of_nonneg_left hLA.le).trans hsum) (hS₁ S hS₁') (hS₂ S hS₂')

theorem out_o_hat_collect {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf a : ℝ} {χ : ℝ → ℝ} {Q R : arr_hat_Query}
    (hQ : arr_hat_On P Bs T pad Cf cf (a+1) χ Q) (hR : arr_hat_On P Bs T pad Cf cf (a+1) χ R) :
    arr_hat_On P Bs T pad Cf cf a χ fun F L Z y Λ C _ S₀ S =>
      (∃ A ∈ Ioc 0 C, ∃ c > 0, Q F L Z y Λ A c S₀ S) ∧
      (∃ B ∈ Ioc 0 C, ∃ d > 0, R F L Z y Λ B d S₀ S) := by
  refine out_o_hat_join hQ hR ?_
  intro N _ F L Z y Λ A B C c d S₀ S _ _ _ _ _ hc hd hA hB ha hb hq hr
  exact ⟨⟨A,⟨hA,ha⟩,c,hc,hq⟩,B,⟨hB,hb⟩,d,hd,hr⟩

theorem out_o_hat_raise {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf a : ℝ} {χ : ℝ → ℝ} {Q V : arr_hat_Query}
    (hQ : arr_hat_On P Bs T pad Cf cf a χ Q)
    (D : ℝ) (n r n₀ : ℕ) (hD : 0 ≤ D)
    (h : ∀ {N : ℕ}, n₀ ≤ N → ∀ (F : Pred) (L : Restart N) (Z : Config N) (y : Fin N → Fin N → ℝ → Pos)
      (Λ A B c : ℝ) (S₀ S : Finset (Fin N)),
      F.Setup L.I.a P Bs T pad Cf cf N → (∃ M, OutRestart P F L M) → S ⊆ S₀ →
      0 < A → A ≤ B → D*(1+A)^n*logScale N^r ≤ B →
      Q F L Z y Λ A c S₀ S → V F L Z y Λ B c S₀ S) :
    arr_hat_On P Bs T pad Cf cf a χ V := by
  intro Cl ml Ct mt
  obtain ⟨A,c,hA,hc,k,N₁,hq⟩ := hQ Cl ml Ct mt
  let m := k + k*n + r
  let B := A+D*(1+A)^n
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B,c,hB,hc,m,N₁+n₀,?_⟩
  intro F N L hN hsetup hok
  refine arr_hat_mono (hq F N L (by omega) hsetup hok) ?_
  intro Zh ξ hZ Z S₀ hprice hrow
  obtain ⟨O,hO,hret⟩ := hZ S₀ hprice hrow
  let u := logScale N
  have hu : 1 ≤ u := st_logScale_one hsetup.two
  have hAB : A*u^k ≤ B*u^m :=
    mul_le_mul (le_add_of_nonneg_right (by positivity))
      (pow_le_pow_right₀ hu (by dsimp [m]; omega)) (by positivity) hB.le
  have hpoly : D*(1+A*u^k)^n*u^r ≤ B*u^m := by
    have hadd : 1+A*u^k ≤ (1+A)*u^k := by
      rw [add_mul,one_mul]
      exact add_le_add_left (one_le_pow₀ hu) _
    calc
      _ ≤ D*((1+A)*u^k)^n*u^r := by gcongr
      _ = D*(1+A)^n*u^(k*n+r) := by rw [pow_add,pow_mul,mul_pow]; ring
      _ ≤ B*u^m := mul_le_mul (le_add_of_nonneg_left hA.le)
        (pow_le_pow_right₀ hu (by dsimp [m]; omega)) (by positivity) hB.le
  have hp : 0 ≤ likelihoodScale N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨O,hO.trans (mul_le_mul_of_nonneg_right hAB hp),?_⟩
  intro S hS
  exact h (by omega) F L (shift Zh ξ) (arr_hat_y F L χ Zh (shift Zh ξ)) _ _ _ _ S₀ S hsetup ⟨_,hok⟩
    (fun _ hi => (Finset.mem_sdiff.mp (hS hi)).1) (by change 0 < A*u^k; positivity)
    hAB hpoly (hret S hS)


theorem out_o_hat_lift {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf a : ℝ} {χ : ℝ → ℝ}
    (hP : P.Ok) {Q : ∀ {N : ℕ}, Pred → Restart N → Bool → Config N → ℝ → ℝ → ℝ →
        Finset (Fin N) → Finset (Fin N) → Prop}
    (hQ : OnArray P Bs T pad Cf cf (2*a) Q) :
    arr_hat_On P Bs T pad Cf cf a χ fun F L Z _ Λ A c S₀ S => Q F L false Z Λ A c S₀ S := by
  intro Cl ml Ct mt
  obtain ⟨C,c,hC,hc,k,n,hq⟩ := hQ Cl ml Ct mt
  refine ⟨C,c,hC,hc,k,n,?_⟩
  intro F N L hn h ho
  obtain ⟨G,hG,hret⟩ := hq F N L false hn h ho.1
  exact arr_hat_mono (arr_hat_lift (a:=a) hP h hG) fun _ _ hz => hret _ hz

end ChaosF.Proofs
