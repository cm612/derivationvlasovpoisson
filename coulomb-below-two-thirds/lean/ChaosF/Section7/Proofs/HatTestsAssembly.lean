module

public import ChaosF.Section7.Proofs.ArrHatDefs
public import ChaosF.Section7.Proofs.StgClauses
public import ChaosF.Section7.Proofs.HatTestsTubeSparse
public import ChaosF.Section7.Proofs.HatTestsTubeWeighted
public import ChaosF.Section7.Proofs.HatTestsVisitBall
public import ChaosF.Section7.Proofs.HatTestsVisitSums
public import ChaosF.Section7.Proofs.HatTestsOrdinary
public import ChaosF.Section7.Proofs.ArrHatFinal
public import ChaosF.Section7.Proofs.ArrHatJoin
public import ChaosF.Section7.Proofs.PthCompareSelect

/-! # Common witness for the translated restart tests -/

@[expose] public section
namespace ChaosF.Proofs
open S6 S7 Set Classical

/-- The frozen witness form, allowing its exact clauses to be assembled
without weakening the price, row or retained-list assumptions. -/
def w2_hat_AssemblyOn (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf a : ℝ) (χ : ℝ → ℝ)
    (Q : arr_hat_Query) : Prop :=
  ∀ (Cl : ℝ) (ml : ℕ) (Ct : ℝ) (mt : ℕ),
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N),
      N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → OutRestart P F L (Cl*logScale N^ml) →
      F.OffGood N L.I.a a fun Zh ξ =>
        let Z := shift Zh ξ
        ∀ S₀ : Finset (Fin N), L.I.Prices F.E false (Cl*logScale N^ml) S₀ Z →
          (∀ i, ∑ l ∈ S₀.erase i, min 1 (L.I.Bker F.E false L.I.d (Z i) (Z l)) ≤ Cl*logScale N^ml) →
          RList F L false Z (Cl*logScale N^ml) S₀ →
          ∃ O : Finset (Fin N), (O.card:ℝ) ≤ C*logScale N^m*likelihoodScale N ∧
            ∀ S ⊆ S₀ \ O, Q F L Z (arr_hat_y F L χ Zh Z) (Ct*logScale N^mt) (C*logScale N^m) c S₀ S

/-- Keep the original coefficient and decay exponent available to each
field; their dominance by the common choices is part of the witness. -/
def w2_hat_Budgeted (Q : arr_hat_Query) : arr_hat_Query :=
  fun F L Z y Λ B d S₀ S =>
    ∃ A c : ℝ, A ≤ B ∧ d ≤ c ∧ Q F L Z y Λ A c S₀ S

theorem w2_hat_on_to_assembly {P : Prof} {Bs : ℕ→ℝ} {T pad Cf cf a : ℝ}
    {χ : ℝ→ℝ} {Q : arr_hat_Query} (hQ : arr_hat_On P Bs T pad Cf cf a χ Q) :
    w2_hat_AssemblyOn P Bs T pad Cf cf a χ Q := by
  intro Cl ml Ct mt
  obtain ⟨C,c,hC,hc,m,N₀,h⟩ := hQ Cl ml Ct mt
  refine ⟨C,c,hC,hc,m,N₀,fun F N L hn hs ho => ?_⟩
  refine arr_hat_mono (h F N L hn hs ho) ?_
  intro Zh ξ h'
  dsimp only
  intro S₀ hp hr _
  exact h' S₀ hp hr

theorem w2_hat_assembly_map {P : Prof} {Bs : ℕ→ℝ} {T pad Cf cf a : ℝ}
    {χ : ℝ→ℝ} {Q Q' : arr_hat_Query} (hQ : w2_hat_AssemblyOn P Bs T pad Cf cf a χ Q)
    (h : ∀ {N : ℕ} (F : Pred) (L : Restart N) (Z : Config N) y Λ A c
      (S₀ S : Finset (Fin N)), 2 ≤ N → L.Outer →
      Q F L Z y Λ A c S₀ S → Q' F L Z y Λ A c S₀ S) :
    w2_hat_AssemblyOn P Bs T pad Cf cf a χ Q' := by
  intro Cl ml Ct mt
  obtain ⟨C,c,hC,hc,m,N₀,hQ⟩ := hQ Cl ml Ct mt
  refine ⟨C,c,hC,hc,m,N₀,fun F N L hn hs ho => ?_⟩
  refine arr_hat_mono (hQ F N L hn hs ho) ?_
  intro Zh ξ H
  dsimp only
  intro S₀ hp hr hl
  obtain ⟨O,hO,hO'⟩ := H S₀ hp hr hl
  refine ⟨O,hO,fun S hS => h F L _ _ _ _ _ S₀ S hs.two ho.2.1 (hO' S hS)⟩

theorem w2_hat_assembly_budget {P : Prof} {Bs : ℕ→ℝ} {T pad Cf cf a : ℝ}
    {χ : ℝ→ℝ} {Q : arr_hat_Query} (hQ : w2_hat_AssemblyOn P Bs T pad Cf cf a χ Q) :
    w2_hat_AssemblyOn P Bs T pad Cf cf a χ (w2_hat_Budgeted Q) :=
  w2_hat_assembly_map hQ (fun _ _ _ _ _ A c _ _ _ _ h => ⟨A,c,le_rfl,le_rfl,h⟩)

theorem w2_hat_assembly_join {P : Prof} {Bs : ℕ→ℝ} {T pad Cf cf a : ℝ} {χ : ℝ→ℝ}
    {Q R : arr_hat_Query}
    (hQ : w2_hat_AssemblyOn P Bs T pad Cf cf (a+1) χ Q)
    (hR : w2_hat_AssemblyOn P Bs T pad Cf cf (a+1) χ R)
    (hmono : ∀ {N : ℕ} (F : Pred) (L : Restart N) (Z : Config N) y Λ A B A' c d d'
      (S₀ S : Finset (Fin N)), 2 ≤ N → L.Outer →
      A ≤ A' → B ≤ A' → c ≤ d → c ≤ d' →
      Q F L Z y Λ A d S₀ S → R F L Z y Λ B d' S₀ S →
      Q F L Z y Λ A' c S₀ S ∧ R F L Z y Λ A' c S₀ S) :
    w2_hat_AssemblyOn P Bs T pad Cf cf a χ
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
  intro S₀ hprice hrow hlist
  obtain ⟨O₁,hO₁,h₁⟩ := HH.1 S₀ hprice hrow hlist
  obtain ⟨O₂,hO₂,h₂⟩ := HH.2 S₀ hprice hrow hlist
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

theorem w2_hat_assembly_join_budgeted {P : Prof} {Bs : ℕ→ℝ} {T pad Cf cf a : ℝ}
    {χ : ℝ→ℝ} {Q R : arr_hat_Query}
    (hQ : w2_hat_AssemblyOn P Bs T pad Cf cf (a+1) χ (w2_hat_Budgeted Q))
    (hR : w2_hat_AssemblyOn P Bs T pad Cf cf (a+1) χ (w2_hat_Budgeted R)) :
    w2_hat_AssemblyOn P Bs T pad Cf cf a χ (fun F L Z y Λ A c S₀ S =>
      w2_hat_Budgeted Q F L Z y Λ A c S₀ S ∧ w2_hat_Budgeted R F L Z y Λ A c S₀ S) :=
  w2_hat_assembly_join hQ hR (by
    intro N F L Z y Λ A B A' c d d' S₀ S _ _ hA hB hd hd' hQ hR
    obtain ⟨Aq,cq,ha,hc,hq⟩ := hQ
    obtain ⟨Ar,cr,hb,he,hr⟩ := hR
    exact ⟨⟨Aq,cq,ha.trans hA,hd.trans hc,hq⟩,⟨Ar,cr,hb.trans hB,hd'.trans he,hr⟩⟩)

private def w2_hat_Global (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf a : ℝ)
    (χ : ℝ→ℝ) (Q : arr_hat_Query) : Prop :=
  ∀ (Cl : ℝ) (ml : ℕ), ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N),
      N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → OutRestart P F L (Cl*logScale N^ml) →
      F.OffGood N L.I.a a fun Zh ξ =>
        let Z := shift Zh ξ
        ∃ O : Finset (Fin N), (O.card:ℝ) ≤ C*logScale N^m*likelihoodScale N ∧
          ∀ S ⊆ Oᶜ, ∀ Λ c S₀, Q F L Z (arr_hat_y F L χ Zh Z) Λ (C*logScale N^m) c S₀ S

private theorem w2_hat_from_global {P : Prof} {Bs : ℕ→ℝ} {T pad Cf cf a : ℝ}
    {χ : ℝ→ℝ} {Q : arr_hat_Query} (hQ : w2_hat_Global P Bs T pad Cf cf a χ Q) :
    w2_hat_AssemblyOn P Bs T pad Cf cf a χ Q := by
  intro Cl ml Ct mt
  obtain ⟨C,hC,m,N₀,hQ⟩ := hQ Cl ml
  refine ⟨C,1,hC,one_pos,m,N₀,fun F N L hn hs ho => ?_⟩
  refine arr_hat_mono (hQ F N L hn hs ho) ?_
  intro Zh ξ H
  dsimp only
  intro S₀ _ _ _
  obtain ⟨O,hO,hO'⟩ := H
  exact ⟨O,hO,fun S hS => hO' S
    (fun i hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp (hS hi)).2) _ _ _⟩

private def w2_hat_sum (κ : ℝ) : arr_hat_Query :=
  fun {N} F L Z y Λ Λ₁ c S₀ S =>
  ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ S.erase i, Uw F L false Z y κ z (Icc L.I.b L.T') i j / min 1 (spd F L false Z i j) ≤ Λ₁ * (N * scTau N * z)

private def w2_hat_square (κ : ℝ) : arr_hat_Query :=
  fun {N} F L Z y Λ Λ₁ c S₀ S =>
  ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ S.erase i, (Uw F L false Z y κ z (Icc L.I.b L.T') i j / min 1 (spd F L false Z i j)) ^ 2 ≤ Λ₁ * scTau N

private def w2_hat_ball (κ : ℝ) : arr_hat_Query :=
  fun {N} F L Z y Λ Λ₁ c S₀ S =>
  ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ x : Pos, ((S.filter fun i => ‖(Z i).1 - x‖ ≤ logScale N ^ 3 * L.I.h ∧ ∃ j ∈ S, Fine F L false Z y κ z (Icc L.I.b L.T') i j).card : ℝ) ≤
    Λ₁ * (1 + N * L.I.h ^ 3 * (N * scTau N * z ^ 2))

private def w2_hat_weighted (κ : ℝ) : arr_hat_Query :=
  fun {N} F L Z y Λ Λ₁ c S₀ S =>
  ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ (w : Phase) (y₁ u t₁ t₂ : ℝ), F.α ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.θ → (t₂ - t₁) * (1 + ‖w.2‖) ≤ scTau N → scRf N ≤ y₁ → y₁ / scTau N ≤ u →
    ∑ i ∈ S.filter (Hits F L false Z w y₁ u t₁ t₂), ∑ j ∈ S.erase i, Ww F L false Z y κ z (Icc L.I.b L.T') i j ≤
      Λ₁ * (charge N / z ^ 2 + if y₁ ≤ scTau N then N * scTau N ^ 2 * y₁ ^ 2 * min 1 (u ^ 4) else N * scTau N * y₁ ^ 3)

private def w2_hat_sparse (κ : ℝ) : arr_hat_Query :=
  fun {N} F L Z y Λ Λ₁ c S₀ S =>
  ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ (x : Pos) (y₁ u : ℝ), scRf N ≤ y₁ → y₁ ≤ scTau N → y₁ / scTau N ≤ u → N * scTau N * y₁ ^ 2 * min 1 (u ^ 4) ≤ powScale 20000 N →
    ((Finset.univ.filter fun e : Fin N × Fin N => e.1 ∈ S ∧ e.2 ∈ S ∧ Fine F L false Z y κ z (Icc L.I.b L.T') e.1 e.2 ∧ ∃ k ∈ S, k ≠ e.1 ∧ k ≠ e.2 ∧
      ‖(Z k).1 - x‖ ≤ logScale N ^ 3 * L.I.h ∧ ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' false) Z e.1 k t).1‖ ≤ y₁ ∧ ‖(F.rel (L.I.from' false) Z e.1 k t).2‖ ≤ u).card : ℝ) ≤
        Λ₁ * (1 + N * L.I.h ^ 3 * (N * scTau N * z ^ 2) * (N * scTau N * y₁ ^ 2 * min 1 (u ^ 4)))

private theorem w2_hat_known_unshifted (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a) (χ : ℝ→ℝ) :
    w2_hat_AssemblyOn P Bs T pad Cf cf a χ (fun F L Z _ _ A _ S₀ S => HatTestsUnshifted F L Z A S₀ S) := by
  apply w2_hat_on_to_assembly
  intro Cl ml Ct mt
  obtain ⟨C,hC,m,N₀,H⟩ := hat_tests_ordinary_witness P hP Bs T pad Cf cf κ a hκ ha Cl ml Ct mt
  exact ⟨C,1,hC,one_pos,m,N₀,fun F N L hn hs ho => H F N L hn hs ho.1⟩

private theorem w2_hat_known_sum (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a) (χ : ℝ→ℝ) (hχ : RadialCutoff χ) :
    w2_hat_AssemblyOn P Bs T pad Cf cf a χ
      (fun F L Z y Λ A c S₀ S => w2_hat_sum κ F L Z y Λ A c S₀ S ∧ w2_hat_square κ F L Z y Λ A c S₀ S) := by
  apply w2_hat_from_global
  intro Cl ml
  obtain ⟨C,hC,m,N₀,H⟩ := hat_tests_visit_sums P hP Bs T pad Cf cf κ a Cl ml hκ ha χ hχ
  refine ⟨C,hC,m,N₀,fun F N L hn hs ho => ?_⟩
  refine arr_hat_mono (H F N L hn hs ho) ?_
  intro Zh ξ h
  obtain ⟨O,hO,hO'⟩ := h
  exact ⟨O,hO,fun S hS _ _ _ => hO' S hS⟩

private theorem w2_hat_known_ball (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a) (χ : ℝ→ℝ) (hχ : RadialCutoff χ) :
    w2_hat_AssemblyOn P Bs T pad Cf cf a χ (w2_hat_ball κ) := by
  apply w2_hat_from_global
  intro Cl ml
  obtain ⟨C,hC,m,N₀,H⟩ := hat_tests_visit_ball P hP Bs T pad Cf cf κ a Cl ml hκ ha χ hχ
  refine ⟨C,hC,m,N₀,fun F N L hn hs ho => ?_⟩
  refine arr_hat_mono (H F N L hn hs ho) ?_
  intro Zh ξ h
  obtain ⟨O,hO,hO'⟩ := h
  exact ⟨O,hO,fun S hS _ _ _ => hO' S hS⟩

private theorem w2_hat_known_weighted (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a) (χ : ℝ→ℝ) (hχ : RadialCutoff χ) :
    w2_hat_AssemblyOn P Bs T pad Cf cf a χ (w2_hat_weighted κ) := by
  apply w2_hat_from_global
  intro Cl ml
  obtain ⟨C,hC,m,N₀,H⟩ := hat_tests_tube_weighted P hP Bs T pad Cf cf κ a Cl ml hκ ha χ hχ
  refine ⟨C,hC,m,N₀,fun F N L hn hs ho => ?_⟩
  refine arr_hat_mono (H F N L hn hs ho) ?_
  intro Zh ξ h
  obtain ⟨O,hO,hO'⟩ := h
  exact ⟨O,hO,fun S hS _ _ _ => hO' S hS⟩

private theorem w2_hat_known_sparse (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a) (χ : ℝ→ℝ) (hχ : RadialCutoff χ) :
    w2_hat_AssemblyOn P Bs T pad Cf cf a χ (w2_hat_sparse κ) := by
  apply w2_hat_from_global
  intro Cl ml
  obtain ⟨C,hC,m,N₀,H⟩ := hat_tests_tube_sparse P hP Bs T pad Cf cf κ a Cl ml hκ ha χ hχ
  refine ⟨C,hC,m,N₀,fun F N L hn hs ho => ?_⟩
  refine arr_hat_mono (H F N L hn hs ho) ?_
  intro Zh ξ h
  obtain ⟨O,hO,hO'⟩ := h
  exact ⟨O,hO,fun S hS _ _ _ => hO' S hS⟩

/-- The confidence parameter is universally quantified so each union can
spend one unit of confidence without shrinking the launch event. -/
private def w2_hat_AllA (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (χ : ℝ→ℝ)
    (Q : arr_hat_Query) : Prop :=
  ∀ a : ℝ, 0 < a → w2_hat_AssemblyOn P Bs T pad Cf cf a χ Q

private theorem w2_hat_all_budget {P : Prof} {Bs : ℕ→ℝ} {T pad Cf cf : ℝ} {χ : ℝ→ℝ}
    {Q : arr_hat_Query} (hQ : w2_hat_AllA P Bs T pad Cf cf χ Q) :
    w2_hat_AllA P Bs T pad Cf cf χ (w2_hat_Budgeted Q) :=
  fun a ha => w2_hat_assembly_budget (hQ a ha)

private def w2_hat_Mono (Q : arr_hat_Query) : Prop :=
  ∀ {N : ℕ} (F : Pred) (L : Restart N) (Z : Config N) y Λ A B c d
    (S₀ S : Finset (Fin N)), A ≤ B → d ≤ c →
    Q F L Z y Λ A c S₀ S → Q F L Z y Λ B d S₀ S

private theorem w2_hat_mono_budget (Q : arr_hat_Query) : w2_hat_Mono (w2_hat_Budgeted Q) := by
  intro N F L Z y Λ A B c d S₀ S ha hd hQ
  obtain ⟨K,e,hK,he,h⟩ := hQ
  exact ⟨K,e,hK.trans ha,hd.trans he,h⟩

private theorem w2_hat_mono_and {Q R : arr_hat_Query} (hQ : w2_hat_Mono Q) (hR : w2_hat_Mono R) :
    w2_hat_Mono (fun F L Z y Λ A c S₀ S => Q F L Z y Λ A c S₀ S ∧ R F L Z y Λ A c S₀ S) := by
  intro N F L Z y Λ A B c d S₀ S ha hd h
  exact ⟨hQ F L Z y Λ A B c d S₀ S ha hd h.1,hR F L Z y Λ A B c d S₀ S ha hd h.2⟩

private theorem w2_hat_all_join {P : Prof} {Bs : ℕ→ℝ} {T pad Cf cf : ℝ} {χ : ℝ→ℝ}
    {Q R : arr_hat_Query} (mQ : w2_hat_Mono Q) (mR : w2_hat_Mono R)
    (hQ : w2_hat_AllA P Bs T pad Cf cf χ Q) (hR : w2_hat_AllA P Bs T pad Cf cf χ R) :
    w2_hat_AllA P Bs T pad Cf cf χ
      (fun F L Z y Λ A c S₀ S => Q F L Z y Λ A c S₀ S ∧ R F L Z y Λ A c S₀ S) := by
  intro a ha
  have ha' : 0 < a+1 := by linarith
  exact w2_hat_assembly_join (hQ (a+1) ha') (hR (a+1) ha') (by
    intro N F L Z y Λ A B A' c d d' S₀ S _ _ hA hB hd hd' hq hr
    exact ⟨mQ F L Z y Λ A A' d c S₀ S hA hd hq, mR F L Z y Λ B A' d' c S₀ S hB hd' hr⟩)

private theorem w2_hat_collect {P : Prof} {Bs : ℕ→ℝ} {T pad Cf cf : ℝ} {χ : ℝ→ℝ}
    {Q R : arr_hat_Query} (hQ : w2_hat_AllA P Bs T pad Cf cf χ Q)
    (hR : w2_hat_AllA P Bs T pad Cf cf χ R) :
    w2_hat_AllA P Bs T pad Cf cf χ
      (fun F L Z y Λ A c S₀ S => w2_hat_Budgeted Q F L Z y Λ A c S₀ S ∧ w2_hat_Budgeted R F L Z y Λ A c S₀ S) :=
  w2_hat_all_join (w2_hat_mono_budget _) (w2_hat_mono_budget _) (w2_hat_all_budget hQ) (w2_hat_all_budget hR)

private theorem w2_hat_collect_next {P : Prof} {Bs : ℕ→ℝ} {T pad Cf cf : ℝ} {χ : ℝ→ℝ}
    {Q R : arr_hat_Query} (hQ : w2_hat_AllA P Bs T pad Cf cf χ Q) (mQ : w2_hat_Mono Q)
    (hR : w2_hat_AllA P Bs T pad Cf cf χ R) :
    w2_hat_AllA P Bs T pad Cf cf χ
      (fun F L Z y Λ A c S₀ S => Q F L Z y Λ A c S₀ S ∧ w2_hat_Budgeted R F L Z y Λ A c S₀ S) :=
  w2_hat_all_join mQ (w2_hat_mono_budget _) hQ (w2_hat_all_budget hR)

/-- Exact translated field `PropSums.ext`. -/
def w2_hat_propExt (κ : ℝ) (χ : ℝ→ℝ) : arr_hat_Query :=
  fun {N} F L Z y Λ Λ₁ c S₀ S =>
    ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ S.erase i, Ww F L false Z y κ z (Icc L.I.b L.T') i j * ∑ k ∈ (S.erase i).erase j, Tw F L false Z (Icc F.α F.θ) i k * (extA F L χ false Z i + extA F L χ false Z k) ≤
    Λ₁ * (N * scTau N ^ 3 * L.sq)

/-- Exact translated field `PropSums.near`. -/
def w2_hat_propNear (κ : ℝ) (χ : ℝ→ℝ) : arr_hat_Query :=
  fun {N} F L Z y Λ Λ₁ c S₀ S =>
    ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ S.erase i, Ww F L false Z y κ z (Icc L.I.b L.T') i j * ∑ k ∈ (S.erase i).erase j, Tw F L false Z (Icc F.α F.θ) i k *
    ∑ l ∈ ((S₀.erase i).erase j).erase k, (bn F L false Z S₀ i l + bn F L false Z S₀ k l) ≤ Λ₁ * (N * scTau N ^ 3 * L.sq)

/-- Exact translated field `PropSums.partner`. -/
def w2_hat_propPartner (κ : ℝ) (χ : ℝ→ℝ) : arr_hat_Query :=
  fun {N} F L Z y Λ Λ₁ c S₀ S =>
    ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => scRdir N ≤ L.I.pr F.E false (Z i) (Z j)), Ww F L false Z y κ z (Icc L.I.b L.T') i j * bn F L false Z S₀ i j *
    ∑ k ∈ (S.erase i).erase j, Tw F L false Z (Icc F.α F.θ) i k ≤ Λ₁ * scTau N ^ 2

/-- Exact translated field `PropSums.repeated`. -/
def w2_hat_propRepeated (κ : ℝ) (χ : ℝ→ℝ) : arr_hat_Query :=
  fun {N} F L Z y Λ Λ₁ c S₀ S =>
    ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ S.erase i, Ww F L false Z y κ z (Icc L.I.b L.T') i j * ∑ k ∈ (S.erase i).erase j, Tw F L false Z (Icc F.α F.θ) i k * (bn F L false Z S₀ i k + bn F L false Z S₀ j k) ≤
    Λ₁ * (N * scTau N * (charge N * scTau N + charge N * scTau N * L.I.h / scRf N))

/-- Exact translated field `PropSums.mat`. -/
def w2_hat_propMat (κ : ℝ) (χ : ℝ→ℝ) : arr_hat_Query :=
  fun {N} F L Z y Λ Λ₁ c S₀ S =>
    ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ sl : Fin N → ℝ, DevBound F L false Z Λ S₀ sl →
    ∑ i ∈ S, ∑ j ∈ S.erase i, Ww F L false Z y κ z (Icc L.I.b L.T') i j * ∑ k ∈ (S.erase i).erase j, Tw F L false Z (Icc F.α F.θ) i k * (matT F L false Z L.I.d S₀ sl i + matT F L false Z L.I.d S₀ sl k) ≤
      Λ₁ * (N * scTau N ^ 3 * (L.I.h ^ 3 * (charge N / L.I.d ^ 3) * (L.I.h + a0 L.I.d N))) + tiny L c / scTau N

/-- Exact translated field `MarkSums.slow`. -/
def w2_hat_markSlow (κ : ℝ) : arr_hat_Query :=
  fun {N} F L Z y Λ Λ₁ c S₀ S =>
    L.Outer → ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ S.erase i, Uw F L false Z y κ z (Icc L.I.b L.T') i j *
    (((S.erase i).erase j).filter fun k => Marked' F L false Z i k ∧ (SlowAt F L false Z S₀ i ∨ SlowAt F L false Z S₀ k)).card ≤ Λ₁ * (N * scTau N * scRho N * L.f' * (scum N ^ 3 + N * L.I.h * L.I.d ^ 2 * scum N ^ 4))

/-- Exact translated field `MarkSums.fourth`. -/
def w2_hat_markFourth (κ : ℝ) : arr_hat_Query :=
  fun {N} F L Z y Λ Λ₁ c S₀ S =>
    ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ S.erase i, Uw F L false Z y κ z (Icc L.I.b L.T') i j * ∑ k ∈ ((S.erase i).erase j).filter (Marked' F L false Z i),
    ∑ l ∈ ((S₀.erase i).erase j).erase k, (bn F L false Z S₀ i l + bn F L false Z S₀ k l) ≤ Λ₁ * (N * scTau N * scRho N * L.f' * L.sq)

/-- Exact translated field `MarkSums.third`. -/
def w2_hat_markThird (κ : ℝ) : arr_hat_Query :=
  fun {N} F L Z y Λ Λ₁ c S₀ S =>
    ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ S.erase i, Uw F L false Z y κ z (Icc L.I.b L.T') i j * ∑ k ∈ ((S.erase i).erase j).filter (fun k => Marked' F L false Z i k ∧ scRf N ≤ L.I.pr F.E false (Z j) (Z k)),
    bn F L false Z S₀ j k ≤ Λ₁ * (N * scTau N * scRho N * L.f' * (charge N / scRf N * (L.h' / scTau N)))

/-- Exact translated field `MarkSums.partner`. -/
def w2_hat_markPartner (κ : ℝ) : arr_hat_Query :=
  fun {N} F L Z y Λ Λ₁ c S₀ S =>
    ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => scRdir N ≤ L.I.pr F.E false (Z i) (Z j)), Uw F L false Z y κ z (Icc L.I.b L.T') i j * bn F L false Z S₀ i j ≤
    Λ₁ * (N * scRho N * charge N)

set_option maxHeartbeats 800000 in
/-- Each unfinished field is an explicit hypothesis; no existence of its
event is inferred from an ordinary (untranslated) test. -/
theorem w2_hat_assemble_conditional (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a) (χ : ℝ→ℝ) (hχ : RadialCutoff χ)
    (hStrong : ∀ a > 0, arr_hat_On P Bs T pad Cf cf a χ fun F L Z y Λ A c S₀ S =>
      StrongEdges F L false Z y κ Λ A c S₀ S)
    (hOut : ∀ a > 0, w2_hat_AssemblyOn P Bs T pad Cf cf a χ fun F L Z y Λ _ c S₀ S =>
      OutTests F L χ false Z y κ Λ c S₀ S)
    (hpropExt : ∀ a > 0, arr_hat_On P Bs T pad Cf cf a χ (w2_hat_propExt κ χ))
    (hpropNear : ∀ a > 0, arr_hat_On P Bs T pad Cf cf a χ (w2_hat_propNear κ χ))
    (hpropPartner : ∀ a > 0, arr_hat_On P Bs T pad Cf cf a χ (w2_hat_propPartner κ χ))
    (hpropRepeated : ∀ a > 0, arr_hat_On P Bs T pad Cf cf a χ (w2_hat_propRepeated κ χ))
    (hpropMat : ∀ a > 0, arr_hat_On P Bs T pad Cf cf a χ (w2_hat_propMat κ χ))
    (hmarkSlow : ∀ a > 0, arr_hat_On P Bs T pad Cf cf a χ (w2_hat_markSlow κ))
    (hmarkFourth : ∀ a > 0, arr_hat_On P Bs T pad Cf cf a χ (w2_hat_markFourth κ))
    (hmarkThird : ∀ a > 0, arr_hat_On P Bs T pad Cf cf a χ (w2_hat_markThird κ))
    (hmarkPartner : ∀ a > 0, arr_hat_On P Bs T pad Cf cf a χ (w2_hat_markPartner κ))
    : w2_hat_AssemblyOn P Bs T pad Cf cf a χ (fun F L Z y Λ A c S₀ S =>
      ArrTests F L χ false Z y κ Λ A c S₀ S ∧ OutTests F L χ false Z y κ Λ c S₀ S) := by
  let QU : arr_hat_Query := fun F L Z _ _ A _ S₀ S => HatTestsUnshifted F L Z A S₀ S
  let QS : arr_hat_Query := fun F L Z y Λ A c S₀ S =>
    w2_hat_sum κ F L Z y Λ A c S₀ S ∧ w2_hat_square κ F L Z y Λ A c S₀ S
  have hknown := w2_hat_collect (Q := QU) (R := QS)
    (w2_hat_known_unshifted P hP Bs T pad Cf cf κ · hκ · χ)
    (w2_hat_known_sum P hP Bs T pad Cf cf κ · hκ · χ hχ)
  let Qallknown : arr_hat_Query := fun F L Z y Λ A c S₀ S =>
    w2_hat_Budgeted QU F L Z y Λ A c S₀ S ∧ w2_hat_Budgeted QS F L Z y Λ A c S₀ S
  have mknown : w2_hat_Mono Qallknown := w2_hat_mono_and (w2_hat_mono_budget QU) (w2_hat_mono_budget QS)
  let Qball : arr_hat_Query := w2_hat_ball κ
  have hball := w2_hat_collect_next (R := Qball) hknown mknown (w2_hat_known_ball P hP Bs T pad Cf cf κ · hκ · χ hχ)
  let Qallball : arr_hat_Query := fun F L Z y Λ A c S₀ S =>
    Qallknown F L Z y Λ A c S₀ S ∧ w2_hat_Budgeted Qball F L Z y Λ A c S₀ S
  have mball : w2_hat_Mono Qallball := w2_hat_mono_and mknown (w2_hat_mono_budget Qball)
  let Qweighted : arr_hat_Query := w2_hat_weighted κ
  have hweighted := w2_hat_collect_next (R := Qweighted) hball mball (w2_hat_known_weighted P hP Bs T pad Cf cf κ · hκ · χ hχ)
  let Qallweighted : arr_hat_Query := fun F L Z y Λ A c S₀ S =>
    Qallball F L Z y Λ A c S₀ S ∧ w2_hat_Budgeted Qweighted F L Z y Λ A c S₀ S
  have mweighted : w2_hat_Mono Qallweighted := w2_hat_mono_and mball (w2_hat_mono_budget Qweighted)
  let Qsparse : arr_hat_Query := w2_hat_sparse κ
  have hsparse := w2_hat_collect_next (R := Qsparse) hweighted mweighted (w2_hat_known_sparse P hP Bs T pad Cf cf κ · hκ · χ hχ)
  let Qallsparse : arr_hat_Query := fun F L Z y Λ A c S₀ S =>
    Qallweighted F L Z y Λ A c S₀ S ∧ w2_hat_Budgeted Qsparse F L Z y Λ A c S₀ S
  have msparse : w2_hat_Mono Qallsparse := w2_hat_mono_and mweighted (w2_hat_mono_budget Qsparse)
  let Qstrong : arr_hat_Query := fun F L Z y Λ A c S₀ S => StrongEdges F L false Z y κ Λ A c S₀ S
  have hstrong := w2_hat_collect_next (R := Qstrong) hsparse msparse (fun b hb => w2_hat_on_to_assembly (hStrong b hb))
  let Qallstrong : arr_hat_Query := fun F L Z y Λ A c S₀ S =>
    Qallsparse F L Z y Λ A c S₀ S ∧ w2_hat_Budgeted Qstrong F L Z y Λ A c S₀ S
  have mstrong : w2_hat_Mono Qallstrong := w2_hat_mono_and msparse (w2_hat_mono_budget Qstrong)
  let Qout : arr_hat_Query := fun F L Z y Λ _ c S₀ S => OutTests F L χ false Z y κ Λ c S₀ S
  have hout := w2_hat_collect_next (R := Qout) hstrong mstrong (hOut)
  let Qallout : arr_hat_Query := fun F L Z y Λ A c S₀ S =>
    Qallstrong F L Z y Λ A c S₀ S ∧ w2_hat_Budgeted Qout F L Z y Λ A c S₀ S
  have mout : w2_hat_Mono Qallout := w2_hat_mono_and mstrong (w2_hat_mono_budget Qout)
  let Qmult : arr_hat_Query := fun F L Z y Λ A c S₀ S => MultSums F L false Z y κ Λ A c S₀ S
  have hmult := w2_hat_collect_next (R := Qmult) hout mout (fun b hb => w2_hat_on_to_assembly (arr_hat_mult_sums P hP Bs T pad Cf cf κ b χ hχ hκ hb))
  let Qallmult : arr_hat_Query := fun F L Z y Λ A c S₀ S =>
    Qallout F L Z y Λ A c S₀ S ∧ w2_hat_Budgeted Qmult F L Z y Λ A c S₀ S
  have mmult : w2_hat_Mono Qallmult := w2_hat_mono_and mout (w2_hat_mono_budget Qmult)
  let Qcountmark : arr_hat_Query := fun F L Z y _ A _ _ S => mks_CountP F L false Z y κ A S
  have hcountmark := w2_hat_collect_next (R := Qcountmark) hmult mmult (fun b hb => w2_hat_on_to_assembly (arr_hat_marker_count P hP Bs T pad Cf cf κ b χ hχ hκ hb))
  let Qallcountmark : arr_hat_Query := fun F L Z y Λ A c S₀ S =>
    Qallmult F L Z y Λ A c S₀ S ∧ w2_hat_Budgeted Qcountmark F L Z y Λ A c S₀ S
  have mcountmark : w2_hat_Mono Qallcountmark := w2_hat_mono_and mmult (w2_hat_mono_budget Qcountmark)
  let Qedgemark : arr_hat_Query := fun F L Z y _ A _ _ S => mks_EdgeP F L false Z y κ A S
  have hedgemark := w2_hat_collect_next (R := Qedgemark) hcountmark mcountmark (fun b hb => w2_hat_on_to_assembly (arr_hat_marker_edge P hP Bs T pad Cf cf κ b χ hχ hκ hb))
  let Qalledgemark : arr_hat_Query := fun F L Z y Λ A c S₀ S =>
    Qallcountmark F L Z y Λ A c S₀ S ∧ w2_hat_Budgeted Qedgemark F L Z y Λ A c S₀ S
  have medgemark : w2_hat_Mono Qalledgemark := w2_hat_mono_and mcountmark (w2_hat_mono_budget Qedgemark)
  let QpropExt : arr_hat_Query := w2_hat_propExt κ χ
  have hpropExt := w2_hat_collect_next (R := QpropExt) hedgemark medgemark (fun b hb => w2_hat_on_to_assembly (hpropExt b hb))
  let QallpropExt : arr_hat_Query := fun F L Z y Λ A c S₀ S =>
    Qalledgemark F L Z y Λ A c S₀ S ∧ w2_hat_Budgeted QpropExt F L Z y Λ A c S₀ S
  have mpropExt : w2_hat_Mono QallpropExt := w2_hat_mono_and medgemark (w2_hat_mono_budget QpropExt)
  let QpropNear : arr_hat_Query := w2_hat_propNear κ χ
  have hpropNear := w2_hat_collect_next (R := QpropNear) hpropExt mpropExt (fun b hb => w2_hat_on_to_assembly (hpropNear b hb))
  let QallpropNear : arr_hat_Query := fun F L Z y Λ A c S₀ S =>
    QallpropExt F L Z y Λ A c S₀ S ∧ w2_hat_Budgeted QpropNear F L Z y Λ A c S₀ S
  have mpropNear : w2_hat_Mono QallpropNear := w2_hat_mono_and mpropExt (w2_hat_mono_budget QpropNear)
  let QpropPartner : arr_hat_Query := w2_hat_propPartner κ χ
  have hpropPartner := w2_hat_collect_next (R := QpropPartner) hpropNear mpropNear (fun b hb => w2_hat_on_to_assembly (hpropPartner b hb))
  let QallpropPartner : arr_hat_Query := fun F L Z y Λ A c S₀ S =>
    QallpropNear F L Z y Λ A c S₀ S ∧ w2_hat_Budgeted QpropPartner F L Z y Λ A c S₀ S
  have mpropPartner : w2_hat_Mono QallpropPartner := w2_hat_mono_and mpropNear (w2_hat_mono_budget QpropPartner)
  let QpropRepeated : arr_hat_Query := w2_hat_propRepeated κ χ
  have hpropRepeated := w2_hat_collect_next (R := QpropRepeated) hpropPartner mpropPartner (fun b hb => w2_hat_on_to_assembly (hpropRepeated b hb))
  let QallpropRepeated : arr_hat_Query := fun F L Z y Λ A c S₀ S =>
    QallpropPartner F L Z y Λ A c S₀ S ∧ w2_hat_Budgeted QpropRepeated F L Z y Λ A c S₀ S
  have mpropRepeated : w2_hat_Mono QallpropRepeated := w2_hat_mono_and mpropPartner (w2_hat_mono_budget QpropRepeated)
  let QpropMat : arr_hat_Query := w2_hat_propMat κ χ
  have hpropMat := w2_hat_collect_next (R := QpropMat) hpropRepeated mpropRepeated (fun b hb => w2_hat_on_to_assembly (hpropMat b hb))
  let QallpropMat : arr_hat_Query := fun F L Z y Λ A c S₀ S =>
    QallpropRepeated F L Z y Λ A c S₀ S ∧ w2_hat_Budgeted QpropMat F L Z y Λ A c S₀ S
  have mpropMat : w2_hat_Mono QallpropMat := w2_hat_mono_and mpropRepeated (w2_hat_mono_budget QpropMat)
  let QmarkSlow : arr_hat_Query := w2_hat_markSlow κ
  have hmarkSlow := w2_hat_collect_next (R := QmarkSlow) hpropMat mpropMat (fun b hb => w2_hat_on_to_assembly (hmarkSlow b hb))
  let QallmarkSlow : arr_hat_Query := fun F L Z y Λ A c S₀ S =>
    QallpropMat F L Z y Λ A c S₀ S ∧ w2_hat_Budgeted QmarkSlow F L Z y Λ A c S₀ S
  have mmarkSlow : w2_hat_Mono QallmarkSlow := w2_hat_mono_and mpropMat (w2_hat_mono_budget QmarkSlow)
  let QmarkFourth : arr_hat_Query := w2_hat_markFourth κ
  have hmarkFourth := w2_hat_collect_next (R := QmarkFourth) hmarkSlow mmarkSlow (fun b hb => w2_hat_on_to_assembly (hmarkFourth b hb))
  let QallmarkFourth : arr_hat_Query := fun F L Z y Λ A c S₀ S =>
    QallmarkSlow F L Z y Λ A c S₀ S ∧ w2_hat_Budgeted QmarkFourth F L Z y Λ A c S₀ S
  have mmarkFourth : w2_hat_Mono QallmarkFourth := w2_hat_mono_and mmarkSlow (w2_hat_mono_budget QmarkFourth)
  let QmarkThird : arr_hat_Query := w2_hat_markThird κ
  have hmarkThird := w2_hat_collect_next (R := QmarkThird) hmarkFourth mmarkFourth (fun b hb => w2_hat_on_to_assembly (hmarkThird b hb))
  let QallmarkThird : arr_hat_Query := fun F L Z y Λ A c S₀ S =>
    QallmarkFourth F L Z y Λ A c S₀ S ∧ w2_hat_Budgeted QmarkThird F L Z y Λ A c S₀ S
  have mmarkThird : w2_hat_Mono QallmarkThird := w2_hat_mono_and mmarkFourth (w2_hat_mono_budget QmarkThird)
  let QmarkPartner : arr_hat_Query := w2_hat_markPartner κ
  have hmarkPartner := w2_hat_collect_next (R := QmarkPartner) hmarkThird mmarkThird (fun b hb => w2_hat_on_to_assembly (hmarkPartner b hb))
  refine w2_hat_assembly_map (hmarkPartner a ha) ?_
  intro N F L Z y Λ A c S₀ S hN ho H
  obtain ⟨H, A0, c0, hA0, hc0, HmarkPartner⟩ := H
  obtain ⟨H, A1, c1, hA1, hc1, HmarkThird⟩ := H
  obtain ⟨H, A2, c2, hA2, hc2, HmarkFourth⟩ := H
  obtain ⟨H, A3, c3, hA3, hc3, HmarkSlow⟩ := H
  obtain ⟨H, A4, c4, hA4, hc4, HpropMat⟩ := H
  obtain ⟨H, A5, c5, hA5, hc5, HpropRepeated⟩ := H
  obtain ⟨H, A6, c6, hA6, hc6, HpropPartner⟩ := H
  obtain ⟨H, A7, c7, hA7, hc7, HpropNear⟩ := H
  obtain ⟨H, A8, c8, hA8, hc8, HpropExt⟩ := H
  obtain ⟨H, A9, c9, hA9, hc9, Hedgemark⟩ := H
  obtain ⟨H, A10, c10, hA10, hc10, Hcountmark⟩ := H
  obtain ⟨H, A11, c11, hA11, hc11, Hmult⟩ := H
  obtain ⟨H, A12, c12, hA12, hc12, Hout⟩ := H
  obtain ⟨H, A13, c13, hA13, hc13, Hstrong⟩ := H
  obtain ⟨H, A14, c14, hA14, hc14, Hsparse⟩ := H
  obtain ⟨H, A15, c15, hA15, hc15, Hweighted⟩ := H
  obtain ⟨H, A16, c16, hA16, hc16, Hball⟩ := H
  obtain ⟨⟨Au,cu,hAu,hcu,Hu⟩,As,cs,hAs,hcs,Hs,Hsq⟩ := H
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg hn.le _
  have hρ : 0 ≤ scRho N := Real.rpow_nonneg hn.le _
  have hε : 0 ≤ F.E.ε N := Real.rpow_nonneg hn.le _
  have hR : 0 ≤ scRf N := Real.rpow_nonneg hn.le _
  have hq : 0 ≤ charge N := inv_nonneg.mpr hn.le
  have hh : 0 ≤ L.I.h := by rw [ho.1]; exact Real.rpow_nonneg hn.le _
  have hd : 0 ≤ L.I.d := by rw [ho.2.1]; exact Real.rpow_nonneg hn.le _
  have hhp : 0 ≤ L.h' := by rw [ho.2.2.2]; unfold hMark sch1 powScale; positivity
  have hℓ : 0 ≤ L.ℓ := ho.2.2.1 ▸ hτ
  have hsq : 0 ≤ L.sq := Real.sqrt_nonneg _
  have hf : 0 ≤ L.f' := by unfold Restart.f'; positivity
  have hff : 0 ≤ ff N := by unfold ff; positivity
  have hGG : 0 ≤ GG N := by unfold GG gg gz charge; positivity
  have hμ : 0 ≤ scum N := by unfold scum scu0 powScale; positivity
  have ha₀ : 0 ≤ a0 L.I.d N := by unfold a0 scD likelihoodScale; positivity
  have htiny {e : ℝ} (he : c ≤ e) : tiny L e ≤ tiny L c := pth_tiny_mono hN hh he
  refine ⟨⟨Hu.sub,⟨Hu.speed,fun i hi => (Hu.degree i hi).trans hAu,?_,?_,?_⟩,
    ⟨?_,?_,fun i hi => (Hu.row i hi).trans hAu,fun k => (Hu.col k).trans hAu,?_⟩,
    ⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩,⟨?_,?_⟩,?_⟩,⟨?_,?_,?_,?_⟩⟩
  · intro z hz
    have := hε.trans hz.1
    exact (Hs z hz).trans (mul_le_mul_of_nonneg_right hAs (by positivity))
  · intro z hz
    exact (Hsq z hz).trans (mul_le_mul_of_nonneg_right hAs hτ)
  · intro z hz x
    exact (Hball z hz x).trans (mul_le_mul_of_nonneg_right hA16 (by positivity))
  · intro w r u a b h₁ h₂ h₃ h₄ h₅ h₆ h₇
    have : 0 ≤ min 1 (u^4) := le_min zero_le_one (by positivity)
    exact (Hu.tubeCoarse w r u a b h₁ h₂ h₃ h₄ h₅ h₆ h₇).trans
      (mul_le_mul_of_nonneg_right hAu (by positivity))
  · intro z hz w r u a b h₁ h₂ h₃ h₄ h₅ h₆
    have hr := hR.trans h₅
    have : 0 ≤ min 1 (u^4) := le_min zero_le_one (by positivity)
    exact (Hweighted z hz w r u a b h₁ h₂ h₃ h₄ h₅ h₆).trans
      (mul_le_mul_of_nonneg_right hA15 (by split_ifs <;> positivity))
  · intro z hz x r u h₁ h₂ h₃ h₄
    have : 0 ≤ min 1 (u^4) := le_min zero_le_one (by positivity)
    exact (Hsparse z hz x r u h₁ h₂ h₃ h₄).trans
      (mul_le_mul_of_nonneg_right hA14 (by positivity))
  · intro z hz
    exact (HpropExt z hz).trans (mul_le_mul_of_nonneg_right hA8 (by positivity))
  · intro z hz
    exact (HpropNear z hz).trans (mul_le_mul_of_nonneg_right hA7 (by positivity))
  · intro z hz
    exact (HpropPartner z hz).trans (mul_le_mul_of_nonneg_right hA6 (by positivity))
  · intro z hz
    exact (HpropRepeated z hz).trans (mul_le_mul_of_nonneg_right hA5 (by positivity))
  · intro z hz sl hsl
    exact (HpropMat z hz sl hsl).trans (add_le_add (mul_le_mul_of_nonneg_right hA4 (by positivity))
      (div_le_div_of_nonneg_right (htiny hc4) hτ))
  · intro z hz
    exact (Hstrong.third z hz).trans (htiny hc13)
  · intro z hz
    exact (Hstrong.partner z hz).trans (htiny hc13)
  · intro z hz
    exact (Hstrong.source z hz).trans (htiny hc13)
  · intro z hz
    exact (Hstrong.direct z hz).trans (mul_le_mul_of_nonneg_right hA13 hh)
  · intro z hz
    exact (Hcountmark z hz).trans (mul_le_mul_of_nonneg_right hA10 (by positivity))
  · intro hOuter z hz
    exact (HmarkSlow hOuter z hz).trans (mul_le_mul_of_nonneg_right hA3 (by positivity))
  · intro z hz
    exact (Hedgemark z hz).trans (mul_le_mul_of_nonneg_right hA9 (by positivity))
  · intro z hz
    exact (HmarkFourth z hz).trans (mul_le_mul_of_nonneg_right hA2 (by positivity))
  · intro z hz
    exact (HmarkThird z hz).trans (mul_le_mul_of_nonneg_right hA1 (by positivity))
  · intro z hz
    exact (HmarkPartner z hz).trans (mul_le_mul_of_nonneg_right hA0 (by positivity))
  · intro z hz
    exact (Hmult.count z hz).trans (mul_le_mul_of_nonneg_right hA11 (by positivity))
  · intro z hz
    exact (Hmult.strong z hz).trans (htiny hc11)
  · obtain ⟨S',hS',hC⟩ := Hu.coarse
    exact ⟨S',hS',arr_coarse_mono hAu hC⟩
  · intro z hz
    exact (Hout.tail z hz).trans (htiny hc12)
  · intro z hz
    exact (Hout.const z hz).trans (htiny hc12)
  · intro z hz
    exact (Hout.near z hz).trans (htiny hc12)
  · intro z hz sl hsl
    exact (Hout.mat z hz sl hsl).trans (htiny hc12)

end ChaosF.Proofs
