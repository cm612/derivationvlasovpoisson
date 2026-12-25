module

public import ChaosF.Section7.Proofs.ArrTubeNet

/-! # A polynomial set of codes for reference path windows -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical

structure arr_Window where
  w : Phase
  l : ℝ
  r : ℝ

def arr_Window.Valid (W : arr_Window) (F : Pred) (N : ℕ) : Prop :=
  F.α ≤ W.l ∧ W.l ≤ W.r ∧ W.r ≤ F.θ ∧ (W.r-W.l)*(1+‖W.w.2‖) ≤ scTau N

def arr_Window.Hit (W : arr_Window) (E : Env) (s y u : ℝ) (z : Phase) : Prop :=
  ∃ t ∈ Icc W.l W.r, ‖(E.φ t s z).1 - (E.φ t s W.w).1‖ ≤ y ∧
    ‖(E.φ t s z).2 - (E.φ t s W.w).2‖ ≤ u

def arr_Window.Bounded (N : ℕ) (z : Phase) : Prop :=
  ‖z‖ ≤ (N:ℝ)^3 ∧ ‖z.2‖ ≤ logScale N^2

def arr_Window.Live (W : arr_Window) (F : Pred) (N : ℕ) (s y u : ℝ) : Prop :=
  W.Valid F N ∧ ∃ z, arr_Window.Bounded N z ∧ W.Hit F.E s y u z

abbrev arr_Code := Bool × TubeIndex × TubeIndex

def arr_Window.Code (W : arr_Window) (E : Env) (N : ℕ) (s : ℝ) (g : arr_Code) : Prop :=
  (g.1 = false ∧ ‖W.w.2‖ ≤ (N:ℝ)^2 ∧ arr_TubeClose (N:=N) W.w.1 W.w.2 W.l g.2.1 ∧
   arr_TubeClose (N:=N) W.w.1 W.w.2 W.r g.2.2) ∨
  (g.1 = true ∧ (N:ℝ)^2 < ‖W.w.2‖ ∧
   arr_TubeClose (N:=N) (E.φ W.l s W.w).1 ((W.r-W.l) • W.w.2) W.l g.2.1)

noncomputable def arr_codes (N : ℕ) : Finset arr_Code :=
  Finset.univ ×ˢ tubeGrid N ×ˢ tubeGrid N

theorem arr_codes_card {N : ℕ} (hN : 2≤N) : (arr_codes N).card ≤ N^197 := by
  have h := tube_grid_card N hN
  have hc : (tubeGrid N).card ≤ N^98 := by exact_mod_cast h
  unfold arr_codes
  rw [Finset.card_product,Finset.card_product,Finset.card_univ,Fintype.card_bool]
  exact (Nat.mul_le_mul hN (Nat.mul_le_mul hc hc)).trans_eq (by rw [← pow_add,← pow_succ'])

structure arr_WindowSetup (F : Pred) (s : ℝ) (N : ℕ) (pad Cf cf : ℝ) : Prop where
  env : F.E.Good pad Cf cf
  time : s ∈ Icc F.α F.θ
  start : 0 ≤ F.α
  stop : F.θ ≤ F.E.T
  length : F.θ - F.α ≤ scTau N
  short : scTau N ≤ 1
  small : (1+Cf)*scTau N ≤ 1/2
  pop : 16≤N
  force : 1+Cf*F.E.T ≤ (N:ℝ)
  horizon : F.E.T ≤ (N:ℝ)
  speed : logScale N^2 ≤ (N:ℝ)
  mesh : 32/(N:ℝ) ≤ scRf N

variable {F : Pred} {s pad Cf cf : ℝ} {N : ℕ}

theorem arr_WindowSetup.in_time (h : arr_WindowSetup F s N pad Cf cf) :
    Icc F.α F.θ ⊆ Icc 0 F.E.T :=
  fun _ ht => ⟨h.start.trans ht.1,ht.2.trans h.stop⟩

theorem arr_WindowSetup.gap (h : arr_WindowSetup F s N pad Cf cf) {v t : ℝ}
    (hv : v ∈ Icc F.α F.θ) (ht : t ∈ Icc F.α F.θ) : |v-t| ≤ scTau N :=
  abs_le.mpr ⟨by linarith [hv.1,ht.2,h.length],by linarith [hv.2,ht.1,h.length]⟩

end ChaosF.Proofs
