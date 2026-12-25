module

public import ChaosF.Section7.Proofs.ArrTubeEvent
public import ChaosF.Section7.Proofs.ArrCollect
public import ChaosF.Section7.Proofs.ArrRaise
public import ChaosF.Section7.Proofs.ArrTubeRows
public import ChaosF.Section5.Proofs.LightPositionTail

/-! # Inputs to the deterministic tube estimates -/

@[expose] public section
namespace ChaosF.Proofs
open S6 S7 Set MeasureTheory Classical

theorem arr_position_box (T pad Cf cf a : ℝ) (ha : 0 < a)
    (P : Prof) (Bs : ℕ → ℝ) :
    OnArray P Bs T pad Cf cf a fun _ L _ Z _ _ _ _ S =>
      ∀ i ∈ S, ‖(Z i).1‖ ≤ logScale L.nn^2 := by
  intro Cl ml Ct mt
  by_cases hc : 0 < Cf ∧ 0 < cf
  swap
  · exact ⟨1,1,one_pos,one_pos,0,0,fun _ _ _ _ _ h =>
      (hc ⟨h.env.data.C_pos,h.env.data.c_pos⟩).elim⟩
  obtain ⟨A,hA,n,hh⟩ := light_position_event T pad Cf cf a hc.1 hc.2 ha
  refine ⟨A,1,hA,one_pos,0,n,?_⟩
  intro F N L b hN h _
  have hs : L.I.from' b ∈ Icc 0 T := by
    rw [← h.time]
    exact ⟨h.ok.start.trans h.mem.1,h.mem.2.trans h.ok.stop⟩
  obtain ⟨G,hG,hg⟩ := hh F.E.f (by rw [← h.time]; exact h.env.data) N hN h.two _ hs
  refine ⟨G,hG,?_⟩
  intro Z hZ S₀ _ _
  refine ⟨Finset.univ.filter fun i => logScale N^2 < ‖(Z i).1‖,by simpa using hg Z hZ,?_⟩
  intro S hS i hi
  exact le_of_not_gt fun ht => (Finset.mem_sdiff.mp (hS hi)).2
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩)

def arr_WindowTests {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
    (κ Λ : ℝ) (S : Finset (Fin N)) : Prop :=
  ∃ D : Finset (Fin N), (∀ i ∈ S, i ∉ D) ∧
    ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ y ∈ Icc (scRf N) (N:ℝ), ∀ u, y/scTau N ≤ u →
      arr_MatchAt F L b Z D κ Λ (arr_tube_vol N y u) z y u

theorem arr_window_tests (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (hκ : 1 ≤ κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L b Z _ Λ _ _ S => arr_WindowTests F L b Z κ Λ S := by
  intro Cl ml Ct mt
  obtain ⟨A,hA,m,n,hg⟩ := arr_tube_event P hP Bs T pad Cf cf κ a hκ ha Cl ml
  refine ⟨A,1,hA,one_pos,m,n,?_⟩
  intro F N L b hN h hok
  obtain ⟨G,hG,hgood⟩ := hg F N L b hN h hok
  refine ⟨G,hG,?_⟩
  intro Z hZ S₀ _ _
  obtain ⟨D,hD,ht⟩ := hgood Z hZ
  exact ⟨D,hD,fun S hs => ⟨D,fun _ hi => (Finset.mem_sdiff.mp (hs hi)).2,ht⟩⟩

end ChaosF.Proofs
