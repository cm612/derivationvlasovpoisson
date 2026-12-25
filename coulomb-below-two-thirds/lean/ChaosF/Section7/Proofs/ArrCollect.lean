module

public import ChaosF.Section7.Proofs.ArrJoin

/-! # Retaining individual constants for differently scaled tests -/

@[expose] public section
namespace ChaosF.Proofs
open S6 S7 Set MeasureTheory

theorem arr_collect {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf a : ℝ} {Q R : arr_Query}
    (hQ : OnArray P Bs T pad Cf cf (a+1) Q) (hR : OnArray P Bs T pad Cf cf (a+1) R) :
    OnArray P Bs T pad Cf cf a fun F L b Z Λ C _ S₀ S =>
      (∃ A ∈ Ioc 0 C, ∃ c > 0, Q F L b Z Λ A c S₀ S) ∧
      (∃ B ∈ Ioc 0 C, ∃ d > 0, R F L b Z Λ B d S₀ S) := by
  refine arr_join hQ hR ?_
  intro N _ F L b Z Λ A B C c d S₀ S _ _ _ _ _ hc hd hA hB ha hb hq hr
  exact ⟨⟨A,⟨hA,ha⟩,c,hc,hq⟩,B,⟨hB,hb⟩,d,hd,hr⟩

end ChaosF.Proofs
