module
public import ChaosF.Section4.Proofs.PriceImpulseColour

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical
set_option backward.isDefEq.respectTransparency false

noncomputable def priceColourS {N : ℕ} (A : (Fin N → Bool) → Fin N → ℝ) (i j : Fin N) : ℝ :=
  8*((2:ℝ)^N)⁻¹*(∑ c : Fin N → Bool,if c i=true ∧ c j=false then A c i else 0)

noncomputable def priceColourCross {N : ℕ} (U : Fin N → Fin N → ℝ) (S : Finset (Fin N))
    (A : (Fin N → Bool) → Fin N → ℝ) (c : Fin N → Bool) : ℝ :=
  ∑ j∈S.filter (fun j => c j=false),∑ i∈S.filter (fun i => c i=true),U i j*A c i

/-- Exact identity pairing the leave-one-out averages with the coloured
positive sums, for an arbitrary retained list. -/
theorem price_colour_sum {N : ℕ} (U : Fin N → Fin N → ℝ) (S : Finset (Fin N)) (A : (Fin N → Bool) → Fin N → ℝ) :
    (∑ i∈S,∑ j∈S.erase i,U i j*priceColourS A i j)=
      8*((2:ℝ)^N)⁻¹*(∑ c : Fin N → Bool,priceColourCross U S A c) := by
  classical
  unfold priceColourS priceColourCross
  have h1 (i j : Fin N) :
      U i j*(8*((2:ℝ)^N)⁻¹*(∑ c : Fin N → Bool,if c i=true ∧ c j=false then A c i else 0)) =
        8*((2:ℝ)^N)⁻¹*(∑ c : Fin N → Bool,if c i=true ∧ c j=false then U i j*A c i else 0) := by
    calc
      _ = 8*((2:ℝ)^N)⁻¹*(U i j*(∑ c : Fin N → Bool,if c i=true ∧ c j=false then A c i else 0)) := by ring
      _ = _ := by
        rw [mul_sum]
        congr 1
        apply sum_congr rfl
        intro c _
        split_ifs <;> ring
  simp_rw [h1,←mul_sum]
  congr 1
  have h2 (i : Fin N) : (∑ j∈S.erase i,∑ c : Fin N → Bool,if c i=true ∧ c j=false then U i j*A c i else 0) =
      ∑ j∈S,∑ c : Fin N → Bool,if c i=true ∧ c j=false then U i j*A c i else 0 := by
    by_cases hi : i∈S
    · rw [←sum_erase_add S _ hi]
      simp
    · rw [erase_eq_of_notMem hi]
  simp_rw [h2]
  calc
    _ = ∑ c : Fin N → Bool,∑ j∈S,∑ i∈S,if c i=true ∧ c j=false then U i j*A c i else 0 := by
      rw [sum_comm (s:=S) (t:=S)]
      simp_rw [sum_comm (s:=S) (t:=univ)]
    _ = _ := ?_
  apply sum_congr rfl
  intro c _
  simp only [sum_filter]
  apply sum_congr rfl
  intro j hj
  by_cases hc : c j=false
  · simp only [hc,if_true,and_true]
  · simp [hc]
end ChaosF.Proofs
