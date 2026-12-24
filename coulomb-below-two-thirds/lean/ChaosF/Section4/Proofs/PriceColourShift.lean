module
public import ChaosF.Section4.Proofs.PriceExteriorLinear
public import ChaosF.Section2.Proofs.ExtSquare

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

theorem price_colour_shift {N : ℕ} (hN : 2≤N) (A : (Fin N → Bool) → Fin N → ℝ)
    (i j : Fin N) (hij : i≠j) (q : ℝ) :
    priceColourS (fun c i => A c i+q) i j=priceColourS A i j+2*q := by
  unfold priceColourS
  have he (c : Fin N → Bool) :
      (if c i=true ∧ c j=false then A c i+q else 0)=
      (if c i=true ∧ c j=false then A c i else 0)+(if c i=true ∧ c j=false then (1:ℝ) else 0)*q := by
    split_ifs <;> ring
  simp_rw [he,sum_add_distrib,←sum_mul]
  rw [xt_count N i j hij]
  have hp : (2:ℝ)^N=4*2^(N-2) := by rw [←show (2:ℝ)^2=4 by norm_num,←pow_add]; congr 1; omega
  rw [hp]
  field_simp
  ring
end ChaosF.Proofs
