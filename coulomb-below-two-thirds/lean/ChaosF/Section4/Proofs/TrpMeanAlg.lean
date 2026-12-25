module
public import ChaosF.Section4.Proofs.TrpDefs

/-! # `trp_mean_stmt`, step (1): the summation identity over ordered pairs (pure algebra) -/

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

/-- For a row `i ∈ G`: the sum over `j ∈ G ∖ {i}` of `A_i - b_{ij}`, with `A_i = ∑_{k ≠ i} b_{ik}`. -/
theorem trp_alg_row {N : ℕ} (G : Finset (Fin N)) (b : Fin N → Fin N → ℝ) {i : Fin N} (hi : i ∈ G) :
    ∑ j ∈ G.erase i, ((∑ k ∈ univ.erase i, b i k) - b i j)
      = ((G.card : ℝ) - 2) * (∑ k ∈ univ.erase i, b i k) + ∑ k ∈ Gᶜ, b i k := by
  have hA : ∑ k ∈ univ.erase i, b i k = ∑ j ∈ G.erase i, b i j + ∑ k ∈ Gᶜ, b i k := by
    have h1 := Finset.add_sum_erase univ (b i) (mem_univ i)
    have h2 := Finset.add_sum_erase G (b i) hi
    have h3 := Finset.sum_add_sum_compl G (b i)
    linarith
  have hc : ((G.erase i).card : ℝ) = (G.card : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hi]
    have : 1 ≤ G.card := Finset.card_pos.2 ⟨i, hi⟩
    push_cast [this]
    ring
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hc]
  rw [hA]
  ring

/-- **The pair identity**: summing over `i ∈ G` and `j ∈ G ∖ {i}` gives
`(|G| - 2) ∑_{i∈G} A_i + ∑_{i∈G} ∑_{k∉G} b_{ik}`. -/
theorem trp_alg {N : ℕ} (G : Finset (Fin N)) (b : Fin N → Fin N → ℝ) :
    ∑ i ∈ G, ∑ j ∈ G.erase i, ((∑ k ∈ univ.erase i, b i k) - b i j)
      = ((G.card : ℝ) - 2) * (∑ i ∈ G, ∑ k ∈ univ.erase i, b i k)
        + ∑ i ∈ G, ∑ k ∈ Gᶜ, b i k := by
  rw [Finset.sum_congr rfl (fun i hi => trp_alg_row G b hi), Finset.sum_add_distrib, Finset.mul_sum]

end ChaosF.Proofs
