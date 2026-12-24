module

public import ChaosF.MathlibImports
public import ChaosF.Barrier.Defs
public import ChaosF.Barrier.ClusterTailBounds

/-! # Section 13, B5 (cluster tail): the two sums of the cluster event, on the reals.

`ct_designated_sum`: the designated labels contribute at least `|s|·c₃S^θ`.
`ct_exterior_real`: the exterior labels contribute at most `K₀ c₀ · (N(ε/S_μ)(log²N)^{θ-1})`, `K₀ = Cu 3^{θ-1}(1+2CC₁)`. -/

@[expose] public section

namespace ChaosF.BarrierProofs

open Finset

theorem ct_designated_sum {ι : Type*} (s : Finset ι) (L v : ι → ℝ) (θ : ℕ) (cl Cl a S : ℝ)
    (hcl : 0 < cl) (ha : 0 < a) (hS4 : 4 / a ≤ S) (hSbig : 2 * Cl ≤ cl * (a / 2) ^ θ * S ^ θ)
    (hv : ∀ i ∈ s, a * S - 2 ≤ v i) (hL : ∀ i ∈ s, cl * (v i) ^ θ - Cl ≤ L i) :
    (s.card : ℝ) * ((cl * (a / 2) ^ θ / 2) * S ^ θ) ≤ ∑ i ∈ s, L i := by
  calc (s.card : ℝ) * ((cl * (a / 2) ^ θ / 2) * S ^ θ) = ∑ _i ∈ s, (cl * (a / 2) ^ θ / 2) * S ^ θ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, L i := Finset.sum_le_sum fun i hi =>
        ct_designated_real θ cl Cl a S (v i) (L i) hcl ha hS4 (hv i hi) hSbig (hL i hi)

/-- The exterior labels: with `Y = (2+L²)^{θ-1} ≤ 3^{θ-1}(L²)^{θ-1}` and `x = |X|τ`, the sum is at most
`K c₀ · N(ε/S_μ)(L²)^{θ-1} ≤ p/2` (cost hypothesis, `K c₀ η ≤ 1/2`). -/
theorem ct_exterior_real (θ : ℕ) (Cu CC₁ N x τ L2 Ssum η p c0 Q E : ℝ)
    (hCu : 0 ≤ Cu) (hCC : 0 ≤ CC₁) (hN : 0 ≤ N) (hτ : 0 ≤ τ) (hL2 : 1 ≤ L2)
    (hx : x ≤ N * τ) (hx0 : 0 ≤ x) (hI : Ssum ≤ CC₁ * (2 * N) * τ) (hI0 : 0 ≤ Ssum)
    (hτc : τ ≤ c0 * Q) (hc0 : 0 ≤ c0) (hQ0 : 0 ≤ Q) (hη : 0 ≤ η)
    (hcost : N * Q * L2 ^ (θ - 1) ≤ η * p) (hp : 0 ≤ p)
    (hK : Cu * 3 ^ (θ - 1) * (1 + 2 * CC₁) * c0 * η ≤ 1 / 2)
    (hE : |E| ≤ Cu * (2 + L2) ^ (θ - 1) * (x + Ssum)) :
    |E| ≤ p / 2 := by
  have hL2p : 0 ≤ L2 := by linarith
  have hY : (2 + L2) ^ (θ - 1) ≤ 3 ^ (θ - 1) * L2 ^ (θ - 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have hS : x + Ssum ≤ (1 + 2 * CC₁) * N * τ := by linarith
  have hS0 : 0 ≤ x + Ssum := by linarith
  have hK0 : 0 ≤ Cu * 3 ^ (θ - 1) * (1 + 2 * CC₁) := by
    apply mul_nonneg (mul_nonneg hCu (by positivity))
    linarith
  have h1 : |E| ≤ Cu * (3 ^ (θ - 1) * L2 ^ (θ - 1)) * ((1 + 2 * CC₁) * N * τ) := by
    calc |E| ≤ Cu * (2 + L2) ^ (θ - 1) * (x + Ssum) := hE
      _ ≤ Cu * (3 ^ (θ - 1) * L2 ^ (θ - 1)) * (x + Ssum) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY hCu) hS0
      _ ≤ Cu * (3 ^ (θ - 1) * L2 ^ (θ - 1)) * ((1 + 2 * CC₁) * N * τ) :=
          mul_le_mul_of_nonneg_left hS (mul_nonneg hCu (mul_nonneg (by positivity) (pow_nonneg hL2p _)))
  have h3 : N * τ * L2 ^ (θ - 1) ≤ c0 * (N * Q * L2 ^ (θ - 1)) := by
    have : N * τ ≤ N * (c0 * Q) := mul_le_mul_of_nonneg_left hτc hN
    calc N * τ * L2 ^ (θ - 1) ≤ N * (c0 * Q) * L2 ^ (θ - 1) :=
          mul_le_mul_of_nonneg_right this (pow_nonneg hL2p _)
      _ = c0 * (N * Q * L2 ^ (θ - 1)) := by ring
  have h4 : Cu * 3 ^ (θ - 1) * (1 + 2 * CC₁) * (N * τ * L2 ^ (θ - 1)) ≤
      Cu * 3 ^ (θ - 1) * (1 + 2 * CC₁) * (c0 * (N * Q * L2 ^ (θ - 1))) :=
    mul_le_mul_of_nonneg_left h3 hK0
  have hKc : 0 ≤ Cu * 3 ^ (θ - 1) * (1 + 2 * CC₁) * c0 := mul_nonneg hK0 hc0
  have h5 : Cu * 3 ^ (θ - 1) * (1 + 2 * CC₁) * (c0 * (N * Q * L2 ^ (θ - 1))) ≤
      Cu * 3 ^ (θ - 1) * (1 + 2 * CC₁) * c0 * (η * p) := by
    calc Cu * 3 ^ (θ - 1) * (1 + 2 * CC₁) * (c0 * (N * Q * L2 ^ (θ - 1)))
        = (Cu * 3 ^ (θ - 1) * (1 + 2 * CC₁) * c0) * (N * Q * L2 ^ (θ - 1)) := by ring
      _ ≤ (Cu * 3 ^ (θ - 1) * (1 + 2 * CC₁) * c0) * (η * p) :=
          mul_le_mul_of_nonneg_left hcost hKc
      _ = Cu * 3 ^ (θ - 1) * (1 + 2 * CC₁) * c0 * (η * p) := rfl
  have h6 : Cu * 3 ^ (θ - 1) * (1 + 2 * CC₁) * c0 * (η * p) ≤ 1 / 2 * p := by
    calc Cu * 3 ^ (θ - 1) * (1 + 2 * CC₁) * c0 * (η * p)
        = (Cu * 3 ^ (θ - 1) * (1 + 2 * CC₁) * c0 * η) * p := by ring
      _ ≤ 1 / 2 * p := mul_le_mul_of_nonneg_right hK hp
  calc |E| ≤ Cu * (3 ^ (θ - 1) * L2 ^ (θ - 1)) * ((1 + 2 * CC₁) * N * τ) := h1
    _ = Cu * 3 ^ (θ - 1) * (1 + 2 * CC₁) * (N * τ * L2 ^ (θ - 1)) := by ring
    _ ≤ Cu * 3 ^ (θ - 1) * (1 + 2 * CC₁) * (c0 * (N * Q * L2 ^ (θ - 1))) := h4
    _ ≤ Cu * 3 ^ (θ - 1) * (1 + 2 * CC₁) * c0 * (η * p) := h5
    _ ≤ 1 / 2 * p := h6
    _ = p / 2 := by ring

end ChaosF.BarrierProofs
