module

public import ChaosF.MathlibImports
public import ChaosF.Barrier.Defs
public import ChaosF.Barrier.ClusterTailForce

/-! # Section 13, B5 (cluster tail): the exterior labels, upper bound.

`ct_abs_sum_le`: a sum of single-label bounds `|L_i| ≤ a(τ + I_i)` gives `|Σ L_i| ≤ a(|X|τ + Σ I_i)`.
`ct_exterior_upper`: for the labels `X` of an entire path with speeds `≤ W` on `[0,t]`, the upper bound of `LabelBounds`
(with its constant `Cu`, unpacked as hypothesis `hCu`) applied label by label.  Helpers prefixed `ct_`. -/

@[expose] public section

namespace ChaosF.BarrierProofs

open MeasureTheory Set Filter
open ChaosF

theorem ct_abs_sum_le {ι : Type*} (X : Finset ι) (L I : ι → ℝ) (a τ : ℝ) (ha : 0 ≤ a)
    (h : ∀ i ∈ X, |L i| ≤ a * (τ + I i)) :
    |∑ i ∈ X, L i| ≤ a * (X.card * τ + ∑ i ∈ X, I i) := by
  calc |∑ i ∈ X, L i| ≤ ∑ i ∈ X, |L i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ X, a * (τ + I i) := Finset.sum_le_sum h
    _ = a * (X.card * τ + ∑ i ∈ X, I i) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]

/-- The exterior labels of an entire path: `|Σ_{i∈X} L_i(t)| ≤ Cu (1+W)^{θ-1} (|X| t + Σ_{i∈X} ∫_0^t |F_i|)`. -/
theorem ct_exterior_upper {N : ℕ} (θ : ℕ) (T Cu : ℝ) (f : ℝ → Phase → ℝ)
    (hCu : ∀ (z : ℝ → Phase) (F : ℝ → Pos) (W t : ℝ), 0 ≤ t → t ≤ T → Continuous F → 0 ≤ W →
      (∀ u ∈ Icc 0 t, HasDerivAt z ((z u).2, F u) u ∧ ‖(z u).2‖ ≤ W) →
      |labelLog f t (z 0) (z t)| ≤ Cu * (1 + W) ^ (θ - 1) * (t + ∫ u in (0 : ℝ)..t, ‖F u‖))
    (hCu0 : 0 ≤ Cu) (K : Pos → Pos) (hK : General.FlowKernel K) (Z : Config N) (γ : ℝ → Config N)
    (hγ0 : γ 0 = Z) (hdist : ∀ t, DistinctPositions (γ t))
    (hd : ∀ t, HasDerivAt γ (CoulombCutoff.particleField K (γ t)) t)
    (X : Finset (Fin N)) (t W : ℝ) (ht0 : 0 ≤ t) (htT : t ≤ T) (hW : 0 ≤ W)
    (hspeed : ∀ i ∈ X, ∀ u ∈ Icc 0 t, ‖(γ u i).2‖ ≤ W) :
    |∑ i ∈ X, labelLog f t (Z i) (γ t i)| ≤
      Cu * (1 + W) ^ (θ - 1) * (X.card * t + ∑ i ∈ X, ∫ u in (0 : ℝ)..t,
        ‖CoulombCutoff.particleForce K (γ u) i‖) := by
  have hnn : 0 ≤ Cu * (1 + W) ^ (θ - 1) := mul_nonneg hCu0 (pow_nonneg (by linarith) _)
  have key : ∀ i ∈ X, |labelLog f t (Z i) (γ t i)| ≤
      Cu * (1 + W) ^ (θ - 1) * (t + ∫ u in (0 : ℝ)..t, ‖CoulombCutoff.particleForce K (γ u) i‖) := by
    intro i hi
    have := hCu (fun u => γ u i) (fun u => CoulombCutoff.particleForce K (γ u) i) W t ht0 htT
      (ct_force_continuous hK hdist hd i) hW
      (fun u hu => ⟨ct_path_hasDerivAt hd i u, hspeed i hi u hu⟩)
    simpa [hγ0] using this
  have := ct_abs_sum_le X (fun i => labelLog f t (Z i) (γ t i))
    (fun i => ∫ u in (0 : ℝ)..t, ‖CoulombCutoff.particleForce K (γ u) i‖)
    (Cu * (1 + W) ^ (θ - 1)) t hnn key
  exact this

end ChaosF.BarrierProofs
