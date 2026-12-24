module

public import ChaosF.MathlibImports
public import ChaosF.Barrier.Defs
public import ChaosF.Barrier.ClusterTailExterior
public import ChaosF.Barrier.ClusterTailSum

/-! # Section 13, B5 (pair tail): the core estimate for one pair.

On a pair `{i, j}` whose two speeds are at least `V` at time `t`, the likelihood sum exceeds `A X` once
`2 (cl V^θ - Cl) - X/2 > A X` and the exterior labels contribute at most `X/2`.  Helpers prefixed `pt_`. -/

@[expose] public section

namespace ChaosF.BarrierProofs

open MeasureTheory Set Filter Topology
open ChaosF

theorem pt_core {N : ℕ} (θ : ℕ) (hθ : 1 ≤ θ) (A X : ℝ) (hX : 0 < X) (T Cu : ℝ) (hCu0 : 0 ≤ Cu)
    (f : ℝ → Phase → ℝ)
    (hup : ∀ (z : ℝ → Phase) (F : ℝ → Pos) (W t : ℝ), 0 ≤ t → t ≤ T → Continuous F → 0 ≤ W →
      (∀ u ∈ Icc 0 t, HasDerivAt z ((z u).2, F u) u ∧ ‖(z u).2‖ ≤ W) →
      |labelLog f t (z 0) (z t)| ≤ Cu * (1 + W) ^ (θ - 1) * (t + ∫ u in (0 : ℝ)..t, ‖F u‖))
    (cl Cl : ℝ) (hcl : 0 < cl) (t : ℝ) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hlo : ∀ z₀ z : Phase, ‖z₀.1‖ ≤ 8 → ‖z₀.2‖ ≤ 1 → cl * ‖z.2‖ ^ θ - Cl ≤ labelLog f t z₀ z)
    (K : Pos → Pos) (hK : General.FlowKernel K) (Z : Config N) (γ : ℝ → Config N)
    (hγ0 : γ 0 = Z) (hdist : ∀ t, DistinctPositions (γ t))
    (hd : ∀ t, HasDerivAt γ (CoulombCutoff.particleField K (γ t)) t)
    (i j : Fin N) (hij : i ≠ j) (hzi : ‖(Z i).1‖ ≤ 8) (hzj : ‖(Z j).1‖ ≤ 8)
    (hzi2 : ‖(Z i).2‖ ≤ 1) (hzj2 : ‖(Z j).2‖ ≤ 1)
    (V : ℝ) (hV0 : 0 ≤ V) (hVi : V ≤ ‖(γ t i).2‖) (hVj : V ≤ ‖(γ t j).2‖)
    (hN2 : 2 ≤ N) (CC : ℝ) (hCC : 0 ≤ CC)
    (hI : ∑ l ∈ ({i, j} : Finset (Fin N))ᶜ, ∫ u in (0 : ℝ)..t, ‖CoulombCutoff.particleForce K (γ u) l‖ ≤
      CC * ((N : ℝ) + 2) * t)
    (W : ℝ) (hW0 : 0 ≤ W) (hWle : W ≤ Real.log N ^ 2 + 1) (hw : 0 ≤ Real.log N ^ 2)
    (hdyn3 : ∀ l ∈ ({i, j} : Finset (Fin N))ᶜ, ∀ u ∈ Icc 0 t, ‖(γ u l).2‖ ≤ W)
    (c0 Q η : ℝ) (hc0 : 0 ≤ c0) (hQ0 : 0 ≤ Q) (hη : 0 ≤ η) (htQ : t ≤ c0 * Q)
    (hcost : (N : ℝ) * Q * (Real.log N ^ 2 + 1) ^ (θ - 1) ≤ η * X)
    (hKc : Cu * 3 ^ (θ - 1) * (1 + 2 * CC) * c0 * η ≤ 1 / 2)
    (hgoal : A * X + X / 2 + 2 * Cl < 2 * cl * V ^ θ) :
    A * X < ∑ l, labelLog f t (Z l) (γ t l) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  -- designated part
  have hdes : 2 * (cl * V ^ θ - Cl) ≤ labelLog f t (Z i) (γ t i) + labelLog f t (Z j) (γ t j) := by
    have hpi : cl * V ^ θ ≤ cl * ‖(γ t i).2‖ ^ θ :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hV0 hVi _) hcl.le
    have hpj : cl * V ^ θ ≤ cl * ‖(γ t j).2‖ ^ θ :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hV0 hVj _) hcl.le
    have h1 := hlo (Z i) (γ t i) hzi hzi2
    have h2 := hlo (Z j) (γ t j) hzj hzj2
    linarith
  -- exterior part
  set Xc := ({i, j} : Finset (Fin N))ᶜ with hXc_def
  have hcardX : (Xc.card : ℝ) ≤ N := by
    have h := Finset.card_le_univ Xc
    simp only [Fintype.card_fin] at h
    exact_mod_cast h
  have hS0 : 0 ≤ ∑ l ∈ Xc, ∫ u in (0 : ℝ)..t, ‖CoulombCutoff.particleForce K (γ u) l‖ :=
    Finset.sum_nonneg (fun l _ => intervalIntegral.integral_nonneg ht0 (fun u _ => norm_nonneg _))
  have hXu := ct_exterior_upper θ T Cu f hup hCu0 K hK Z γ hγ0 hdist hd Xc t W ht0 htT hW0 hdyn3
  have hpow : (1 + W) ^ (θ - 1) ≤ (2 + (Real.log N ^ 2 + 1)) ^ (θ - 1) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hxS0 : 0 ≤ (Xc.card : ℝ) * t + ∑ l ∈ Xc, ∫ u in (0 : ℝ)..t, ‖CoulombCutoff.particleForce K (γ u) l‖ :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) ht0) hS0
  have hEabs : |∑ l ∈ Xc, labelLog f t (Z l) (γ t l)| ≤ X / 2 := by
    apply ct_exterior_real θ Cu CC N ((Xc.card : ℝ) * t) t (Real.log N ^ 2 + 1)
      (∑ l ∈ Xc, ∫ u in (0 : ℝ)..t, ‖CoulombCutoff.particleForce K (γ u) l‖) η X c0 Q _
      hCu0 hCC hN ht0 (by linarith [sq_nonneg (Real.log N)]) (mul_le_mul_of_nonneg_right hcardX ht0)
      (mul_nonneg (Nat.cast_nonneg _) ht0) ?_ hS0 htQ hc0 hQ0 hη hcost hX.le ?_ ?_
    · calc _ ≤ CC * ((N : ℝ) + 2) * t := hI
        _ ≤ CC * (2 * N) * t := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hCC) ht0
    · exact hKc
    · calc _ ≤ Cu * (1 + W) ^ (θ - 1) * ((Xc.card : ℝ) * t + ∑ l ∈ Xc,
            ∫ u in (0 : ℝ)..t, ‖CoulombCutoff.particleForce K (γ u) l‖) := hXu
        _ ≤ Cu * (2 + (Real.log N ^ 2 + 1)) ^ (θ - 1) * ((Xc.card : ℝ) * t + ∑ l ∈ Xc,
            ∫ u in (0 : ℝ)..t, ‖CoulombCutoff.particleForce K (γ u) l‖) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hCu0) hxS0
  -- splitting the sum over all labels
  have hsplit := Finset.sum_add_sum_compl ({i, j} : Finset (Fin N)) (fun l => labelLog f t (Z l) (γ t l))
  have hpair : ∑ l ∈ ({i, j} : Finset (Fin N)), labelLog f t (Z l) (γ t l) =
      labelLog f t (Z i) (γ t i) + labelLog f t (Z j) (γ t j) := Finset.sum_pair hij
  have hab := abs_le.1 hEabs
  linarith [hab.1, hdes, hsplit, hpair, hgoal]

end ChaosF.BarrierProofs
