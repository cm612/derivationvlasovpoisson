module

public import ChaosF.MathlibImports
public import ChaosF.Barrier.Defs
public import ChaosF.Barrier.ClusterTailGain
public import ChaosF.Barrier.ClusterTailForce
public import ChaosF.Barrier.ClusterTailExterior
public import ChaosF.Barrier.ClusterTailSum
public import ChaosF.Barrier.ClusterTailHelp

/-! # Section 13, B5: the core estimate on a fixed `N` (cluster tail).

On a configuration of the cluster event with the flow `γ` of `Z`, the likelihood sum exceeds `A p` once the
designated labels give `(2A+1) p` and the exterior labels give at most `p/2`.  Helpers prefixed `ct_`. -/

@[expose] public section

namespace ChaosF.BarrierProofs

open MeasureTheory Set Filter Topology
open ChaosF

theorem ct_core {N : ℕ} (θ : ℕ) (hθ : 1 ≤ θ) (A : ℝ) (hA : 0 < A) (T Cu : ℝ) (hCu0 : 0 ≤ Cu)
    (f : ℝ → Phase → ℝ)
    (hup : ∀ (z : ℝ → Phase) (F : ℝ → Pos) (W t : ℝ), 0 ≤ t → t ≤ T → Continuous F → 0 ≤ W →
      (∀ u ∈ Icc 0 t, HasDerivAt z ((z u).2, F u) u ∧ ‖(z u).2‖ ≤ W) →
      |labelLog f t (z 0) (z t)| ≤ Cu * (1 + W) ^ (θ - 1) * (t + ∫ u in (0 : ℝ)..t, ‖F u‖))
    (cl Cl : ℝ) (hcl : 0 < cl) (t : ℝ) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hlo : ∀ z₀ z : Phase, ‖z₀.1‖ ≤ 8 → ‖z₀.2‖ ≤ 1 → cl * ‖z.2‖ ^ θ - Cl ≤ labelLog f t z₀ z)
    (K : Pos → Pos) (hK : General.FlowKernel K) (Z : Config N) (γ : ℝ → Config N)
    (hγ0 : γ 0 = Z) (hdist : ∀ t, DistinctPositions (γ t))
    (hd : ∀ t, HasDerivAt γ (CoulombCutoff.particleField K (γ t)) t)
    (k : ℕ) (P M : Finset (Fin N)) (hPk : P.card = k) (hMk : M.card = k) (hdisj : Disjoint P M)
    (e : Pos) (ℓ δ R Rh w C₁ : ℝ) (he : ‖e‖ = 1) (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (hδ1 : δ ≤ 1)
    (hC : ClusterStart P M 0 e ℓ δ Z) (hX : ExteriorStart (P ∪ M)ᶜ N 0 R Rh w C₁ Z)
    (a S : ℝ) (ha : 0 < a) (hS4 : 4 / a ≤ S) (hSbig : 2 * Cl ≤ cl * (a / 2) ^ θ * S ^ θ)
    (hv : ∀ i ∈ P ∪ M, a * S - 2 ≤ ‖(γ t i).2‖)
    (B μ p Sm κ c3 : ℝ) (hB : 1 ≤ B) (hc3 : c3 = cl * (a / 2) ^ θ / 2) (hκ : 0 < κ)
    (hBbig : 2 * A + 1 ≤ 2 * B * c3 * κ) (hp : 0 ≤ p) (hSm : 0 ≤ Sm) (hμ : 1 ≤ μ)
    (hgain : κ * p ≤ μ * Sm ^ θ) (hkB : B * μ ≤ k) (hS : Real.sqrt (2 * B) * Sm ≤ S)
    (hp0 : 0 < p) (hk2 : 2 * k ≤ N) (CC : ℝ) (hCC : 0 ≤ CC)
    (hI : ∑ i ∈ (P ∪ M)ᶜ, ∫ u in (0 : ℝ)..t, ‖CoulombCutoff.particleForce K (γ u) i‖ ≤
      CC * (N + 2 * k) * t)
    (W : ℝ) (hW0 : 0 ≤ W) (hWle : W ≤ w + 1) (hw : 0 ≤ w)
    (hdyn3 : ∀ i ∈ (P ∪ M)ᶜ, ∀ u ∈ Icc 0 t, ‖(γ u i).2‖ ≤ W)
    (c0 Q η : ℝ) (hc0 : 0 ≤ c0) (hQ0 : 0 ≤ Q) (hη : 0 ≤ η) (htQ : t ≤ c0 * Q)
    (hcost : N * Q * (w + 1) ^ (θ - 1) ≤ η * p)
    (hKc : Cu * 3 ^ (θ - 1) * (1 + 2 * CC) * c0 * η ≤ 1 / 2) :
    A * p < ∑ i, labelLog f t (Z i) (γ t i) := by
  have hPM : ((P ∪ M).card : ℝ) = 2 * (k : ℝ) := by
    rw [Finset.card_union_of_disjoint hdisj, hPk, hMk]; push_cast; ring
  have hc3pos : 0 < c3 := by
    rw [hc3]; exact div_pos (mul_pos hcl (pow_pos (half_pos ha) _)) two_pos
  have hbound : ∀ i ∈ P ∪ M, ‖(Z i).1‖ ≤ 8 ∧ ‖(Z i).2‖ ≤ 1 := by
    intro i hi
    have hb : ‖(Z i).1‖ ≤ 3 * ℓ / 2 + δ * ℓ ∧ ‖(Z i).2‖ ≤ 1 := by
      rcases Finset.mem_union.1 hi with h | h
      · exact ct_pos_bound hC he hℓ h
      · exact ct_neg_bound hC he hℓ h
    refine ⟨?_, hb.2⟩
    nlinarith [mul_nonneg (sub_nonneg.2 hδ1) hℓ]
  have hdes0 := ct_designated_sum (P ∪ M) (fun i => labelLog f t (Z i) (γ t i))
    (fun i => ‖(γ t i).2‖) θ cl Cl a S hcl ha hS4 hSbig hv (fun i hi => by
      exact hlo (Z i) (γ t i) (hbound i hi).1 (hbound i hi).2)
  rw [hPM, ← hc3] at hdes0
  have hgain' := ct_gain_B θ hθ A B c3 κ p μ Sm S k hB hc3pos hκ hBbig hp hSm hμ hgain hkB hS
  have hDes : (2 * A + 1) * p ≤ ∑ i ∈ P ∪ M, labelLog f t (Z i) (γ t i) := by
    have := hgain'.trans (by linarith [hdes0] : 2 * (k : ℝ) * (c3 * S ^ θ) ≤
      ∑ i ∈ P ∪ M, labelLog f t (Z i) (γ t i))
    exact this
  have hXc : ((P ∪ M)ᶜ.card : ℝ) ≤ N := by
    have h := Finset.card_le_univ ((P ∪ M)ᶜ)
    simp only [Fintype.card_fin] at h
    exact_mod_cast h
  have hS0 : 0 ≤ ∑ i ∈ (P ∪ M)ᶜ, ∫ u in (0 : ℝ)..t, ‖CoulombCutoff.particleForce K (γ u) i‖ :=
    Finset.sum_nonneg (fun i _ => intervalIntegral.integral_nonneg ht0 (fun u _ => norm_nonneg _))
  have hX := ct_exterior_upper θ T Cu f hup hCu0 K hK Z γ hγ0 hdist hd (P ∪ M)ᶜ t W ht0 htT hW0 hdyn3
  have hpow : (1 + W) ^ (θ - 1) ≤ (2 + (w + 1)) ^ (θ - 1) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hxS0 : 0 ≤ ((P ∪ M)ᶜ.card : ℝ) * t + ∑ i ∈ (P ∪ M)ᶜ, ∫ u in (0 : ℝ)..t, ‖CoulombCutoff.particleForce K (γ u) i‖ :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) ht0) hS0
  have hEabs : |∑ i ∈ (P ∪ M)ᶜ, labelLog f t (Z i) (γ t i)| ≤ p / 2 := by
    apply ct_exterior_real θ Cu CC N (((P ∪ M)ᶜ.card : ℝ) * t) t (w + 1)
      (∑ i ∈ (P ∪ M)ᶜ, ∫ u in (0 : ℝ)..t, ‖CoulombCutoff.particleForce K (γ u) i‖) η p c0 Q _
      hCu0 hCC (Nat.cast_nonneg N) ht0 (by linarith) (mul_le_mul_of_nonneg_right hXc ht0)
      (mul_nonneg (Nat.cast_nonneg _) ht0) ?_ hS0 htQ hc0 hQ0 hη hcost hp0.le hKc ?_
    · have h2k : (N : ℝ) + 2 * k ≤ 2 * N := by
        have : (2 * k : ℝ) ≤ N := by exact_mod_cast hk2
        linarith
      calc _ ≤ CC * (N + 2 * k) * t := hI
        _ ≤ CC * (2 * N) * t := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2k hCC) ht0
    · calc _ ≤ Cu * (1 + W) ^ (θ - 1) * (((P ∪ M)ᶜ.card : ℝ) * t + ∑ i ∈ (P ∪ M)ᶜ, ∫ u in (0 : ℝ)..t, ‖CoulombCutoff.particleForce K (γ u) i‖) := hX
        _ ≤ Cu * (2 + (w + 1)) ^ (θ - 1) * (((P ∪ M)ᶜ.card : ℝ) * t + ∑ i ∈ (P ∪ M)ᶜ, ∫ u in (0 : ℝ)..t, ‖CoulombCutoff.particleForce K (γ u) i‖) := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hCu0) hxS0
  have hsplit := Finset.sum_add_sum_compl (P ∪ M) (fun i => labelLog f t (Z i) (γ t i))
  have hab := abs_le.1 hEabs
  have hpA : 0 < A * p := mul_pos hA hp0
  linarith [hab.1, hDes, hsplit, hpA]

end ChaosF.BarrierProofs
