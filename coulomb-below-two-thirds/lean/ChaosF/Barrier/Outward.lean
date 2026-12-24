module

public import ChaosF.Barrier.Static
public import ChaosF.Barrier.ForceBounds

/-! # Section 13, B2(b5): the outward component of the internal force

For `i ∈ P` (the cluster centred at `x₀ + (3ℓ/2)e`), the opposite cluster `M` pushes `i` outward with component `≥ (1/32)(ℓ²)⁻¹`
each, the same cluster pushes back by at most `η (ℓ²)⁻¹` each.  Hence the outward component of the internal force is
`≥ (1/128)(2k/N)/ℓ²` when `η ≤ 1/64`.
-/

@[expose] public section

namespace ChaosF.BarrierProofs

open MeasureTheory Set Filter Classical
open scoped ENNReal Topology

/-- Outside `ε`, the barrier force is the Coulomb kernel (for `0 ≤ ε`). -/
theorem bd_far_all {σ : ℝ} {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 ≤ ε) {x : Pos} (hle : ε ≤ ‖x‖) :
    barrierForce σ ζ ε x = CoulombCutoff.coulombKernel 1 x := by
  rcases hε.eq_or_lt with h0 | hpos
  · rw [← h0, barrierForce_zero]
  · exact bd_coulomb_of_far hζ hpos hle

/-- The outward component of an opposite-cluster kernel value. -/
theorem bd_opp_inner {y₁ y₂ x₀ e : Pos} {ℓ δ : ℝ} (hℓ : 0 < ℓ) (he : ‖e‖ = 1) (hδ : δ ≤ 1 / 16)
    (h1 : ‖y₁ - (x₀ + (3 * ℓ / 2) • e)‖ ≤ 2 * δ * ℓ) (h2 : ‖y₂ - (x₀ - (3 * ℓ / 2) • e)‖ ≤ 2 * δ * ℓ) :
    (1 / 32) * (ℓ ^ 2)⁻¹ ≤ inner ℝ e (CoulombCutoff.coulombKernel 1 (y₁ - y₂)) := by
  set x := y₁ - y₂ with hxdef
  -- a := x - 3ℓ e is small
  have hcpm : (x₀ + (3 * ℓ / 2) • e) - (x₀ - (3 * ℓ / 2) • e) = (3 * ℓ) • e := by module
  set a := x - (3 * ℓ) • e with hadef
  have ha : a = (y₁ - (x₀ + (3 * ℓ / 2) • e)) - (y₂ - (x₀ - (3 * ℓ / 2) • e)) := by
    rw [hadef, hxdef]
    rw [← hcpm]
    abel
  have hna : ‖a‖ ≤ 4 * δ * ℓ := by
    rw [ha]
    have := norm_sub_le (y₁ - (x₀ + (3 * ℓ / 2) • e)) (y₂ - (x₀ - (3 * ℓ / 2) • e))
    linarith
  have hδℓ : 4 * δ * ℓ ≤ ℓ / 4 := by nlinarith
  have hinner : 3 * ℓ - ‖a‖ ≤ inner ℝ e x := by
    have hx : x = (3 * ℓ) • e + a := by rw [hadef]; abel
    rw [hx, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
    have hca : |inner ℝ e a| ≤ ‖e‖ * ‖a‖ := abs_real_inner_le_norm e a
    rw [he, one_mul] at hca
    have := neg_abs_le (inner ℝ e a)
    nlinarith
  have hxn1 : ‖x‖ ≤ 4 * ℓ := by
    have : ‖x‖ ≤ ‖(3 * ℓ) • e‖ + ‖a‖ := by
      have hx : x = (3 * ℓ) • e + a := by rw [hadef]; abel
      rw [hx]
      exact norm_add_le _ _
    rw [norm_smul, he, Real.norm_eq_abs, abs_of_pos (by positivity), mul_one] at this
    linarith
  have hxn0 : 0 < ‖x‖ := by
    have hinner' : 2 * ℓ ≤ inner ℝ e x := by linarith
    have : 0 < inner ℝ e x := by linarith
    have hcs : inner ℝ e x ≤ ‖e‖ * ‖x‖ := real_inner_le_norm e x
    rw [he, one_mul] at hcs
    linarith
  have hlow : 2 * ℓ ≤ inner ℝ e x := by linarith
  rw [CoulombCutoff.coulombKernel, real_inner_smul_right, one_mul]
  have hs : ‖x‖ ^ 3 ≤ (4 * ℓ) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hxn1 3
  have h4 : (4 * ℓ) ^ 3 = 64 * ℓ ^ 3 := by ring
  have hpos3 : 0 < ‖x‖ ^ 3 := by positivity
  have h1 : (64 * ℓ ^ 3)⁻¹ ≤ (‖x‖ ^ 3)⁻¹ := inv_anti₀ hpos3 (by linarith)
  have h2 : (1 / 32) * (ℓ ^ 2)⁻¹ = (64 * ℓ ^ 3)⁻¹ * (2 * ℓ) := by
    field_simp
    ring
  rw [h2]
  exact mul_le_mul h1 hlow (by positivity) (by positivity)

/-- Swapping the two clusters (and the direction) keeps the hypotheses. -/
theorem bd_clusterPos_swap {N : ℕ} {P M : Finset (Fin N)} {x₀ e : Pos} {ℓ δ R Rh : ℝ} {Y : Config N}
    (hC : ClusterPos P M x₀ e ℓ δ R Rh Y) : ClusterPos M P x₀ (-e) ℓ δ R Rh Y where
  des_plus := fun i hi => by
    have := hC.des_minus i hi
    rwa [smul_neg, ← sub_eq_add_neg] at *
  des_minus := fun i hi => by
    have := hC.des_plus i hi
    rwa [smul_neg, sub_neg_eq_add] at *
  ext_sep := fun i hi j hj hij =>
    hC.ext_sep i (by rwa [Finset.union_comm] at hi) j (by rwa [Finset.union_comm] at hj) hij
  ext_hole := fun i hi => hC.ext_hole i (by rwa [Finset.union_comm] at hi)

/-- The outward component of the internal force of a designated label of `P`. -/
theorem bd_des_outward {N k : ℕ} {P M : Finset (Fin N)} {x₀ e : Pos} {ℓ δ R Rh η : ℝ} {Y : Config N}
    {K : Pos → Pos} (hC : ClusterPos P M x₀ e ℓ δ R Rh Y) (hPk : P.card = k) (hMk : M.card = k)
    (hdisj : Disjoint P M) (hN : 1 ≤ N) (hℓ : 0 < ℓ) (hδ : δ ≤ 1 / 16) (he : ‖e‖ = 1)
    (hη : 0 ≤ η) (hη' : η ≤ 1 / 64) (hKfar : ∀ x : Pos, ℓ ≤ ‖x‖ → K x = CoulombCutoff.coulombKernel 1 x)
    (hKc : 1 < k → ∀ x : Pos, ‖x‖ ≤ 4 * δ * ℓ → ‖K x‖ ≤ η * (ℓ ^ 2)⁻¹)
    {i : Fin N} (hi : i ∈ P) :
    (1 / 128) * (2 * k / N / ℓ ^ 2) ≤
      inner ℝ e ((N : ℝ)⁻¹ • ∑ j ∈ (P ∪ M).erase i, K ((Y i).1 - (Y j).1)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hiM : i ∉ M := fun h => Finset.disjoint_left.mp hdisj hi h
  have hsplit : (P ∪ M).erase i = P.erase i ∪ M := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_union]
    constructor
    · rintro ⟨hne, hP | hM⟩
      · exact Or.inl ⟨hne, hP⟩
      · exact Or.inr hM
    · rintro (⟨hne, hP⟩ | hM)
      · exact ⟨hne, Or.inl hP⟩
      · exact ⟨fun h => hiM (h ▸ hM), Or.inr hM⟩
  have hdE : Disjoint (P.erase i) M := Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hdisj
  have hM_term : ∀ j ∈ M, (1 / 32) * (ℓ ^ 2)⁻¹ ≤ inner ℝ e (K ((Y i).1 - (Y j).1)) := by
    intro j hj
    have hd := bd_opp_dist hℓ he (hC.des_plus i hi) (hC.des_minus j hj)
    have hδℓ : 4 * δ * ℓ ≤ ℓ := by nlinarith
    have hfar : ℓ ≤ ‖(Y i).1 - (Y j).1‖ := by linarith
    rw [hKfar _ hfar]
    exact bd_opp_inner hℓ he hδ (hC.des_plus i hi) (hC.des_minus j hj)
  have hP_term : ∀ j ∈ P.erase i, -(η * (ℓ ^ 2)⁻¹) ≤ inner ℝ e (K ((Y i).1 - (Y j).1)) := by
    intro j hj
    obtain ⟨hne, hjP⟩ := Finset.mem_erase.mp hj
    have hk : 1 < k := by
      rw [← hPk]
      exact Finset.one_lt_card.mpr ⟨i, hi, j, hjP, Ne.symm hne⟩
    have hsame := bd_same_dist (hC.des_plus i hi) (hC.des_plus j hjP)
    have hb := hKc hk _ (by linarith)
    have hcs := abs_real_inner_le_norm e (K ((Y i).1 - (Y j).1))
    rw [he, one_mul] at hcs
    have := neg_abs_le (inner ℝ e (K ((Y i).1 - (Y j).1)))
    linarith
  have hcardE : ((P.erase i).card : ℝ) ≤ k := by
    have := Finset.card_erase_le (s := P) (a := i)
    rw [hPk] at this
    exact_mod_cast this
  have hsumM : (k : ℝ) * ((1 / 32) * (ℓ ^ 2)⁻¹) ≤ ∑ j ∈ M, inner ℝ e (K ((Y i).1 - (Y j).1)) := by
    calc (k : ℝ) * ((1 / 32) * (ℓ ^ 2)⁻¹) = ∑ j ∈ M, (1 / 32) * (ℓ ^ 2)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul, hMk]
      _ ≤ _ := Finset.sum_le_sum hM_term
  have hsumP : -((k : ℝ) * (η * (ℓ ^ 2)⁻¹)) ≤ ∑ j ∈ P.erase i, inner ℝ e (K ((Y i).1 - (Y j).1)) := by
    have hcon : (0 : ℝ) ≤ η * (ℓ ^ 2)⁻¹ := by positivity
    calc -((k : ℝ) * (η * (ℓ ^ 2)⁻¹)) ≤ -(((P.erase i).card : ℝ) * (η * (ℓ ^ 2)⁻¹)) := by
          have := mul_le_mul_of_nonneg_right hcardE hcon
          linarith
      _ = ∑ j ∈ P.erase i, -(η * (ℓ ^ 2)⁻¹) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ _ := Finset.sum_le_sum hP_term
  have htot : (1 / 64) * (k : ℝ) * (ℓ ^ 2)⁻¹ ≤ inner ℝ e (∑ j ∈ (P ∪ M).erase i, K ((Y i).1 - (Y j).1)) := by
    rw [hsplit, Finset.sum_union hdE, inner_add_right]
    simp only [inner_sum]
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have hη2 : η * (k : ℝ) * (ℓ ^ 2)⁻¹ ≤ (1 / 64) * (k : ℝ) * (ℓ ^ 2)⁻¹ := by
      have : 0 ≤ (k : ℝ) * (ℓ ^ 2)⁻¹ := by positivity
      nlinarith
    nlinarith [hsumM, hsumP, hη2]
  rw [real_inner_smul_right]
  have hfin : (1 / 128) * (2 * k / N / ℓ ^ 2) = (N : ℝ)⁻¹ * ((1 / 64) * (k : ℝ) * (ℓ ^ 2)⁻¹) := by
    field_simp
    ring
  rw [hfin]
  exact mul_le_mul_of_nonneg_left htot (by positivity)
