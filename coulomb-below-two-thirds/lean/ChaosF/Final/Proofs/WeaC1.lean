module

public import ChaosF.Final.Proofs.WeaC1A

/-! # Part W2: `wea_c1`, the exact pathwise identity (finite-sum algebra; prefix `wc1s_`). -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set
open scoped ENNReal ContDiff

theorem wc1s_pair {N : ℕ} (g : Fin N → Fin N → ℝ) (hg : ∀ i j, g i j = g j i) :
    2 * ∑ i, ∑ j, (if i < j then g i j else 0) = ∑ i, ∑ j, g i j - ∑ i, g i i := by
  have h1 : ∑ i, ∑ j, (if j < i then g i j else 0) = ∑ i, ∑ j, (if i < j then g i j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    rw [hg b a]
  have h2 : ∀ i j, g i j = (if i < j then g i j else 0) + (if j < i then g i j else 0) +
      (if i = j then g i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt.2 h.le, ne_of_lt h]
    · simp
    · simp [h, not_lt.2 h.le, ne_of_gt h]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => h2 i j))]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  linarith [h1]

/-- The pair kernel of the particles, `k_ij = <K_eps(x_i - x_j), A_i - A_j>`. -/
theorem wc1s_X {ζ : ℝ → ℝ} {ε : ℝ} {N : ℕ} (A : Phase → Pos) (Z : Config N) :
    ∑ i, ∑ j, inner ℝ (A (Z i)) (coreForce ζ ε ((Z i).1 - (Z j).1)) =
      ∑ i, ∑ j, (if i < j then inner ℝ (coreForce ζ ε ((Z i).1 - (Z j).1)) (A (Z i) - A (Z j)) else 0) := by
  set k : Fin N → Fin N → ℝ := fun i j => inner ℝ (coreForce ζ ε ((Z i).1 - (Z j).1)) (A (Z i) - A (Z j)) with hk
  have hkodd : ∀ i j, coreForce ζ ε ((Z j).1 - (Z i).1) = -coreForce ζ ε ((Z i).1 - (Z j).1) := by
    intro i j
    rw [← neg_sub (Z i).1 (Z j).1, wc3_core_neg]
  have hsym : ∀ i j, k i j = k j i := by
    intro i j
    exact wc1_k_symm (ζ := ζ) (ε := ε) A (Z i) (Z j)
  have hY : ∑ i, ∑ j, k i j = 2 * ∑ i, ∑ j, inner ℝ (A (Z i)) (coreForce ζ ε ((Z i).1 - (Z j).1)) := by
    have hsplit : ∀ i j, k i j = inner ℝ (A (Z i)) (coreForce ζ ε ((Z i).1 - (Z j).1)) -
        inner ℝ (A (Z j)) (coreForce ζ ε ((Z i).1 - (Z j).1)) := by
      intro i j
      rw [hk]
      dsimp only
      rw [inner_sub_right, real_inner_comm (coreForce ζ ε ((Z i).1 - (Z j).1)) (A (Z i)),
        real_inner_comm (coreForce ζ ε ((Z i).1 - (Z j).1)) (A (Z j))]
    have hswap : ∑ i, ∑ j, inner ℝ (A (Z j)) (coreForce ζ ε ((Z i).1 - (Z j).1)) =
        -∑ i, ∑ j, inner ℝ (A (Z i)) (coreForce ζ ε ((Z i).1 - (Z j).1)) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [hkodd a b, inner_neg_right]
    simp only [hsplit, Finset.sum_sub_distrib]
    rw [hswap]
    ring
  have hdiag : ∑ i, k i i = 0 := by
    refine Finset.sum_eq_zero (fun i _ => ?_)
    simp only [hk, sub_self, coreForce]
    simp
  have hpair := wc1s_pair k hsym
  rw [hdiag, sub_zero] at hpair
  have hX : ∑ i, ∑ j, inner ℝ (A (Z i)) (coreForce ζ ε ((Z i).1 - (Z j).1)) =
      ∑ i, ∑ j, (if i < j then k i j else 0) := by
    linarith [hY, hpair]
  exact hX


/-- **`wea_c1`** (step (c1)): the exact pathwise identity for the particle force against the cut field. -/
theorem wea_c1 (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ K : ℝ)
    (f φ : ℝ → Phase → ℝ) (hf : ChaosData T pad C₀ c₀ f) (hφ : WeakTest T pad K φ) (t : ℝ)
    (ht : t ∈ Icc 0 T) {N : ℕ} (hN : 2 ≤ N) (Z : Config N) :
    (N : ℝ)⁻¹ * ∑ i, inner ℝ (velocityGrad φ t (Z i))
        (newtonForce ζ β Z i - weaCutField ζ (coreRadius β N) f t (Z i).1) =
      (N : ℝ)⁻¹ * weaQ ζ β f φ t Z
        - (N : ℝ)⁻¹ ^ 2 * ∑ i, inner ℝ (velocityGrad φ t (Z i)) (weaCutField ζ (coreRadius β N) f t (Z i).1)
        - (1 - (N : ℝ)⁻¹) * fluctuationPairing f t (fun z => weaCutConv ζ (coreRadius β N) (testCurrent f φ t) z.1) Z := by
  have hT : 0 < T := hf.T_pos
  have hpad : 0 < pad := hf.pad_pos
  have htw : t ∈ paddedWindow T pad := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hqN : (N : ℝ)⁻¹ * N = 1 := inv_mul_cancel₀ hNpos.ne'
  have hε : 0 < coreRadius β N := by
    unfold coreRadius; exact Real.rpow_pos_of_pos hNpos _
  have hε1 : coreRadius β N ≤ 1 := by
    unfold coreRadius
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith [hβ.1])
  set ε := coreRadius β N with hεdef
  set q : ℝ := (N : ℝ)⁻¹ with hq
  set P : Phase → ℝ := fun z => inner ℝ (velocityGrad φ t z) (weaCutField ζ ε f t z.1) -
    weaCutConv ζ ε (testCurrent f φ t) z.1 with hPdef
  set Ic : ℝ := ∫ z : Phase, weaCutConv ζ ε (testCurrent f φ t) z.1 * f t z with hIc
  have hM : ∫ w : Phase, P w * f t w = -2 * Ic := wc1_mean hζ hε hε1 hT hpad hf hφ ht
  have hF1 : ∀ z : Phase, ∫ w : Phase, inner ℝ (coreForce ζ ε (z.1 - w.1)) (velocityGrad φ t z - velocityGrad φ t w) * f t w = P z :=
    fun z => wc1_F1 hζ hε hf hφ htw z
  have hF2 : ∀ z : Phase, ∫ w : Phase, inner ℝ (coreForce ζ ε (w.1 - z.1)) (velocityGrad φ t w - velocityGrad φ t z) * f t w = P z :=
    fun z => wc1_F2 hζ hε hf hφ htw z
  have hF3 : ∫ w : Phase, ∫ w' : Phase, inner ℝ (coreForce ζ ε (w.1 - w'.1)) (velocityGrad φ t w - velocityGrad φ t w') *
      f t w * f t w' = -2 * Ic := by
    rw [wc1_F3 hζ hε hf hφ htw]
    exact hM
  -- the centred kernel at a pair of particles
  have hWc : ∀ i j : Fin N, weaCentred (f t) (weaPairKernel ζ β N (velocityGrad φ t)) (Z i) (Z j) =
      inner ℝ (coreForce ζ ε ((Z i).1 - (Z j).1)) (velocityGrad φ t (Z i) - velocityGrad φ t (Z j)) -
        P (Z i) - P (Z j) - 2 * Ic := by
    intro i j
    unfold weaCentred weaPairKernel
    rw [hF1 (Z i), hF2 (Z j), hF3]
    ring
  have hkii : ∀ i : Fin N, inner ℝ (coreForce ζ ε ((Z i).1 - (Z i).1))
      (velocityGrad φ t (Z i) - velocityGrad φ t (Z i)) = 0 :=
    fun i => by simp [coreForce]
  have hksym : ∀ i j : Fin N, inner ℝ (coreForce ζ ε ((Z i).1 - (Z j).1))
      (velocityGrad φ t (Z i) - velocityGrad φ t (Z j)) =
      inner ℝ (coreForce ζ ε ((Z j).1 - (Z i).1)) (velocityGrad φ t (Z j) - velocityGrad φ t (Z i)) :=
    fun i j => wc1_k_symm (ζ := ζ) (ε := ε) (velocityGrad φ t) (Z i) (Z j)
  have hpk := wc1s_pair (fun i j : Fin N => inner ℝ (coreForce ζ ε ((Z i).1 - (Z j).1))
      (velocityGrad φ t (Z i) - velocityGrad φ t (Z j))) (fun i j => hksym i j)
  rw [Finset.sum_congr rfl (fun i _ => hkii i), Finset.sum_const_zero, sub_zero] at hpk
  have hpg := wc1s_pair (fun i j : Fin N => inner ℝ (coreForce ζ ε ((Z i).1 - (Z j).1))
      (velocityGrad φ t (Z i) - velocityGrad φ t (Z j)) - P (Z i) - P (Z j) - 2 * Ic)
    (fun i j => by beta_reduce; rw [hksym i j]; ring)
  have hS1 : ∑ i, ∑ j, (if i < j then weaCentred (f t) (weaPairKernel ζ β N (velocityGrad φ t)) (Z i) (Z j) else 0) =
      ∑ i, ∑ j, (if i < j then inner ℝ (coreForce ζ ε ((Z i).1 - (Z j).1))
        (velocityGrad φ t (Z i) - velocityGrad φ t (Z j)) - P (Z i) - P (Z j) - 2 * Ic else 0) := by
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    split_ifs with h
    · exact hWc i j
    · rfl
  have hWQ : weaQ ζ β f φ t Z = q * ∑ i, ∑ j, (if i < j then inner ℝ (coreForce ζ ε ((Z i).1 - (Z j).1))
        (velocityGrad φ t (Z i) - velocityGrad φ t (Z j)) - P (Z i) - P (Z j) - 2 * Ic else 0) := by
    unfold weaQ
    rw [hS1]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_mul] at hpg
  have hSumP : ∑ i : Fin N, ∑ j : Fin N, P (Z j) = N * ∑ i, P (Z i) := by
    simp [Finset.sum_const, Finset.card_univ, Finset.mul_sum]
  have hSg : ∑ i, ∑ j, (if i < j then inner ℝ (coreForce ζ ε ((Z i).1 - (Z j).1))
      (velocityGrad φ t (Z i) - velocityGrad φ t (Z j)) - P (Z i) - P (Z j) - 2 * Ic else 0) =
      (∑ i, ∑ j, (if i < j then inner ℝ (coreForce ζ ε ((Z i).1 - (Z j).1))
        (velocityGrad φ t (Z i) - velocityGrad φ t (Z j)) else 0)) -
        (N - 1) * ∑ i, P (Z i) - N * (N - 1) * Ic := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, hkii, Finset.sum_const_zero] at hpg
    linarith [hpg, hpk, hSumP]
  have hFi : ∀ i : Fin N, inner ℝ (velocityGrad φ t (Z i)) (newtonForce ζ β Z i) =
      q * ∑ j, inner ℝ (velocityGrad φ t (Z i)) (coreForce ζ ε ((Z i).1 - (Z j).1)) := by
    intro i
    have h0 : inner ℝ (velocityGrad φ t (Z i)) (coreForce ζ (coreRadius β N) ((Z i).1 - (Z i).1)) = 0 := by
      simp [coreForce]
    unfold newtonForce CoulombCutoff.particleForce
    rw [inner_smul_right, inner_sum, Finset.sum_erase (Finset.univ) (f := fun j : Fin N =>
      inner ℝ (velocityGrad φ t (Z i)) (coreForce ζ (coreRadius β N) ((Z i).1 - (Z j).1))) (a := i) h0]
  have hsumF : ∑ i, inner ℝ (velocityGrad φ t (Z i)) (newtonForce ζ β Z i) =
      q * ∑ i, ∑ j, (if i < j then inner ℝ (coreForce ζ ε ((Z i).1 - (Z j).1))
        (velocityGrad φ t (Z i) - velocityGrad φ t (Z j)) else 0) := by
    rw [Finset.sum_congr rfl (fun i _ => hFi i), ← Finset.mul_sum, wc1s_X (ζ := ζ) (ε := ε) (velocityGrad φ t) Z]
  have hfl : fluctuationPairing f t (fun z => weaCutConv ζ ε (testCurrent f φ t) z.1) Z =
      q * ∑ i, weaCutConv ζ ε (testCurrent f φ t) (Z i).1 - Ic := by
    unfold fluctuationPairing
    rfl
  have hPsum : ∑ i, P (Z i) = (∑ i, inner ℝ (velocityGrad φ t (Z i)) (weaCutField ζ ε f t (Z i).1)) -
      ∑ i, weaCutConv ζ ε (testCurrent f φ t) (Z i).1 := by
    simp only [hPdef, Finset.sum_sub_distrib]
  have hLHS : ∑ i, inner ℝ (velocityGrad φ t (Z i)) (newtonForce ζ β Z i - weaCutField ζ ε f t (Z i).1) =
      q * ∑ i, ∑ j, (if i < j then inner ℝ (coreForce ζ ε ((Z i).1 - (Z j).1))
        (velocityGrad φ t (Z i) - velocityGrad φ t (Z j)) else 0) -
        ∑ i, inner ℝ (velocityGrad φ t (Z i)) (weaCutField ζ ε f t (Z i).1) := by
    have hsub : ∑ i, inner ℝ (velocityGrad φ t (Z i)) (newtonForce ζ β Z i - weaCutField ζ ε f t (Z i).1) =
        ∑ i, inner ℝ (velocityGrad φ t (Z i)) (newtonForce ζ β Z i) -
          ∑ i, inner ℝ (velocityGrad φ t (Z i)) (weaCutField ζ ε f t (Z i).1) := by
      simp only [inner_sub_right, Finset.sum_sub_distrib]
    rw [hsub, hsumF]
  rw [hLHS, hWQ, hSg, hPsum, hfl]
  linear_combination (q * (∑ i, inner ℝ (velocityGrad φ t (Z i)) (weaCutField ζ ε f t (Z i).1)) -
    q * (∑ i, weaCutConv ζ ε (testCurrent f φ t) (Z i).1) + (q * N + 1 - q) * Ic) * hqN

end ChaosF
