module

public import ChaosF.Section3.Proofs.GtOmitVel
public import ChaosF.Section3.Proofs.GtChain
public import ChaosF.Section3.Proofs.GtEdge
public import ChaosF.Section3.Proofs.GtEdgeCost
public import ChaosF.Section3.Proofs.GtMass

/-! # Chains of marks: the expected counts (helper for `GtOmitA`)

The chain event of a test `g` of `n + 1` edges: the first mark lies in `gS g 17`, the `n` edges
are `Linked` except the last one, which lies in the relation `D` (`ggaE`).  The probability of
the chain is bounded by `gg_chain_mean`; the last edge costs `N^(ρ-1)`, each `Linked` edge costs
`C N^(-1-1/25)` (`gt_linked_cost`), and the first mark costs `gg_mass`. -/

@[expose] public section

open MeasureTheory Set Classical Filter Topology
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3

/-- The edge relations of a chain of `n` edges: `Linked`, except that the last edge is in `D`. -/
def ggaR (N : ℕ) (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (D : Set (Phase × Phase)) (n : ℕ) :
    Fin n → Set (Phase × Phase) :=
  fun u => if (u : ℕ) + 1 < n then {p | Linked φ N t₀ p.1 p.2} else D

/-- The chain event of a test `g`: `n + 1` edges, started in `gS g 17`, with `D` as last edge. -/
def ggaE (N : ℕ) (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (D : Set (Phase × Phase)) (g : GTest) :
    (n : ℕ) → Set (Fin (n + 1) → Phase)
  | 0 => ∅
  | n + 1 => gg_chainSet (gS φ t₀ g 17) (ggaR N φ t₀ D (n + 1))

lemma gga_prod (A B : ℝ≥0∞) (m : ℕ) :
    ∏ u : Fin (m + 1), (if (u : ℕ) + 1 < m + 1 then A else B) = A ^ m * B := by
  rw [Fin.prod_univ_castSucc]
  simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma gga_R_meas (N : ℕ) (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (D : Set (Phase × Phase))
    (hL : MeasurableSet {p : Phase × Phase | Linked φ N t₀ p.1 p.2}) (hD : MeasurableSet D) (n : ℕ) (u : Fin n) :
    MeasurableSet (ggaR N φ t₀ D n u) := by
  unfold ggaR
  split_ifs
  exacts [hL, hD]

/-- The chain bound: the probability of a chain of `m + 2` marks, in terms of the first mark and the edges. -/
lemma gga_mean (N : ℕ) (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (D : Set (Phase × Phase))
    (hL : MeasurableSet {p : Phase × Phase | Linked φ N t₀ p.1 p.2}) (hD : MeasurableSet D)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (S : Set Phase) (hS : MeasurableSet S)
    (A CL ρ : ℝ) (hA : 0 ≤ A) (hCL : 0 ≤ CL) (hμS : μ S ≤ ENNReal.ofReal A)
    (hLc : ∀ z : Phase, μ {y | (z, y) ∈ {p : Phase × Phase | Linked φ N t₀ p.1 p.2}} ≤
      ENNReal.ofReal (CL * (N : ℝ) ^ (-1 - 1 / 25 : ℝ)))
    (hDc : ∀ z : Phase, μ {y | (z, y) ∈ D} ≤ ENNReal.ofReal ((N : ℝ) ^ (ρ - 1))) (m : ℕ) :
    (Measure.pi (fun _ : Fin (m + 1 + 1) => μ) (gg_chainSet S (ggaR N φ t₀ D (m + 1)))).toReal ≤
      A * ((CL * (N : ℝ) ^ (-1 - 1 / 25 : ℝ)) ^ m * (N : ℝ) ^ (ρ - 1)) := by
  have hX0 : 0 ≤ CL * (N : ℝ) ^ (-1 - 1 / 25 : ℝ) :=
    mul_nonneg hCL (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hY0 : 0 ≤ (N : ℝ) ^ (ρ - 1) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hR : ∀ u : Fin (m + 1), MeasurableSet (ggaR N φ t₀ D (m + 1) u) :=
    fun u => gga_R_meas N φ t₀ D hL hD (m + 1) u
  have hq : ∀ (u : Fin (m + 1)) (z : Phase), μ {y | (z, y) ∈ ggaR N φ t₀ D (m + 1) u} ≤
      (if (u : ℕ) + 1 < m + 1 then ENNReal.ofReal (CL * (N : ℝ) ^ (-1 - 1 / 25 : ℝ))
        else ENNReal.ofReal ((N : ℝ) ^ (ρ - 1))) := by
    intro u z
    unfold ggaR
    split_ifs with h
    · exact hLc z
    · exact hDc z
  have hchain := gg_chain_mean μ (m + 1) S hS (ggaR N φ t₀ D (m + 1)) hR _ hq
  have hprod := gga_prod (ENNReal.ofReal (CL * (N : ℝ) ^ (-1 - 1 / 25 : ℝ))) (ENNReal.ofReal ((N : ℝ) ^ (ρ - 1))) m
  have hfin : Measure.pi (fun _ : Fin (m + 1 + 1) => μ) (gg_chainSet S (ggaR N φ t₀ D (m + 1)))
      ≤ ENNReal.ofReal (A * ((CL * (N : ℝ) ^ (-1 - 1 / 25 : ℝ)) ^ m * (N : ℝ) ^ (ρ - 1))) := by
    refine hchain.trans ?_
    rw [hprod]
    calc μ S * (ENNReal.ofReal (CL * (N : ℝ) ^ (-1 - 1 / 25 : ℝ)) ^ m * ENNReal.ofReal ((N : ℝ) ^ (ρ - 1)))
        ≤ ENNReal.ofReal A * (ENNReal.ofReal (CL * (N : ℝ) ^ (-1 - 1 / 25 : ℝ)) ^ m *
            ENNReal.ofReal ((N : ℝ) ^ (ρ - 1))) := mul_le_mul' hμS le_rfl
      _ = ENNReal.ofReal (A * ((CL * (N : ℝ) ^ (-1 - 1 / 25 : ℝ)) ^ m * (N : ℝ) ^ (ρ - 1))) := by
        rw [← ENNReal.ofReal_pow hX0, ← ENNReal.ofReal_mul (pow_nonneg hX0 m),
          ← ENNReal.ofReal_mul hA]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hA (mul_nonneg (pow_nonneg hX0 m) hY0)) hfin

/-- The bound of one term: the chain of `m + 2` marks, multiplied by `N^(m+2)`. -/
lemma gga_term (N : ℕ) (hN : 1 ≤ N) (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (D : Set (Phase × Phase))
    (hL : MeasurableSet {p : Phase × Phase | Linked φ N t₀ p.1 p.2}) (hD : MeasurableSet D)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (S : Set Phase) (hS : MeasurableSet S)
    (A CL ρ e K0 : ℝ) (hA : 0 ≤ A) (hCL : 0 ≤ CL) (hμS : μ S ≤ ENNReal.ofReal A)
    (hLc : ∀ z : Phase, μ {y | (z, y) ∈ {p : Phase × Phase | Linked φ N t₀ p.1 p.2}} ≤
      ENNReal.ofReal (CL * (N : ℝ) ^ (-1 - 1 / 25 : ℝ)))
    (hDc : ∀ z : Phase, μ {y | (z, y) ∈ D} ≤ ENNReal.ofReal ((N : ℝ) ^ (ρ - 1)))
    (hAN : A * N ≤ K0 * (N : ℝ) ^ e) (m : ℕ) :
    (N : ℝ) ^ (m + 2) * (Measure.pi (fun _ : Fin (m + 1 + 1) => μ) (gg_chainSet S (ggaR N φ t₀ D (m + 1)))).toReal
      ≤ K0 * (CL ^ m * (N : ℝ) ^ (e + ρ)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hmean := gga_mean N φ t₀ D hL hD μ S hS A CL ρ hA hCL hμS hLc hDc m
  have hTN : (N : ℝ) ^ (-1 - 1 / 25 : ℝ) * N = (N : ℝ) ^ (-(1 / 25) : ℝ) := by
    rw [← Real.rpow_add_one hNpos.ne']
    norm_num
  have hYN : (N : ℝ) ^ (ρ - 1) * N = (N : ℝ) ^ ρ := by
    rw [← Real.rpow_add_one hNpos.ne']
    norm_num
  have hW1 : (N : ℝ) ^ (-(1 / 25) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have hW0 : 0 ≤ (N : ℝ) ^ (-(1 / 25) : ℝ) := Real.rpow_nonneg hNpos.le _
  have hY0 : 0 ≤ (N : ℝ) ^ ρ := Real.rpow_nonneg hNpos.le _
  have hCm : 0 ≤ CL ^ m := pow_nonneg hCL m
  have hM0 : 0 ≤ A * CL ^ m * ((N : ℝ) * (N : ℝ) ^ ρ) := by positivity
  calc (N : ℝ) ^ (m + 2) * (Measure.pi (fun _ : Fin (m + 1 + 1) => μ) (gg_chainSet S (ggaR N φ t₀ D (m + 1)))).toReal
      ≤ (N : ℝ) ^ (m + 2) * (A * ((CL * (N : ℝ) ^ (-1 - 1 / 25 : ℝ)) ^ m * (N : ℝ) ^ (ρ - 1))) :=
        mul_le_mul_of_nonneg_left hmean (by positivity)
    _ = A * CL ^ m * ((N : ℝ) * ((N : ℝ) ^ (ρ - 1) * (N : ℝ))) *
          ((N : ℝ) ^ (-1 - 1 / 25 : ℝ) * (N : ℝ)) ^ m := by ring
    _ = A * CL ^ m * ((N : ℝ) * (N : ℝ) ^ ρ) * ((N : ℝ) ^ (-(1 / 25) : ℝ)) ^ m := by rw [hYN, hTN]
    _ ≤ A * CL ^ m * ((N : ℝ) * (N : ℝ) ^ ρ) * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ hW0 hW1) hM0
    _ = (A * N) * (CL ^ m * (N : ℝ) ^ ρ) := by ring
    _ ≤ (K0 * (N : ℝ) ^ e) * (CL ^ m * (N : ℝ) ^ ρ) :=
        mul_le_mul_of_nonneg_right hAN (mul_nonneg hCm hY0)
    _ = K0 * (CL ^ m * (N : ℝ) ^ (e + ρ)) := by rw [Real.rpow_add hNpos]; ring

end ChaosF.Proofs
