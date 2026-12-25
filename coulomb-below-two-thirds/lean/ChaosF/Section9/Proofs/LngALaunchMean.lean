module

public import ChaosF.Section9.Proofs.LngAForestChain
public import ChaosF.Section9.Proofs.LngATuple
public import ChaosF.Section3.Proofs.GtEdge
public import ChaosF.Section3.Proofs.ForestTwo

/-! # Long launch groups, mass of a chain with a fixed number of edges -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set S3 S9 Classical
open scoped ENNReal

lemma lngA_chain_power (N d : ℕ) (hN : 2 ≤ N) (δ C : ℝ) (hC : 0 < C)
    (hd : 2 ≤ (d : ℝ) * δ) :
    (N : ℝ)^ (1 : ℝ) * ((N : ℝ)^(d+1) * (C * sc (-1-δ) N)^d) ≤ C^d := by
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hn' : 0 < (N : ℝ) := zero_lt_one.trans_le hn
  rw [mul_pow,gt_sc_nat_mul _ _ _]
  unfold sc
  rw [← Real.rpow_natCast (N : ℝ) (d+1)]
  calc
    _ = C^d * ((N : ℝ)^ (1 : ℝ) * (N : ℝ)^((d+1 : ℕ) : ℝ) *
        (N : ℝ)^((d : ℝ)*(-1-δ))) := by ring
    _ ≤ C^d * 1 := by
      rw [← Real.rpow_add hn', ← Real.rpow_add hn']
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_one_of_one_le_of_nonpos hn
      push_cast
      linarith
    _ = _ := mul_one _

def lngA_launch_set (N d : ℕ) : Set (Fin (d+1) → Phase) :=
  {y | ((0 : Pos),y) ∈ lngA_ftree (2*d) N Set.univ d}

lemma lngA_launch_mean {N d : ℕ} (hN : 2 ≤ N) (C : ℝ) (hC : 0 < C)
    (hd : 2 ≤ (d : ℝ) * (62*eta)) (ν : Measure Phase) [IsProbabilityMeasure ν]
    (hb : ∀ z, ν {y | (z,y) ∈ lngA_B (2*(2*d)) N} ≤ ENNReal.ofReal (C * sc (-1-62*eta) N)) :
    (N : ℝ)^(1 : ℝ) * ((N : ℝ)^(d+1) *
      (Measure.pi (fun _ : Fin (d+1) => ν) (lngA_launch_set N d)).toReal) ≤ C^d := by
  have h := lngA_ftree_bound (m₀ := 2*d) ν Set.univ MeasurableSet.univ 1 _
    (fun v => by simp) hb d 0
  have h0 : 0 ≤ C * sc (-1-62*eta) N := by unfold sc; positivity
  rw [one_mul, ← ENNReal.ofReal_pow h0] at h
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (pow_nonneg h0 d)] at hreal
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hreal (by positivity))
    (by positivity)).trans (lngA_chain_power N d hN _ C hC hd)

end ChaosF.Proofs
