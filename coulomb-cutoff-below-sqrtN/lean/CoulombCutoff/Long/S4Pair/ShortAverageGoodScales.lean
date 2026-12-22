module
public import CoulombCutoff.Long.S4Pair.ShortAverageGoodInputs
public import CoulombCutoff.Long.S4Pair.ShortAverageShiftGeometry

/-! Quantitative margins used when the actual remainder is evaluated on a
regular time. The phase shift is compared at the cutoff radius, not at the
larger radius of the deterministic block graph. -/

@[expose] public section

namespace CoulombCutoff

open Filter Set
open scoped Topology

theorem shortAvg_absorb_small_power {c : ℝ} (hc : 0 < c) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, K * lScale N ^ (-c) ≤ 1 := by
  have he : Tendsto (fun N : ℕ => lScale N ^ (-c)) atTop (𝓝 0) := by
    have hh := (tendsto_rpow_neg_atTop (show 0 < c/42 by positivity)).comp tendsto_natCast_atTop_atTop
    refine hh.congr (fun N => ?_)
    change (N : ℝ) ^ (-(c/42)) = lScale N ^ (-c)
    rw [lScale, ← Real.rpow_mul (Nat.cast_nonneg N)]
    congr 1
    ring
  have ht : Tendsto (fun N : ℕ => K * lScale N ^ (-c)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul he
  exact ht.eventually (gt_mem_nhds zero_lt_one) |>.mono (fun _ h => h.le)

set_option maxHeartbeats 600000 in
theorem shortAvg_good_scales {β κ : ℝ} (hβ : β ∈ Icc (1/2 : ℝ) (14/25))
    (hκ : κ ∈ Ioo (0 : ℝ) (1/100000)) :
    ∃ c > 0, ∀ {σ : ℝ}, σ ≤ c/2 → ∀ {K Q : ℝ}, 0 ≤ K → 0 ≤ Q →
    ∀ᶠ N : ℕ in atTop,
      let m := mLong β κ N
      let M := K * lScale N^σ * M1Long β N
      m^2*M ≤ cutoffScale β N ∧
      m*M ≤ lScale N^(-5 : ℝ) ∧ Q*m*etaScale β N ≤ cutoffScale β N := by
  obtain ⟨c,hc,H⟩ := largecost_inequalities hβ hκ
  refine ⟨c,hc,?_⟩
  intro σ hσ K Q hK hQ
  filter_upwards [eventually_ge_atTop (1 : ℕ), shortAvg_absorb_small_power (show 0 < c/2 by positivity) K,
    shortAvg_absorb_small_power hc Q] with N hN hKN hQN
  dsimp only
  obtain ⟨_,_,ha,_,_,hb,hd,_,_,_⟩ := H N hN
  obtain ⟨hL0,hL1,_,_,hlogη,_⟩ := largecost_logs β κ hN
  have hε := capAux_cutoffScale_pos β hN
  have hη0 : 0 < etaScale β N := by unfold etaScale cutoffScale; positivity
  have hη : etaScale β N ≤ lScale N ^ (-5 : ℝ) := by
    rw [(Real.log_injOn_pos hη0 (Real.rpow_pos_of_pos hL0 _))
      (hlogη.trans (Real.log_rpow hL0 _).symm)]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [hβ.2])
  have hKN' : K*lScale N^σ*lScale N^(-c) ≤ 1 := by
    calc
      _ = K*lScale N^(σ-c) := by rw [mul_assoc, ← Real.rpow_add hL0]; ring_nf
      _ ≤ K*lScale N^(-(c/2)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) hK
      _ ≤ 1 := hKN
  have hP : 0 ≤ K*lScale N^σ := by positivity
  have ha' := (div_le_iff₀ hε).mp ha
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ = (K*lScale N^σ)*(mLong β κ N^2*M1Long β N) := by ring
      _ ≤ (K*lScale N^σ)*(lScale N^(-c)*cutoffScale β N) :=
        mul_le_mul_of_nonneg_left ha' hP
      _ ≤ cutoffScale β N := by rw [← mul_assoc]; exact mul_le_of_le_one_left hε.le hKN'
  · calc
      _ = (K*lScale N^σ)*(mLong β κ N*M1Long β N) := by ring
      _ ≤ (K*lScale N^σ)*(lScale N^(-c)*etaScale β N) :=
        mul_le_mul_of_nonneg_left hb hP
      _ ≤ etaScale β N := by rw [← mul_assoc]; exact mul_le_of_le_one_left hη0.le hKN'
      _ ≤ _ := hη
  · calc
      _ = Q*(mLong β κ N*etaScale β N) := by ring
      _ ≤ Q*(lScale N^(-c)*cutoffScale β N) := mul_le_mul_of_nonneg_left hd hQ
      _ ≤ cutoffScale β N := by rw [← mul_assoc]; exact mul_le_of_le_one_left hε.le hQN

end CoulombCutoff
