module

public import ChaosF.Section7.Proofs.HatErrB
public import ChaosF.Section4.Proofs.PartitionLengths

/-! # hat_error side facts for `hte_eJ` (see hatbrief, job H6): scale comparisons, contacts -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical

namespace S7

open S6
open ChaosF.Proofs

/-- A power of `N` eventually exceeds any constant (for a positive exponent). -/
theorem hte_eventually_pow (d : ℝ) (hd : 0 < d) (c : ℝ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → c ≤ (N : ℝ) ^ d := by
  have ht : Filter.Tendsto (fun x : ℝ => x ^ d) Filter.atTop Filter.atTop := tendsto_rpow_atTop hd
  have hn : Filter.Tendsto (fun N : ℕ => (N : ℝ)) Filter.atTop Filter.atTop := tendsto_natCast_atTop_atTop
  obtain ⟨N₀, h⟩ := Filter.eventually_atTop.mp ((ht.comp hn).eventually_ge_atTop c)
  exact ⟨N₀, fun N hN => h N hN⟩

/-- `d_+(N^{jη}) = N^{(-1 - jη)/2}`. -/
theorem hte_dPlus_pow (j : ℤ) {N : ℕ} (hN : 0 < N) :
    dPlus (powScale j N) N = (N : ℝ) ^ ((-1 - (j : ℝ) * eta) / 2) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have e : (N : ℝ) * (N : ℝ) ^ ((j : ℝ) * eta) = (N : ℝ) ^ (1 + (j : ℝ) * eta) := by
    rw [Real.rpow_add hN0, Real.rpow_one]
  unfold dPlus powScale
  rw [e, ← Real.rpow_mul hN0.le]
  congr 1
  ring

theorem hte_dPlus_sch1 {N : ℕ} (hN : 0 < N) :
    dPlus (sch1 N) N = (N : ℝ) ^ ((-1 - (-219583 : ℝ) * eta) / 2) := by
  unfold sch1
  rw [hte_dPlus_pow (-219583) hN]
  norm_num

theorem hte_scLam_eq {N : ℕ} : scLam N = (N : ℝ) ^ ((108759 : ℝ) * eta) := by
  unfold scLam powScale
  norm_num

theorem hte_scLam_ge_one {N : ℕ} (hN : 1 ≤ N) : 1 ≤ scLam N := by
  rw [hte_scLam_eq]
  exact Real.one_le_rpow (by exact_mod_cast hN) (by unfold eta; norm_num)

theorem hte_dPlus_pos {N : ℕ} (hN : 0 < N) : 0 < dPlus (sch1 N) N := by
  rw [hte_dPlus_sch1 hN]
  exact Real.rpow_pos_of_pos (by exact_mod_cast hN) _

theorem hte_scd1_le {N : ℕ} (hN : 1 ≤ N) : scd1 N ≤ dPlus (sch1 N) N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [hte_dPlus_sch1 (by omega)]
  unfold scd1 powScale
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
  unfold eta
  norm_num

/-- The radius `r = d_+/λ` is at most `d_+`. -/
theorem hte_rr_le {N : ℕ} (hN : 1 ≤ N) : dPlus (sch1 N) N / scLam N ≤ dPlus (sch1 N) N := by
  have h0 : 0 ≤ dPlus (sch1 N) N := (hte_dPlus_pos (by omega)).le
  exact div_le_self h0 (hte_scLam_ge_one hN)

theorem hte_rr_pow {N : ℕ} (hN : 0 < N) :
    dPlus (sch1 N) N / scLam N = (N : ℝ) ^ ((-1 - (-219583 : ℝ) * eta) / 2 - 108759 * eta) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [hte_dPlus_sch1 hN, hte_scLam_eq, ← Real.rpow_sub hN0]

/-- The cut-off radius is at most `r/16` for `N` large, uniformly in `β ∈ [7/10, 739/1000]`. -/
theorem hte_eps_le {N : ℕ} (β : ℝ) (hβ1 : 7 / 10 ≤ β) (hN : 1 ≤ N)
    (hbig : 16 ≤ (N : ℝ) ^ (1 / 5 : ℝ)) :
    (N : ℝ) ^ (-β) ≤ dPlus (sch1 N) N / scLam N / 16 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [hte_rr_pow (by omega), le_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
  have hsplit : (N : ℝ) ^ ((-1 - (-219583 : ℝ) * eta) / 2 - 108759 * eta) =
      (N : ℝ) ^ (-β) * (N : ℝ) ^ ((-1 - (-219583 : ℝ) * eta) / 2 - 108759 * eta + β) := by
    rw [← Real.rpow_add hN0]
    ring_nf
  have hmono : (N : ℝ) ^ (1 / 5 : ℝ) ≤ (N : ℝ) ^ ((-1 - (-219583 : ℝ) * eta) / 2 - 108759 * eta + β) := by
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
    unfold eta
    norm_num
    linarith
  rw [hsplit]
  exact mul_le_mul_of_nonneg_left (hbig.trans hmono) (Real.rpow_nonneg hN0.le _)

theorem hte_rel_half (c : ℝ) (hc : 0 < c) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ) ^ (-c) ≤ 1 / 2 := by
  obtain ⟨N₀, h⟩ := hte_eventually_pow c hc 2
  refine ⟨N₀, fun N hN => ?_⟩
  rw [Real.rpow_neg (by positivity), one_div]
  exact inv_anti₀ (by norm_num) (h N hN)

theorem hte_half_mul (x m : ℝ) (hx : x ≤ 1 / 2) (hm : 0 ≤ m) : x * m ≤ m / 2 := by
  have := mul_le_mul_of_nonneg_right hx hm
  linarith

/-- Off the list `S₀` (closed under the contact graph), a source is at distance `> d` from a list member on the whole step. -/
theorem hte_contact_far {N : ℕ} (I : Step N) (Z : ℝ → Config N) (S₀ : Finset (Fin N))
    (hcl : ∀ i ∈ S₀, I.comp Z i ⊆ S₀) (i : Fin N) (hi : i ∈ S₀) (l : Fin N) (hl : l ∉ S₀) :
    ∀ u ∈ Icc I.a I.b, I.d < ‖(Z u i).1 - (Z u l).1‖ := by
  intro u hu
  by_contra hlt
  have hle : ‖(Z u i).1 - (Z u l).1‖ ≤ I.d := not_lt.1 hlt
  have hne : i ≠ l := fun h => hl (h ▸ hi)
  have hadj : (I.graph Z).Adj i l := by
    unfold Step.graph
    rw [SimpleGraph.fromRel_adj]
    exact ⟨hne, Or.inl ⟨u, hu, hle⟩⟩
  have hmem : l ∈ I.comp Z i := Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj.reachable⟩
  exact hl (hcl i hi hmem)

end S7

end ChaosF
