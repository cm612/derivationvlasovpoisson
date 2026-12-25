module

public import ChaosF.Section3.Proofs.GtOmitVel

/-! # Uniform thresholds for the velocity bounds (`GtOmitU`)

`gg_link_vel` and `gg_group_vel` give thresholds `N₀` depending on the chaos data `f`. The statement
`groups_tests` needs one `N₀` for all `f`. The thresholds of `gd_N0` depend only on `T, pad, Cf`,
so the same arguments work uniformly; the proofs below are those of `gg_link_vel`, `gg_group_vel`
with the threshold `N₀` taken before `f`. -/

@[expose] public section

open MeasureTheory Set Finset Classical

namespace ChaosF.Proofs

open ChaosF S3 RepulsiveChaos

/-- The threshold of `gd_N0`, uniform in the chaos data. -/
lemma gg_unif_u (T pad Cf cf : ℝ) : ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N ∧ 4 * Cf * sc eH N ≤ sc eU N ∧ 4 * sc eWr N ≤ sc eU N ∧
      2 * sc eH N ≤ pad / 2 := by
  by_cases hp : 0 < pad ∧ 0 ≤ Cf
  · obtain ⟨N₀, h⟩ := gd_N0 T pad Cf hp.1 hp.2
    exact ⟨N₀, fun _ _ N hN => h N hN⟩
  · exact ⟨0, fun f hf => absurd ⟨hf.pad_pos, hf.C_pos.le⟩ hp⟩

/-- `gg_link_vel` with a threshold uniform in `f`. -/
theorem gg_link_vel_u (T pad Cf cf : ℝ) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ t₀ ∈ Icc 0 T, ∀ N : ℕ, N₀ ≤ N → ∀ z z' : Phase,
      (Linked φ N t₀ z z' → ‖z.2 - z'.2‖ ≤ 25 * sc eU N) ∧
      ((z, z') ∈ gt_RC φ N t₀ → ‖z.2 - z'.2‖ ≤ 25 * sc eU N) := by
  obtain ⟨N₀, hN₀⟩ := gg_unif_u T pad Cf cf
  refine ⟨max N₀ 2, le_max_right _ _, fun f hf φ hφ t₀ ht₀ N hN z z' => ⟨fun hL => ?_, fun hR => ?_⟩⟩
  · obtain ⟨hN2, hA, hB, hW⟩ := hN₀ f hf N (le_trans (le_max_left _ _) hN)
    have hN1 : 1 ≤ N := by omega
    have hUm : sc eUm N ≤ sc eU N :=
      gt_sc_le _ _ N hN1 (by unfold eUm eU eP lStar eta; norm_num)
    have hpos : 0 < sc eU N := gt_sc_pos eU N hN1
    rcases hL with ⟨_, hv⟩ | h2 | h3
    · linarith
    · have := gd_meet_vel T pad Cf cf f hf φ hφ t₀ ht₀ N hN2 hW _ _ z z' h2
      linarith
    · have := gd_meet_vel T pad Cf cf f hf φ hφ t₀ ht₀ N hN2 hW _ _ z z' h3
      linarith
  · obtain ⟨hN2, hA, _, hW⟩ := hN₀ f hf N (le_trans (le_max_left _ _) hN)
    have hN1 : 1 ≤ N := by omega
    have hpos : 0 < sc eU N := gt_sc_pos eU N hN1
    have := gd_meet_vel T pad Cf cf f hf φ hφ t₀ ht₀ N hN2 hW _ _ z z' hR
    linarith

/-- `gg_group_vel` with a threshold uniform in `f`. -/
theorem gg_group_vel_u (T pad Cf cf : ℝ) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ t₀ ∈ Icc 0 T, ∀ N : ℕ, N₀ ≤ N → ∀ (Z : Config N) (i j k : Fin N) (m₀ : ℕ),
      j ∈ group φ t₀ Z i → (group φ t₀ Z i).card ≤ m₀ → (Z j, Z k) ∈ gt_RC φ N t₀ →
      ‖(Z i).2 - (Z k).2‖ ≤ 25 * (m₀ + 1) * sc eU N := by
  obtain ⟨N₀, hN₀2, hN₀⟩ := gg_link_vel_u T pad Cf cf
  refine ⟨N₀, hN₀2, fun f hf φ hφ t₀ ht₀ N hN Z i j k m₀ hj hm hR => ?_⟩
  have hc : ∀ a b, (linkGraph φ t₀ Z).Adj a b → ‖(Z a).2 - (Z b).2‖ ≤ 25 * sc eU N := by
    intro a b hab
    simp only [linkGraph, SimpleGraph.fromRel_adj] at hab
    rcases hab.2 with h | h
    · exact (hN₀ f hf φ hφ t₀ ht₀ N hN (Z a) (Z b)).1 h
    · rw [norm_sub_rev]
      exact (hN₀ f hf φ hφ t₀ ht₀ N hN (Z b) (Z a)).1 h
  obtain ⟨p, hp⟩ := gd_group_path φ t₀ Z i j hj
  have hlen : p.length ≤ m₀ := by omega
  have hlenR : (p.length : ℝ) ≤ m₀ := by exact_mod_cast hlen
  have h1 := gd_walk_vel (linkGraph φ t₀ Z) Z (25 * sc eU N) hc p
  have h2 := (hN₀ f hf φ hφ t₀ ht₀ N hN (Z j) (Z k)).2 hR
  have hsplit := norm_add_le ((Z i).2 - (Z j).2) ((Z j).2 - (Z k).2)
  rw [sub_add_sub_cancel] at hsplit
  have hs : 0 < sc eU N := gt_sc_pos eU N (by linarith [hN₀2, hN] : 1 ≤ N)
  have h3 := mul_le_mul_of_nonneg_left hlenR (by linarith : (0:ℝ) ≤ 25 * sc eU N)
  nlinarith

end ChaosF.Proofs
