module

public import ChaosF.Section3.Proofs.VisitOne

@[expose] public section

namespace ChaosF.Proofs

open Set

/-- A time set of diameter at most `100 R / w` is covered by a mesh with spacing
`z / w`, including when the time interval is a singleton. -/
theorem arr_probe_time_mesh {b T' w R z : ℝ} (hw : 0 < w) (hR : 0 < R) (hz : 0 < z)
    (hzR : z ≤ R) (S : Set ℝ) (hS : S ⊆ Icc b T')
    (hdiam : ∀ s ∈ S, ∀ t ∈ S, |s - t| ≤ 100 * R / w) :
    ∃ G : Finset ℝ, (G.card : ℝ) ≤ 202 * R / z ∧
      (∀ s ∈ G, s ∈ Icc b T') ∧ ∀ t ∈ S, ∃ s ∈ G, |s - t| ≤ z / w := by
  classical
  by_cases hSn : S.Nonempty
  · obtain ⟨a, ha⟩ := hSn
    let d := 100 * R / w
    let σ := z / w
    let l := max b (a - d)
    let r := min T' (a + d)
    have hσ : 0 < σ := div_pos hz hw
    have hS' : S ⊆ Icc l r := by
      intro t ht
      have hd := abs_le.mp (hdiam t ht a ha)
      exact ⟨max_le (hS ht).1 (by linarith only [hd.1]), le_min (hS ht).2 (by linarith only [hd.2])⟩
    have hlr : l ≤ r := (hS' ha).1.trans (hS' ha).2
    let m := ⌈(r - l) / σ⌉₊
    let node := fun j : ℕ => min r (l + (j : ℝ) * σ)
    let G := (Finset.range (m + 1)).image node
    refine ⟨G, ?_, ?_, ?_⟩
    · have hcard : G.card ≤ m + 1 := Finset.card_image_le.trans_eq (Finset.card_range _)
      have hcardR : (G.card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hcard
      have hm : (m : ℝ) < (r - l) / σ + 1 :=
        Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hlr) hσ.le)
      have hlen : r - l ≤ 200 * R / w := by
        have hright : r ≤ a + d := min_le_right _ _
        have hleft : a - d ≤ l := le_max_right _ _
        dsimp only [d] at hright hleft
        rw [mul_div_assoc] at hright hleft ⊢
        linarith only [hright, hleft]
      have hratio : (r - l) / σ ≤ 200 * R / z := by
        calc
          _ ≤ (200 * R / w) / σ := div_le_div_of_nonneg_right hlen hσ.le
          _ = _ := by
            dsimp only [σ]
            field_simp [hw.ne', hz.ne']
      have hRz : 1 ≤ R / z := (le_div_iff₀ hz).mpr (by simpa only [one_mul] using hzR)
      rw [mul_div_assoc] at hratio ⊢
      linarith only [hcardR, hm, hratio, hRz]
    · intro s hs
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
      have hleft : l ≤ node j :=
        le_min hlr (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hσ.le))
      have hright : node j ≤ r := min_le_left _ _
      exact ⟨(le_max_left _ _).trans hleft, hright.trans (min_le_left _ _)⟩
    · intro t ht
      have ht' := hS' ht
      obtain ⟨j, hj, htj, hjt⟩ :=
        vp_mesh_index l (r - l) σ t hσ ht'.1 (by linarith only [ht'.2])
      refine ⟨node j, Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩, ?_⟩
      have hleft : t ≤ node j := le_min ht'.2 htj
      have hright : node j ≤ t + σ := (min_le_right _ _).trans hjt
      change |node j - t| ≤ σ
      rw [abs_of_nonneg (sub_nonneg.mpr hleft)]
      linarith only [hright]
  · refine ⟨∅, ?_, by simp, ?_⟩
    · simpa only [Finset.card_empty, Nat.cast_zero] using
        (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 202) hR.le) hz.le)
    · intro t ht
      exact (hSn ⟨t, ht⟩).elim

/-- A visit on the time set yields a visit at a grid point with the modulus loss. -/
theorem arr_probe_mesh_cover {b T' w z K κ : ℝ} (hw : 0 < w) (hK : 0 ≤ K)
    (S : Set ℝ) (hS : S ⊆ Icc b T') (G : Finset ℝ) (hG : ∀ s ∈ G, s ∈ Icc b T')
    (hmesh : ∀ t ∈ S, ∃ s ∈ G, |s - t| ≤ z / w) (y : ℝ → Pos)
    (hmod : ∀ t ∈ Icc b T', ∀ s ∈ Icc b T', ‖y t - y s‖ ≤ K * w * |t - s|)
    (hvisit : ∃ t ∈ S, ‖y t‖ ≤ κ * z) :
    ∃ s ∈ G, ‖y s‖ ≤ (K + κ) * z := by
  obtain ⟨t, ht, hy⟩ := hvisit
  obtain ⟨s, hs, hst⟩ := hmesh t ht
  refine ⟨s, hs, ?_⟩
  have hd := (hmod s (hG s hs) t (hS ht)).trans
    (mul_le_mul_of_nonneg_left hst (mul_nonneg hK hw.le))
  have hsimp : K * w * (z / w) = K * z := by
    field_simp [hw.ne']
  rw [hsimp] at hd
  calc
    ‖y s‖ = ‖(y s - y t) + y t‖ := by rw [sub_add_cancel]
    _ ≤ ‖y s - y t‖ + ‖y t‖ := norm_add_le _ _
    _ ≤ (K + κ) * z := by linarith only [hd, hy]

end ChaosF.Proofs
