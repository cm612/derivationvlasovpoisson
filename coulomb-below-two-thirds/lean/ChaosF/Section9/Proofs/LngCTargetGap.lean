module

public import ChaosF.Section9.LongDefs

/-! # Consecutive levels for the target partition -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc)
open S9 Set Classical

private lemma lngC_target_half {N : ℕ} (hN : 2 ≤ N) {x y : ℝ}
    (hx : IsLvl N x) (hy : IsLvl N y) (hxy : x < y) (hgap : 2 * sc x N < sc y N) :
    ∃ z, IsLvl N z ∧ x < z ∧ z < y := by
  have hn₁ : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hn := zero_lt_one.trans hn₁
  have hlog := Real.log_pos hn₁
  have hlog₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let d := Real.log 2 / Real.log N
  let z := y - d
  have hd : 0 < d := div_pos hlog₂ hlog
  have hd₂ : (N : ℝ) ^ d = 2 := by
    rw [Real.rpow_def_of_pos hn]
    have he : Real.log N * d = Real.log 2 := by
      dsimp only [d]
      field_simp [hlog.ne']
    rw [he, Real.exp_log (by norm_num)]
  have hval : sc z N = sc y N / 2 := by
    change (N : ℝ) ^ (y - d) = (N : ℝ) ^ y / 2
    rw [Real.rpow_sub hn, hd₂]
  have hxz : x < z := by
    by_contra! hle
    have h := Real.rpow_le_rpow_of_exponent_le hn₁.le hle
    change sc z N ≤ sc x N at h
    rw [hval] at h
    linarith
  have hzy : z < y := sub_lt_self _ hd
  have hyne : y ≠ xe := fun he => (not_lt_of_ge hx.1.1) (he ▸ hxy)
  have hdy : ∃ l : ℕ, sc (xD - y) N = 2 ^ l := by
    rcases hy.2.resolve_left hyne with rfl | hp
    · refine ⟨0, ?_⟩
      simp only [sub_self, sc, Real.rpow_zero, pow_zero]
    · exact hp
  obtain ⟨l, hl⟩ := hdy
  refine ⟨z, ⟨⟨hx.1.1.trans hxz.le, hzy.le.trans hy.1.2⟩, Or.inr (Or.inr ⟨l + 1, ?_⟩)⟩, hxz, hzy⟩
  have he : xD - z = xD - y + d := by dsimp only [z]; ring
  rw [he, sc, Real.rpow_add hn, hd₂, ← sc, hl, pow_succ]

theorem lngC_target_gap {N : ℕ} (hN : 2 ≤ N) {x y : ℝ} (hx : IsLvl N x) (hy : IsPrev N x y) :
    sc y N ≤ 2 * sc x N := by
  by_contra! hgap
  obtain ⟨z, hz, hxz, hzy⟩ := lngC_target_half hN hx hy.1 hy.2.1 hgap
  exact (not_le_of_gt hzy) (hy.2.2 z hz hxz)

theorem lngC_target_prev {N : ℕ} {S : Finset ℝ} (hs : ∀ x, x ∈ S ↔ IsLvl N x)
    {x : ℝ} (_hx : IsLvl N x) (hlt : x < xD) : ∃ y, IsPrev N x y := by
  let A := S.filter (fun y => x < y)
  have hxD : IsLvl N xD := ⟨⟨by norm_num [xe, xD, eta], le_rfl⟩, Or.inr (Or.inl rfl)⟩
  have hA : A.Nonempty := ⟨xD, Finset.mem_filter.mpr ⟨(hs _).mpr hxD, hlt⟩⟩
  let y := A.min' hA
  obtain ⟨hy, hxy⟩ := Finset.mem_filter.mp (Finset.min'_mem A hA)
  refine ⟨y, (hs y).mp hy, hxy, ?_⟩
  intro z hz hxz
  exact Finset.min'_le A z (Finset.mem_filter.mpr ⟨(hs z).mpr hz, hxz⟩)

end ChaosF.Proofs
