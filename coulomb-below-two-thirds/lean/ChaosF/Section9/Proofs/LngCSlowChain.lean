module

public import ChaosF.Section9.Proofs.LngCCapSplit
public import ChaosF.Section9.Proofs.LngCTargetList

/-! Combine the single-slab bounds for the slow tube family. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set

theorem lngC_slow_chain {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (P : Pm) (D : Block N) (hD : S9.Physical D T pad f) (hN : 2 ≤ N)
    (hpad : D.tf < pad) (H : Entries N) (m : ℕ) {z U t B : ℝ}
    (hz : 0 ≤ z) (hU : 0 < U) (ht : t ∈ Icc 0 D.tf) (hk : 0 ≤ D.k) (hε : 0 < D.ε)
    (hB : 0 ≤ B) (hp : 3 * B ≤ P.Lv N)
    (hslab : ∀ σ ∈ Icc 0 t, lngC_cap_Fam P D H z U m
      (B * (D.k * (charge N / D.ε)) / U) σ (min t (σ + lngC_slabLen N z U))) :
    lngC_Tubes P m D H t z U := by
  let a := lngC_slabLen N z U
  let n := ⌈t/a⌉₊
  let c := D.k * (charge N / D.ε)
  have hcharge : 0 ≤ charge N := by change 0 ≤ (N : ℝ)⁻¹; positivity
  have hc : 0 ≤ c := mul_nonneg hk (div_nonneg hcharge hε.le)
  have hb : 0 ≤ B * c / U := by positivity
  have ha : 0 < a := lngC_slabLen_pos hN z U
  have hcount : (n : ℝ) ≤ 3 * (sc z N * max 1 U) :=
    lngC_cap_count hN hz ha (α := 0) (β := t)
      (by rw [sub_zero, lngC_cap_span hN z U]; exact ht.2.trans hD.range.2)
      (by simpa only [sub_zero] using (Nat.ceil_lt_add_one (div_nonneg ht.1 ha.le)).le)
  have hlast : t ≤ (n : ℝ) * a := (div_le_iff₀ ha).mp (Nat.le_ceil (t/a))
  have hchain := lngC_cap_chain hD hN hpad ht.2 ha.le hb
    (show (0 : ℝ) ∈ Icc 0 t from ⟨le_rfl, ht.1⟩) hslab n
  rw [zero_add, min_eq_left hlast] at hchain
  have hsc : 0 ≤ sc z N := (lp_sc_pos (by exact_mod_cast hN) z).le
  have hmin : 0 < min 1 U := lt_min zero_lt_one hU
  apply lngC_cap_mono hchain
  calc
    (n : ℝ) * (B * c / U) ≤ (3 * (sc z N * max 1 U)) * (B * c / U) :=
      mul_le_mul_of_nonneg_right hcount hb
    _ = (3*B) * (c * sc z N / min 1 U) := by
      rcases le_total U 1 with h | h
      · rw [max_eq_left h, min_eq_right h]
        ring
      · rw [max_eq_right h, min_eq_left h, div_one]
        field_simp [hU.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right hp (by positivity)

end ChaosF.Proofs
