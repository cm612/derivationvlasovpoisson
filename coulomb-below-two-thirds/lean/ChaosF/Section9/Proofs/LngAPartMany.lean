module

public import ChaosF.Section9.Proofs.LngAPartSplit
public import ChaosF.Section9.Proofs.LngAPartWindow

/-! # Retaining many partners at times separated from a prescribed time -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc)
open S9 Set Classical

theorem lngA_part_many {N : ℕ} {P : Pm} {D : Block N} (H : lngC_PartBase P D)
    {a b M v ρ x ξ z : ℝ} (hr : lngC_PartRow a b M v ρ) (hx : x ∈ Icc 0 v)
    (hs : lngC_PartSlab a b M x ρ ξ z) (i : Fin N)
    (hi : sc (M-x-100*lngC_part_δ) N ≤ ((lngC_part_set D a b x i).card:ℝ))
    (Er : ℕ → Finset (Fin N)) (t : ℕ → Fin N → ℝ) :
    let l := sc (xT-ξ) N
    let L := Finset.range (lngC_slabCount D.tf l)
    let E := fun p : ℕ => lngC_part_hits D a b x i (p*l) l
    let X := fun p : ℕ => (Er p).filter (fun j => lngC_PartTrack D j (p*l) b)
    (∀ p ∈ L, TubeCounts P D.φ (D.t₀+p*l) (D.γ (p*l)) (Er p) (fun _=>True) 1) →
    (∀ p ∈ L, ∀ j ∈ E p, t p j ∈ Icc (p*l) (p*l+l) ∧ lngC_PartTouch D a b x i j (t p j)) →
    ∀ u : ℝ, sc (M-x-110*lngC_part_δ) N ≤
      ((∑ p ∈ L, ((E p ∩ X p).filter fun j => sc (xT-z) N ≤ |u-t p j|).card : ℕ):ℝ) := by
  classical
  intro l L E X hTube htime
  let R := sc (M-x-110*lngC_part_δ) N
  let d := sc (xT-z) N
  have hN := H.n
  have hN₁ : 1 ≤ N := by omega
  have hl : 0 < l := dps_sc_pos hN _
  have hd : 0 < d := dps_sc_pos hN _
  have hξ : 0 ≤ ξ := (by norm_num [eta] : 0 ≤ eta).trans hs.1
  have hlT : l ≤ sc xT N := dps_sc_mono hN₁ (by linarith)
  have hset : lngC_part_set D a b x i ⊆ L.biUnion E := by
    intro j hj
    obtain ⟨hjO, u, hu⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨p, hp, hpu⟩ := lngC_part_slab hl hu.1
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjO, u, hpu, hu⟩⟩
  have hremain : R + R + R ≤ ((L.biUnion E).card : ℝ) := by
    have hgain : 8 * R ≤ sc (M-x-100*lngC_part_δ) N :=
      lngC_part_absorb hN H.eight (by linarith [lngC_part_δ_pos])
    have hR : 0 ≤ R := (dps_sc_pos hN _).le
    exact (show R+R+R ≤ 8*R by linarith).trans
      (hgain.trans (hi.trans (by exact_mod_cast Finset.card_le_card hset)))
  cases' (lngC_slab_bounds hl hlT H.range.1 H.range.2) with _ hcount
  have hL : (L.card : ℝ) ≤ 3 * sc ξ N := by
    change ((Finset.range (lngC_slabCount D.tf l)).card : ℝ) ≤ _
    rw [Finset.card_range]
    refine hcount.trans_eq ?_
    change 3 * sc xT N / sc (xT-ξ) N = _
    rw [mul_div_assoc, lngC_part_div hN, show xT - (xT-ξ) = ξ by ring]
  have hoff (p : ℕ) (hp : p ∈ L) : ((E p \ X p).card : ℝ) ≤ sc (M-ξ-x-500*lngC_part_δ) N := by
    have hsub : E p \ X p ⊆ E p \ Er p := by
      intro j hj
      obtain ⟨hjE, hjX⟩ := Finset.mem_sdiff.mp hj
      refine Finset.mem_sdiff.mpr ⟨hjE, fun hjEr => hjX ?_⟩
      have h := htime p hp j hjE
      have hTr := lngC_part_track_mono h.2.2.2.1 h.1.1
      exact Finset.mem_filter.mpr ⟨hjEr, hTr⟩
    exact (by exact_mod_cast Finset.card_le_card hsub : ((E p \ X p).card : ℝ) ≤ ((E p \ Er p).card : ℝ)).trans
      (lngA_part_off H hr hx hs (p*l) (mul_nonneg (Nat.cast_nonneg _) hl.le) (Er p) (hTube p hp) i)
  have hout : (∑ p ∈ L, ((E p \ X p).card : ℝ)) ≤ R := by
    let C := sc (M-ξ-x-500*lngC_part_δ) N
    have hC : 0 ≤ C := (dps_sc_pos hN _).le
    calc
      _ ≤ ∑ _p ∈ L, C := Finset.sum_le_sum hoff
      _ = (L.card:ℝ) * C := by simp
      _ ≤ (3 * sc ξ N) * C := mul_le_mul_of_nonneg_right hL hC
      _ = 3 * sc (M-x-500*lngC_part_δ) N := by
        change (3 * sc ξ N) * sc (M-ξ-x-500*lngC_part_δ) N = _
        rw [mul_assoc, lngC_part_mul hN, show ξ+(M-ξ-x-500*lngC_part_δ) = M-x-500*lngC_part_δ by ring]
      _ ≤ R := lngC_part_absorb hN ((by norm_num : (3:ℝ) ≤ 8).trans H.eight)
        (by linarith [lngC_part_δ_pos])
  have hwin (u : ℝ) : ((L.biUnion (fun p => (E p).filter (fun j => |u-t p j| < d))).card : ℝ) ≤ R := by
    let s := max 0 (u-d)
    have hs₀ : 0 ≤ s := le_max_left _ _
    have hsub : L.biUnion (fun p => (E p).filter (fun j => |u-t p j| < d)) ⊆
        lngC_part_hits D a b x i s (2*d) := by
      intro j hj
      obtain ⟨p, hp, hpj⟩ := Finset.mem_biUnion.mp hj
      obtain ⟨hjE, hjd⟩ := Finset.mem_filter.mp hpj
      have hjO : j ∉ D.O := (Finset.mem_filter.mp hjE).2.1
      have htouch := (htime p hp j hjE).2
      have hhalf := abs_lt.mp hjd
      have hsu : t p j ∈ Icc s (s+2*d) :=
        ⟨max_le htouch.1.1 (by linarith only [hhalf.2]),
          by linarith only [hhalf.1, le_max_right (0:ℝ) (u-d)]⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjO, t p j, hsu, htouch⟩
    calc
      _ ≤ ((lngC_part_hits D a b x i s (2*d)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      _ ≤ sc (M-x-500*lngC_part_δ) N := lngA_part_window H hr hx hs i s hs₀
      _ ≤ R := dps_sc_mono hN₁ (by linarith [lngC_part_δ_pos])
  exact lngA_part_split L E X t d R R R hremain hout hwin

end ChaosF.Proofs
