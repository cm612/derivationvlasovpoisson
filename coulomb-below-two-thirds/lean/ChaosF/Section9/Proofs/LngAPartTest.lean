module

public import ChaosF.Section9.Proofs.LngCPartTube

/-! # Long-block visit tests from partner encounters -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc ref VisitTest)
open S9 Set

private lemma lngA_part_test_scales {N : ℕ} (hN : 2 ≤ N) (P : Pm)
    (hm : 4 ≤ P.m) (hκ : P.κ ≤ lngC_part_δ) {a b M v ρ x ξ z : ℝ}
    (hr : lngC_PartRow a b M v ρ) (hx : x ∈ Icc 0 v)
    (hs : lngC_PartSlab a b M x ρ ξ z) :
    let l := sc (xT-ξ) N
    let B := sc (xT-a+4*lngC_part_δ) N
    let U := sc (-x+4*lngC_part_δ) N
    l ≤ sc xT N ∧ B/U ≤ l ∧ B/U ≤ (N:ℝ)^(-P.κ) * sc (xT-z) N ∧
      ∀ y ∈ ({B,U} : Set ℝ), (N:ℝ)^(-(P.m:ℝ)) ≤ y ∧ y ≤ (N:ℝ)^P.m := by
  have hNm : (1 : ℕ) ≤ N := by omega
  have hη : 0 < eta := by norm_num [eta]
  have hκ' : P.κ ≤ eta := hκ.trans (by norm_num [lngC_part_δ, eta])
  obtain ⟨hξ, _, _, hmesh, _, _, _, hsep, _⟩ := hs
  have hM : (4 : ℝ) ≤ P.m := by exact_mod_cast hm
  have ha₀ := hr.range.1
  have ha₁ := hr.range.2.1
  have hx₁ : x ≤ -xr := hx.2.trans hr.speed.2.1
  dsimp only
  have hBU : sc (xT-a+4*lngC_part_δ) N / sc (-x+4*lngC_part_δ) N = sc (xT-a+x) N := by
    rw [lngC_part_div hN]
    congr 1
    ring
  rw [hBU]
  refine ⟨dps_sc_mono hNm (by linarith), dps_sc_mono hNm ?_, ?_, ?_⟩
  · linarith [hr.power.2, le_max_right (b-a) 0]
  · change sc (xT-a+x) N ≤ sc (-P.κ) N * sc (xT-z) N
    rw [lngC_part_mul hN]
    exact dps_sc_mono hNm (by linarith [hsep.trans (min_le_left a b)])
  · intro y hy
    rw [mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · change sc (-(P.m:ℝ)) N ≤ sc (xT-a+4*lngC_part_δ) N ∧
         sc (xT-a+4*lngC_part_δ) N ≤ (N:ℝ)^P.m
      rw [← Real.rpow_natCast]
      refine ⟨dps_sc_mono hNm ?_, dps_sc_mono hNm ?_⟩ <;>
        norm_num [xT, xf, lngC_part_δ, eta] at ha₀ ha₁ ⊢ <;> linarith
    · change sc (-(P.m:ℝ)) N ≤ sc (-x+4*lngC_part_δ) N ∧
         sc (-x+4*lngC_part_δ) N ≤ (N:ℝ)^P.m
      rw [← Real.rpow_natCast]
      refine ⟨dps_sc_mono hNm ?_, dps_sc_mono hNm ?_⟩ <;>
        norm_num [xr, lngC_part_δ, eta] at hx₁ ⊢ <;> linarith [hx.1]

theorem lngA_part_test {N : ℕ} (hN : 2≤N) (h8 : 8≤sc lngC_part_δ N)
    (P : Pm) (hm : 4≤P.m) (hκ : 0<P.κ ∧ P.κ ≤ lngC_part_δ)
    (D : Block N) (hf : lngC_PartFlow D) {a b M v ρ x ξ z : ℝ}
    (hr : lngC_PartRow a b M v ρ) (hx : x ∈ Icc 0 v) (hs : lngC_PartSlab a b M x ρ ξ z)
    (htf : D.tf ≤ 2*sc xT N) (j : Fin N) (s : ℝ) (hs0 : s ∈ Icc 0 D.tf)
    (hj : lngC_PartTrack D j s b) :
    let δ := sc (xT-z) N
    let l := sc (xT-ξ) N
    let B := sc (xT-a+4*lngC_part_δ) N
    let U := sc (-x+4*lngC_part_δ) N
    ∃ τ : VisitTest, (τ.start = s ∧ τ.len = l ∧ τ.B = B ∧ τ.U = U ∧ LOk P D τ ∧
      B/U ≤ (N:ℝ)^(-P.κ)*δ) ∧
      ∀ i u, u ∈ Icc s (s+l) → lngC_PartTouch D a b x i j u → Hits P D τ u i := by
  intro δ l B U
  have hη : 0 < eta := by norm_num [eta]
  have hb : lngC_part_δ ≤ b := by
    have hb₀ := hr.range.2.2.1
    norm_num [xD, lngC_part_δ, eta] at hb₀ ⊢
    linarith
  obtain ⟨Z, hZ, hpath⟩ := hf.mark j s b hs0 hb hj 0 ⟨le_rfl, hs0.1⟩
  have hpath' (u : ℝ) (hu : u ∈ Icc s D.tf) :
      ref D.φ D.t₀ u Z = D.φ (D.t₀+u) (D.t₀+s) (D.γ s j) := by
    simpa only [add_zero, sub_zero] using hpath u hu
  obtain ⟨hl, hmesh, hgap, hpoly⟩ := lngA_part_test_scales hN P hm hκ.2 hr hx hs
  let τ : VisitTest := ⟨fun u => ref D.φ D.t₀ u Z, s, l, B, U⟩
  refine ⟨τ, ⟨rfl, rfl, rfl, rfl, ?_, hgap⟩, ?_⟩
  · have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    refine ⟨⟨Z, hZ.trans (pow_le_pow_right₀ hn hm), Or.inl rfl⟩, ⟨hs0.1, ?_⟩, hmesh, hpoly⟩
    change s + l ≤ 3 * sc xT N
    have hsum := add_le_add (hs0.2.trans htf) hl
    linarith only [hsum]
  · intro i u hu htouch
    have hu0 : u ∈ Icc 0 D.tf := htouch.1
    have hxa : x ≤ a := by
      have ha := hr.range.1
      have hv := hx.2.trans hr.speed.2.1
      norm_num [xf, xr, eta] at ha hv
      linarith
    have hxb : x ≤ b := by
      have hb₀ := hr.range.2.2.1
      have hv := hx.2.trans hr.speed.2.1
      norm_num [xD, xr, eta] at hb₀ hv
      linarith
    obtain ⟨_, hξ, _, _, hcore, _⟩ := hs
    have hw : a ≤ b+ξ := by linarith only [hη, hξ, le_max_left (a-b) 0]
    have hcore' : xb ≤ xT-a := by linarith only [hw, hcore, hη]
    have hslab : u-s ≤ 2 * sc (xT-ξ) N := by
      have hp := dps_sc_pos hN (xT-ξ)
      have hu₂ : u ≤ s + sc (xT-ξ) N := hu.2
      linarith only [hu₂, hp]
    obtain ⟨hpx, hpv⟩ := lngC_part_tube hN h8 hf (s := 0) (t := s) (r := 0) (q := ξ) (w := a)
      htouch ⟨le_rfl, hu0.1⟩ ⟨hs0.1, hu.1⟩
      (by simpa only [sub_zero] using hu0.2.trans htf) hslab
      (by simp) hw hcore' hxa hxb
    refine ⟨hu, ?_, ?_⟩
    · change ‖(ref D.φ D.t₀ u Z).1 - (ref D.φ D.t₀ u (D.γ 0 i)).1‖ ≤ B
      rw [hpath' u ⟨hu.1, hu0.2⟩, norm_sub_rev]
      simpa only [ref, add_zero] using hpx
    · change ‖(ref D.φ D.t₀ u Z).2 - (ref D.φ D.t₀ u (D.γ 0 i)).2‖ ≤ P.Lv N * U
      rw [hpath' u ⟨hu.1, hu0.2⟩, norm_sub_rev]
      exact (by simpa only [ref, add_zero] using hpv : _ ≤ U).trans
        (le_mul_of_one_le_left (dps_sc_pos hN _).le (lngC_part_one hN (by linarith [hκ.1]) : 1 ≤ P.Lv N))

end ChaosF.Proofs
