module

public import ChaosF.Section9.Proofs.LngCPartNum
public import ChaosF.Section3.Proofs.RbFasterA

/-! A source in an exceptional set supplies the first visit of a two-visit test. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block VisitTest sc live)
open S9 Set Classical

theorem lngC_late_extra {N : ℕ} (hN : 2≤N) (P : Pm)
    (hκ : 0<P.κ ∧ P.κ≤1/1000000000) (hm : 2≤P.m) (D : Block N)
    (hbox : ∀ i, ‖D.γ 0 i‖ ≤ (N:ℝ)^2) (htwo : TwoVisit P D)
    (b : ℝ) (hb : b ∈ Icc xe xD) (A : Finset VisitTest)
    (hok : ∀ τ ∈ A, LOk P D τ ∧ τ.B/τ.U ≤ sc (-P.κ) N*sc (xT+b-xD) N)
    (W : Finset (Fin N)) (hc : 0<P.C) :
    ((live D.O fun i => ∃ l ∈ W, ∃ τ' ∈ A, ∃ u' u,
        sc (xT+b-xD) N ≤ |u-u'| ∧ Hits P D τ' u' i ∧ u ∈ Icc 0 (2*sc xT N) ∧
        ‖(D.bar u i).1 - (D.bar u l).1‖ ≤ P.Lv N * sc (xT+xD) N ∧
        ‖(D.bar u i).2 - (D.bar u l).2‖ ≤ P.Lv N).card : ℝ) ≤
      cap (N:=N) P (W.card + A.card)
        (16*(P.Lv N)^2*W.card*(N * sc xT N * sc (xT+xD) N ^ 2 *
          (∑ τ ∈ A, cost τ) / sc (xT+b-xD) N ^ 3)) := by
  let r := sc (xT+b-xD) N
  let B := P.Lv N * sc (xT+xD) N
  let T := sc xT N
  let τ (l : Fin N) : VisitTest := ⟨fun u => D.bar u l, 0, 2*T, B, 1⟩
  let L := W.image τ
  have hN₁ : 1 ≤ N := by omega
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN₁
  have hm' : (2:ℝ) ≤ P.m := by exact_mod_cast hm
  have hTp : 0 < T := dps_sc_pos hN _
  have hrp : 0 < r := dps_sc_pos hN _
  have hb' := hb.1
  have hBr : B ≤ sc (-P.κ) N * r := by
    change sc (P.κ/20) N * sc (xT+xD) N ≤ sc (-P.κ) N * sc (xT+b-xD) N
    rw [lngC_part_mul hN, lngC_part_mul hN]
    apply dps_sc_mono hN₁
    norm_num [xD, xe, eta] at hb' ⊢
    linarith [hκ.2]
  have hmesh : B ≤ T := by
    change sc (P.κ/20) N * sc (xT+xD) N ≤ sc xT N
    rw [lngC_part_mul hN]
    apply dps_sc_mono hN₁
    norm_num [xD, eta]
    linarith [hκ.2]
  have hfirst (l : Fin N) : LOk P D (τ l) := by
    refine ⟨⟨D.γ 0 l, (hbox l).trans (pow_le_pow_right₀ hNr hm), Or.inl rfl⟩, ?_, ?_, ?_⟩
    · exact ⟨le_rfl, by change 0+2*T ≤ 3*T; linarith⟩
    · change B / 1 ≤ 2*T
      rw [div_one]
      linarith
    · intro y hy
      change y ∈ ({B,1} : Set ℝ) at hy
      rcases mem_insert_iff.mp hy with rfl | hy
      · have he : B = sc (P.κ/20+(xT+xD)) N := lngC_part_mul hN _ _
        rw [he]
        refine ⟨dps_sc_mono hN₁ ?_, ?_⟩
        · norm_num [xT, xD, eta]
          linarith [hκ.1]
        · rw [← Real.rpow_natCast]
          exact dps_sc_mono hN₁ (by norm_num [xT, xD, eta]; linarith [hκ.2])
      · rw [mem_singleton_iff.mp hy]
        exact ⟨Real.rpow_le_one_of_one_le_of_nonpos hNr (by linarith),
          one_le_pow₀ hNr⟩
  have hδp : (N:ℝ)^(-(P.m:ℝ)) ≤ r := by
    apply dps_sc_mono hN₁
    norm_num [xT, xD, xe, eta] at hb' ⊢
    linarith
  have ht := (htwo L A r hδp (fun q hq => by
    rcases Finset.mem_union.mp hq with hq | hq
    · obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hq
      refine ⟨hfirst l, ?_⟩
      change B / 1 ≤ sc (-P.κ) N * r
      rwa [div_one]
    · exact hok q hq)).1
  have hsub (i : Fin N) (h : ∃ l ∈ W, ∃ τ' ∈ A, ∃ u' u,
      r ≤ |u-u'| ∧ Hits P D τ' u' i ∧ u ∈ Icc 0 (2*T) ∧
        ‖(D.bar u i).1 - (D.bar u l).1‖ ≤ B ∧ ‖(D.bar u i).2 - (D.bar u l).2‖ ≤ P.Lv N) :
      ∃ q ∈ L, ∃ q' ∈ A, ∃ u u', r ≤ |u-u'| ∧ Hits P D q u i ∧ Hits P D q' u' i := by
    obtain ⟨l, hl, q, hq, u', u, hsep, hhit, hu, hx, hv⟩ := h
    refine ⟨τ l, Finset.mem_image_of_mem _ hl, q, hq, u, u', hsep, ?_, hhit⟩
    change u ∈ Icc 0 (0+2*T) ∧ ‖(D.bar u l).1 - (D.bar u i).1‖ ≤ B ∧
      ‖(D.bar u l).2 - (D.bar u i).2‖ ≤ P.Lv N * 1
    rw [zero_add, mul_one, norm_sub_rev (D.bar u l).1, norm_sub_rev (D.bar u l).2]
    exact ⟨hu, hx, hv⟩
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (ht.trans ?_)
  · intro i hi
    simp only [live, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨hi.1, hsub i hi.2⟩
  · have hcard : (L.card:ℝ) ≤ W.card := Nat.cast_le.mpr Finset.card_image_le
    have hsum : (N:ℝ) * (∑ q ∈ L, ∑ q' ∈ A, q.meanSharp r q') ≤
        16 * (P.Lv N)^2 * W.card *
          (N * T * sc (xT+xD) N^2 * (∑ q' ∈ A, cost q') / r^3) := by
      have hp (q : VisitTest) (hq : q ∈ A) : 0 ≤ q.U ∧ 0 ≤ q.len := by
        have h := (hok q hq).1
        have hB := (dps_sc_pos hN (-(P.m:ℝ))).trans_le (h.poly q.B (by simp)).1
        have hU := (dps_sc_pos hN (-(P.m:ℝ))).trans_le (h.poly q.U (by simp)).1
        exact ⟨hU.le, (div_pos hB hU).le.trans h.mesh⟩
      let c := 16*T*B^2/r^3
      have hc₀ : 0 ≤ c := div_nonneg (by positivity) (pow_nonneg hrp.le _)
      have hterm (q : VisitTest) (hq : q ∈ L) (q' : VisitTest) (hq' : q' ∈ A) :
          q.meanSharp r q' ≤ c * cost q' := by
        obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hq
        refine (rf_meanSharp_le r hrp (τ l) q' (by exact mul_nonneg (by norm_num) hTp.le)
          (hp q' hq').2 zero_le_one (hp q' hq').1).trans_eq ?_
        dsimp [τ, c, cost]
        ring
      have hcs : 0 ≤ c * ∑ q' ∈ A, cost q' := mul_nonneg hc₀
        (Finset.sum_nonneg fun q' hq' => mul_nonneg (mul_nonneg (hp q' hq').2 (hp q' hq').1) (sq_nonneg _))
      calc
        _ ≤ (N:ℝ) * ∑ _q ∈ L, c * ∑ q' ∈ A, cost q' := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q hq => ?_) (Nat.cast_nonneg _)
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun q' hq' => hterm q hq q' hq'
        _ = (N:ℝ) * (L.card * (c * ∑ q' ∈ A, cost q')) := by simp
        _ ≤ (N:ℝ) * (W.card * (c * ∑ q' ∈ A, cost q')) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hcs) (Nat.cast_nonneg _)
        _ = _ := by dsimp only [c, B]; ring
    unfold cap
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hcard le_rfl) le_rfl)
      (mul_le_mul_of_nonneg_left hsum (dps_sc_pos hN _).le)) hc.le

end ChaosF.Proofs
