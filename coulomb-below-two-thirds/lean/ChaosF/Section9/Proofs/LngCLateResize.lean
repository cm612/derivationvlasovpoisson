module

public import ChaosF.Section9.Proofs.LngCPartNum
public import ChaosF.Section9.Proofs.LngCTargetBins

/-! Resize tests to use a common separation within a bin of levels. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block VisitTest sc)
open S9 Set

theorem lngC_late_resize {N : ℕ} (hN : 2≤N) (P : Pm)
    (hκ : 0<P.κ ∧ P.κ≤1/1000000000) (hm : 2≤P.m) (D : Block N) (x b : ℝ)
    (hx : x ∈ Icc xe xD) (hb : b ∈ Icc xe xD) (hbx : b≤x) (hxb : x≤b+P.κ)
    (τ : VisitTest) (ht : LOk P D τ) (hw : τ.B ≤ P.Lv N * sc (xT+x) N)
    (hs : τ.B/τ.U ≤ sc (-P.κ) N * sc (xT+x-xD) N) :
    ∃ σ : VisitTest, LOk P D σ ∧ σ.B/σ.U ≤ sc (-P.κ) N*sc (xT+b-xD) N ∧
      cost σ ≤ sc P.κ N * cost τ ∧ ∀ u i, Hits P D τ u i → Hits P D σ u i := by
  let A := (N : ℝ)^P.m
  let s := sc P.κ N
  let U := min A (s * τ.U)
  let σ : VisitTest := {τ with U := U}
  have hN₁ : 1 ≤ N := by omega
  have hUτ := ht.poly τ.U (by simp)
  have hB := ht.poly τ.B (by simp)
  have huτ : 0 < τ.U := (dps_sc_pos hN _).trans_le hUτ.1
  have hbτ : 0 ≤ τ.B := (dps_sc_pos hN _).le.trans hB.1
  have hs₁ : 1 ≤ s := lngC_part_one hN hκ.1.le
  have hs₀ : 0 < s := zero_lt_one.trans_le hs₁
  have hU : τ.U ≤ U := le_min hUτ.2 (le_mul_of_one_le_left huτ.le hs₁)
  have hu : 0 < U := huτ.trans_le hU
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ht.slab, ?_, ?_⟩
    · obtain ⟨c, hc, hp | ⟨hp, hq⟩⟩ := ht.path
      · exact ⟨c, hc, Or.inl hp⟩
      · exact ⟨c, hc, Or.inr ⟨hp, hq.trans (pow_le_pow_left₀ huτ.le hU 2)⟩⟩
    · exact (div_le_div_of_nonneg_left hbτ huτ hU).trans ht.mesh
    · intro y hy
      change y ∈ ({τ.B,U} : Set ℝ) at hy
      rcases mem_insert_iff.mp hy with rfl | hy
      · exact hB
      · have hy' := mem_singleton_iff.mp hy
        rw [hy']
        exact ⟨hUτ.1.trans hU, min_le_left _ _⟩
  · change τ.B / U ≤ _
    by_cases hc : A ≤ s * τ.U
    · rw [show U = A from min_eq_left hc]
      have hm' : (2:ℝ) ≤ P.m := by exact_mod_cast hm
      have hs' : τ.B / A ≤ sc (P.κ/20+xT+x-P.m) N := by
        calc
          _ ≤ (sc (P.κ/20) N * sc (xT+x) N) / A :=
            div_le_div_of_nonneg_right hw (huτ.le.trans hUτ.2)
          _ = _ := by
            have hA : A = sc (P.m : ℝ) N := (Real.rpow_natCast _ _).symm
            rw [hA, lngC_part_mul hN, lngC_part_div hN]
            apply congrArg (fun y => sc y N)
            ring
      rw [lngC_part_mul hN]
      refine hs'.trans (dps_sc_mono hN₁ ?_)
      have hx' := hx.2
      have hb' := hb.1
      norm_num [xe, xD, eta] at hx' hb' ⊢
      linarith [hκ.2]
    · rw [show U = s * τ.U from min_eq_right (le_of_not_ge hc)]
      rw [mul_comm s τ.U, ← div_div]
      have hsep := (lngC_target_bin_sep hN (P := P) hbx hxb).2
      refine (div_le_div_of_nonneg_right hs hs₀.le).trans ?_
      rw [show (sc (-P.κ) N * sc (xT+x-xD) N) / s =
          sc (-2*P.κ) N * sc (xT+x-xD) N by
        rw [mul_comm, mul_div_assoc]
        change sc (xT+x-xD) N * (sc (-P.κ) N / sc P.κ N) = _
        rw [lngC_part_div hN, mul_comm]
        congr 2
        ring]
      exact hsep
  · change τ.len * U * τ.B ^ 2 ≤ s * (τ.len * τ.U * τ.B ^ 2)
    have hlen : 0 ≤ τ.len := (div_nonneg hbτ huτ.le).trans ht.mesh
    calc
      _ ≤ τ.len * (s * τ.U) * τ.B ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hlen) (sq_nonneg _)
      _ = _ := by ring
  · intro u i h
    exact ⟨h.1, h.2.1, h.2.2.trans (mul_le_mul_of_nonneg_left hU (dps_sc_pos hN (P.κ/20)).le)⟩

end ChaosF.Proofs
