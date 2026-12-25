module

public import ChaosF.Section9.Proofs.LngCTargetWindow
public import ChaosF.Section9.Proofs.LngCTargetAtt

/-! # Portions of the shell impulse for the final list (L10682–10705, L11035–53) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set

/-- A single sampled interval suffices for each qualifying label. -/
def lngC_Portion {N : ℕ} (D : Block N) (H : Entries N) (t C A U x s : ℝ) (i : Fin N) : Prop :=
  i ∉ D.O ∧ ∃ a ∈ Icc 0 t, ∃ b ∈ Icc a t, b ≤ entry D H i ∧ s ≤ a ∧
    A < shellB D H U a b i ∧
    ∀ u ∈ Icc a b, ‖(D.γ u i).1 - (D.bar u i).1‖ ≤ C * sc (xT + x) N

lemma lngC_target_att_nonneg {N : ℕ} {D : Block N} (H : Entries N)
    (i : Fin N) (ht : 0 ≤ D.tf) (x : ℝ) : 0 ≤ att D H (sc x N) i := by
  unfold att
  apply le_csInf ⟨D.tf+1, Or.inl rfl⟩
  rintro u (hu | hu)
  · rw [mem_singleton_iff.mp hu]
    linarith
  · exact hu.1.1

theorem lngC_target_portion {N : ℕ} (hN : 2 ≤ N) {T pad Cf cf : ℝ}
    {f : ℝ → Phase → ℝ} {D : Block N} {P : Pm} (hr : Ready P D T pad Cf cf f)
    (hpad : D.tf < pad) (H : Entries N) {i : Fin N} (hi : i ∉ D.O)
    {C : ℝ} (hC : 0 < C) {t v U A : ℝ} (ht : t ∈ Icc 0 D.tf) (hv : v ∈ Icc 0 t)
    (he : v ≤ entry D H i) (ha : 0 ≤ A) {L : Finset ℝ} (hl : ∀ x, x ∈ L ↔ IsLvl N x)
    (hreg : ∀ u ∈ Icc 0 D.tf, u ≤ entry D H i →
      ‖(D.γ u i).2 - (D.bar u i).2‖ ≤ S9.guard D i ∧
      ‖(D.γ u i).1 - (D.bar u i).1‖ ≤ 3 * sc xT N * S9.guard D i ∧
      (¬ Sec D i → ∀ x ∈ Icc xe xD, u ≤ att D H (sc x N) i →
        ‖(D.γ u i).1 - (D.bar u i).1‖ ≤ C * sc (xT + x) N))
    (h : ((L.card : ℝ)+1)*A < shellB D H U 0 v i) :
    (Sec D i ∧ lngC_Portion D H t (2*C+12) A U xf 0 i) ∨
      (¬ Sec D i ∧ (lngC_Portion D H t (2*C+12) A U xe 0 i ∨
        ∃ x, IsLvl N x ∧ x < xD ∧ att D H (sc x N) i < v ∧
          lngC_Portion D H t (2*C+12) A U x
            (att D H (sc x N) i + sc (xT+x-xD) N) i)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hvt : v ∈ Icc 0 D.tf := ⟨hv.1, hv.2.trans ht.2⟩
  by_cases hs : Sec D i
  · refine Or.inl ⟨hs, hi, 0, ⟨le_rfl, ht.1⟩, v, hv, he, le_rfl, ?_, ?_⟩
    · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) L.card) ha]
    intro u hu
    have hp := (hreg u ⟨hu.1, hu.2.trans hvt.2⟩ (hu.2.trans he)).2.1
    rw [S9.guard, ite_eq_left hs, mul_assoc] at hp
    have heq : sc (xT+xf) N = sc xT N * sc xf N := Real.rpow_add hn _ _
    rw [← heq] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hn.le _))
  refine Or.inr ⟨hs, ?_⟩
  simp only [S9.guard, ite_eq_right hs] at hreg
  have hm := lngC_target_time_mem H i hvt
  have htrack {x y : ℝ} (hx : IsLvl N x) (hy : y = x ∨ IsPrev N x y) :=
    fun u hu => lngC_target_window hN hr hpad (H := H) (i := i) hC
      (fun t ht hte => ⟨(hreg t ht hte).1, (hreg t ht hte).2.2 hs⟩)
      (fun t ht hte => (hreg t ht hte).2.1) hvt he hx hy (u := u) hu
  have hiU := lngC_shell_integrable D hr.physical hN hr.data.pad_pos
    (by linarith [hr.physical.start.2]) H U i hvt
  rcases lngC_target_partition H i hl hvt ha hiU h with hfirst | ⟨x,y,hx,hy,hsplit,hpart⟩
  · have hxe : IsLvl N xe := ⟨⟨le_rfl, by norm_num [xe,xD,eta]⟩, Or.inl rfl⟩
    exact Or.inl ⟨hi, 0, ⟨le_rfl, ht.1⟩, _, ⟨(hm xe).1, (hm xe).2.trans hv.2⟩,
      (hm xe).2.trans he, le_rfl, hfirst, htrack hxe (Or.inl rfl)⟩
  · have hstart := lngC_target_att_nonneg H i hr.physical.range.1 x
    have hsep : 0 < sc (xT+x-xD) N := Real.rpow_pos_of_pos hn _
    have hu := hsplit.trans_le (hm y).2
    refine Or.inr ⟨x, hx, hy.2.1.trans_le hy.1.1.2, by linarith, hi, _,
      ⟨add_nonneg hstart hsep.le, hu.le.trans hv.2⟩, _,
      ⟨hsplit.le, (hm y).2.trans hv.2⟩, (hm y).2.trans he, le_rfl, hpart, ?_⟩
    intro u hmem
    exact htrack hx (Or.inr hy) u ⟨(add_nonneg hstart hsep.le).trans hmem.1, hmem.2⟩

end ChaosF.Proofs
