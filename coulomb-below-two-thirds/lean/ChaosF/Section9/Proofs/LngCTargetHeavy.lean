module

public import ChaosF.Section9.Proofs.LngCTargetPortion
public import ChaosF.Section9.Proofs.LngCTargetShell

/-! # A shell portion at the first attainment of a heavy impulse -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set

theorem lngC_target_heavy {N : ℕ} (hN : 2 ≤ N) {T pad Cf cf : ℝ}
    {f : ℝ → Phase → ℝ} {D : Block N} {P : Pm} (hr : Ready P D T pad Cf cf f)
    (hpad : D.tf < pad) (H : Entries N) {i : Fin N} (hi : i ∉ D.O)
    {C : ℝ} (hC : 0 < C) {t D' G : ℝ} (ht : t ∈ Icc 0 D.tf) (hd : 0 < D') (hG : 0 < G)
    {L : Finset ℝ} (hl : ∀ x, x ∈ L ↔ IsLvl N x)
    (hreg : ∀ u ∈ Icc 0 D.tf, u ≤ entry D H i →
      ‖(D.γ u i).2 - (D.bar u i).2‖ ≤ S9.guard D i ∧
      ‖(D.γ u i).1 - (D.bar u i).1‖ ≤ 3 * sc xT N * S9.guard D i ∧
      (¬ Sec D i → ∀ x ∈ Icc xe xD, u ≤ att D H (sc x N) i →
        ‖(D.γ u i).1 - (D.bar u i).1‖ ≤ C * sc (xT + x) N))
    (hh : IsHistory D H) (S : Finset ℝ)
    (hs : ∀ v ∈ Icc (sc xr N / 4) ((N : ℝ) ^ (5 : ℝ)), ∃ U ∈ S, U / 2 ≤ v ∧ v ≤ 2 * U)
    (hbox : ∀ i, ∀ u ∈ Icc 0 D.tf, ‖D.γ u i‖ ≤ (N : ℝ) ^ (3 : ℝ))
    (hguard : S9.guard D i ≤ sc xr N / 4) (hsize : 4 * (S.card : ℝ) * ((L.card : ℝ) + 1) ≤ G)
    (hc : crossP D H D.tf i ≤ D' / 4) (h : D' ≤ imp D H t i) :
    ∃ U ∈ S, let v := trg D H D' i; let A := D' / G
      (Sec D i ∧ lngC_Portion D H t (2*C+12) A U xf 0 i) ∨
        (¬ Sec D i ∧ (lngC_Portion D H t (2*C+12) A U xe 0 i ∨
          ∃ x, IsLvl N x ∧ x < xD ∧ att D H (sc x N) i < v ∧
            lngC_Portion D H t (2*C+12) A U x
              (att D H (sc x N) i + sc (xT+x-xD) N) i)) := by
  let v := trg D H D' i
  let A := D' / G
  have hA : 0 ≤ A := div_nonneg hd.le hG.le
  obtain ⟨hv, hvImp⟩ := lngC_target_trg hN hr.physical hh ht hd i h
  have hvt : v ∈ Icc 0 t := ⟨hv.1, hv.2.trans (min_le_left _ _)⟩
  have hve : v ≤ entry D H i := hv.2.trans (min_le_right _ _)
  have hvD : v ∈ Icc 0 D.tf := ⟨hvt.1, hvt.2.trans ht.2⟩
  have hbudget : (S.card : ℝ) * (((L.card : ℝ) + 1) * A) ≤ D' / 4 := by
    have hcA : G * A = D' := by dsimp only [A]; field_simp
    have hprod := mul_le_mul_of_nonneg_right hsize hA
    rw [hcA] at hprod
    nlinarith only [hprod]
  have hlarge :
      crossP D H D.tf i + (S.card : ℝ) * (((L.card : ℝ) + 1) * A) < imp D H v i := by
    change imp D H v i = D' at hvImp
    rw [hvImp]
    linarith only [hc, hbudget, hd]
  have hend : D.t₀ + D.tf < T + pad := by linarith [hr.physical.start.2]
  obtain ⟨U, hU, hlargeU⟩ := lngC_target_shell hN hr.physical hr.data.pad_pos hend hh i hvD hve
    S hs hbox (fun u hu => ((hreg u ⟨hu.1, hu.2.trans hvD.2⟩ (hu.2.trans hve)).1.trans hguard)) hlarge
  exact ⟨U, hU, lngC_target_portion hN hr hpad H hi hC ht hvt hve hA hl hreg hlargeU⟩

end ChaosF.Proofs
