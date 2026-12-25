module

public import ChaosF.Section3.Proofs.RegSystemVirial
public import ChaosF.Section9.Proofs.LngBStrong
public import ChaosF.Section9.Proofs.LngBOrdinary
public import ChaosF.Section9.Proofs.LngBAttain
public import ChaosF.Section9.Proofs.LongParams

/-! # Part F, Section 9: assembling the tracking bounds for regular labels (L10020–10082) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set

theorem lngB_regular
    (hstrong : ∀ P : Pm, 0 < P.C → ∀ Cf : ℝ, 0 < Cf →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ {T pad cf : ℝ} {f : ℝ → Phase → ℝ}
        (D : Block N), Ready P D T pad Cf cf f → D.tf < pad → ∀ H, IsHistory D H →
        ∀ u ∈ Icc 0 D.tf, ∀ j, u ≤ entry D H j → ‖(D.γ u j).2 - (D.bar u j).2‖ ≤ sc xf N)
    (ζ : ℝ → ℝ) (_hζ : Cutoff ζ) (T pad Cf cf : ℝ) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ → Ready P D T pad Cf cf f →
      ∀ H : Entries N, IsHistory D H → ∀ u ∈ Icc 0 D.tf, ∀ j, u ≤ entry D H j → let e := (D.γ u j).2 - (D.bar u j).2; let ξ := (D.γ u j).1 - (D.bar u j).1
        ‖e‖ ≤ guard D j ∧ ‖ξ‖ ≤ 3 * sc xT N * guard D j ∧ (Sec D j → ¬ Strong D j → ‖e‖ ≤ sc xDm N ∧ ‖ξ‖ ≤ 3 * sc (xT + xDm) N) ∧
        (¬ Sec D j → ∀ x ∈ Icc xe xD, u ≤ att D H (sc x N) j → ‖e‖ ≤ C * sc x N ∧ ‖ξ‖ ≤ C * sc (xT + x) N) := by
  classical
  refine ⟨0, 1, by norm_num, fun P hP => ⟨4, by norm_num, ?_⟩⟩
  by_cases hpos : 0 < pad ∧ 0 < Cf
  · obtain ⟨Np, hp⟩ := lp_absorb (3 / pad) (-xT) (by norm_num [xT, eta])
    obtain ⟨Ns, hs⟩ := hstrong P hP.pos.1 Cf hpos.2
    obtain ⟨No, ho⟩ := lngB_ordinary P hP.pos.1 Cf hpos.2
    obtain ⟨Na, hatt⟩ := lngB_attain P hP.pos.1 Cf hpos.2
    refine ⟨Np + Ns + No + Na, ?_⟩
    intro f N hN₀ hN D _ hR H hH u hu j he
    have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have ht : 0 < sc xT N := Real.rpow_pos_of_pos hn _
    have hrel : sc (-xT) N * sc xT N = 1 := by
      unfold sc
      rw [← Real.rpow_add hn, neg_add_cancel, Real.rpow_zero]
    have hmul := mul_le_mul_of_nonneg_right (hp N (by omega)) ht.le
    change 3 / pad * sc xT N ≤ sc (-xT) N * sc xT N at hmul
    rw [hrel, div_mul_eq_mul_div, div_le_iff₀ hpos.1, one_mul] at hmul
    have htf : D.tf < pad := hR.physical.range.2.trans_lt (by linarith)
    have hsize : u ≤ 3 * sc xT N := hu.2.trans
      (hR.physical.range.2.trans (by linarith))
    have hguard (v : ℝ) (hv : v ∈ Icc 0 D.tf) (hvE : v ≤ entry D H j) :
        ‖(D.γ v j).2 - (D.bar v j).2‖ ≤ guard D j := by
      by_cases hj : Sec D j
      · simpa only [S9.guard, ite_eq_left hj] using hs N (by omega) hN D hR htf H hH v hv j hvE
      · simpa only [S9.guard, ite_eq_right hj] using (ho N (by omega) hN D hR htf H hH v hv j hvE).1 hj
    have hpre (v : ℝ) (hv : v ∈ Icc 0 u) : v ∈ Icc 0 D.tf := ⟨hv.1, hv.2.trans hu.2⟩
    have hv := hguard u hu he
    refine ⟨hv, ?_, ?_, ?_⟩
    · have hb := lngB_pos_le D hR.physical htf hu j
        (fun v hv => hguard v (hpre v hv) (hv.2.trans he))
      exact hb.trans (mul_le_mul_of_nonneg_right hsize ((norm_nonneg _).trans hv))
    · intro hsec hmild
      have hm (v : ℝ) (hv : v ∈ Icc 0 u) : ‖(D.γ v j).2 - (D.bar v j).2‖ ≤ sc xDm N :=
        (ho N (by omega) hN D hR htf H hH v (hpre v hv) j (hv.2.trans he)).2 hsec hmild
      refine ⟨hm u ⟨hu.1, le_rfl⟩, (lngB_pos_le D hR.physical htf hu j hm).trans ?_⟩
      calc
        _ ≤ (3 * sc xT N) * sc xDm N :=
          mul_le_mul_of_nonneg_right hsize (Real.rpow_nonneg hn.le _)
        _ = _ := by rw [mul_assoc]; unfold sc; rw [← Real.rpow_add hn]
    · intro _ x hx hax
      exact hatt N (by omega) hN hR.data D hR.physical htf hR.force H hH u hu j he x hx hax
  · refine ⟨0, ?_⟩
    intro f N _ _ D _ hR
    exact False.elim (hpos ⟨hR.data.pad_pos, hR.data.C_pos⟩)

#print axioms lngB_regular

end ChaosF.Proofs
