module

public import ChaosF.Section9.Proofs.LngBOccGlobal
public import ChaosF.Section9.Proofs.LngBOccWindow
public import ChaosF.Section9.Proofs.LngBOccVel

/-! # Part F, Section 9: occupation along a long prefix (L10086–10155) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9
open MeasureTheory Set Classical

theorem lngB_occupation (hreg : ∀ (ζ : ℝ → ℝ), Cutoff ζ → ∀ T pad Cf cf : ℝ,
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ → Ready P D T pad Cf cf f →
      ∀ H : Entries N, IsHistory D H → ∀ u ∈ Icc 0 D.tf, ∀ j, u ≤ entry D H j → let e := (D.γ u j).2 - (D.bar u j).2; let ξ := (D.γ u j).1 - (D.bar u j).1
        ‖e‖ ≤ guard D j ∧ ‖ξ‖ ≤ 3 * sc xT N * guard D j ∧ (Sec D j → ¬ Strong D j → ‖e‖ ≤ sc xDm N ∧ ‖ξ‖ ≤ 3 * sc (xT + xDm) N) ∧
        (¬ Sec D j → ∀ x ∈ Icc xe xD, u ≤ att D H (sc x N) j → ‖e‖ ≤ C * sc x N ∧ ‖ξ‖ ≤ C * sc (xT + x) N))
    (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ → Ready P D T pad Cf cf f →
      ∀ H : Entries N, IsHistory D H → ∀ n t, Current D H n t → ((before D H n).card : ℝ) ≤ D.k → ∀ i ∈ before D H n, ∀ t₁ ∈ Icc 0 t, ∀ t₂ ∈ Icc t₁ t,
        ∫ u in t₁..t₂, ∑ j ∈ Finset.univ.filter (fun j => j ∉ before D H n), ((1 + D.r u i j / D.ε) ^ 2)⁻¹ ≤
          C * ((t₂ - t₁) + logScale N ^ m * (D.ε / sc xr N + N * sc (3 * (xT + xD)) N * D.ε / sc xo N)) := by
  obtain ⟨m₁, κ₀, hκ, hreg'⟩ := hreg ζ hζ T pad Cf cf
  refine ⟨m₁, κ₀, hκ, ?_⟩
  intro P hP
  by_cases hpos : 0 < pad ∧ 0 < Cf
  · obtain ⟨Np, hp⟩ := lp_absorb (3 / pad) (-xT) (by norm_num [xT, eta])
    obtain ⟨Cr, hCr, Nr, hregP⟩ := hreg' P hP
    obtain ⟨C, hC, m, Ng, hg⟩ := lngB_occ_global P hP.pos.1 hP.pos.2.1
    obtain ⟨Nw, hw⟩ := lngB_occ_window P hP.pos.1 hP.pos.2.1
    obtain ⟨Nv, hv⟩ := lngB_occ_vel P Cf hpos.2
    refine ⟨C, hC, m, Np + Nr + Ng + Nw + Nv, ?_⟩
    intro f N hlarge hN D hζD hR H hH n t ht hcard i _ t₁ ht₁ t₂ ht₂
    let U := before D H n
    let S := Uᶜ
    have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hT₀ : 0 < sc xT N := Real.rpow_pos_of_pos hn _
    have he : 0 < D.ε := Real.rpow_pos_of_pos hn _
    have hrel : sc (-xT) N * sc xT N = 1 := by
      unfold sc
      rw [← Real.rpow_add hn, neg_add_cancel, Real.rpow_zero]
    have hmul := mul_le_mul_of_nonneg_right (hp N (by omega : Np ≤ N)) hT₀.le
    change 3 / pad * sc xT N ≤ sc (-xT) N * sc xT N at hmul
    rw [hrel, div_mul_eq_mul_div, div_le_iff₀ hpos.1, one_mul] at hmul
    have hD := hR.physical
    have htf : D.tf < pad := hD.range.2.trans_lt (by linarith)
    have htD : t ≤ D.tf := ht.2.2.1
    have ht₂D : t₂ ≤ D.tf := ht₂.2.trans htD
    have ht₂T : t₂ ≤ 3 * sc xT N := ht₂D.trans
      (hD.range.2.trans (by linarith))
    have hsub : Icc t₁ t₂ ⊆ Icc 0 t := Icc_subset_Icc ht₁.1 ht₂.2
    have hsO (j : Fin N) (hj : j ∈ S) : j ∉ D.O :=
      fun hjO => (Finset.mem_compl.mp hj) (Finset.mem_union_left _ hjO)
    have hsCom : ((Sᶜ.card : ℝ)) ≤ P.CR * likelihoodScale N := by
      dsimp only [S]
      rw [compl_compl]
      exact hcard.trans hR.k_up
    have htrack (j : Fin N) (hj : j ∈ S) (u : ℝ) (hu : u ∈ Icc 0 t) :
        ‖(D.γ u j).2 - (D.bar u j).2‖ ≤ guard D j ∧
        ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ 3 * sc xT N * guard D j := by
      have hentry := (hv N (by omega) hN D hR htf H hH n t ht j (Finset.mem_compl.mp hj) u hu).1
      have hh := hregP f N (by omega) hN D hζD hR H hH u ⟨hu.1, hu.2.trans htD⟩ j hentry
      exact ⟨hh.1, hh.2.1⟩
    have hvel (j : Fin N) (hj : j ∈ S) (u : ℝ) (hu : u ∈ Icc 0 t) :=
      (hv N (by omega) hN D hR htf H hH n t ht j (Finset.mem_compl.mp hj) u hu).2
        (htrack j hj u hu).1
    have hvar (a : ℝ) (ha : a ∈ Icc t₁ t₂) (b : ℝ) (hb : b ∈ Icc a t₂)
        (hlen : b - a ≤ sc (-(3 / 5)) N) :
        ‖(D.γ b i).2 - (D.γ a i).2‖ ≤ sc xo N / 8 := by
      have hab : Icc a b ⊆ Icc 0 t := (Icc_subset_Icc ha.1 hb.2).trans hsub
      exact hw N (by omega) hN D hR.launch hD hD.beta (ht₁.1.trans ha.1) hb.1
        (hb.2.trans ht₂D) (hb.2.trans ht₂T) he S hsO
        (fun j hj u hu => (htrack j hj u (hab hu)).2) hsCom hlen i
    have h := hg N (by omega) hN D hR.launch hD hD.beta
      (show t₁ ∈ Icc 0 (3 * sc xT N) from ⟨ht₁.1, ht₂.1.trans ht₂T⟩)
      ht₂.1 ht₂D ht₂T he S hsO
      (fun j hj u hu => (htrack j hj u (hsub hu)).2)
      (fun j hj u hu => (htrack j hj u (hsub hu)).1)
      i (fun j hj u hu => (hvel j hj u ⟨hu.1, hu.2.trans ht₂.2⟩).1)
      hvar (fun j hj u hu => (hvel j hj u (hsub hu)).2)
    have hS : Finset.univ.filter (fun j => j ∉ before D H n) = S := by
      ext j
      simp [S, U, Finset.mem_compl]
    rw [hS]
    exact h
  · refine ⟨1, by norm_num, 0, 0, ?_⟩
    intro f N _ _ D _ hR
    exact False.elim (hpos ⟨hR.data.pad_pos, hR.data.C_pos⟩)

#print axioms lngB_occupation

end ChaosF.Proofs
