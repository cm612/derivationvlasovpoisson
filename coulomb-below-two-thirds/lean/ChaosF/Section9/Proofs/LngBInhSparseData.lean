module

public import ChaosF.Section3.WorkUnif
public import ChaosF.Section9.Proofs.LngBInhWork
public import ChaosF.Section9.Proofs.LngBInhFree
public import ChaosF.Section9.Proofs.LngBInhGiven
public import ChaosF.Section9.Proofs.LngBInhSizes
public import ChaosF.Section9.Proofs.LngAInhRegTwo

/-! # Part F, Section 9: assembling the sparse data on a long prefix (L10058–10272) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set

theorem lngB_inh_sparse_data (hfixed : Work.FixedUnif) (ζ : ℝ → ℝ) (hζ : Cutoff ζ)
    (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∀ Cs : ℝ, 0 < Cs →
      ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T →
      ∀ N ≥ N₀, 2 ≤ N → ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N),
        Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t →
          Sparse.Given D.ζ (par D) (before D H n) (entry D H) D.γ
            (lngB_exterior D (before D H n)) t C m := by
  obtain ⟨md, κd, hκd, hdata⟩ := lngB_inh_work_data ζ hζ T pad Cf cf r hr
  obtain ⟨mf, κf, hκf, hfree⟩ := lngB_inh_free ζ hζ T pad Cf cf
  refine ⟨max md mf, min κd κf, lt_min hκd hκf, ?_⟩
  intro P hP Cs hCs
  obtain ⟨C₀, hC₀, Nd, hNd⟩ :=
    hdata P (lngB_inh_big hP (le_max_left _ _) (min_le_left _ _)) Cs hCs
  obtain ⟨Nf, hNf⟩ := hfree P (lngB_inh_big hP (le_max_right _ _) (min_le_right _ _))
  obtain ⟨Cw, hCw, mw, Nw, hNw⟩ := hfixed Cf (1 / 10000) C₀ (by norm_num [sigmaStar, eta]) hC₀ 3
  obtain ⟨Ns, hNs⟩ := lngB_inh_sizes P hP.pos.1 hP.pos.2.1
  let C := max 1 (max C₀ Cw)
  let m := mw + 3
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hCw' : Cw ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC₀' : C₀ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₁ : 1 ≤ C := le_max_left _ _
  refine ⟨C, hC, m, Nd + Nf + Nw + Ns, ?_⟩
  intro E hζE hTE N hN' hN R Z te g D hov hR H hh n t hpre
  let A := before D H n
  have hζD : D.ζ = ζ := by rw [hov.eq]; exact hζE
  have hcut : Cutoff D.ζ := hζD.symm ▸ hζ
  have hcb : CutoffBound Cf D.ζ := by
    rw [hζD, ← hζE]
    exact hov.good.core
  have ht : t ∈ Icc 0 D.tf := ⟨hpre.1.2.1, hpre.1.2.2.1⟩
  obtain ⟨hd, he⟩ := hNd E hζE hTE N (by omega) hN R Z te g D hov hR H hh n t hpre
  have hw := hNw D.ζ hcut hcb N (by omega) hN (lngB_inh_par D) A (entry D H) D.γ t hd
  have hlog : 1 ≤ logScale N := st_logScale_one hN
  have hΛ : Cw * logScale N ^ mw ≤ C * logScale N ^ m :=
    mul_le_mul hCw' (pow_le_pow_right₀ hlog (Nat.le_add_right _ _))
      (pow_nonneg (zero_le_one.trans hlog) _) hC.le
  have hcost : 0 ≤ D.k * sc xT N :=
    mul_nonneg ((Real.rpow_nonneg (Nat.cast_nonneg N) _).trans hR.k_low)
      (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  have he' := he.trans (mul_le_mul_of_nonneg_right hC₀' hcost)
  have hsize := hNs N (by omega) hN D hR.physical.beta hR.k_low hR.k_up
  have hfree' (u : ℝ) (hu : u ∈ Icc 0 t) :=
    hNf E.f N (by omega) hN D hζD hR H hh u (Icc_subset_Icc_right ht.2 hu)
  refine lngB_inh_given hN D hR.physical H n ht C _ C₀ m (by dsimp [m]; omega) hd hw hΛ he' ?_ ?_
  · intro u hu V c hsz hV _hl
    obtain ⟨hK, hQ⟩ := hsize V hsz
    exact (lngA_inh_reg_one hN P D H A hR.launch u hu.1 (hfree' u hu) V c hsz hV hK).trans
      (le_mul_of_one_le_left hQ hC₁)
  · intro l V c hsz _hV _hl u hu hsl
    obtain ⟨hK, hQ⟩ := hsize V hsz
    have hu₂ : u ≤ 2 * sc xT N := hu.2.trans (ht.2.trans hR.physical.range.2)
    exact (lngA_inh_reg_two hN P D H A hR.launch u hu.1 (hfree' u hu)
      V c hsz hu₂ l hsl hK).trans (le_mul_of_one_le_left hQ hC₁)

#print axioms lngB_inh_sparse_data

end ChaosF.Proofs
