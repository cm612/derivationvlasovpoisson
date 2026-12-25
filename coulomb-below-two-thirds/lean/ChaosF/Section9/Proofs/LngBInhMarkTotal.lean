module

public import ChaosF.Section9.Proofs.LngBInhMarkLarge1
public import ChaosF.Section9.Proofs.LngBInhMarkLarge2
public import ChaosF.Section9.Proofs.LngBInhMarkSmall
public import ChaosF.Section9.Proofs.LngBInhMarkSetup
public import ChaosF.Section9.Proofs.LngBInhMarkScales
public import ChaosF.Section9.Proofs.LngBInhSparse
public import ChaosF.Section3.Proofs.MkRepsB

@[expose] public section

namespace ChaosF.Proofs
open Set MeasureTheory Classical
open S3 (Block Entries markMean sc)
open S9

/-- The count of new crowd markings on a long prefix has a uniform power saving. -/
theorem lngB_inh_mark_total (hB : Work.ScoreBumpsUnif) (hF : Work.FixedUnif)
    (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∀ Cs : ℝ, 0 < Cs →
      ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N ≥ N₀, 2 ≤ N →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N),
        Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t →
          ((Finset.univ.filter fun j => Marked D H n t j ∧ j ∉ D.O).card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k := by
  obtain ⟨mS, κS, hκS, hsmall⟩ := lngB_inh_mark_small ζ hζ T pad Cf cf r hr
  obtain ⟨m1, κ1, hκ1, hlarge1⟩ := lngB_inh_mark_large1 hB ζ hζ T pad Cf cf r hr
  obtain ⟨m2, κ2, hκ2, hlarge2⟩ := lngB_inh_mark_large2 hB ζ hζ T pad Cf cf r hr
  obtain ⟨mP, κP, hκP, hsparse⟩ := lngB_inh_sparse hF ζ hζ T pad Cf cf r hr 1
  refine ⟨max (max mS m1) (max m2 mP), min (min κS κ1) (min κ2 κP),
    lt_min (lt_min hκS hκ1) (lt_min hκ2 hκP), ?_⟩
  intro P hP Cs hCs
  have hPs := lngB_inh_big hP
    ((le_max_left mS m1).trans (le_max_left _ _)) ((min_le_left _ _).trans (min_le_left κS κ1))
  have hP1 := lngB_inh_big hP
    ((le_max_right mS m1).trans (le_max_left _ _)) ((min_le_left _ _).trans (min_le_right κS κ1))
  have hP2 := lngB_inh_big hP
    ((le_max_left m2 mP).trans (le_max_right _ _)) ((min_le_right _ _).trans (min_le_left κ2 κP))
  have hPp := lngB_inh_big hP
    ((le_max_right m2 mP).trans (le_max_right _ _)) ((min_le_right _ _).trans (min_le_right κ2 κP))
  obtain ⟨Cs₀, hCs₀, Ns, hS⟩ := hsmall P hPs Cs hCs
  obtain ⟨Cl, hCl, Nl, hLg⟩ := hlarge1 P hP1 Cs hCs
  obtain ⟨Cl₂, hCl₂, Nl₂, hLg₂⟩ := hlarge2 P hP2 Cs hCs
  obtain ⟨cs, hcs, Nsp, hSp⟩ := hsparse P hPp Cs hCs
  have hCR : 1 ≤ P.CR := hP.pos.2.1
  have hC : 0 < P.C := hP.pos.1
  obtain ⟨ca, hca, m, Na, hadm⟩ := long_params_proof P.CR hCR
  obtain ⟨A, hA, hLA⟩ := mkr_logpow (P.mc+13) (ca/4) (by linarith)
  obtain ⟨NR, hNR⟩ := sp_absorb (3*P.CR) 1 one_pos
  let K := (2*Cs₀ + Cl + 3*Cl₂) * P.C
  let J := 2 * ((m + 1 : ℕ) : ℝ) / Real.log 2 + 3
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  obtain ⟨NB, hNB⟩ := sp_absorb (K*J*A) (ca/4) (by linarith)
  obtain ⟨N2, hF2⟩ := lngB_inh_mark_scales2 hCR
  obtain ⟨NL, hNL⟩ := mks_log13
  refine ⟨ca/2, by linarith, max (max (max Ns Nl) (max Nl₂ Nsp))
    (max (max Na N2) (max (max NR NB) NL)), ?_⟩
  intro E hζE hT N hN hN2 R Z te g D hov hR H hH n t hp
  have hn1 : 1 ≤ N := by omega
  have hn2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hn : (0 : ℝ) < N := by linarith
  have hnr : (1 : ℝ) ≤ N := by linarith
  have hphys := hR.physical
  have hkpos : 0 < D.k := (Real.rpow_pos_of_pos hn _ : 0 < likelihoodScale N).trans_le hR.k_low
  obtain ⟨hAdm, hbound⟩ := hadm N (by omega) hN2 D hphys.beta hR.k_low hR.k_up
  have hW2 : (par D).Wr ≤ 2 * (par D).Rmax N :=
    (hF2 N (by omega) hN2 D.β D.k hphys.beta.1 hphys.beta.2 hR.k_low hR.k_up).2.1
  have hL13 : 13 ≤ logScale N := hNL N (by omega)
  have hL : 3 ≤ logScale N ^ 2 := by nlinarith
  have hsm := hS E hζE hT N (by omega) hN2 R Z te g D hov hR H hH n t hp
  have hlg1 := hLg E hζE hT N (by omega) hN2 R Z te g D hov hR H hH n t hp
  have hlg2 := hLg₂ E hζE hT N (by omega) hN2 R Z te g D hov hR H hH n t hp
  have hsp := hSp E hζE hT N (by omega) hN2 R Z te g D hov hR H hH n t hp
  have hSp' : ∀ V : ℝ, V ≤ (par D).Rflat N →
      Sparse.sparseSum D.ζ (par D) (before D H n) (entry D H) D.γ t (logScale N * (par D).Rflat N) ≤ D.k := by
    intro V _
    rw [pow_one] at hsp
    exact hsp.trans (mul_le_of_le_one_left hkpos.le
      (Real.rpow_le_one_of_one_le_of_nonpos hnr (neg_nonpos.mpr hcs.le)))
  have hmain := lngB_mkc_setup D H hH hphys hN2 P hR.launch hC n hp hAdm hL
    Cs₀ Cl Cl₂ hCs₀.le hCl.le hCl₂.le hsm hlg1 hlg2 hSp' hW2
  have hWr := hAdm.pos.2.2.2.2.1
  have hRpos : 0 < (par D).Rmax N := lp_Rmax_pos N hn2 D.β D.k hkpos
  have hRm : (par D).Rmax N ≤ (N : ℝ) ^ (2 * (m + 1)) * (par D).Wr := by
    apply sd_Rmax_le (par D) hca.le hN2 hAdm
    simpa only [Real.rpow_one] using hNR N (by omega)
  let q := fun V => (par D).H * markMean (par D) N V / ((par D).HV N V * (par D).crowd N V)
  have hsum := mkr_sum (par D) N hN2 ca (m+1) hWr hRpos hRm q (fun V hV hV' => hbound V hV hV')
  have hlog : logScale N ^ (P.mc+13) ≤ A * (N : ℝ) ^ (ca/4) := hLA N hn1
  have hcoef : K*J*A ≤ (N : ℝ) ^ (ca/4) := hNB N (by omega)
  have hprod : (N : ℝ) ^ (ca/4) * (N : ℝ) ^ (ca/4) * (N : ℝ) ^ (-ca) = (N : ℝ) ^ (-(ca/2)) := by
    rw [← Real.rpow_add hn, ← Real.rpow_add hn]
    congr 1
    ring
  let S := ss_sizes (par D) N (2 * (par D).Rmax N)
  calc
    _ ≤ K * logScale N ^ (P.mc+12) * D.k * ∑ V ∈ S, q V := hmain
    _ ≤ K * logScale N ^ (P.mc+12) * D.k * (J * logScale N * (N : ℝ)^(-ca)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (K*J * logScale N ^ (P.mc+13)) * D.k * (N : ℝ)^(-ca) := by
      rw [show P.mc+13 = (P.mc+12)+1 by omega, pow_succ]
      ring
    _ ≤ (K*J * (A * (N : ℝ) ^ (ca/4))) * D.k * (N : ℝ)^(-ca) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog (by positivity)) hkpos.le) (by positivity)
    _ = (K*J*A) * (N : ℝ) ^ (ca/4) * D.k * (N : ℝ)^(-ca) := by ring
    _ ≤ (N : ℝ) ^ (ca/4) * (N : ℝ) ^ (ca/4) * D.k * (N : ℝ)^(-ca) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoef (by positivity)) hkpos.le) (by positivity)
    _ = _ := by
      rw [show (N : ℝ) ^ (ca/4) * (N : ℝ) ^ (ca/4) * D.k * (N : ℝ)^(-ca) =
        ((N : ℝ) ^ (ca/4) * (N : ℝ) ^ (ca/4) * (N : ℝ)^(-ca)) * D.k by ring, hprod]

end ChaosF.Proofs
