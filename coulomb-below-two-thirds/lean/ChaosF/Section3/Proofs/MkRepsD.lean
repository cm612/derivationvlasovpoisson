module

public import ChaosF.Section3.Proofs.MkRepsC
public import ChaosF.Section3.Proofs.MkRepsB
public import ChaosF.Section3.Proofs.MkSmallC
public import ChaosF.Section3.Proofs.MkLargeH
public import ChaosF.Section3.Proofs.MkLargeI
public import ChaosF.Section3.Proofs.MkSparse
public import ChaosF.Section3.Proofs.MkFinal
public import ChaosF.Section3.Proofs.ParamsAdmissible

/-! # Part F, Section 3: `mk_total` and `mk_sparse_and_marked` (FILE MkRepsD, prefix `mk_`)

* `mk_total`: the marked count outside `O` is at most `N^{-c} k` on a prefix (`MkMarkedStmt`).
  It combines `mkc_setup` (one setup) with the constants of `mk_small`, `mk_large1`, `mk_large2`, `mk_sparse`,
  and the size sum `mkr_sum`; `L⁵³` is absorbed by `mkr_logpow`.
* `mk_sparse_and_marked`: `sparse_and_marked_of` applied to `mk_total`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology S3

theorem mk_total (hB : vlc_BumpsStmt) (hS : SparsePartStmt) (hF : FixedStmt) (ζ : ℝ → ℝ) (hζ : Cutoff ζ)
    (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ) (hK : RegK T pad Cf cf K) (hCR : 1 ≤ CR) :
    MkMarkedStmt ζ T pad Cf cf m₀ m₁ K CR := by
  obtain ⟨Cs, hCs, Ns, hsmS⟩ := mk_small ζ hζ T pad Cf cf m₀ m₁ K CR hK hCR
  obtain ⟨Cl, hCl, Nl, hlgS⟩ := mk_large1 ζ hζ hB T pad Cf cf m₀ m₁ K CR hK hCR
  obtain ⟨Cl2, hCl2, Nl2, hlg2S⟩ := mk_large2 ζ hζ hB T pad Cf cf m₀ m₁ K CR hK hCR
  obtain ⟨cs, hcs, Nsp, hspS⟩ := mk_sparse hS hF ζ hζ T pad Cf cf m₀ m₁ 1 K CR hK hCR
  obtain ⟨ca, hca, m, Na, hadm⟩ := params_admissible_proof CR hCR
  obtain ⟨A, hA, hLA⟩ := mkr_logpow 53 (ca / 4) (by linarith)
  obtain ⟨NR, hNR⟩ := sp_absorb (3 * CR) 1 one_pos
  obtain ⟨NB, hNB⟩ := sp_absorb ((2 * Cs + Cl + 3 * Cl2) * CR *
    (2 * ((m + 1 : ℕ) : ℝ) / Real.log 2 + 3) * A) (ca / 4) (by linarith)
  obtain ⟨N2, hF2⟩ := mkl_facts2 hCR
  obtain ⟨NL, hNL⟩ := mks_log13
  refine ⟨ca / 2, by linarith, max (max (max Ns Nl) (max Nl2 Nsp)) (max (max Na N2) (max (max NR NB) (max NL 2))), ?_⟩
  intro f N hN hN2 D hζD hR H hH n t hP
  have hNs : Ns ≤ N := by omega
  have hNl : Nl ≤ N := by omega
  have hNl2 : Nl2 ≤ N := by omega
  have hNsp : Nsp ≤ N := by omega
  have hNa : Na ≤ N := by omega
  have hN2' : N2 ≤ N := by omega
  have hNR' : NR ≤ N := by omega
  have hNB' : NB ≤ N := by omega
  have hNL' : NL ≤ N := by omega
  have hN1 : (1 : ℕ) ≤ N := by omega
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1r : (1 : ℝ) ≤ N := by linarith
  have hphys := hR.physical
  obtain ⟨hβ1, hβ2⟩ := hphys.beta
  have hk0 : 0 ≤ D.k := by
    have hlik : 0 < likelihoodScale N := by
      unfold likelihoodScale; exact Real.rpow_pos_of_pos hN0 _
    linarith [hR.k_low]
  have hkpos : 0 < D.k := by
    have hlik : 0 < likelihoodScale N := by
      unfold likelihoodScale; exact Real.rpow_pos_of_pos hN0 _
    linarith [hR.k_low]
  have hadmN := hadm N hNa hN2 D.β hphys.beta D.k hR.k_low hR.k_up
  have hA' : D.par.Admissible N ca CR m := hadmN.1
  have hbound := hadmN.2
  have hW2 : D.par.Wr ≤ 2 * D.par.Rmax N := (hF2 N hN2' hN2 D.β D.k hβ1 hβ2 hR.k_low hR.k_up).2.1
  have hL13 : 13 ≤ logScale N := hNL N hNL'
  have hL : 3 ≤ logScale N ^ 2 := by nlinarith
  have hsm := hsmS f N hNs hN2 D hζD hR H hH n t hP
  have hlg1 := hlgS f N hNl hN2 D hζD hR H hH n t hP
  have hlg2 := hlg2S f N hNl2 hN2 D hζD hR H hH n t hP
  have hspc := hspS f N hNsp hN2 D hζD hR H hH n t hP
  have hSp : ∀ V : ℝ, V ≤ D.par.Rflat N →
      Sparse.sparseSum D.ζ D.par (H.before D n) (H.entry D) D.γ t (logScale N * D.par.Rflat N) ≤ D.k := by
    intro V _
    rw [pow_one] at hspc
    refine le_trans hspc (mul_le_of_le_one_left hk0 ?_)
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1r (by linarith)
  have hmain := mkc_setup D H hH hphys hN2 m₀ K CR hR.ref hCR n hP hA' hL Cs Cl Cl2 hCs.le hCl.le hCl2.le
    hsm hlg1 hlg2 hSp hW2
  have hWr : 0 < D.par.Wr := hA'.pos.2.2.2.2.1
  have hRpos : 0 < D.par.Rmax N := by
    have hlik : 0 < likelihoodScale N := by
      unfold likelihoodScale; exact Real.rpow_pos_of_pos hN0 _
    have e := mkl_Rmax D.β D.k N hNr
    have hW : 0 < sc eW N := sp_sc_pos hNr eW
    have hWr' : 0 < sc eWr N := sp_sc_pos hNr eWr
    rw [show D.par.Rmax N = D.k * (sc eW N) ^ 2 / (likelihoodScale N * sc eWr N) from e]
    exact div_pos (mul_pos hkpos (pow_pos hW 2)) (mul_pos hlik hWr')
  have hRm : D.par.Rmax N ≤ (N : ℝ) ^ (2 * (m + 1)) * D.par.Wr := by
    apply sd_Rmax_le D.par (by linarith) hN2 hA'
    have := hNR N hNR'
    rwa [Real.rpow_one] at this
  have hgV : ∀ V : ℝ, D.par.Wr ≤ V → V ≤ 2 * D.par.Rmax N →
      D.par.H * markMean D.par N V / (D.par.HV N V * D.par.crowd N V) ≤ (N : ℝ) ^ (-ca) :=
    fun V hV1 hV2 => hbound V hV1 hV2
  have hsumS := mkr_sum D.par N hN2 ca (m + 1) hWr hRpos hRm
    (fun V => D.par.H * markMean D.par N V / (D.par.HV N V * D.par.crowd N V)) hgV
  -- the constants
  have hz0 : (0 : ℝ) ≤ (N : ℝ) ^ (-ca) := Real.rpow_nonneg hN0.le _
  have hy0 : (0 : ℝ) ≤ (N : ℝ) ^ (ca / 4) := Real.rpow_nonneg hN0.le _
  have hL0 : (0 : ℝ) ≤ logScale N := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hQ0 : 0 ≤ 2 * ((m + 1 : ℕ) : ℝ) / Real.log 2 + 3 := by
    have : 0 ≤ 2 * ((m + 1 : ℕ) : ℝ) / Real.log 2 :=
      div_nonneg (by positivity) hlog2.le
    linarith
  have hKe0 : 0 ≤ (2 * Cs + Cl + 3 * Cl2) * CR := mul_nonneg (by linarith) (by linarith)
  have hKQ0 : 0 ≤ (2 * Cs + Cl + 3 * Cl2) * CR * (2 * ((m + 1 : ℕ) : ℝ) / Real.log 2 + 3) :=
    mul_nonneg hKe0 hQ0
  have hLA' : logScale N ^ 53 ≤ A * (N : ℝ) ^ (ca / 4) := hLA N hN1
  have hBy : (2 * Cs + Cl + 3 * Cl2) * CR * (2 * ((m + 1 : ℕ) : ℝ) / Real.log 2 + 3) * A ≤
      (N : ℝ) ^ (ca / 4) := hNB N hNB'
  have hyz : (N : ℝ) ^ (ca / 4) * (N : ℝ) ^ (ca / 4) * (N : ℝ) ^ (-ca) = (N : ℝ) ^ (-(ca / 2)) := by
    rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
    congr 1
    ring
  have hKx0 : 0 ≤ (2 * Cs + Cl + 3 * Cl2) * CR * logScale N ^ 52 * D.k :=
    mul_nonneg (mul_nonneg hKe0 (pow_nonneg hL0 _)) hk0
  calc _ ≤ (2 * Cs + Cl + 3 * Cl2) * CR * logScale N ^ 52 * D.k *
        ∑ V ∈ ss_sizes D.par N (2 * D.par.Rmax N),
          D.par.H * markMean D.par N V / (D.par.HV N V * D.par.crowd N V) := hmain
    _ ≤ (2 * Cs + Cl + 3 * Cl2) * CR * logScale N ^ 52 * D.k *
          (((2 * ((m + 1 : ℕ) : ℝ)) / Real.log 2 + 3) * logScale N * (N : ℝ) ^ (-ca)) :=
        mul_le_mul_of_nonneg_left hsumS hKx0
    _ = ((2 * Cs + Cl + 3 * Cl2) * CR * (2 * ((m + 1 : ℕ) : ℝ) / Real.log 2 + 3)) *
          logScale N ^ 53 * D.k * (N : ℝ) ^ (-ca) := by ring
    _ ≤ ((2 * Cs + Cl + 3 * Cl2) * CR * (2 * ((m + 1 : ℕ) : ℝ) / Real.log 2 + 3)) *
          ((A * (N : ℝ) ^ (ca / 4))) * D.k * (N : ℝ) ^ (-ca) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLA' hKQ0) hk0) hz0
    _ = (((2 * Cs + Cl + 3 * Cl2) * CR * (2 * ((m + 1 : ℕ) : ℝ) / Real.log 2 + 3)) * A) *
          (N : ℝ) ^ (ca / 4) * D.k * (N : ℝ) ^ (-ca) := by ring
    _ ≤ (N : ℝ) ^ (ca / 4) * (N : ℝ) ^ (ca / 4) * D.k * (N : ℝ) ^ (-ca) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBy hy0) hk0) hz0
    _ = (N : ℝ) ^ (-(ca / 2)) * D.k := by
        rw [show (N : ℝ) ^ (ca / 4) * (N : ℝ) ^ (ca / 4) * D.k * (N : ℝ) ^ (-ca)
            = ((N : ℝ) ^ (ca / 4) * (N : ℝ) ^ (ca / 4) * (N : ℝ) ^ (-ca)) * D.k by ring, hyz]

/-- **`mk_sparse_and_marked`**: the sparse bound and the marked count, from `mk_sparse` and `mk_total`. -/
theorem mk_sparse_and_marked (hB : vlc_BumpsStmt) (hS : SparsePartStmt) (hF : FixedStmt) (ζ : ℝ → ℝ)
    (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ mf : ℕ) (K CR : ℝ) (hK : RegK T pad Cf cf K) (hCR : 1 ≤ CR) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ →
      D.Ready T pad Cf cf m₀ m₁ K CR f → ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
        Sparse.sparseSum D.ζ D.par (H.before D n) (H.entry D) D.γ t (logScale N ^ mf * D.par.Rflat N) ≤ (N : ℝ) ^ (-c) * D.k ∧
        ((Finset.univ.filter fun j => H.Marked D n t j ∧ j ∉ D.O).card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k :=
  sparse_and_marked_of hB hS hF ζ hζ T pad Cf cf m₀ m₁ mf K CR hK hCR
    (mk_total hB hS hF ζ hζ T pad Cf cf m₀ m₁ K CR hK hCR)

end ChaosF.Proofs
