module

public import ChaosF.Section3.Proofs.MkGivenFinal

/-! # Part F, Section 3: the first claim of `sparse_and_marked` on a prefix (FILE MkSparse, prefix `ms_`/`mk_`)

`mk_sparse`: the sparse part of the force integral is at most `N^{-c} k`, from the Prop `SparsePartStmt` (the statement of
`Sparse.sparse_part`), applied to the hypotheses `Sparse.Given` of `mk_given` and the admissibility of `params_admissible_proof`.
The two exponents of `Admissible` and of `Given` are made equal by monotonicity in `m`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical

namespace Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

/-- `Admissible` is monotone in the exponent `m` of the powers of `N`. -/
lemma ms_adm_mono (P : Sparse.Params) (N : ℕ) (c C₁ : ℝ) {m m' : ℕ} (hN1 : (1 : ℝ) ≤ N) (hmm : m ≤ m')
    (h : P.Admissible N c C₁ m) : P.Admissible N c C₁ m' := by
  have hm : (m : ℝ) ≤ m' := Nat.cast_le.mpr hmm
  refine { h with poly := fun x hx => ⟨?_, ?_⟩ }
  · exact (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)).trans (h.poly x hx).1
  · exact (h.poly x hx).2.trans (Real.rpow_le_rpow_of_exponent_le hN1 hm)

/-- `Sparse.Given` is monotone in the exponent `m` of the logarithm and of the powers of `N`. -/
lemma ms_given_mono {N : ℕ} (ζ : ℝ → ℝ) (P : Sparse.Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (f : ℝ → Fin N → Pos) (tf C₀ : ℝ) {m m' : ℕ} (hC : 0 ≤ C₀) (hN1 : (1 : ℝ) ≤ N) (hL : 1 ≤ logScale N)
    (hX : 0 ≤ charge N / P.ε) (hW : 0 ≤ P.W) (hmm : m ≤ m')
    (h : Sparse.Given ζ P A entry γ f tf C₀ m) : Sparse.Given ζ P A entry γ f tf C₀ m' := by
  have hab : C₀ * logScale N ^ m ≤ C₀ * logScale N ^ m' :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hmm) hC
  have hk2 : 0 ≤ P.k ^ 2 := sq_nonneg _
  have hm : (m : ℝ) ≤ m' := Nat.cast_le.mpr hmm
  refine { h with
    poly := fun i hi t ht => (h.poly i hi t ht).trans (Real.rpow_le_rpow_of_exponent_le hN1 hm),
    fast := h.fast.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab hk2) hX),
    work := h.work.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab hk2) hW) (Real.sqrt_nonneg _)),
    triple := h.triple.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab hk2) hW) }

/-- **The first claim of `sparse_and_marked`** (`ad:result`, sparse part): on a prefix the sparse sum is at most `N^{-c} k`. -/
theorem mk_sparse (hS : SparsePartStmt) (hF : FixedStmt) (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ mf : ℕ)
    (K CR : ℝ) (hK : RegK T pad Cf cf K) (hCR : 1 ≤ CR) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ →
      D.Ready T pad Cf cf m₀ m₁ K CR f → ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
        Sparse.sparseSum D.ζ D.par (H.before D n) (H.entry D) D.γ t (logScale N ^ mf * D.par.Rflat N) ≤
          (N : ℝ) ^ (-c) * D.k := by
  obtain ⟨C₀, hC₀, m_g, N_g, hG⟩ := mk_given ζ hζ T pad Cf cf m₀ m₁ K CR hK hCR hF
  obtain ⟨c_a, hc_a, m_a, N_a, hAd⟩ := params_admissible_proof CR hCR
  have hν : (0 : ℝ) < 6 * eta := by unfold eta; norm_num
  obtain ⟨c, hc, N_s, hS'⟩ := hS ζ hζ (6 * eta) c_a C₀ CR hν hc_a hC₀ (by linarith) (max m_a m_g) mf
  refine ⟨c, hc, max (max N_s N_a) N_g, fun f N hN hN2 D hζD hR' H hH n t hP => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNs, hNa⟩, hNg⟩ := hN
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hL : 1 ≤ logScale N := vc_L_ge_one hN2
  have hD := hR'.physical
  have hcur := hP.1
  have ht0 : 0 ≤ t := hcur.2.1
  have htf : t ≤ D.tf := hcur.2.2.1
  have hk1 : likelihoodScale N ≤ D.k := hR'.k_low
  have hk2 : D.k ≤ CR * likelihoodScale N := hR'.k_up
  have hlik : 0 < likelihoodScale N := by
    unfold likelihoodScale; exact Real.rpow_pos_of_pos (by linarith) _
  have hk : 0 < D.k := lt_of_lt_of_le hlik hk1
  have hG' := hG f N hNg hN2 D hζD hR' H hH n t hP
  rw [hζD] at hG'
  have hX : 0 ≤ charge N / D.par.ε := div_nonneg (sv_charge_nonneg N) (block_eps_pos D hN2).le
  have hW : 0 ≤ D.par.W := (sp_sc_pos hN' eW).le
  have hGm := ms_given_mono ζ D.par (H.before D n) (H.entry D) D.γ _ t C₀ hC₀.le hN1 hL hX hW (le_max_right m_a m_g) hG'
  have hAm := ms_adm_mono D.par N c_a CR hN1 (le_max_left m_a m_g) (hAd N hNa hN2 D.β hD.beta D.k hk1 hk2).1
  have ht : t ∈ Icc 0 (2 * D.par.H) := ⟨ht0, htf.trans hD.range.2⟩
  have key := hS' N hNs hN2 D.par rfl hAm t ht (H.before D n) (H.entry D) D.γ _ hGm
  rw [hζD]
  exact key

end Proofs

end ChaosF
