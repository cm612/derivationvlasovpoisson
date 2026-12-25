module

public import ChaosF.Section9.Proofs.LngBInhSparseData
public import ChaosF.Section3.Proofs.SparseFinal
public import ChaosF.Section3.Proofs.LnF
public import ChaosF.Section3.Proofs.LnE3

/-! # Part F, Section 9: sparse work on a long prefix (L10058–10272) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set MeasureTheory

/-- `Admissible` is monotone in the exponent `m` of the powers of `N`. -/
private lemma lngB_inh_adm_mono (P : Sparse.Params) (N : ℕ) (c C₁ : ℝ) {m m' : ℕ} (hN1 : (1 : ℝ) ≤ N) (hmm : m ≤ m')
    (h : P.Admissible N c C₁ m) : P.Admissible N c C₁ m' := by
  have hm : (m : ℝ) ≤ m' := Nat.cast_le.mpr hmm
  refine { h with poly := fun x hx => ⟨?_, ?_⟩ }
  · exact (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)).trans (h.poly x hx).1
  · exact (h.poly x hx).2.trans (Real.rpow_le_rpow_of_exponent_le hN1 hm)

/-- `Sparse.Given` is monotone in the exponent `m` of the logarithm and of the powers of `N`. -/
private lemma lngB_inh_given_mono {N : ℕ} (ζ : ℝ → ℝ) (P : Sparse.Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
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

theorem lngB_inh_sparse (hfixed : Work.FixedUnif) (ζ : ℝ → ℝ) (hζ : Cutoff ζ)
    (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) (mf : ℕ) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∀ Cs : ℝ, 0 < Cs →
      ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N),
          Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
          ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t →
            Sparse.sparseSum D.ζ (par D) (before D H n) (entry D H) D.γ t
              (logScale N ^ mf * (par D).Rflat N) ≤ (N : ℝ) ^ (-c) * D.k := by
  obtain ⟨m₁, κ₀, hκ, hgiven⟩ := lngB_inh_sparse_data hfixed ζ hζ T pad Cf cf r hr
  refine ⟨m₁, κ₀, hκ, ?_⟩
  intro P hP Cs hCs
  obtain ⟨C, hC, mg, Ng, hG⟩ := hgiven P hP Cs hCs
  have hCR : 1 ≤ P.CR := hP.pos.2.1
  obtain ⟨ca, hca, ma, Na, hA⟩ := long_params_proof P.CR hCR
  have hν : 0 < 6 * eta := by norm_num [eta]
  obtain ⟨c, hc, Ns, hS⟩ := sf_sparse_part_of ζ hζ (6 * eta) ca C P.CR hν hca hC
    (zero_lt_one.trans_le hCR) (max ma mg) mf
    (fun _ _ hν' hC' m' => la_line_action hζ (la_line_total hζ hν' hC' m'))
  refine ⟨c, hc, Ng + Na + Ns, ?_⟩
  intro E hζE hTE N hN' hN R Z te g D hov hR H hh n t hpre
  have hζD : D.ζ = ζ := by rw [hov.eq]; exact hζE
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn : (0 : ℝ) < N := zero_lt_one.trans_le hn1
  have ht : t ∈ Icc 0 (2 * (par D).H) := ⟨hpre.1.2.1, hpre.1.2.2.1.trans hR.physical.range.2⟩
  have hd := hG E hζE hTE N (by omega) hN R Z te g D hov hR H hh n t hpre
  rw [hζD] at hd
  have hX : 0 ≤ charge N / (par D).ε := by
    exact div_nonneg (by unfold charge; positivity) (Real.rpow_nonneg hn.le _)
  have hW : 0 ≤ (par D).W := Real.rpow_nonneg hn.le _
  have hd' := lngB_inh_given_mono ζ (par D) (before D H n) (entry D H) D.γ _ t C
    hC.le hn1 (st_logScale_one hN) hX hW (le_max_right ma mg) hd
  have ha := (hA N (by omega) hN D hR.physical.beta hR.k_low hR.k_up).1
  have ha' := lngB_inh_adm_mono (par D) N ca P.CR hn1 (le_max_left ma mg) ha
  rw [hζD]
  exact hS N (by omega) hN (par D) rfl ha' t ht (before D H n) (entry D H) D.γ _ hd'


end ChaosF.Proofs
