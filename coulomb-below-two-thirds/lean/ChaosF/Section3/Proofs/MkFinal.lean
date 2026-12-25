module

public import ChaosF.Section3.Proofs.MkSparse
public import ChaosF.Section3.Proofs.VelA

/-! # Part F, Section 3: `sparse_and_marked_of` (FILE MkFinal, prefix `mk_`)

* `MkMarkedStmt ζ T pad Cf cf m₀ m₁ K CR`: the count of marked labels outside `O` is `≤ N^{-c} k` on a prefix.
  This is the conclusion of `mk_total` (MkFinalA/MkFinalB, the sizes and slabs of `mk_reps`), NOT proved here.
* `sparse_and_marked_of`: the body of `Mixed.sparse_and_marked`, from `mk_sparse` (first conjunct) and
  `MkMarkedStmt` (second conjunct). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology S3

/-- The statement of `mk_total`: on a prefix, the marked labels outside `O` number at most `N^{-c} k`. -/
def MkMarkedStmt (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ →
    D.Ready T pad Cf cf m₀ m₁ K CR f → ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
      ((Finset.univ.filter fun j => H.Marked D n t j ∧ j ∉ D.O).card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k

/-- **`sparse_and_marked`** from `mk_sparse` and the marked count `MkMarkedStmt` (which is `mk_total`, open). -/
theorem sparse_and_marked_of (hB : vlc_BumpsStmt) (hS : SparsePartStmt) (hF : FixedStmt) (ζ : ℝ → ℝ)
    (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ mf : ℕ) (K CR : ℝ) (hK : RegK T pad Cf cf K) (hCR : 1 ≤ CR)
    (hT : MkMarkedStmt ζ T pad Cf cf m₀ m₁ K CR) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ →
      D.Ready T pad Cf cf m₀ m₁ K CR f → ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
        Sparse.sparseSum D.ζ D.par (H.before D n) (H.entry D) D.γ t (logScale N ^ mf * D.par.Rflat N) ≤ (N : ℝ) ^ (-c) * D.k ∧
        ((Finset.univ.filter fun j => H.Marked D n t j ∧ j ∉ D.O).card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k := by
  obtain ⟨c1, hc1, N1, hS1⟩ := mk_sparse hS hF ζ hζ T pad Cf cf m₀ m₁ mf K CR hK hCR
  obtain ⟨c2, hc2, N2, hM2⟩ := hT
  refine ⟨min c1 c2, lt_min hc1 hc2, max N1 N2, fun f N hN hN2 D hζD hR' H hH n t hP => ?_⟩
  simp only [max_le_iff] at hN
  have hk0 : 0 ≤ D.k := by
    have : 0 < likelihoodScale N := by
      unfold likelihoodScale; exact Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) _
    linarith [hR'.k_low]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hmono : ∀ c : ℝ, min c1 c2 ≤ c → (N : ℝ) ^ (-c) ≤ (N : ℝ) ^ (-min c1 c2) := fun c h =>
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have e1 : (N : ℝ) ^ (-c1) ≤ (N : ℝ) ^ (-min c1 c2) := hmono c1 (min_le_left _ _)
  have e2 : (N : ℝ) ^ (-c2) ≤ (N : ℝ) ^ (-min c1 c2) := hmono c2 (min_le_right _ _)
  have hS' := hS1 f N hN.1 hN2 D hζD hR' H hH n t hP
  have hM' := hM2 f N hN.2 hN2 D hζD hR' H hH n t hP
  exact ⟨le_trans hS' (mul_le_mul_of_nonneg_right e1 hk0),
    le_trans hM' (mul_le_mul_of_nonneg_right e2 hk0)⟩

end ChaosF.Proofs
