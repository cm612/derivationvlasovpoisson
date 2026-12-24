module

public import ChaosF.Section7.Proofs.SignedKernelPacket
public import ChaosF.Section7.Proofs.SignedActualVisitRows
public import ChaosF.Section7.Proofs.SignedMaskedSuffixRows

@[expose] public section
namespace ChaosF.S7
open Set S6 ChaosF.Proofs

/-- Kernel orientation does not change a two-mark envelope. -/
theorem signed_edge_kernel_symm (F : Pred) {N : ℕ} (L : Restart N) (A Cf : ℝ)
    (kind : SignedEdgeKind) (x y : Phase) :
    signedEdgeKernel F L A Cf kind x y = signedEdgeKernel F L A Cf kind y x := by
  cases kind
  · unfold signedEdgeKernel coarseSlow
    have he := coarseEncounter_symm F N L.I.a ((A+1)*scRf N) (logScale N^2) Cf x y
    by_cases hv : coarseEncounter F N L.I.a ((A+1)*scRf N) (logScale N^2) Cf x y
    · simp [hv,he.mp hv]
    · have hn : ¬coarseEncounter F N L.I.a ((A+1)*scRf N) (logScale N^2) Cf y x :=
        fun h => hv (he.mpr h)
      simp [hv,hn]
  · exact signed_suffixH_symm F L x y
  · simp only [signedEdgeKernel,signed_suffixH_symm F L x y]
  · simp only [signedEdgeKernel,coarseBcap,coarseB_symm F N L.I.a x y]

/-- Actual kernels for the deterministic incidence estimate. The first
label of the suffix and full weights is the retained receiver; the
second label is not masked here. The visit edge requires both labels. -/
noncomputable def signedRetainedEdge {F : Pred} {N : ℕ} (L : Restart N) (A : ℝ)
    (Z : Config N) (S : Finset (Fin N)) (kind : SignedEdgeKind) (i j : Fin N) : ℝ :=
  match kind with
  | .visit => signedVisitRow (F:=F) L A Z S i j
  | .suffix => signedReceiverMask S (fun i j => Hw F L Z i j) i j
  | .diagonal => signedReceiverMask S (fun i j => Hw F L Z i j^2) i j
  | .full => signedReceiverMask S (fun i j => coarseBcap F N L.I.a (Z i) (Z j)) i j

theorem signed_retained_edge_rows {F : Pred} {N : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf A Λ : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    (hw : Icc L.I.b L.T' ⊆ Icc F.α F.θ) (Z : Config N) (S : Finset (Fin N))
    (hS : F.Coarse L.I.a Z A Λ S) (hΛ : 0 ≤ Λ) (kind : SignedEdgeKind) :
    let K := signedRetainedEdge (F:=F) L A Z S kind
    (∀ i j, 0 ≤ K i j) ∧ (∀ i, ∑ j, K i j ≤ Λ) ∧ (∀ j, ∑ i, K i j ≤ Λ) := by
  cases kind
  · exact signed_actual_visit_rows L A Λ Z S hS hw hΛ
  · simpa only [signedRetainedEdge,pow_one] using
      signed_suffix_mask_rows L P Bs T pad Cf cf A Λ h hw Z S hS hΛ 1 le_rfl
  · exact signed_suffix_mask_rows L P Bs T pad Cf cf A Λ h hw Z S hS hΛ 2 (by decide)
  · apply signed_masked_kernel_rows L.I.a Z A Λ S hS hΛ _
    · intro i j
      exact le_min zero_le_one (coarseB_nonneg _ _ _ _ _)
    · intro i j
      rw [coarseBcap,← coarseB_eq L.I.a Z i j]
      exact signed_full_le_bplus _ (by have := h.two; omega) Z i j

theorem signed_retained_edge_le_kernel {F : Pred} {N : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf A Λ : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    (hL : L.Ok F Λ) (hpad : scTau N ≤ pad/2) (hA : 0 ≤ A)
    (Z : Config N) (S : Finset (Fin N)) (hS : F.Coarse L.I.a Z A Λ S)
    (kind : SignedEdgeKind) (i j : Fin N) :
    signedRetainedEdge (F:=F) L A Z S kind i j ≤ signedEdgeKernel F L A Cf kind (Z i) (Z j) := by
  cases kind
  · unfold signedRetainedEdge signedVisitRow
    split_ifs with hret
    · obtain ⟨hi,hj,hv⟩ := hret
      have hN : (0:ℝ) < N := by exact_mod_cast (show 0<N by have := h.two; omega)
      have hR : 0 < scRf N := by unfold scRf powScale; positivity
      have hU : 0 < logScale N^2 := by
        obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hl,_⟩ := coarse_scale_bounds N h.two
        positivity
      have hc : coarseEncounter F N L.I.a ((A+1)*scRf N) (logScale N^2) Cf (Z i) (Z j) := by
        apply coarseEncounter_of_visit L.I.a ((A+1)*scRf N) (logScale N^2) P Bs T pad Cf cf
          h hpad (by positivity) hU (Z i) (Z j) (hS.speed i hi) (hS.speed j hj)
        obtain ⟨u,hu,hux⟩ := hv.2.2
        have hu' := signed_suffix_subset hL hu
        exact ⟨u, ⟨hu'.1, by linarith [hu'.2,h.ok.length]⟩,
          hux.trans (mul_le_mul_of_nonneg_right (by linarith) hR.le)⟩
      simp [signedEdgeKernel,coarseSlow,hc]
    · exact (signed_edge_kernel_cap F L A Cf .visit _ _).1
  · unfold signedRetainedEdge signedReceiverMask
    split_ifs
    · exact le_rfl
    · exact (signed_edge_kernel_cap F L A Cf .suffix _ _).1
  · unfold signedRetainedEdge signedReceiverMask
    split_ifs
    · exact le_rfl
    · exact (signed_edge_kernel_cap F L A Cf .diagonal _ _).1
  · unfold signedRetainedEdge signedReceiverMask
    split_ifs
    · exact le_rfl
    · exact (signed_edge_kernel_cap F L A Cf .full _ _).1

end ChaosF.S7
