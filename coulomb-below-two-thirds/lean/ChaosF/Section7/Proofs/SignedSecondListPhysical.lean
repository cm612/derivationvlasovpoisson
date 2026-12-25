module
public import ChaosF.Section7.Proofs.SignedDiagonalListPhysical
public import ChaosF.Section7.Proofs.SignedDistinctListPhysical
public import ChaosF.Section7.Proofs.SignedSecondListBudget

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 RepulsiveChaos ChaosF.Proofs Classical

/-- The complete second weighted list at the frozen outer scales, with the
diagonal and distinct-source masses kept separate until the final sum. -/
theorem signed_second_list_physical (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf a A CΛ : ℝ)
    (hpad : 0 < pad) (hCf : 0 < Cf) (hcf : 0 < cf) (ha : 0 < a) (hA : 0 < A)
    (hCΛ : 0 ≤ CΛ) (mΛ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
      (hχ : RepulsiveChaos.RadialCutoff χ) (h : F.Setup L.I.a P Bs T pad Cf cf N) (hN₀ : N₀ ≤ N)
      (hOuter : L.Outer) (Λ : ℝ) (hΛ : 1 ≤ Λ) (hΛU : Λ ≤ CΛ*logScale N^mΛ) (hL : L.Ok F Λ),
      ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => F.hatLaw N L.I.a) G ∧
        ∀ Z∈G, ∀ S : Finset (Fin N), F.Coarse L.I.a Z A Λ S →
          (charge N/scRf N^2)*(∑ e∈signedSuffixEdges (F:=F) L A Z S, (edgeDprime (F:=F) L χ Z e)^2) ≤
            C*logScale N^15*(scTau N^2*((N:ℝ)*scTau N^3*gg N)*L.sq^2) := by
  obtain ⟨Cd,hCd,Nd,hDiag⟩ := signed_diagonal_list_physical P hP Bs T pad Cf cf (a+1) A CΛ
    hpad hCf hcf (by linarith) hA hCΛ mΛ
  obtain ⟨Cs,hCs,Ns,hStar⟩ := signed_distinct_list_physical P hP Bs T pad Cf cf (a+1) A CΛ
    hpad hCf hcf (by linarith) hA hCΛ mΛ
  refine ⟨16*(Cd+Cs),by positivity,max Nd Ns,?_⟩
  intro F N L χ hχ h hN₀ hOuter Λ hΛ hΛU hL
  obtain ⟨Gd,hGd,hd⟩ := hDiag L χ hχ h ((le_max_left _ _).trans hN₀) hOuter Λ hΛ hΛU hL
  obtain ⟨Gs,hGs,hs⟩ := hStar L χ hχ h ((le_max_right _ _).trans hN₀) hOuter Λ hΛ hΛU hL
  refine ⟨Gd∩Gs,canon_inter_good h.two a _ _ _ hGd hGs,?_⟩
  intro Z hZ S hS
  let ℓ := logScale N
  let τ := scTau N
  let W := (N:ℝ)*τ^3*gg N*L.sq^2
  have hℓ : 1 ≤ ℓ := (coarse_scale_bounds N h.two).2.2.2.2.2.2.2.2.2.2.2.1
  have hW : 0 ≤ W := by unfold W τ gg charge scTau scRf powScale; positivity
  have hDom : Cd*ℓ^13*W ≤ Cd*ℓ^15*W :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hℓ (by decide : 13 ≤ (15:ℕ))) hCd.le) hW
  refine (signed_second_list_budget_of_roots (F:=F) L χ A Z S (Cd*ℓ^15*W) (Cs*ℓ^15*W)
    (fun v => (hd Z hZ.1 S hS v).trans hDom) (hs Z hZ.2 S hS)).trans_eq ?_
  unfold W τ
  ring

end ChaosF.S7
