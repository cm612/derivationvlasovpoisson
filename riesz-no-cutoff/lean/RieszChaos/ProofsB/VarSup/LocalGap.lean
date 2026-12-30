module

public import RieszChaos.ProofsB.VarSup.LocalEntry
public import RieszChaos.ProofsB.VarSup.EncounterIndex
public import RieszChaos.ProofsB.VarSup.FisherGap

/-! # The supercritical gap for the actual centred directions on a local frame -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Metric
open scoped ENNReal InnerProduct

noncomputable def varSupGridLp (μ : Measure Phase) [IsFiniteMeasure μ]
    (m : ℕ) (i : Fin (varSupDim m)) : Lp ℝ 2 μ :=
  varSupBumpLp μ m (varSupSite m i)

/-- The window is fixed before choosing the scale and the profile.
Only the reference Gram error and an upper spectral bound are needed
in addition to the local physical estimates. -/
theorem varSup_local_gap {α κ : ℝ} (hα : 2 < α ∧ α < 3) (hκ : 0 < κ+1)
    (L H E S : ℝ) (hL : 0 ≤ L) (hH : 0 ≤ H) (hE : 0 ≤ E) (hS : 0 ≤ S) :
    ∃ δ ∈ Ioc 0 (κ+1), ∀ (d : VarSupDirections) (B c F T C K : ℝ),
    1 ≤ B → 0 < c → 0 < F → T ∈ Ioc 0 δ → 0 ≤ C →
    ∃ g : ℝ, 0 < g ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 1 ≤ m →
    ∀ {f : ℝ → Phase → ℝ} [IsFiniteMeasure (vlasovMeasure f 0)]
      (D : LinearisedPropagatorData α κ f), VarSupLocal α κ L H E S f →
    ∀ t ∈ Icc (T/2) T, VarSupWindow d α t E S B c F f D.Φ →
    (∀ z ∈ closedBall (0 : Phase) (2*10+5), c ≤ f 0 z) →
    ∀ A : Matrix (Fin (varSupDim m)) (Fin (varSupDim m)) ℝ,
    let v := varSupGridLp (vlasovMeasure f 0) m
    matrixLoewnerLE (varSupGram v) (C • 1) →
    matrixHSSq (A - varSupGram (fun i => D.Ufam t 0 (v i))) ≤ K →
    g*(m:ℝ)^(2*(α-2)) ≤ matrixHSSq (A - varSupGram v) := by
  obtain ⟨δ,hδ,M,_,hcov⟩ := varSup_local_operator hα hκ L H E S hL hH hE hS
  refine ⟨δ,hδ,?_⟩
  intro d B c F T C K hB hc hF hT hC
  obtain ⟨a,b,ha,hb,m₁,hentries⟩ := varSup_local_entries hα d B c F T hB hc hF hT.1
  obtain ⟨m₂,hgap⟩ := varSup_scale_gap hα a b (2*(K+C^2*M)) ha hb
  refine ⟨a*b^2/4,by positivity,max m₁ m₂,?_⟩
  intro m hm hm1 f inst D hf t ht hwin hlow A v hv hk
  have htδ : t ∈ Icc 0 δ := ⟨hwin.ht.1.le,ht.2.trans hT.2⟩
  have hti : t ∈ profileTimeInterval κ := ⟨htδ.1,htδ.2.trans hδ.2⟩
  obtain ⟨⟨R,hR⟩,hHS,hM⟩ := hcov hf D t htδ
  obtain ⟨hm₁,hm₂⟩ := max_le_iff.mp hm
  obtain ⟨hC₁,hC₂,_⟩ := varSup_sites_spec hm1
  obtain ⟨s,hs,hs',he⟩ := hentries m hm₁ hm1 (varSupSites m) hC₁ hC₂ D hf ht.1 hti hwin hlow hR
  obtain ⟨u,hu,hu'⟩ := varSup_reindex s hs
  have hframe := varSup_gram_frame v C hC hv
  have hcomp := (varSup_compression v C hC hframe _ hHS).trans
    (mul_le_mul_of_nonneg_left hM (sq_nonneg C))
  refine hgap m hm₂ (varSupMatrix v (-J_t D.Tfam t)) _ u (by rw [hu]; exact hs') ?_
    (varSup_gram_error v (D.Ufam t 0) (J_t D.Tfam t) _ K (C^2*M) hk hcomp)
  intro p hp
  change _ ≤ |inner ℝ (v p.1) (-(J_t D.Tfam t (v p.2)))|
  rw [inner_neg_right, abs_neg]
  exact (he _ (hu' p hp)).trans (le_abs_self _)

end RieszChaos.ProofsB
