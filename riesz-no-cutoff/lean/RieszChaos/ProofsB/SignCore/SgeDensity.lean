module

public import RieszChaos.ProofsB.SignCore.SgeDensityBlock
public import RieszChaos.ProofsB.SignCore.SgeDensityScale
public import RieszChaos.ProofsB.SignCore.SgeDetBridge
public import RieszChaos.ProofsB.S5.Base.S5IndependentBase
public import RieszChaos.ProofsB.SignCore.SgmInputs
public import RieszChaos.ProofsB.SignCore.Sgq8

/-! # The density clauses in the sign data for a trial -/
@[expose] public section

namespace RieszChaos.ProofsB

open Set Metric
open scoped ContDiff

private noncomputable def sgeDensityMark {D : CutTrial} {r N₀ : ℕ}
    (p : SgmPar D r N₀) (e : Fin r) : SgmX r →L[ℝ] Phase :=
  (unscalePhaseCLM (signBPrime D.row p.N) (signH D.row p.N)).comp
    ((ContinuousLinearMap.proj e).comp (sgeDetInput r))

private theorem sge_density_mark_apply {D : CutTrial} {r N₀ : ℕ}
    (p : SgmPar D r N₀) (e : Fin r) (x : SgmX r) :
    sgeDensityMark p e x = unscalePhase (signBPrime D.row p.N) (signH D.row p.N) (sgmPt x e) := by
  rw [sgeDensityMark, ContinuousLinearMap.comp_apply, unscalePhaseCLM_apply]
  congr 1
  exact phaseBasis.equivFun_symm_apply (fun a => x (e, a))

private theorem sge_density_mark_single {D : CutTrial} {r N₀ : ℕ}
    (p : SgmPar D r N₀) (e : Fin r) (d : Fin r × SgmK) :
    sgeDensityMark p e (Pi.single d 1) =
      unscalePhase (signBPrime D.row p.N) (signH D.row p.N)
        ((Pi.single d.1 (phaseBasis d.2) : Fin r → Phase) e) := by
  rcases d with ⟨i,a⟩
  simp only [sgeDensityMark, ContinuousLinearMap.comp_apply, sge_det_input_single,
    ContinuousLinearMap.proj_apply, unscalePhaseCLM_apply]

def SgeLogBounds (D : CutTrial) : Prop :=
  ∀ J : ℕ, ∀ {κ : ℝ}, 0 < κ →
    (∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval D.T, (∀ z, 0 < D.F N t z) ∧
      ContDiff ℝ ∞ (D.F N t) ∧ ContDiff ℝ ∞ (fun z => Real.log (D.F N t z))) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ t ∈ profileTimeInterval D.T, ∀ z, japaneseBracket z ≤ (N : ℝ)^δ →
      ∀ j : ℕ, 1 ≤ j → j ≤ J →
        ‖iteratedFDeriv ℝ j (fun w => Real.log (D.F N t w)) z‖ ≤ C * (N : ℝ)^κ

theorem sge_density (D : CutTrial) (hl : SgeLogBounds D) (r M : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ₀ ∈ Set.Ioc 0 δ₁, ∀ δ : ℝ, ∀ m N₀ : ℕ,
    (∀ (p : SgmPar D r N₀), ∀ x ∈ sgmU δ δ₀ p,
      sgmZ p x ∈ cut_tri_good_marks D p.s p.N δ₀) →
    (∀ (p : SgmPar D r N₀), ContDiffOn ℝ ∞ (sgmL p) (sgmU δ δ₀ p)) ∧
    (∀ c : Fin r × SgmK, SgeJets (sgmU (D:=D) (r:=r) (N₀:=N₀) δ δ₀)
      (sgmW κ m) (sgmBeta κ) M {c.1} (fun p => sgqPd c (sgmL p))) := by
  obtain ⟨hsm, δ₁, hδ₁, C, hC, hjet⟩ := hl (M+1) hκ
  refine ⟨δ₁, hδ₁, fun δ₀ hδ₀ δ m N₀ hgood => ?_⟩
  let P := SgmPar D r N₀
  let a (p : P) := signBPrime D.row p.N / signH D.row p.N
  have ht (p : P) : p.s ∈ profileTimeInterval D.T :=
    ⟨p.hs.1, p.hs.2.trans (by linarith)⟩
  have ha (p : P) : 0 ≤ a p ∧ a p ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := signBPrime_le_signB_le_signH D.row D.hrow p.hN.2
    have hb := signBPrime_pos' D.row p.hN.2
    have hh := signH_pos' D.row p.hN.2
    exact ⟨div_nonneg hb.le hh.le, (div_le_one hh).2 (h₁.trans h₂)⟩
  have hj : SgePositiveJets (sgmU (D:=D) (r:=r) (N₀:=N₀) δ δ₀)
      (sgmW κ m) (sgmBeta κ) (M+1) ∅ sgmL := by
    have hfun : (sgmL : P → SgmX r → ℝ) = fun p x =>
        ∑ e, (Real.log (D.F p.N p.s (sgeDensityMark p e x)) +
          Real.log ((signBPrime D.row p.N ^ 2 / signH D.row p.N) ^ 3)) := by
      funext p x
      simp only [sgmL, sge_density_mark_apply]
    rw [hfun]
    change SgePositiveJets _ _ (fun p : P => (p.N : ℝ)^κ * a p) (M+1) ∅ _
    refine sge_density_block_jets sgeDensityMark
      (fun p => (hsm p.N p.hN.2 p.s (ht p)).2.2) ?_ ha (fun _ => by positivity) hC
      ?_ ?_ (fun p e x => sgq8_hull_one _ e) _
    · intro p e d hd
      rw [sge_density_mark_single, Pi.single_eq_of_ne hd.symm]
      simp [unscalePhase]
    · intro p e d
      rw [sge_density_mark_single]
      refine (sge_density_unscale_bound D.hrow p.hN.2 _).trans ?_
      apply mul_le_of_le_one_right (ha p).1
      by_cases hd : e = d.1
      · rw [hd]
        simpa using norm_phaseBasis_le_one d.2
      · rw [Pi.single_eq_of_ne hd]
        simp
    · intro p e x hx j h₁ h₂
      have hz : sgeDensityMark p e x = sgmZ p x (sgaRight (p.blocks e)) :=
        (sge_density_mark_apply p e x).trans
          (sgaConfig_right D.row p.blocks p.disj p.Z (sgmPt x) e).symm
      exact hjet p.N p.hN.2 p.s (ht p) _ (by
        rw [hz]
        exact ((hgood p x hx).2 _).le.trans (Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast p.hN.2) hδ₀.2)) j h₁ h₂
  refine ⟨hj.1, fun c => ?_⟩
  simpa only [show insert c.1 (∅ : Finset (Fin r)) = {c.1} by ext i; simp] using sge_positive_jets_pd
    (fun p => Metric.isOpen_thickening) hj c

#print axioms sge_density_mark_apply
#print axioms sge_density_mark_single
#print axioms sge_density

end RieszChaos.ProofsB
