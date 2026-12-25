module

public import ChaosF.Section9.Proofs.LngAForceTests
public import ChaosF.Section9.Proofs.LngAReadyBox
public import ChaosF.Section9.Proofs.LngAReadyGrid
public import ChaosF.Section9.Proofs.LngAReadySample
public import ChaosF.Section4.Proofs.TestedAnd

/-! # Readiness at every long-block start -/

@[expose] public section

namespace ChaosF.Proofs

open S9

theorem lngA_ready_tested (T pad Cf cf a : ℝ) (ha : 0 < a) (m₁ : ℕ) (κ₀ : ℝ)
    (hκ₀ : 0 < κ₀) (𝒵₀ : Finset ℝ) (h𝒵 : ∀ x ∈ 𝒵₀, 0 < x) :
    ∃ P : Pm, P.Big m₁ κ₀ 𝒵₀ ∧ ∃ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → Tested (N := N) E a mt fun Z te =>
        ∀ g < nSteps (longLen T N) te, ∃ (k : ℝ) (O : Finset (Fin N)),
          (O.card : ℝ) ≤ P.γ / 4 * k ∧ Ready P (longBlock E Z te g k O) T pad Cf cf E.f := by
  obtain ⟨mc,C,_,mf,Nf,hf⟩ := lngA_force_tests T pad Cf cf (a+1) (by linarith)
  obtain ⟨P,hP,hm,hC,hCR,Ns,hs⟩ :=
    lngA_ready_sample T pad Cf cf (a+1+1) (by linarith) m₁ κ₀ hκ₀ 𝒵₀ h𝒵 mc C
  obtain ⟨Nb,hb⟩ := lngA_ready_box T pad Cf cf (a+1+1) (by linarith)
  obtain ⟨mg,Ng,hg⟩ := lngA_ready_grid (T := T) (a := a+1) (pad := pad) (Cf := Cf)
    (cf := cf) hP hCR
  refine ⟨P,hP,max mg mf + 1,max (max Ns Nb) (max Ng Nf),?_⟩
  intro E hE hT N hn hN
  subst T
  have hs' := hs E.f hE.data E.φ hE.flow E.β hE.beta N (by omega) hN
  have hb' := hb E.f hE.data N (by omega) hN
  have hg' := hg E hE rfl N (by omega) hN hs' hb'
  have hf' := hf E hE rfl N (by omega) hN
  have hp : 1 ≤ likelihoodScale N :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [eta])
  obtain ⟨S,G,hS,hG,h⟩ := tested_and_proof hN (a := a) le_rfl hg' hf' hp
  refine ⟨S,G,hS,hG,?_⟩
  intro te hte Z hZ hgood g hstep
  obtain ⟨hgrid,hforce⟩ := h te hte Z hZ hgood
  exact hgrid g hstep (hforce P hm hC g hstep)

end ChaosF.Proofs
