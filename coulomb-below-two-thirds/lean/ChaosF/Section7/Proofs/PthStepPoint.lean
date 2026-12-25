module

public import ChaosF.Section7.Proofs.PthStepPhysical
public import ChaosF.Section7.Proofs.PthStepMarker
public import ChaosF.Section7.Proofs.PthStepSmall
public import ChaosF.Section7.Proofs.PthStepTwo

/-! # Regular forces and the change of time origin on the step -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set

theorem pth_step_point {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ)
    {K c : ℝ} {S : Finset (Fin N)} (hN : 2 ≤ N)
    (hsetup : ∀ back, F.Setup (L.I.from' back) P Bs T pad Cf cf N)
    (hP : P.Ok) (hok : L.Ok F Λ) (hz : F.E.Solution Z) (hc : c ≤ 1/8)
    {i j k : Fin N} (ha : Active F L Z i j) (hr : RegPair F L Z K c S i j)
    (hk : k ∈ (S.erase i).erase j) (back : Bool) (t : ℝ) (ht : t ∈ Icc L.I.a L.I.b) :
    let x := (Z t i).1 - (Z t k).1
    let X := (F.rel (L.I.from' back) (Z (L.I.from' back)) i k t).1
    let B := 16 * max 1 (Bs 1) * (L.I.h * (dvv F L Z i + dvv F L Z k)) *
      ((scRf N + ‖X‖)^3)⁻¹
    ‖F.E.K N x - F.KR X‖ ≤ B ∧
      ‖F.KR (F.rel L.I.a (Z L.I.a) i k t).1 - F.KR (F.rel L.I.b (Z L.I.b) i k t).1‖ ≤ B := by
  intro x X B
  have hR : 0 < scRf N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hk' : k ∈ (Finset.univ.erase i).erase j := by
    obtain ⟨hkj,hki⟩ := Finset.mem_erase.mp hk
    exact Finset.mem_erase.mpr ⟨hkj,Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp hki).1,Finset.mem_univ _⟩⟩
  have hsmall (b : Bool) := pth_step_small hN hok hc hr hk b t ht
  have hdist (b : Bool) := pth_step_physical F L Z P Bs T pad Cf cf Λ hN
    (hsetup false) hok hz b i k t ht
    (pth_step_marker F L Z P Bs T pad Cf cf Λ hN b (hsetup b) hP hok (ha b).2 hk' t ht)
    ((hsmall b).trans (by linarith [norm_nonneg (F.rel (L.I.from' b) (Z (L.I.from' b)) i k t).1]))
  have hX : X = (F.rel L.I.a (Z L.I.a) i k t).1 ∨ X = (F.rel L.I.b (Z L.I.b) i k t).1 := by
    cases back
    · exact Or.inl rfl
    · exact Or.inr rfl
  rw [show F.E.K N x = F.KR x from (hdist back).2]
  exact pth_step_two (hsetup back).ok.trunc hR hX (hdist false).1 (hdist true).1 (hsmall back)

end ChaosF.Proofs
