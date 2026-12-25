module
public import ChaosF.Section7.Proofs.W1HatRepeatedReady
public import ChaosF.Section7.Proofs.ArrHatDefs

@[expose] public section
namespace ChaosF.Proofs
open Set Finset S6 S7 Classical

/-- The second propagation field, with the actual translated visits
and the common fixed past list. The denominator and powers in its
conclusion coincide with the frozen PropSums.repeated. -/
theorem w1_hat_prop_repeated (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf κ a : ℝ) (hκ : 1≤κ) (ha : 0<a) (χ : ℝ→ℝ) (hχ : RadialCutoff χ) :
    arr_hat_On P Bs T pad Cf cf a χ
      (fun {N} F L Z Y _ A _ S₀ S=>∀ z∈Icc (F.E.ε N) (scRho N),
        ∑ i∈S,∑ j∈S.erase i,Ww F L false Z Y κ z (Icc L.I.b L.T') i j*
          ∑ k∈(S.erase i).erase j,Tw F L false Z (Icc F.α F.θ) i k*
            (bn F L false Z S₀ i k+bn F L false Z S₀ j k)≤
          A*(N*scTau N*(charge N*scTau N+charge N*scTau N*L.I.h/scRf N))) := by
  intro Cl ml Ct mt
  exact w1_hat_repeated_field P hP Bs T pad Cf cf κ a Cl ml Ct mt hκ ha χ hχ

end ChaosF.Proofs
