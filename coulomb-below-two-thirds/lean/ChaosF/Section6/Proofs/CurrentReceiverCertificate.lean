module
public import ChaosF.Section6.Proofs.CurrentReceiverRows
public import ChaosF.Section6.Proofs.CurrentTcurExtension
public import ChaosF.Section5.Proofs.MidDyadicCount

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical ChaosF.S6 ChaosF.S7

/-- The row certificate to retain in the signed-current construction:
on a canonical list of protected receivers, use the deterministic
cap at twice the receiver constant. No extra degree test is needed.
The constant does not depend on the list or the realized offsets. -/
theorem current_receiver_rows_from_node (hCap : CurrentCapInput)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (hP : P.Ok)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (C : ℝ) (hC : 0≤C) (m : ℕ) :
    ∃ K : ℝ,0 < K ∧ ∃ N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N) (Λ : ℝ),
      N₀≤N→2≤N→F.Setup L.I.a P Bs T pad Cf cf N→L.Ok F Λ→L.InnerL→
      ∀ (Zh Z : Config N) (S : Finset (Fin N)) (A : ℝ) (m₁ : ℕ),
        20≤A→S⊆F.canon L.I.a Z A m₁→
        (∀ i∈S,∀ j∈S,∀ t∈Icc L.I.a L.I.b,
          ‖Tcur F L χ Zh i j t‖+L.I.h*‖deriv (Tcur F L χ Zh i j) t‖≤
            C*logScale N^m*dCur L)→
        ∀ i∈S,∑ j∈S.erase i,|currentSignedWeight F L χ Zh Z i j|≤
          K*(m₁:ℝ)*sStar2 F.E N := by
  obtain ⟨K,hK,n₀,h⟩ := hCap P Bs T pad Cf cf hP χ hχ (2*C) m
  refine ⟨2*K,by positivity,n₀,?_⟩
  intro F N L Λ hn hN hs hL hInner Zh Z S A m₁ hA hS hReceivers
  have ha : 0≤L.I.a := hs.ok.start.trans hL.start
  have hb : L.I.b≤F.E.T := hL.suffix.trans (hL.stop.trans hs.ok.stop)
  have hh : 0≤L.I.h := by rw [hInner.1]; unfold scH powScale; positivity
  have hw : 0≤logScale N := zero_le_one.trans (mid_logScale_one_le N hN)
  let D := C*logScale N^m*dCur L
  have hD : 0≤D := by unfold D dCur charge; positivity
  have hs₂ : 0≤sStar2 F.E N := by unfold sStar2 charge Env.ε coreRadius; positivity
  have hcap (i j : Fin N) (y : ℝ→Pos) (hy : ContDiff ℝ 1 y)
      (hyb : ∀ t∈Icc L.I.a L.I.b,‖y t‖+L.I.h*‖deriv y t‖≤2*D) :=
    h F N L Λ hn hs hL hInner Z i j y hy (fun t ht=>(hyb t ht).trans_eq (by unfold D; ring))
  have hrow := current_receiver_rows_of_cap F L χ Zh Z A hA m₁ S hS Λ D (K*sStar2 F.E N)
    hL hh hD (mul_nonneg hK.le hs₂)
    (fun i _ j _=>current_tcur_extension F L χ hχ Zh i j hs.env hN ha hb hL.order)
    hReceivers hcap
  intro i hi
  exact (hrow i hi).trans_eq (by ring)

end ChaosF.Proofs
