module

public import ChaosF.Section7.Proofs.SignedPairImpulse

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6

/-- The reference-field term subtracted from the coarse impulse. -/
noncomputable def signedFieldImpulse (F : Pred) {N : ℕ} (L : Restart N) (z : Phase) : Phase :=
  let E := fun u => ChaosF.E F.E.f u (F.E.φ u L.I.a z).1
  (∫ u in L.I.a..L.I.b, ((L.I.b-u)/L.I.h) • E u, ∫ u in L.I.a..L.I.b, E u)

/-- Separate each impulse as a sum over its original source labels.
The reference field is subtracted after the sum, so any later projection
or splitting of sources must account for the changed mean separately. -/
theorem signed_impulse_split (F : Pred) {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (Z : Config N) (i : Fin N)
    (hcont : ∀ j, ContinuousOn (fun u => outForce χ F.E.ζ (F.E.ε N) (rr L)
      (F.rel L.I.a Z i j u).1) (uIcc L.I.a L.I.b))
    (hecont : ContinuousOn (fun u => ChaosF.E F.E.f u (F.path L.I.a Z i u).1) (uIcc L.I.a L.I.b)) :
    jimp F L χ L.I.a Z i =
      ∑ j ∈ Finset.univ.erase i, signedPairImpulse F L χ (Z i) (Z j) -
        signedFieldImpulse F L (Z i) := by
  let A := fun j u => charge N • outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a Z i j u).1
  let E := fun u => ChaosF.E F.E.f u (F.path L.I.a Z i u).1
  let w := fun u => (L.I.b-u)/L.I.h
  let S := Finset.univ.erase i
  have hA (j) : ContinuousOn (A j) (uIcc L.I.a L.I.b) :=
    (continuous_const_smul (charge N)).comp_continuousOn (hcont j)
  have hw : Continuous w := (continuous_const.sub continuous_id).div_const _
  have hI (j) : IntervalIntegrable (A j) volume L.I.a L.I.b := (hA j).intervalIntegrable
  have hIw (j) : IntervalIntegrable (fun u => w u • A j u) volume L.I.a L.I.b :=
    (hw.continuousOn.smul (hA j)).intervalIntegrable
  have hIE : IntervalIntegrable E volume L.I.a L.I.b := hecont.intervalIntegrable
  have hIEw : IntervalIntegrable (fun u => w u • E u) volume L.I.a L.I.b :=
    (hw.continuousOn.smul hecont).intervalIntegrable
  have hbr (u) :
      charge N • ∑ j ∈ S, outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a Z i j u).1 - E u =
        (∑ j ∈ S, A j u) - E u := by rw [Finset.smul_sum]
  apply Prod.ext
  · change (∫ u in L.I.a..L.I.b, w u • (charge N •
      ∑ j ∈ S, outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a Z i j u).1-E u)) =
        (∑ j ∈ S, signedPairImpulse F L χ (Z i) (Z j)).1 -
        (signedFieldImpulse F L (Z i)).1
    simp_rw [hbr,smul_sub,Finset.smul_sum]
    have hi : IntervalIntegrable (fun u => ∑ j ∈ S, w u • A j u) volume L.I.a L.I.b := by
      rw [show (fun u => ∑ j ∈ S, w u • A j u) = (∑ j ∈ S, fun u => w u • A j u) by
        funext u; rw [Finset.sum_apply]]
      exact IntervalIntegrable.sum S fun j _ => hIw j
    rw [intervalIntegral.integral_sub hi hIEw,
      intervalIntegral.integral_finsetSum (fun j _ => hIw j),Prod.fst_sum]
    rfl
  · change (∫ u in L.I.a..L.I.b, charge N •
      ∑ j ∈ S, outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a Z i j u).1-E u) =
        (∑ j ∈ S, signedPairImpulse F L χ (Z i) (Z j)).2 -
        (signedFieldImpulse F L (Z i)).2
    simp_rw [hbr]
    have hi : IntervalIntegrable (fun u => ∑ j ∈ S, A j u) volume L.I.a L.I.b := by
      rw [show (fun u => ∑ j ∈ S, A j u) = (∑ j ∈ S, A j) by
        funext u; rw [Finset.sum_apply]]
      exact IntervalIntegrable.sum S fun j _ => hI j
    rw [intervalIntegral.integral_sub hi hIE,
      intervalIntegral.integral_finsetSum (fun j _ => hI j),Prod.snd_sum]
    rfl

end ChaosF.S7
