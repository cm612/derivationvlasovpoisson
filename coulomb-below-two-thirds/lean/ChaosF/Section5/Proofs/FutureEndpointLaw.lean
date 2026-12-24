module
public import ChaosF.Section5.Proofs.FutureActualRows
public import ChaosF.Section2.Proofs.LikCharacteristicsTransport

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
open scoped ENNReal

/-- Pull a product-good test at the right endpoint back to the
issuing marks in either orientation. -/
theorem future_endpoint_law {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {N : ℕ} (I : Step N) (hI : I.InTime E.T) (a : ℝ) (G : Set (Config N))
    (hG : SampleGood a 1 (productLaw E.f I.b N) G) (back : Bool) :
    SampleGood a 1 (productLaw E.f (I.from' back) N)
      ((fun w : Config N=>fun i=>I.path E back I.b (w i)) ⁻¹' G) := by
  have hp := hE.data.pad_pos
  have hw (t : ℝ) (ht : t∈Icc I.a I.b) : t∈paddedWindow E.T pad :=
    ⟨by linarith [hI.start,ht.1],by linarith [hI.stop,ht.2]⟩
  have hf : I.from' back∈Icc I.a I.b := by cases back <;> simp [Step.from',hI.order]
  have hb : I.b∈Icc I.a I.b := ⟨hI.order,le_rfl⟩
  let F := fun w : Config N=>fun i=>I.path E back I.b (w i)
  have hF : MeasurePreserving F (productLaw E.f (I.from' back) N) (productLaw E.f I.b N) :=
    characteristics_transport_proof hE.data hE.flow N (hw _ hb) (hw _ hf)
  refine ⟨hF.measurable hG.1,?_⟩
  rw [← preimage_compl]
  calc
    _ = (productLaw E.f I.b N) Gᶜ := by rw [← hF.map_eq,Measure.map_apply hF.measurable hG.1.compl]
    _ ≤ _ := hG.2

/-- Membership in the pulled-back test is exactly membership of the
actual endpoint reference array. -/
theorem future_endpoint_membership {E : Env} {N : ℕ} (I : Step N)
    (Z : ℝ→Config N) (back : Bool) (G : Set (Config N)) :
    Z (I.from' back)∈((fun w : Config N=>fun i=>I.path E back I.b (w i)) ⁻¹' G) ↔
      I.ref E Z back I.b ∈ G := Iff.rfl
end ChaosF.Proofs
