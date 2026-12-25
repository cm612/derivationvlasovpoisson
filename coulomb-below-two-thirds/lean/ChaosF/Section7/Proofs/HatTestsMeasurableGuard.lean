module

public import ChaosF.Section7.Proofs.HatTestsEligible
public import ChaosF.Section7.RestartDefs

/-! # A measurable scalar guard containing all eligible survivor pairs -/

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set S6 S7

/-- The suffix row is measured on the coarse law alone. -/
theorem hat_tests_bw_meas {F : Pred} {N : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    {Λ : ℝ} (hL : L.Ok F Λ) (i j : Fin N) :
    Measurable (fun Zh : Config N => F.Bw L.I.a Zh (Icc L.I.b L.T') i j) := by
  let V := fun p : Config N × ℝ => ((scRf N + ‖(xvRel (F := F) L.I.a i j p).1‖)^3)⁻¹
  have hV : Measurable V := (((xv_rel_meas L.I.a i j P Bs T pad Cf cf h).fst.norm.const_add _).pow_const _).inv
  have hInt : Measurable (fun Zh => ∫ u in Icc L.I.b L.T', V (Zh,u)) :=
    (hV.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Icc L.I.b L.T'))).measurable
  have he : (fun Zh : Config N => F.Bw L.I.a Zh (Icc L.I.b L.T') i j) =
      fun Zh => charge N * scTau N * ∫ u in Icc L.I.b L.T', V (Zh,u) := by
    funext Zh
    unfold Pred.Bw
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    dsimp only [V]
    rw [xv_rel_eq L.I.a i j (Zh,t)
      ⟨h.ok.start.trans (hL.start.trans (hL.order.trans ht.1)),ht.2.trans (hL.stop.trans h.ok.stop)⟩]
  rw [he]
  exact measurable_const.mul hInt

/-- The measurable mask does not select a survivor canonically. Every
pair on any valid survivor already satisfies its scalar row conditions. -/
theorem hat_tests_row_mask_meas {F : Pred} {N : ℕ} (L : Restart N)
    (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    {Λ : ℝ} (hL : L.Ok F Λ) (i j : Fin N) (K : ℝ) :
    MeasurableSet {Zh : Config N |
      (∃ ξ : Fin N → Pos, (∀ k, ‖ξ k‖ ≤ 1) ∧ F.mult L.I.a (shift Zh ξ) i j ≠ 0) →
      ∑ k ∈ (Finset.univ.erase i).erase j,
        (F.Bw L.I.a Zh (Icc L.I.b L.T') i k + F.Bw L.I.a Zh (Icc L.I.b L.T') j k) ≤ K} := by
  let E := {Zh : Config N | ∃ ξ : Fin N → Pos, (∀ k, ‖ξ k‖ ≤ 1) ∧
    F.mult L.I.a (shift Zh ξ) i j ≠ 0}
  let g := fun Zh : Config N => ∑ k ∈ (Finset.univ.erase i).erase j,
    (F.Bw L.I.a Zh (Icc L.I.b L.T') i k + F.Bw L.I.a Zh (Icc L.I.b L.T') j k)
  have hE : MeasurableSet E := hat_tests_eligible_meas L.I.a P hP Bs T pad Cf cf h i j
  have hg : Measurable g := Finset.measurable_sum _ (fun k _ =>
    (hat_tests_bw_meas L P Bs T pad Cf cf h hL i k).add (hat_tests_bw_meas L P Bs T pad Cf cf h hL j k))
  have he : {Zh : Config N |
      (∃ ξ : Fin N → Pos, (∀ k, ‖ξ k‖ ≤ 1) ∧ F.mult L.I.a (shift Zh ξ) i j ≠ 0) →
      ∑ k ∈ (Finset.univ.erase i).erase j,
        (F.Bw L.I.a Zh (Icc L.I.b L.T') i k + F.Bw L.I.a Zh (Icc L.I.b L.T') j k) ≤ K} =
      Eᶜ ∪ {Zh | g Zh ≤ K} := by
    ext Zh
    change (Zh ∈ E → g Zh ≤ K) ↔ ¬ Zh ∈ E ∨ g Zh ≤ K
    tauto
  rw [he]
  exact hE.compl.union (measurableSet_le hg measurable_const)

end ChaosF.Proofs
