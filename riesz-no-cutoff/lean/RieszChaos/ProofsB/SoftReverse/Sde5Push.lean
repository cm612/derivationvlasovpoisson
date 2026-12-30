module

public import RieszChaos.ProofsB.SoftReverse.Sde5Proj
public import RieszChaos.ProofsB.E4Inc.E4TripleProjection

/-! # Change of variables and the pair projection of `indeT` (prefix `sde5_`, P3 part 2)

The pull-back `z = Φ s 0 ζ` turns the physical pair projection into the kernel `sdyW`, and the
symmetrisation of `indeT` gives `indeT q = -pairKernelAverage (sdeTQ μ W s Q)`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.SoftUniform

/-- Change of variables from time `s` to time `0`: `∫ F dν_s = ∫ F(Φ_{s,0} ζ) dμ`. -/
lemma sde5_push_integral {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hD : SdyData C d T χ g Φ) {s : ℝ}
    (hs : s ∈ softTimeInterval T) (F : Phase → ℝ) (hF : Measurable F) :
    ∫ x, F x ∂(vlasovMeasure g s) = ∫ ζ, F (Φ s 0 ζ) ∂(vlasovMeasure g 0) := by
  have hmp := hD.frame.pushes_measure s hs
  have hm : Measurable (fun ζ : Phase => Φ s 0 ζ) :=
    (sdk_flow_contDiff hD hs).continuous.measurable
  rw [← hmp.map_eq, integral_map hm.aemeasurable hF.aestronglyMeasurable]

/-- Measurability of the transported kernel in its first mark. -/
lemma sde5_Qs_measurable_fst {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hD : SdyData C d T χ g Φ) {s : ℝ}
    (hs : s ∈ softTimeInterval T) {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) (y : Phase) :
    Measurable (fun x : Phase => sde5Qs Φ s Q x y) := by
  have hc := (sde5_Qs_contDiff hD hs hQ).continuous
  have h2 : Continuous (fun x : Phase => ((x, y) : Phase × Phase)) := by fun_prop
  have h3 := (hc.comp h2).measurable
  exact h3

/-- The pair projection of the physical velocity gradient, pulled back to time `0`. -/
theorem sde5_pair_pull {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hD : SdyData C d T χ g Φ) {s : ℝ}
    (hs : s ∈ softTimeInterval T) {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) {MQ : ℝ}
    (hQv : ∀ z w : Phase, |Q z w| ≤ MQ)
    (hQd : ∀ p : Phase × Phase, ‖fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p‖ ≤ MQ)
    (y w : Phase) :
    ∫ x : Phase, ⟪beG (sde5Qs Φ s Q) x y, regularisedForceKernel 2 χ d g s x w⟫_ℝ
        ∂(vlasovMeasure g s)
      = -∫ ζ : Phase, Q ζ (Φ 0 s y) * sdyW χ d g Φ s ζ (Φ 0 s w) ∂(vlasovMeasure g 0) := by
  rw [sde5_pair_ibp hD hs hQ hQv hQd y w]
  congr 1
  have h1 := sde5_Qs_measurable_fst hD hs hQ y
  have h2 : Measurable (fun x : Phase => ((x, w) : Phase × Phase)) := by fun_prop
  have h3 := (sde5_regLin_measurable hD hs).comp h2
  have hF0 := h1.mul h3
  have hF : Measurable (fun x : Phase => sde5Qs Φ s Q x y * regularisedLinearisedKernel 2 χ d g s x w) :=
    hF0
  rw [sde5_push_integral hD hs _ hF]
  congr 1
  funext ζ
  have e1 : Φ 0 s (Φ s 0 ζ) = ζ := sde5_back_forth hD hs ζ
  have e2 : Φ s 0 (Φ 0 s w) = w := sde5_forth_back hD hs w
  unfold sde5Qs sdyW regularisedPulledBackKernel
  rw [e1, e2]

end RieszChaos.ProofsB
