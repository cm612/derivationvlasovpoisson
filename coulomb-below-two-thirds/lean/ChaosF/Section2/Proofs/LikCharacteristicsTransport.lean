module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section2.LikelihoodDefs
public import RepulsiveChaos.Infra.Flow.Reference

/-! # Part F, Section 2: the characteristics transport the product law (`Coulomb-739.tex` L427-429, node F-L3)

Proof of `characteristics_transport`.  Any `ReferenceFlow` agrees with the reference flow of Part D on the padded window
(time-dependent ODE uniqueness, for a fixed issuing time and a fixed initial point: Part D's `reference_local_unique`
restricted to one curve at a time), so it transports the one-mark law `f_t dz` to `f_s dz` (Part D's
`referenceFlow_exists`), and the product of one-mark transports is the product transport (`Measure.pi_map_pi`).
Helper prefix `lk_ct_`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set
open RepulsiveChaos

/-- ODE uniqueness for one characteristic curve, issued at the time `t` from `z`, on a window `(a,b)` of the padded
interval.  Only the curves issued at `t` and `z` enter. -/
lemma lk_ct_unique {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C c f)
    {a b : ℝ} {ψ ψ' : ℝ → ℝ → Phase → Phase}
    (ha : a ∈ paddedWindow T pad) (hb : b ∈ paddedWindow T pad) {t : ℝ} {z : Phase}
    (hself : ψ t t z = z) (hself' : ψ' t t z = z)
    (hd : ∀ s ∈ Ioo a b, HasDerivAt (fun u => ψ u t z) ((ψ s t z).2, E f s (ψ s t z).1) s)
    (hd' : ∀ s ∈ Ioo a b, HasDerivAt (fun u => ψ' u t z) ((ψ' s t z).2, E f s (ψ' s t z).1) s)
    {s : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    ψ s t z = ψ' s t z := by
  let K : NNReal := max 1 ⟨C, hf.C_pos.le⟩
  have hL (u : ℝ) (hu : u ∈ Ioo a b) : LipschitzWith K (CoulombCutoff.vlasovField (E f) u) := by
    have hpad : u ∈ paddedWindow T pad := ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩
    have h := CoulombCutoff.lipschitzWith_vlasovField (G := fun _ => E f u)
      (fun _ => dns_reference_field_lip hf u hpad) u
    exact h
  exact ODE_solution_unique_of_mem_Ioo (K := K) (v := CoulombCutoff.vlasovField (E f)) (s := fun _ => univ)
    (fun u hu => (hL u hu).lipschitzOnWith) ht
    (fun u hu => ⟨hd u hu, mem_univ _⟩)
    (fun u hu => ⟨hd' u hu, mem_univ _⟩)
    (by rw [hself, hself']) hs

/-- Any `ReferenceFlow` coincides on the padded window with Part D's reference flow. -/
lemma lk_ct_eq_reference {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C c f)
    {φ φD : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) (hφD : ReferenceFlow T pad f φD)
    {s t : ℝ} (hs : s ∈ paddedWindow T pad) (ht : t ∈ paddedWindow T pad) :
    φ s t = φD s t := by
  funext z
  obtain ⟨a, b, ha, hb, _, hsI, htI⟩ := dns_reference_window_pair hf.toDensData hs ht
  have hW : ∀ u ∈ Ioo a b, u ∈ paddedWindow T pad := fun u hu =>
    ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩
  exact lk_ct_unique hf ha hb (hφ.self t ht z) (hφD.self t ht z)
    (fun u hu => hφ.deriv t ht u (hW u hu) z)
    (fun u hu => hφD.deriv t ht u (hW u hu) z) hsI htI

/-- **F-L3**, the Vlasov characteristics transport the product law (L427-429), in both time directions: a test at the time `s` on the characteristics issued
at the time `t` from independent marks is a test under `G_s`. -/
theorem characteristics_transport_proof {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C c f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) (N : ℕ) {s t : ℝ} (hs : s ∈ paddedWindow T pad) (ht : t ∈ paddedWindow T pad) :
    MeasurePreserving (fun Z : Config N => fun i => φ s t (Z i)) (productLaw f t N) (productLaw f s N) := by
  have hR := hf
  obtain ⟨φD, hφD, hD⟩ := dns_referenceFlow_exists hR
  have heq : φ s t = φD s t := lk_ct_eq_reference hR hφ hφD hs ht
  have hmap : (CoulombCutoff.initialMeasure (f t)).map (φ s t) = CoulombCutoff.initialMeasure (f s) := by
    rw [heq]
    exact (hD s hs t ht).2
  have hc : Continuous (φ s t) := continuousOn_univ.mp
    (hφ.joint_continuous.comp
      ((continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn)
      (fun z _ => ⟨hs, ht, mem_univ z⟩))
  haveI : IsProbabilityMeasure (CoulombCutoff.initialMeasure (f s)) := (dns_markLaw_facts hR.toDensData s hs).1
  have hSigma : ∀ _ : Fin N, SigmaFinite ((CoulombCutoff.initialMeasure (f t)).map (φ s t)) := fun _ => by
    rw [hmap]
    infer_instance
  refine ⟨Measurable.of_eval (fun i => hc.measurable.comp (measurable_pi_apply i)), ?_⟩
  change (Measure.pi (fun _ : Fin N => CoulombCutoff.initialMeasure (f t))).map (fun Z i => φ s t (Z i)) =
    Measure.pi (fun _ : Fin N => CoulombCutoff.initialMeasure (f s))
  rw [Measure.pi_map_pi (hμ := hSigma) (fun _ => hc.measurable.aemeasurable)]
  simp only [hmap]

end ChaosF.Proofs
