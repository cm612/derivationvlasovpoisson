module

public import ChaosF.Section7.Proofs.ArrHatResample
public import ChaosF.Section7.Proofs.ArrProbeIndependent

/-! Pair coordinates of a resampled matching have the product law with frozen second endpoints. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory ProbabilityTheory Set S6 Classical

theorem arr_hat_mix_bound {N k : ℕ} (M : Fin k → Fin N × Fin N) (hM : IsMatching M)
    (μ : Fin N → Measure Pos) [∀ i, IsProbabilityMeasure (μ i)]
    (hu : ∀ i, ∀ᵐ x ∂μ i, ‖x‖ ≤ 1) (ξ : Fin N → Pos) (hξ : ∀ i, ‖ξ i‖ ≤ 1)
    (A : Set (Fin N → Pos)) (hA : MeasurableSet A) :
    Measure.pi μ {η | arr_hat_mix (Finset.univ.image (fun e => (M e).1)) ξ η ∈ A} ≤
      (Measure.pi fun e => (μ (M e).1).prod (Measure.dirac (ξ (M e).2)))
        {ω | glue M ξ ω ∈ A} := by
  let f (e : Fin k) := (M e).1
  let g (e : Fin k) := (M e).2
  let S := Finset.univ.image f
  let P := Measure.pi μ
  let ν (e : Fin k) := (μ (f e)).prod (Measure.dirac (ξ (g e)))
  let pair (η : Fin N → Pos) (e : Fin k) := (η (f e), ξ (g e))
  have hf : Function.Injective f := fun e e' he =>
    Sum.inl.inj (hM (show (Sum.elim f g) (.inl e) = (Sum.elim f g) (.inl e') from he))
  have hind : iIndepFun (fun (i : Fin N) (η : Fin N → Pos) => η i) P :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hselect : MeasurePreserving (fun η : Fin N → Pos => fun e => η (f e)) P
      (Measure.pi fun e => μ (f e)) := by
    refine ⟨measurable_pi_iff.mpr (fun e => measurable_pi_apply (f e)), ?_⟩
    rw [(hind.precomp hf).map_fun_eq_pi_map (fun e => (measurable_pi_apply (f e)).aemeasurable)]
    congr 1
    funext e
    exact (measurePreserving_eval μ (f e)).map_eq
  have hpair : MeasurePreserving pair P (Measure.pi ν) := by
    have hpoint (e : Fin k) : MeasurePreserving (fun x : Pos => (x, ξ (g e))) (μ (f e)) (ν e) :=
      ⟨measurable_id.prodMk measurable_const, (Measure.prod_dirac _).symm⟩
    exact (measurePreserving_pi (fun e => μ (f e)) ν hpoint).comp hselect
  have hclip : Measurable clip :=
    Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id measurable_const
  have hglue : Measurable (glue M ξ) := by
    apply measurable_pi_iff.mpr
    intro i
    unfold glue
    split_ifs
    · exact hclip.comp (measurable_pi_apply _).fst
    · exact hclip.comp (measurable_pi_apply _).snd
    · exact measurable_const
  have hunit : ∀ᵐ η ∂P, ∀ i, ‖η i‖ ≤ 1 := ae_all_iff.mpr fun i =>
    (measurePreserving_eval μ i).quasiMeasurePreserving.ae (hu i)
  have heq : ∀ᵐ η ∂P, arr_hat_mix S ξ η = glue M ξ (pair η) := by
    filter_upwards [hunit] with η hη
    funext i
    unfold glue
    split_ifs with h₁ h₂
    · have he : f h₁.choose = i := h₁.choose_spec.symm
      have hi : i ∈ S := Finset.mem_image.mpr ⟨h₁.choose, Finset.mem_univ _, he⟩
      simp only [arr_hat_mix, ite_eq_left hi, pair, clip, ite_eq_left (hη _), he]
    · have hi : i ∉ S := by
        intro h
        obtain ⟨e, _, he⟩ := Finset.mem_image.mp h
        exact h₁ ⟨e, he.symm⟩
      have he : g h₂.choose = i := h₂.choose_spec.symm
      simp only [arr_hat_mix, ite_eq_right hi, pair, clip, ite_eq_left (hξ _), he]
    · have hi : i ∉ S := by
        intro h
        obtain ⟨e, _, he⟩ := Finset.mem_image.mp h
        exact h₁ ⟨e, he.symm⟩
      simp only [arr_hat_mix, ite_eq_right hi, clip, ite_eq_left (hξ _)]
  have hmeas := hA.preimage hglue
  change P {η | arr_hat_mix S ξ η ∈ A} ≤ _
  calc
    _ = P (pair ⁻¹' (glue M ξ ⁻¹' A)) := by
      apply measure_congr
      filter_upwards [heq] with η hη
      exact iff_of_eq (congrArg (fun ω => ω ∈ A) hη)
    _ = _ := hpair.measure_preimage hmeas.nullMeasurableSet
    _ ≤ _ := le_rfl

end ChaosF.Proofs
