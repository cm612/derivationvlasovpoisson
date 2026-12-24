module

public import RieszChaos.Proofs.BeStaticHB
public import RieszChaos.Proofs.BeMoments
public import RieszChaos.Proofs.BeTriple

/-!
# Integrability on triple products and on distinct triples of the sample (FILE 3)

`G(x, (y, z))` integrable on `μ ⊗ (μ ⊗ μ)` when `G(x, z)` is integrable on `μ ⊗ μ`, and the
integrability of `ω ↦ G(ω i, (ω j, ω k))` on the i.i.d. sample for distinct `i, j, k`.
-/

@[expose] public section

open MeasureTheory Finset

namespace RieszChaos.Proofs

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem bs_integrable_triple_of_pair {G : X → X → ℝ} (hG : Measurable (fun p : X × X => G p.1 p.2))
    (hGI : Integrable (fun p : X × X => G p.1 p.2) (μ.prod μ)) :
    Integrable (fun q : X × (X × X) => G q.1 q.2.2) (μ.prod (μ.prod μ)) := by
  have hm : Measurable (fun q : X × (X × X) => G q.1 q.2.2) :=
    hG.comp (measurable_fst.prodMk measurable_snd.snd)
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · filter_upwards [hGI.prod_right_ae] with x hx
    exact hx.comp_snd μ
  · have key : ∀ x : X, ∫ p : X × X, ‖G x p.2‖ ∂(μ.prod μ) = ∫ z, ‖G x z‖ ∂μ := by
      intro x
      rw [integral_fun_snd (μ := μ) (ν := μ) (fun z => ‖G x z‖)]
      simp
    exact (hGI.norm.integral_prod_left).congr (Filter.Eventually.of_forall fun x => (key x).symm)

theorem bs_integrable_triple_pi {N : ℕ} {G : X × (X × X) → ℝ} (hG : Measurable G)
    (hGI : Integrable G (μ.prod (μ.prod μ))) {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) :
    Integrable (fun ω : Fin N → X => G (ω i, (ω j, ω k))) (Measure.pi fun _ : Fin N => μ) := by
  set p : Fin 3 → Fin N := ![i, j, k] with hp
  have hinj : Function.Injective p := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [hp]
  have hT := be_map_tuple (μ := μ) (N := N) (n := 3) (p := p) hinj
  have hTm : Measurable (fun ω : Fin N → X => fun a : Fin 3 => ω (p a)) :=
    by
      apply measurable_pi_lambda
      intro a
      exact measurable_pi_apply (p a)
  have hTri : Measurable (fun x : Fin 3 → X => (x 0, x 1, x 2)) :=
    (measurable_pi_apply 0).prodMk ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2))
  set F3 : (Fin 3 → X) → ℝ := fun x => G (x 0, (x 1, x 2)) with hF3def
  have hF3m : Measurable F3 := hG.comp hTri
  have hF3 : Integrable F3 (Measure.pi fun _ : Fin 3 => μ) := by
    have h1 : Integrable G (Measure.map (fun x : Fin 3 → X => (x 0, x 1, x 2))
        (Measure.pi fun _ : Fin 3 => μ)) := by
      rw [be_map_triple]; exact hGI
    exact (integrable_map_measure hG.aestronglyMeasurable hTri.aemeasurable).1 h1
  have hF3' : Integrable F3 (Measure.map (fun ω : Fin N → X => fun a : Fin 3 => ω (p a))
      (Measure.pi fun _ : Fin N => μ)) := by
    rw [hT]; exact hF3
  have hres := (integrable_map_measure hF3m.aestronglyMeasurable hTm.aemeasurable).1 hF3'
  refine hres.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp [hF3def, hp]

end RieszChaos.Proofs
