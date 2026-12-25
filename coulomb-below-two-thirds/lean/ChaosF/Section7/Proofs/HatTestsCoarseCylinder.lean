module

public import ChaosF.Section7.Proofs.HatTestsPairMean
public import ChaosF.Section7.Proofs.HatTestsPairMeas
public import ChaosF.Section6.Proofs.InitialConditional

/-! # Coarse cylinder means do not depend on the translated positions -/

@[expose] public section
namespace ChaosF.Proofs
open Set Metric MeasureTheory S6 S7
open scoped ENNReal

private theorem hat_tests_split_preserving {X : Type*} [MeasurableSpace X] {N n : ℕ} (M : Fin n → Fin N × Fin N) (hM : IsMatching M)
    (μ : Fin N → Measure X) [∀ l, IsProbabilityMeasure (μ l)] :
    MeasurePreserving
      (fun ξ : Fin N → X => ((fun l : MatchOutside M => ξ l.val), fun e => (ξ (M e).1, ξ (M e).2)))
      (Measure.pi μ) ((Measure.pi fun l : MatchOutside M => μ l.val).prod
        (Measure.pi fun e => (μ (M e).1).prod (μ (M e).2))) := by
  let I := initialIndex M hM
  let ν : (Fin n ⊕ Fin n) ⊕ MatchOutside M → Measure X := fun l => μ (I l)
  have hp := (measurePreserving_piCongrLeft (α := fun _ : Fin N => X) μ I).symm
  have hq := measurePreserving_sumPiEquivProdPi ν
  have hr := measurePreserving_sumPiEquivProdPi (fun l : Fin n ⊕ Fin n => ν (.inl l))
  have hs := (measurePreserving_arrowProdEquivProdArrow X X (Fin n)
    (fun e => μ (M e).1) (fun e => μ (M e).2)).symm
  let f : ((Fin n ⊕ Fin n) → X) → (Fin n → X × X) :=
    (MeasurableEquiv.arrowProdEquivProdArrow X X (Fin n)).symm ∘
      MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => X)
  have hf : MeasurePreserving f (Measure.pi fun l => ν (.inl l))
      (Measure.pi fun e => (μ (M e).1).prod (μ (M e).2)) := hs.comp hr
  have hg := hf.prod (MeasurePreserving.id (Measure.pi fun l : MatchOutside M => μ l.val))
  have h := (Measure.measurePreserving_swap.comp (hg.comp (hq.comp hp)))
  convert h using 1
  rfl

def hatCoarsePair (F : Pred) (N : ℕ) (s U : ℝ) (w x : Phase) : Prop :=
  ‖(F.E.φ F.α s w - F.E.φ F.α s x).2‖ ≤ 4*U ∧
    ∃ t ∈ Icc F.α F.θ, ‖(F.E.φ t s w - F.E.φ t s x).1‖ ≤ 20*scRf N

theorem hat_tests_coarse_cylinder_meas {F : Pred} {N : ℕ} (s : ℝ) (P : Prof)
    (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (U : ℝ) :
    MeasurableSet {p : Phase × Phase | hatCoarsePair F N s U p.1 p.2} := by
  have hwin : Icc F.α F.θ ⊆ paddedWindow F.E.T pad := by
    intro t ht
    exact ⟨by linarith [ht.1,h.ok.start,h.env.data.pad_pos],
      by linarith [ht.2,h.ok.stop,h.env.data.pad_pos]⟩
  have hc (t : ℝ) (ht : t ∈ Icc F.α F.θ) : Continuous (fun w : Phase => F.E.φ t s w) :=
    (coarse_reference_transport h.env.data h.env.flow (hwin h.mem) (hwin ht)).1
  have hct (w : Phase) : ContinuousOn (fun t => F.E.φ t s w) (Icc F.α F.θ) :=
    fun t ht => (h.env.flow.deriv s (hwin h.mem) t (hwin ht) w).continuousAt.continuousWithinAt
  let d (t : ℝ) (p : Phase × Phase) := F.E.φ t s p.1 - F.E.φ t s p.2
  have hD (t : ℝ) (ht : t ∈ Icc F.α F.θ) : Continuous (d t) :=
    ((hc t ht).comp continuous_fst).sub ((hc t ht).comp continuous_snd)
  have hv := (hD F.α ⟨le_rfl,h.ok.order⟩).snd.norm.measurable
  have hclose := hat_tests_time_meas (fun (p : Phase × Phase) t => ‖(d t p).1‖)
    F.α F.θ (20*scRf N) (fun p => ((hct p.1).sub (hct p.2)).fst.norm)
    (fun t ht => (hD t ht).fst.norm.measurable)
  change MeasurableSet ({p : Phase × Phase | ‖(d F.α p).2‖ ≤ 4*U} ∩
    {p : Phase × Phase | ∃ t ∈ Icc F.α F.θ, ‖(d t p).1‖ ≤ 20*scRf N})
  exact (measurableSet_le hv measurable_const).inter hclose

/-- The conditional coarse-cylinder mean tensorizes over disjoint
pairs of labels. The coordinate law need only satisfy the known
one-mark domination, not an array-wide density comparison. -/
theorem hat_tests_coarse_cylinder_product {F : Pred} {N n : ℕ} (s : ℝ) (P : Prof)
    (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hpad : scTau N ≤ pad / 2) (hsmall : Cf*scTau N^2 ≤ 1/4)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (A : ℝ) (hA : 0 ≤ A)
    (hμ : μ ≤ ENNReal.ofReal A • RepulsiveChaos.markLaw F.E.f s)
    (U : ℝ) (hU : 0 < U) (hdrop : 2*Cf*scTau N ≤ U)
    (hsize : 20*scRf N ≤ scTau N*(5*U))
    (M : Fin n → Fin N × Fin N) (hM : IsMatching M) :
    (Measure.pi fun _ : Fin N => μ) {Zh | ∀ e, hatCoarsePair F N s U (Zh (M e).1) (Zh (M e).2)} ≤
      ENNReal.ofReal ((216*A*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)
        *20^2*5^4) * (scTau N*scRf N^2*U^4))^n := by
  classical
  let V := {p : Phase × Phase | hatCoarsePair F N s U p.1 p.2}
  let S := {Zh : Config N | ∀ e, hatCoarsePair F N s U (Zh (M e).1) (Zh (M e).2)}
  have hV : MeasurableSet V := hat_tests_coarse_cylinder_meas s P Bs T pad Cf cf h U
  have hS : MeasurableSet S := by
    have he : S = ⋂ e : Fin n, (fun Zh : Config N => (Zh (M e).1, Zh (M e).2)) ⁻¹' V := by
      ext Zh
      simp only [S,V,mem_ofPred_eq,mem_iInter,mem_preimage]
    rw [he]
    exact MeasurableSet.iInter (fun e => ((measurable_pi_apply _).prodMk (measurable_pi_apply _)) hV)
  let C := ENNReal.ofReal ((216*A*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)
        *20^2*5^4) * (scTau N*scRf N^2*U^4))
  have hM₂ : (μ.prod μ) V ≤ C := by
    rw [Measure.prod_apply hV]
    refine (lintegral_mono (g := fun _ => C) (fun w => ?_)).trans_eq ?_
    · exact hat_tests_pair_coarse_mean s P Bs T pad Cf cf h hpad hsmall μ A hA hμ U hU hdrop hsize w
    · simp
  let m : Fin N → Measure Phase := fun _ => μ
  let T₀ := fun Zh : Config N => ((fun k : MatchOutside M => Zh k.val),fun e => (Zh (M e).1,Zh (M e).2))
  have hm := hat_tests_split_preserving M hM m
  let B : Set ((MatchOutside M → Phase) × (Fin n → Phase × Phase)) := univ ×ˢ (univ.pi fun _ : Fin n => V)
  have hB : MeasurableSet B := MeasurableSet.univ.prod (MeasurableSet.univ_pi (fun _ => hV))
  change (Measure.pi m) S ≤ C^n
  have he : S = T₀ ⁻¹' B := by ext Zh; simp [S,T₀,B,V]
  rw [he, hm.measure_preimage hB.nullMeasurableSet]
  change ((Measure.pi fun _ : MatchOutside M => μ).prod (Measure.pi fun _ : Fin n => μ.prod μ)) B ≤ C^n
  unfold B
  rw [Measure.prod_prod, measure_univ, one_mul, Measure.pi_pi]
  simpa using Finset.prod_le_prod' (s := (Finset.univ : Finset (Fin n))) (fun _ _ => hM₂)

end ChaosF.Proofs
