module
public import ChaosF.Section6.PredDefs
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- The coordinates off a matching. -/
def MatchOutside {N n : ℕ} (M : Fin n → Fin N × Fin N) :=
  {l : Fin N // l ∉ Set.range (Sum.elim (fun e => (M e).1) (fun e => (M e).2))}

noncomputable instance {N n : ℕ} (M : Fin n → Fin N × Fin N) : Fintype (MatchOutside M) := by
  classical
  unfold MatchOutside
  infer_instance

noncomputable def initialIndex {N n : ℕ} (M : Fin n → Fin N × Fin N) (hM : IsMatching M) :
    (Fin n ⊕ Fin n) ⊕ MatchOutside M ≃ Fin N :=
  ((Equiv.ofInjective _ hM).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl _)

theorem initialIndex_left {N n : ℕ} (M : Fin n → Fin N × Fin N) (hM : IsMatching M)
    (e : Fin n ⊕ Fin n) : initialIndex M hM (.inl e) =
      Sum.elim (fun d => (M d).1) (fun d => (M d).2) e := rfl

theorem initialIndex_right {N n : ℕ} (M : Fin n → Fin N × Fin N) (hM : IsMatching M)
    (l : MatchOutside M) : initialIndex M hM (.inr l) = l.val := rfl

/-- Independent product offsets split into the matched pairs and all the
remaining labels. This formulation does not condition on an event of measure zero. -/
theorem initial_split_preserving {N n : ℕ} (M : Fin n → Fin N × Fin N) (hM : IsMatching M)
    (μ : Fin N → Measure Pos) [∀ l, IsProbabilityMeasure (μ l)] :
    MeasurePreserving
      (fun ξ : Fin N → Pos => ((fun l : MatchOutside M => ξ l.val), fun e => (ξ (M e).1, ξ (M e).2)))
      (Measure.pi μ) ((Measure.pi fun l : MatchOutside M => μ l.val).prod
        (Measure.pi fun e => (μ (M e).1).prod (μ (M e).2))) := by
  let I := initialIndex M hM
  let ν : (Fin n ⊕ Fin n) ⊕ MatchOutside M → Measure Pos := fun l => μ (I l)
  have hp := (measurePreserving_piCongrLeft (α := fun _ : Fin N => Pos) μ I).symm
  have hq := measurePreserving_sumPiEquivProdPi ν
  have hr := measurePreserving_sumPiEquivProdPi (fun l : Fin n ⊕ Fin n => ν (.inl l))
  have hs := (measurePreserving_arrowProdEquivProdArrow Pos Pos (Fin n)
    (fun e => μ (M e).1) (fun e => μ (M e).2)).symm
  let f : ((Fin n ⊕ Fin n) → Pos) → (Fin n → Pos × Pos) :=
    (MeasurableEquiv.arrowProdEquivProdArrow Pos Pos (Fin n)).symm ∘
      MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => Pos)
  have hf : MeasurePreserving f (Measure.pi fun l => ν (.inl l))
      (Measure.pi fun e => (μ (M e).1).prod (μ (M e).2)) := hs.comp hr
  have hg := hf.prod (MeasurePreserving.id (Measure.pi fun l : MatchOutside M => μ l.val))
  have h := (Measure.measurePreserving_swap.comp (hg.comp (hq.comp hp)))
  convert h using 1
  rfl

/-- Extend the unmatched coordinates to the whole label set (zero on the
matched labels). -/
noncomputable def initialOutside {N n : ℕ} (M : Fin n → Fin N × Fin N)
    (x : MatchOutside M → Pos) (l : Fin N) : Pos :=
  if h : l ∈ Set.range (Sum.elim (fun e => (M e).1) (fun e => (M e).2)) then 0 else x ⟨l,h⟩

theorem initialOutside_meas {N n : ℕ} (M : Fin n → Fin N × Fin N) :
    Measurable (initialOutside M) := by
  apply Measurable.of_eval
  intro l
  unfold initialOutside
  split_ifs
  · exact measurable_const
  · exact measurable_pi_apply _

theorem initial_glue_split {N n : ℕ} (M : Fin n → Fin N × Fin N)
    (ξ : Fin N → Pos) (hξ : ∀ l, ‖ξ l‖ ≤ 1) :
    glue M (initialOutside M (fun l => ξ l.val)) (fun e => (ξ (M e).1, ξ (M e).2)) = ξ := by
  funext l
  unfold glue
  split_ifs with h₁ h₂
  · change clip (ξ (M h₁.choose).1) = ξ l
    rw [←h₁.choose_spec]
    simp [clip,hξ]
  · change clip (ξ (M h₂.choose).2) = ξ l
    rw [←h₂.choose_spec]
    simp [clip,hξ]
  · have hh : l ∉ Set.range (Sum.elim (fun e => (M e).1) (fun e => (M e).2)) := by
      rintro ⟨d,hd⟩
      cases d with
      | inl e => exact h₁ ⟨e,hd.symm⟩
      | inr e => exact h₂ ⟨e,hd.symm⟩
    unfold initialOutside
    rw [dif_neg hh]
    simp [clip,hξ]


theorem initial_conditional_tail {N n : ℕ} (M : Fin n → Fin N × Fin N) (hM : IsMatching M)
    (μ : Fin N → Measure Pos) [∀ l, IsProbabilityMeasure (μ l)]
    (hunit : ∀ l, μ l {x | 1 < ‖x‖} = 0)
    (B : Set (Fin N → Pos)) (hB : MeasurableSet B) (δ : ℝ≥0∞)
    (hprob : ∀ ξ : Fin N → Pos,
      (Measure.pi fun e => (μ (M e).1).prod (μ (M e).2)) {ω | glue M ξ ω ∈ B} ≤ δ) :
    (Measure.pi μ) B ≤ δ := by
  let ν := Measure.pi μ
  let μ₁ := Measure.pi fun l : MatchOutside M => μ l.val
  let μ₂ := Measure.pi fun e => (μ (M e).1).prod (μ (M e).2)
  let C : Set ((MatchOutside M → Pos) × (Fin n → Pos × Pos)) :=
    {x | glue M (initialOutside M x.1) x.2 ∈ B}
  have hglue : Measurable (fun x : (MatchOutside M → Pos) × (Fin n → Pos × Pos) =>
      glue M (initialOutside M x.1) x.2) := by
    apply Measurable.of_eval
    intro l
    unfold glue
    have hclip : Measurable clip := by
      unfold clip
      exact measurable_id.piecewise (measurableSet_le continuous_norm.measurable measurable_const) measurable_const
    split_ifs
    · exact hclip.comp (measurable_fst.comp ((measurable_pi_apply _).comp measurable_snd))
    · exact hclip.comp (measurable_snd.comp ((measurable_pi_apply _).comp measurable_snd))
    · exact hclip.comp ((measurable_pi_apply _).comp (initialOutside_meas M |>.comp measurable_fst))
  have hC : MeasurableSet C := hglue hB
  have hCbound : (μ₁.prod μ₂) C ≤ δ := by
    rw [Measure.prod_apply hC]
    exact (lintegral_mono fun x => hprob (initialOutside M x)).trans_eq (by simp)
  let split : (Fin N → Pos) → ((MatchOutside M → Pos) × (Fin n → Pos × Pos)) :=
    fun ξ => ((fun l => ξ l.val),fun e => (ξ (M e).1,ξ (M e).2))
  have hp := initial_split_preserving M hM μ
  have hU : ∀ᵐ ξ ∂ν, ∀ l, ‖ξ l‖ ≤ 1 := by
    rw [ae_all_iff]
    intro l
    have hmap := measurePreserving_eval μ l
    rw [← ae_map_iff hmap.measurable.aemeasurable (measurableSet_le continuous_norm.measurable measurable_const),
      hmap.map_eq]
    rw [ae_iff]
    simpa only [not_le] using hunit l
  have hEq : B =ᵐ[ν] split ⁻¹' C := by
    filter_upwards [hU] with ξ hξ
    change (ξ ∈ B) ↔ (glue M (initialOutside M (fun l => ξ l.val))
      (fun e => (ξ (M e).1,ξ (M e).2)) ∈ B)
    rw [initial_glue_split M ξ hξ]
  calc
    ν B = ν (split ⁻¹' C) := measure_congr hEq
    _ = (μ₁.prod μ₂) C := hp.measure_preimage hC.nullMeasurableSet
    _ ≤ δ := hCbound
end ChaosF.Proofs
