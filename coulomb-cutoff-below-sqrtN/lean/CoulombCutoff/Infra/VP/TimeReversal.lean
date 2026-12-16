module

public import CoulombCutoff.Infra.VP.SolutionOn
public import CoulombCutoff.Setting.Data
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Time reversal

Realises "using time reversal for `t < 0`" (rev4 L277--279; infrastructure I5; node A.I5.4, S4):
if `f` solves Vlasov--Poisson on `J` then `g(t, x, v) = f(-t, x, -v)` solves it on `-J`, and the
reflected datum of a short datum is again short (same `c, M, B`).
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The velocity reflection `(x, v) ↦ (x, -v)` of phase space, as a linear isometry. -/
noncomputable def phaseReflect : Phase ≃ₗᵢ[ℝ] Phase where
  toFun z := (z.1, -z.2)
  invFun z := (z.1, -z.2)
  map_add' z z' := by simp [add_comm]
  map_smul' a z := by simp
  left_inv z := by simp
  right_inv z := by simp
  norm_map' z := by simp [Prod.norm_def]

/-- `phaseReflect (x, v) = (x, -v)`. -/
theorem phaseReflect_apply (z : Phase) : phaseReflect z = (z.1, -z.2) := rfl

/-- The velocity reflection preserves Lebesgue measure on phase space. -/
theorem measurePreserving_phaseReflect : MeasurePreserving phaseReflect := by
  have h := (MeasurePreserving.id (volume : Measure Pos)).prod
    (LinearIsometryEquiv.neg ℝ (E := Pos)).measurePreserving
  have he : (Prod.map id (LinearIsometryEquiv.neg ℝ (E := Pos)) : Phase → Phase) = phaseReflect := by
    funext z; rfl
  rw [he] at h
  exact h

/-- Integrals over phase space are invariant under `v ↦ -v`. -/
theorem integral_comp_phaseReflect (g : Phase → ℝ) :
    ∫ z : Phase, g (z.1, -z.2) = ∫ z, g z :=
  measurePreserving_phaseReflect.integral_comp phaseReflect.toHomeomorph.measurableEmbedding g

/-- Integrability is invariant under `v ↦ -v`. -/
theorem integrable_comp_phaseReflect {g : Phase → ℝ} (hg : Integrable g) :
    Integrable (fun z : Phase => g (z.1, -z.2)) :=
  (measurePreserving_phaseReflect.integrable_comp_emb
    phaseReflect.toHomeomorph.measurableEmbedding).2 hg

/-- The time-reversed function `g(t, x, v) = f(-t, x, -v)` (A.I5.4). -/
def timeReverse (f : ℝ → Phase → ℝ) : ℝ → Phase → ℝ := fun t z => f (-t) (z.1, -z.2)

/-- Time reversal maps solutions on `J` to solutions on `-J` (A.I5.4). -/
theorem IsClassicalVPSolutionOn.timeReverse {ω : ℝ} {J : Set ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolutionOn ω J f) :
    IsClassicalVPSolutionOn ω ((fun t : ℝ => -t) ⁻¹' J) (CoulombCutoff.timeReverse f) := by
  have hE : ∀ t, selfField ω (CoulombCutoff.timeReverse f) t = selfField ω f (-t) := by
    intro t
    set e := LinearIsometryEquiv.neg ℝ (E := Pos)
    have h : ∀ y, spatialDensity (CoulombCutoff.timeReverse f) t y = spatialDensity f (-t) y :=
      fun y => e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
        (fun v => f (-t) (y, v))
    funext x
    simp only [selfField, h]
  -- the linear map `L (t, (x, v)) = (-t, (x, -v))`
  set L : ℝ × Phase →L[ℝ] ℝ × Phase :=
    (-(ContinuousLinearMap.fst ℝ ℝ Phase)).prod
      ((ContinuousLinearMap.fst ℝ Pos Pos ∘L ContinuousLinearMap.snd ℝ ℝ Phase).prod
        (-(ContinuousLinearMap.snd ℝ Pos Pos ∘L ContinuousLinearMap.snd ℝ ℝ Phase))) with hL
  have hLapp : ∀ p : ℝ × Phase, L p = (-p.1, (p.2.1, -p.2.2)) := fun p => rfl
  set F : ℝ × Phase → ℝ := fun p => f p.1 p.2 with hF
  have hG : (fun p : ℝ × Phase => CoulombCutoff.timeReverse f p.1 p.2) = F ∘ L := by
    funext p; rfl
  have hmaps : Set.MapsTo L (((fun t : ℝ => -t) ⁻¹' J) ×ˢ Set.univ) (J ×ˢ Set.univ) :=
    fun p hp => ⟨by simpa [hLapp] using hp.1, trivial⟩
  refine ⟨hf.isOpen.preimage continuous_neg, ⟨fun a ha b hb t ht => ?_⟩, ?_, fun t ht z =>
    hf.nonneg (-t) ht _, fun t ht => ?_, ?_, fun t ht => ?_, ?_, fun a ha b hb => ?_, ?_⟩
  · exact hf.ordConnected.out hb ha ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩
  · rw [hG]; exact hf.contDiffOn.comp L.contDiff.contDiffOn hmaps
  · exact integrable_comp_phaseReflect (hf.integrable (-t) ht)
  · have hc : Continuous (fun p : ℝ × Pos => (-p.1, p.2)) := continuous_fst.neg.prodMk continuous_snd
    have : (fun p : ℝ × Pos => selfField ω (CoulombCutoff.timeReverse f) p.1 p.2) =
        (fun p : ℝ × Pos => selfField ω f p.1 p.2) ∘ (fun p : ℝ × Pos => (-p.1, p.2)) := by
      funext p; simp [hE]
    rw [this]
    exact hf.field_continuous.comp hc.continuousOn fun p hp => ⟨by simpa using hp.1, trivial⟩
  · rw [hE]; exact hf.field_differentiable (-t) ht
  · have hc : Continuous (fun p : ℝ × Pos => (-p.1, p.2)) := continuous_fst.neg.prodMk continuous_snd
    have : (fun p : ℝ × Pos => fderiv ℝ (selfField ω (CoulombCutoff.timeReverse f) p.1) p.2) =
        (fun p : ℝ × Pos => fderiv ℝ (selfField ω f p.1) p.2) ∘ (fun p : ℝ × Pos => (-p.1, p.2)) := by
      funext p; simp [hE]
    rw [this]
    exact hf.field_fderiv_continuous.comp hc.continuousOn fun p hp => ⟨by simpa using hp.1, trivial⟩
  · obtain ⟨C, hC⟩ := hf.field_bounded (-b) hb (-a) ha
    exact ⟨C, fun t ht x => by
      rw [hE]; exact hC (-t) ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩ x⟩
  · intro t ht x v
    have hdiff : DifferentiableAt ℝ F (L (t, (x, v))) := by
      have hmem : L (t, (x, v)) ∈ J ×ˢ (Set.univ : Set Phase) := hmaps ⟨ht, trivial⟩
      exact (hf.contDiffOn.differentiableOn one_ne_zero).differentiableAt
        ((hf.isOpen.prod isOpen_univ).mem_nhds hmem)
    rw [hG, fderiv_comp _ hdiff L.differentiableAt, L.fderiv, ContinuousLinearMap.comp_apply,
      hLapp, hLapp]
    have heq := hf.equation (-t) ht x (-v)
    have hlin : ((-(1 : ℝ), ((v, selfField ω (CoulombCutoff.timeReverse f) t x).1,
        -(v, selfField ω (CoulombCutoff.timeReverse f) t x).2)) : ℝ × Phase) =
        -((1 : ℝ), ((-v, selfField ω f (-t) x) : Phase)) := by
      simp [hE]
    simp only at hlin ⊢
    rw [hlin, map_neg]
    simp only [hF] at heq ⊢
    rw [heq, neg_zero]

/-- The velocity-reflected datum of a short datum is a short datum with the same constants
(A.I5.4; the class is invariant under `v ↦ -v`). -/
theorem IsShortDatum.reflect {c M B : ℝ} {fin : Phase → ℝ} (h : IsShortDatum c M B fin) :
    IsShortDatum c M B (fun z => fin (z.1, -z.2)) := by
  have hfR : (fun z : Phase => fin (z.1, -z.2)) = fin ∘ phaseReflect := rfl
  have hlR : (fun z : Phase => Real.log (fin (z.1, -z.2))) =
      (fun z => Real.log (fin z)) ∘ phaseReflect := rfl
  refine ⟨h.c_pos, fun z => h.pos _, ?_, integrable_comp_phaseReflect h.integrable, ?_, ?_, ?_, ?_,
    ?_⟩
  · rw [hfR]; exact h.contDiff.comp phaseReflect.contDiff
  · rw [integral_comp_phaseReflect fin]; exact h.integral_eq_one
  · have := integrable_comp_phaseReflect h.exp_integrable
    simpa only [norm_neg] using this
  · have := integral_comp_phaseReflect (fun z : Phase => Real.exp (c * ‖z.2‖) * fin z)
    simp only [norm_neg] at this
    rw [this]; exact h.exp_moment_le
  · intro z
    rw [hlR, ← norm_iteratedFDeriv_one, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right,
      norm_iteratedFDeriv_one]
    exact h.grad_log_le _
  · intro z
    rw [hlR, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
    exact h.hess_log_le _

end CoulombCutoff
