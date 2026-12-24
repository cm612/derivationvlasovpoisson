module
public import ChaosF.Section6.Proofs.ProbeVolume
public import ChaosF.Section6.Proofs.XvalMeas
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
open scoped ENNReal

/-- The joint offset array when the first endpoints in S are variable and
all other endpoints are fixed. -/
noncomputable def probeAssemble {ι : Type*} (p : ι → Prop) [DecidablePred p] (x : {i : ι // p i} → Pos)
    (u : {i : ι // ¬p i} → Pos) (v : ι → Pos) : ι → Pos × Pos :=
  fun i => (if h : p i then x ⟨i,h⟩ else u ⟨i,h⟩,v i)

theorem probe_assemble_meas {ι : Type*} (p : ι → Prop) [DecidablePred p] (u : {i : ι // ¬p i} → Pos) (v : ι → Pos) :
    Measurable (fun x : {i : ι // p i} → Pos => probeAssemble p x u v) := by
  classical
  apply measurable_pi_iff.mpr
  intro i
  unfold probeAssemble
  by_cases hi : p i
  · simp only [dif_pos hi]
    exact (measurable_pi_apply _).prodMk measurable_const
  · simp [hi]

theorem probe_condition {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (μ ν : ι → Measure Pos) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (f : (ι → Pos × Pos) → ℝ≥0∞) (hf : Measurable f) (B : ℝ≥0∞)
    (hbound : ∀ u : {i : ι // ¬p i} → Pos, ∀ v : ι → Pos,
      ∫⁻ x : {i : ι // p i} → Pos, f (probeAssemble p x u v) ∂(Measure.pi fun e : {i : ι // p i} => μ e) ≤ B) :
    ∫⁻ ω, f ω ∂(Measure.pi fun i => (μ i).prod (ν i)) ≤ B := by
  classical
  let e := MeasurableEquiv.arrowProdEquivProdArrow Pos Pos ι
  let q := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => Pos) (p)
  have he := measurePreserving_arrowProdEquivProdArrow Pos Pos ι μ ν
  have hq := measurePreserving_piEquivPiSubtypeProd (α := fun _ : ι => Pos) μ (p)
  have he' : MeasurePreserving e.symm ((Measure.pi μ).prod (Measure.pi ν)) (Measure.pi fun i => (μ i).prod (ν i)) :=
    he.symm e
  have hq' : MeasurePreserving q.symm ((Measure.pi fun i : {i : ι // p i} => μ i).prod (Measure.pi fun i : {i : ι // ¬p i} => μ i)) (Measure.pi μ) :=
    hq.symm q
  have hh : ∀ (x : {i : ι // p i} → Pos) (u : {i : ι // ¬p i} → Pos) (v : ι → Pos),
      e.symm (q.symm (x,u),v)=probeAssemble p x u v := by
    intro x u v
    funext i
    by_cases hi : p i <;> simp [probeAssemble,e,q,MeasurableEquiv.piEquivPiSubtypeProd,Equiv.piEquivPiSubtypeProd,MeasurableEquiv.arrowProdEquivProdArrow,Equiv.arrowProdEquivProdArrow,hi]
  calc
    _ = ∫⁻ p, f (e.symm p) ∂((Measure.pi μ).prod (Measure.pi ν)) := (he'.lintegral_comp hf).symm
    _ = ∫⁻ v, ∫⁻ y, f (e.symm (y,v)) ∂(Measure.pi μ) ∂(Measure.pi ν) :=
      lintegral_prod_symm' _ (hf.comp e.symm.measurable)
    _ = ∫⁻ v, ∫⁻ p, f (e.symm (q.symm p,v)) ∂((Measure.pi fun i : {i : ι // p i} => μ i).prod (Measure.pi fun i : {i : ι // ¬p i} => μ i)) ∂(Measure.pi ν) := by
      apply lintegral_congr
      intro v
      exact (hq'.lintegral_comp (hf.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const)))).symm
    _ = ∫⁻ v, ∫⁻ u, ∫⁻ x, f (probeAssemble p x u v) ∂(Measure.pi fun e : {i : ι // p i} => μ e) ∂(Measure.pi fun i : {i : ι // ¬p i} => μ i) ∂(Measure.pi ν) := by
      apply lintegral_congr
      intro v
      have hm : Measurable (fun p' : ({i : ι // p i} → Pos) × ({i : ι // ¬p i} → Pos) => f (e.symm (q.symm p',v))) :=
        hf.comp (e.symm.measurable.comp (q.symm.measurable.prodMk measurable_const))
      rw [lintegral_prod_symm' _ hm]
      simp_rw [hh]
    _ ≤ ∫⁻ v, ∫⁻ _u : {i : ι // ¬p i} → Pos, B ∂(Measure.pi fun i : {i : ι // ¬p i} => μ i) ∂(Measure.pi ν) :=
      lintegral_mono fun v => lintegral_mono fun u => hbound u v
    _ = B := by simp

/-- The flat coordinate representation of a finite product of spatial
vectors preserves Lebesgue measure. -/
noncomputable def probeFlat {ι : Type*} (x : ι → Pos) : ι × Fin 3 → ℝ := fun p => (x p.1).ofLp p.2

noncomputable def probeUnflat {ι : Type*} (x : ι × Fin 3 → ℝ) : ι → Pos := fun i => WithLp.toLp 2 (fun k => x (i,k))

theorem probe_flat_volume {ι : Type*} [Fintype ι] : MeasurePreserving (probeFlat (ι := ι)) := by
  classical
  let e := (MeasurableEquiv.curry ι (Fin 3) ℝ).symm
  have h₁ : MeasurePreserving (fun x : ι → Pos => fun i => (x i).ofLp) :=
    volume_preserving_pi fun _ => PiLp.volume_preserving_ofLp (Fin 3)
  have h₂ : MeasurePreserving e := by
    refine ⟨e.measurable,?_⟩
    rw [volume_pi,volume_pi]
    symm
    apply Measure.pi_eq
    intro s hs
    rw [e.map_apply]
    have he : e ⁻¹' univ.pi s = univ.pi (fun i => univ.pi (fun k => s (i,k))) := by
      ext x
      simp only [mem_preimage,mem_univ_pi,e,MeasurableEquiv.curry,MeasurableEquiv.symm_mk,MeasurableEquiv.coe_mk,Equiv.coe_fn_mk]
      exact ⟨fun h i k => h (i,k),fun h p => h p.1 p.2⟩
    rw [he,Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type (fun i : ι × Fin 3 => volume (s i))).symm
  exact h₂.comp h₁

theorem probe_unflat_flat {ι : Type*} (x : ι → Pos) : probeUnflat (probeFlat x)=x := by
  funext i
  simp [probeUnflat,probeFlat]

end ChaosF.Proofs
