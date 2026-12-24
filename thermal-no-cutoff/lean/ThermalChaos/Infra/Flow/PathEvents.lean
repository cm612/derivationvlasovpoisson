module
public import ThermalChaos.Infra.Flow.Events
public import ThermalChaos.Infra.Flow.Laws
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section
namespace ThermalChaos.FlowProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem fe_compact_sup_meas {U D : Type*} [TopologicalSpace U] [CompactSpace U] [Nonempty U]
    [TopologicalSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]
    (f : U×D→ℝ) (hf : Continuous f) :
    Measurable (fun z=>sSup (range (fun t=>f (t,z)))) := by
  apply measurable_of_Ici
  intro b
  let A := {p : U×D | b≤f p}
  have hA : IsClosed A := isClosed_le continuous_const hf
  have hc : IsClosed (Prod.snd '' A) := isClosedMap_snd_of_compactSpace _ hA
  have he : (fun z=>sSup (range (fun t=>f (t,z)))) ⁻¹' Ici b=Prod.snd '' A := by
    ext z
    have hcon : Continuous (fun t : U=>f (t,z)) := hf.comp (continuous_id.prodMk continuous_const)
    obtain ⟨r,hr⟩ := (isCompact_range hcon).exists_isGreatest (range_nonempty _)
    obtain ⟨t,ht⟩ := hr.1
    change f (t,z)=r at ht
    change b≤sSup (range (fun t=>f (t,z))) ↔ z∈Prod.snd '' A
    rw [hr.csSup_eq]
    constructor
    · intro hb
      exact ⟨(t,z),by change b≤f (t,z); rwa [ht],rfl⟩
    · rintro ⟨⟨t',z'⟩,hm,rfl⟩
      exact hm.trans (hr.2 (mem_range_self t'))
  rw [he]
  exact hc.measurableSet

theorem fe_phaseDistance_tube (g : Geometry) (hg : ValidGeometry g) (s : Sign) (ρ : Position g→ℝ)
    (N : ℕ) (T : ℝ) (i : Fin N)
    (href : Continuous (fun p : ℝ×LiftPhase=>referenceLift g s ρ p.1 p.2)) :
    Continuous (fun p : (Icc (0:ℝ) T) × survivalDomain g s N T=>
      phaseDistance g (liveFlow g s p.1.val p.2.val i) (referenceFlow g s ρ p.1.val (p.2.val i))) := by
  let X := fun p : (Icc (0:ℝ) T) × survivalDomain g s N T=>liveLift g s p.1.val p.2.val i
  let Y := fun p : (Icc (0:ℝ) T) × survivalDomain g s N T=>referenceLift g s ρ p.1.val (lift g (p.2.val i))
  have hX : Continuous X := (continuous_apply i).comp (fe_liveLift_on_tube g hg s N T)
  have hLift : Continuous (lift g) := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hY : Continuous Y := href.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (hLift.comp ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))))
  have hc := ((GreenProofs.gf_cont g).comp (hX.fst.prodMk hY.fst)).add ((hX.snd.sub hY.snd).norm)
  have he (p : (Icc (0:ℝ) T) × survivalDomain g s N T) :
      phaseDistance g (liveFlow g s p.1.val p.2.val i) (referenceFlow g s ρ p.1.val (p.2.val i)) =
      distance g (X p).1 (Y p).1+‖(X p).2-(Y p).2‖ := by
    change distance g (wrap g (X p).1).val (wrap g (Y p).1).val+‖(X p).2-(Y p).2‖=_
    rw [GreenProofs.gf_periodic]
  change Continuous (fun p=>distance g (X p).1 (Y p).1+‖(X p).2-(Y p).2‖) at hc
  simpa only [he] using hc

theorem fe_gradient_meas (f : Pos→ℝ) : Measurable (gradient f) := by
  unfold gradient
  exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.measurable.comp (measurable_fderiv ℝ f)

theorem fe_accel_meas (g : Geometry) (s : Sign) (N : ℕ) (i : Fin N) :
    Measurable (fun Z : LiftConfig N=>particleAcceleration g s Z i) := by
  unfold particleAcceleration
  have h1 : Measurable (fun Z : LiftConfig N=> -gradient (W g) (Z i).1) :=
    ((fe_gradient_meas (W g)).comp (measurable_pi_apply i).fst).neg
  have h2 : Measurable (fun Z : LiftConfig N=>∑ j∈Finset.univ.filter (fun j=>j≠i),gradient (green g) ((Z i).1-(Z j).1)) :=
    Finset.measurable_sum _ fun j _=>(fe_gradient_meas (green g)).comp ((measurable_pi_apply i).fst.sub (measurable_pi_apply j).fst)
  exact h1.add (h2.const_smul (s.val*q N))


theorem fe_E_meas (g : Geometry) (s : Sign) (ρ : Position g→ℝ) : Measurable (E g s ρ) := by
  unfold E
  exact (fe_gradient_meas (W g)).neg.add ((fe_gradient_meas (potential g ρ)).const_smul s.val)

theorem fe_path_integral_meas (g : Geometry) (hg : ValidGeometry g) (s : Sign) (ρ : Position g→ℝ)
    (N : ℕ) (T : ℝ) (i : Fin N)
    (href : Continuous (fun p : ℝ×LiftPhase=>referenceLift g s ρ p.1 p.2)) :
    Measurable (fun Z : Config g N=>∫ t in Icc 0 T, ‖particleAcceleration g s (liveLift g s t Z) i -
        E g s ρ (referenceFlow g s ρ t (Z i)).1.val‖) := by
  have hLive : Measurable (fun p : Config g N×ℝ=>liveFlow g s p.2 p.1) :=
    (fd_cell_measurable g hg s N).2.2.1.comp (measurable_snd.prodMk measurable_fst)
  have hF : Measurable (fun p : Config g N×ℝ => particleAcceleration g s (liftConfig g (liveFlow g s p.2 p.1)) i) :=
    (fe_accel_meas g s N i).comp ((fd_liftConfig_continuous g N).measurable.comp hLive)
  have hLift : Measurable (lift g) := (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have hR : Measurable (fun p : Config g N×ℝ=>referenceFlow g s ρ p.2 (p.1 i)) :=
    (GreenProofs.ga_measurable g).2.1.comp (href.measurable.comp
      (measurable_snd.prodMk (hLift.comp ((measurable_pi_apply i).comp measurable_fst))))
  have hE := (fe_E_meas g s ρ).comp (measurable_subtype_coe.comp hR.fst)
  have hM : Measurable (fun p : Config g N×ℝ=>‖particleAcceleration g s (liftConfig g (liveFlow g s p.2 p.1)) i - E g s ρ (referenceFlow g s ρ p.2 (p.1 i)).1.val‖) := (hF.sub hE).norm
  have hI := hM.stronglyMeasurable.integral_prod_right' (ν:=(volume : Measure ℝ).restrict (Icc 0 T))
  have he (p : Config g N×ℝ) : particleAcceleration g s (liftConfig g (liveFlow g s p.2 p.1)) i =
      particleAcceleration g s (liveLift g s p.2 p.1) i := (fe_accel_wrap g s _ i).symm
  have heq : (fun Z : Config g N=>∫ t in Icc 0 T, ‖particleAcceleration g s (liftConfig g (liveFlow g s t Z)) i - E g s ρ (referenceFlow g s ρ t (Z i)).1.val‖) =
      (fun Z : Config g N=>∫ t in Icc 0 T, ‖particleAcceleration g s (liveLift g s t Z) i - E g s ρ (referenceFlow g s ρ t (Z i)).1.val‖) := by
    funext Z
    apply integral_congr_ae
    exact ae_of_all _ fun t=>by
      have hh := he (Z,t)
      change particleAcceleration g s (liftConfig g (liveFlow g s t Z)) i=particleAcceleration g s (liveLift g s t Z) i at hh
      change ‖particleAcceleration g s (liftConfig g (liveFlow g s t Z)) i-E g s ρ (referenceFlow g s ρ t (Z i)).1.val‖=‖particleAcceleration g s (liveLift g s t Z) i-E g s ρ (referenceFlow g s ρ t (Z i)).1.val‖
      rw [hh]
  rw [←heq]
  exact hI.measurable

theorem fe_path_events_of (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ) (hβ : 0 < β) (hCρ : 0 < Cρ)
    (ρ : Position g → ℝ) (heq : Equilibrium g s β Cρ ρ) (N : ℕ) (hN : 2 ≤ N) (T C b : ℝ) (hT : 0 < T)
    (href : Continuous (fun p : ℝ×LiftPhase=>referenceLift g s ρ p.1 p.2)) :
    MeasurableSet {Z : Config g N | pathBad g s ρ T C Z} ∧
    MeasurableSet {Z : Config g N | closeBad g s T b Z} ∧
    ∀ i : Fin N, MeasurableSet {Z : Config g N | taggedBad g s i T b Z} := by
  refine ⟨?_,fe_close_events g hg s N hN T b hT,fun i=>fe_tagged_events g hg s N T b hT i⟩
  let D := survivalDomain g s N T
  let U := Icc (0:ℝ) T
  letI : CompactSpace U := isCompact_iff_compactSpace.mp isCompact_Icc
  letI : Nonempty U := ⟨⟨0,⟨le_rfl,hT.le⟩⟩⟩
  have hDm : MeasurableSet D := ((fd_cell_measurable g hg s N).1 T hT.le).measurableSet
  have hsup (i : Fin N) : Measurable (fun z : D=>sSup {r | ∃ t∈Icc 0 T,r=
      phaseDistance g (liveFlow g s t z.val i) (referenceFlow g s ρ t (z.val i))}) := by
    have hh := fe_compact_sup_meas _ (fe_phaseDistance_tube g hg s ρ N T i href)
    have he (z : D) : range (fun t : U=>phaseDistance g (liveFlow g s t.val z.val i) (referenceFlow g s ρ t.val (z.val i)))=
      {r | ∃ t∈Icc 0 T,r=phaseDistance g (liveFlow g s t z.val i) (referenceFlow g s ρ t (z.val i))} := by
      ext r
      constructor
      · rintro ⟨t,rfl⟩
        exact ⟨t.val,t.property,rfl⟩
      · rintro ⟨t,ht,rfl⟩
        exact ⟨⟨t,ht⟩,rfl⟩
    change Measurable (fun z : D=>sSup (range (fun t : U=>phaseDistance g (liveFlow g s t.val z.val i) (referenceFlow g s ρ t.val (z.val i))))) at hh
    simpa only [he] using hh
  have hP : Measurable (fun z : D=>pathError g s ρ T z.val) := by
    unfold pathError
    exact measurable_const.mul (Finset.measurable_sum _ fun i _=>
      (hsup i).add ((fe_path_integral_meas g hg s ρ N T i href).comp measurable_subtype_coe))
  let A := {z : D | pathError g s ρ T z.val > C*(N:ℝ)^(-1/3:ℝ)}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hP
  have he : {Z : Config g N | pathBad g s ρ T C Z}=Dᶜ ∪ (Subtype.val : D→Config g N) '' A := by
    ext Z
    constructor
    · rintro (hd|hp)
      · exact Or.inl hd
      · by_cases hs : Z∈D
        · exact Or.inr ⟨⟨Z,hs⟩,hp,rfl⟩
        · exact Or.inl hs
    · rintro (hd|⟨z,hz,rfl⟩)
      · exact Or.inl hd
      · exact Or.inr hz
  rw [he]
  exact hDm.compl.union ((MeasurableEmbedding.subtypeVal hDm).measurableSet_image.mpr hA)

end ThermalChaos.FlowProofs
