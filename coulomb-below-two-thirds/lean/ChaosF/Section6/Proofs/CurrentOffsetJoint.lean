module
public import ChaosF.Setting.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import ChaosF.Section6.Proofs.CurrentSectionChoice

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Classical
open scoped ENNReal

noncomputable def currentOffsetUp {N : ℕ} (r : ℝ) (Z : Config N) (ξ : Fin N→Pos) : Config N :=
  fun i=>((Z i).1+r • ξ i,(Z i).2)
noncomputable def currentOffsetDown {N : ℕ} (r : ℝ) (Zh : Config N) (ξ : Fin N→Pos) : Config N :=
  fun i=>((Zh i).1-r • ξ i,(Zh i).2)

theorem current_offset_up_down {N : ℕ} (r : ℝ) (Zh : Config N) (ξ : Fin N→Pos) :
    currentOffsetUp r (currentOffsetDown r Zh ξ) ξ=Zh := by
  funext i
  simp [currentOffsetUp,currentOffsetDown]

theorem current_offset_down_up {N : ℕ} (r : ℝ) (Z : Config N) (ξ : Fin N→Pos) :
    currentOffsetDown r (currentOffsetUp r Z ξ) ξ=Z := by
  funext i
  simp [currentOffsetUp,currentOffsetDown]

/- Translation on the finite Cartesian product; retained here so
that the joint measurable change of variables does not import the
conditional density theory of the predictor. -/
theorem current_offset_translate {N : ℕ} (r : ℝ) (ξ : Fin N → Pos) (G : (Fin N → Phase) → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ Z, G Z = ∫⁻ Zh : Fin N → Phase, G (fun i => ((Zh i).1 - r • ξ i, (Zh i).2)) := by
  have hP : (volume : Measure Phase).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]; infer_instance
  let c : Fin N → Phase := fun i => (-(r • ξ i), (0 : Pos))
  have hmp : MeasurePreserving (fun Zh : Fin N → Phase => fun i => Zh i + c i)
      (Measure.pi fun _ : Fin N => (volume : Measure Phase)) (Measure.pi fun _ : Fin N => (volume : Measure Phase)) :=
    measurePreserving_pi _ _ (fun i => measurePreserving_add_right volume (c i))
  rw [volume_pi, ← hmp.lintegral_comp hG]
  refine lintegral_congr fun Zh => ?_
  congr 1
  funext i
  simp [c, Prod.ext_iff, sub_eq_add_neg]

set_option maxHeartbeats 700000 in
/-- The same joint change of variables as offsets_to_product, now for
a measurable event on marks AND offsets. This permits selecting a
measurable fixed-offset section, without proving a projected
existential (over coarse marks and offsets) is measurable. -/
theorem current_offset_joint_mass {N : ℕ} (r : ℝ)
    (μ : Measure (Config N)) [SFinite μ]
    (ν : Measure (Fin N→Pos)) [SFinite ν]
    (νh : Config N→Measure (Fin N→Pos))
    (f : Config N→ℝ≥0∞) (ψ : (Fin N→Pos)→ℝ≥0∞)
    (p : Config N→ℝ≥0∞) (g : Config N→(Fin N→Pos)→ℝ≥0∞)
    (hf : Measurable f) (hψ : Measurable ψ) (hg : ∀ Zh,Measurable (g Zh))
    (hμ : μ=volume.withDensity f) (hν : ν=volume.withDensity ψ)
    (hνh : ∀ Zh,νh Zh=volume.withDensity (g Zh))
    (hfactor : ∀ Zh ξ,ψ ξ*f (currentOffsetDown r Zh ξ)=p Zh*g Zh ξ)
    (G : Set (Config N×(Fin N→Pos))) (hG : MeasurableSet G) :
    (ν.prod μ) {x | (currentOffsetUp r x.2 x.1,x.1) ∉ G} =
      ∫⁻ Zh, p Zh*νh Zh {ξ | (Zh,ξ)∉G} := by
  let H : Set ((Fin N→Pos)×Config N) := {x | (currentOffsetUp r x.2 x.1,x.1)∉G}
  let B := fun ξ : Fin N→Pos=>{Z : Config N | (currentOffsetUp r Z ξ,ξ)∉G}
  let D := fun Zh : Config N=>{ξ : Fin N→Pos | (Zh,ξ)∉G}
  have hUp : Measurable (fun x : (Fin N→Pos)×Config N=> (currentOffsetUp r x.2 x.1,x.1)) := by
    unfold currentOffsetUp
    fun_prop
  have hH : MeasurableSet H := hG.compl.preimage hUp
  have hB (ξ : Fin N→Pos) : MeasurableSet (B ξ) := by
    change MeasurableSet ((fun Z : Config N=>(ξ,Z)) ⁻¹' H)
    exact hH.preimage (measurable_const.prodMk measurable_id)
  have hD (Zh : Config N) : MeasurableSet (D Zh) := hG.compl.preimage (measurable_const.prodMk measurable_id)
  have hMass : (ν.prod μ) H=∫⁻ ξ,μ (B ξ) ∂ν := Measure.prod_apply hH
  have hMb : Measurable (fun ξ=>μ (B ξ)) := measurable_measure_prodMk_left hH
  have hMass' : (ν.prod μ) H=∫⁻ ξ,ψ ξ*μ (B ξ) := by
    rw [hMass,hν,lintegral_withDensity_eq_lintegral_mul volume hψ hMb]
    rfl
  have hsec (ξ : Fin N→Pos) :
      μ (B ξ)=∫⁻ Zh, (Gᶜ.indicator (fun x : Config N×(Fin N→Pos) => f (currentOffsetDown r x.1 x.2))) (Zh,ξ) := by
    rw [hμ,withDensity_apply _ (hB ξ),←lintegral_indicator (hB ξ)]
    rw [current_offset_translate r ξ _ (hf.indicator (hB ξ))]
    apply lintegral_congr
    intro Zh
    change (B ξ).indicator f (currentOffsetDown r Zh ξ)=_
    by_cases hz : (Zh,ξ)∈G
    · have hBz : currentOffsetDown r Zh ξ∉B ξ := by
        simp only [B,mem_setOf_eq,not_not,current_offset_up_down]
        exact hz
      rw [Set.indicator_of_notMem hBz,Set.indicator_of_notMem (show (Zh,ξ)∉Gᶜ from fun h=>h hz)]
    · have hBz : currentOffsetDown r Zh ξ∈B ξ := by
        simp only [B,mem_setOf_eq,current_offset_up_down]
        exact hz
      rw [Set.indicator_of_mem hBz,Set.indicator_of_mem (show (Zh,ξ)∈Gᶜ from hz)]
  let J := Gᶜ.indicator (fun x : Config N×(Fin N→Pos)=>ψ x.2*f (currentOffsetDown r x.1 x.2))
  have hdown : Measurable (fun x : Config N×(Fin N→Pos)=>currentOffsetDown r x.1 x.2) := by
    unfold currentOffsetDown
    fun_prop
  have hJ : Measurable J := ((hψ.comp measurable_snd).mul (hf.comp hdown)).indicator hG.compl
  have hMass'' : (ν.prod μ) H=∫⁻ ξ : Fin N→Pos,∫⁻ Zh : Config N,J (Zh,ξ) := by
    rw [hMass']
    apply lintegral_congr
    intro ξ
    rw [hsec ξ]
    have hm : Measurable (fun Zh : Config N=>Gᶜ.indicator
        (fun x : Config N×(Fin N→Pos)=>f (currentOffsetDown r x.1 x.2)) (Zh,ξ)) :=
      ((hf.comp hdown).indicator hG.compl).comp (measurable_id.prodMk measurable_const)
    rw [←lintegral_const_mul _ hm]
    apply lintegral_congr
    intro Zh
    unfold J
    by_cases hz : (Zh,ξ)∈Gᶜ
    · simp only [Set.indicator_of_mem hz]
    · simp only [Set.indicator_of_notMem hz,mul_zero]
  haveI : SigmaFinite (volume : Measure Phase) := by rw [Measure.volume_eq_prod]; infer_instance
  haveI : SigmaFinite (volume : Measure (Config N)) := by rw [volume_pi]; infer_instance
  haveI : SigmaFinite (volume : Measure (Fin N→Pos)) := by rw [volume_pi]; infer_instance
  have hswap : (∫⁻ ξ : Fin N→Pos,∫⁻ Zh : Config N,J (Zh,ξ))=∫⁻ Zh : Config N,∫⁻ ξ : Fin N→Pos,J (Zh,ξ) :=
    lintegral_lintegral_swap (μ:=(volume : Measure (Fin N→Pos))) (ν:=(volume : Measure (Config N)))
      (hJ.comp measurable_swap).aemeasurable
  rw [show {x : (Fin N→Pos)×Config N | (currentOffsetUp r x.2 x.1,x.1)∉G}=H from rfl,hMass'',hswap]
  apply lintegral_congr
  intro Zh
  have hp : ∀ ξ : Fin N→Pos,J (Zh,ξ)=(D Zh).indicator (fun ξ=>p Zh*g Zh ξ) ξ := by
    intro ξ
    unfold J
    by_cases hz : (Zh,ξ)∈Gᶜ
    · have hm : ξ∈D Zh := hz
      rw [Set.indicator_of_mem hz,Set.indicator_of_mem hm]
      exact hfactor Zh ξ
    · have hn : ξ∉D Zh := hz
      rw [Set.indicator_of_notMem hz,Set.indicator_of_notMem hn]
  rw [lintegral_congr hp,lintegral_indicator (hD Zh),lintegral_const_mul _ (hg Zh),hνh Zh,
    withDensity_apply _ (hD Zh)] <;> rfl

end ChaosF.Proofs
