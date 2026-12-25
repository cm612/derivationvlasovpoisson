module
public import RepulsiveChaos.Likelihood.Outer.RowTests
public import ChaosF.Section5.Proofs.LightKernelImpulse

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset
open scoped ENNReal

/-- Uniform signed phase rows of a bounded, jointly measurable
raw pair response, centred under the terminal reference measure. -/
theorem light_bounded_phase_rows {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (N : ℕ) (U : α→α→Phase) (hU : Measurable (Function.uncurry U))
    (s t : ℝ) (hs : 0<s) (ht : 0≤t) (hcap : ∀ z z',‖U z z'‖≤s) :
    ∃ G : Set (Fin N→α),MeasurableSet G ∧
      (Measure.pi fun _ : Fin N=>μ) Gᶜ≤ENNReal.ofReal (12*(N:ℝ)*Real.exp (-t)) ∧
      ∀ w∈G,∀ i,‖∑ j∈univ.erase i,(U (w i) (w j)-∫ z,U (w i) z ∂μ)‖≤
        Real.sqrt 3*(Real.sqrt (2*((N:ℝ)*((2*s)*(2*s)))*t)+2/3*(2*s)*t) := by
  let P := Measure.pi fun _ : Fin N=>μ
  let V := fun z z'=>U z z'-∫ x,U z x ∂μ
  have hUint (z : α) : Integrable (U z) μ :=
    (integrable_const s).mono' (hU.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ (hcap z))
  have hmean (z : α) : ‖∫ x,U z x ∂μ‖≤s := (norm_integral_le_integral_norm _).trans
    ((integral_mono_of_nonneg (ae_of_all _ fun _=>norm_nonneg _) (integrable_const s) (ae_of_all _ (hcap z))).trans_eq (by simp))
  have hV : Measurable (Function.uncurry V) :=
    hU.sub (hU.stronglyMeasurable.integral_prod_right'.measurable.comp measurable_fst)
  have hVcap (z z' : α) : ‖V z z'‖≤2*s := (norm_sub_le _ _).trans (by linarith [hcap z z',hmean z])
  have hVint (z : α) : Integrable (V z) μ := (hUint z).sub (integrable_const _)
  have hVzero (z : α) : ∫ x,V z x ∂μ=0 := by
    unfold V
    rw [integral_sub (hUint z) (integrable_const _)]
    simp
  let L (b : Bool) : Phase →L[ℝ] Pos := if b then ContinuousLinearMap.fst ℝ Pos Pos else ContinuousLinearMap.snd ℝ Pos Pos
  have hL (b : Bool) (v : Phase) : ‖L b v‖≤‖v‖ := by cases b <;> simp [L,Prod.norm_def]
  let W (b : Bool) (z z' : α) := L b (V z z')
  have hEach (b : Bool) := RepulsiveChaos.outer_row_good_signed (N:=N) μ (W b)
    ((L b).continuous.measurable.comp hV) (b:=2*s) (m:=2*s) (s:=t) (by positivity) (by positivity) ht
    (fun z z'=>(hL b _).trans (hVcap z z'))
    (fun z=> (integral_mono_of_nonneg (ae_of_all _ fun _=>norm_nonneg _) (integrable_const (2*s))
      (ae_of_all _ fun z'=>(hL b _).trans (hVcap z z'))).trans_eq (by simp))
    (fun z=>by unfold W; rw [(L b).integral_comp_comm (hVint z),hVzero,map_zero])
  choose G hGm hGp hG using hEach
  refine ⟨G true∩G false,(hGm true).inter (hGm false),?_,?_⟩
  · rw [compl_inter]
    refine (measure_union_le _ _).trans ((add_le_add (hGp true) (hGp false)).trans ?_)
    rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)
  · intro w hw i
    have h1 := hG true w hw.1 i
    have h2 := hG false w hw.2 i
    unfold W at h1 h2
    rw [←map_sum] at h1 h2
    change ‖∑ j∈univ.erase i,V (w i) (w j)‖≤_
    rw [Prod.norm_def]
    exact max_le h1 h2

end ChaosF.Proofs
