module
public import ChaosF.Section7.Proofs.CurShiftReindex
public import ChaosF.Section7.Proofs.CurShiftIndicatorProduct
public import ChaosF.Section6.Proofs.ProbeDensity
public import ChaosF.Section7.Proofs.ArrProbeShift

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Fixed partial offset array; all active coordinates are left at
their coarse centres. -/
noncomputable def curProbeBase {N k : ℕ} (Zh : Config N) (j : Fin k↪Fin N)
    (u : {i : Fin N // i∉Set.range j}→Pos) : Config N :=
  shift Zh (fun i=>if h : i∉Set.range j then u ⟨i,h⟩ else 0)

theorem cur_probe_base_split {N k : ℕ} (Zh : Config N) (j : Fin k↪Fin N)
    (x : {i : Fin N // i∈Set.range j}→Pos) (u : {i : Fin N // i∉Set.range j}→Pos) :
    let f := fun e : Fin k=>x ⟨j e,⟨e,rfl⟩⟩
    shift Zh ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N=>Pos) (fun i=>i∈Set.range j)).symm (x,u)) =
      shift (curProbeBase Zh j u) (Function.extend j f 0) := by
  classical
  intro f
  have he := cur_reindex_offset_split j x u
  change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N=>Pos) (fun i=>i∈Set.range j)).symm (x,u)=_
    at he
  rw [he]
  funext i
  by_cases hi : i∈Set.range j
  · obtain ⟨e,rfl⟩ := hi
    simp [shift,curProbeBase,j.injective.extend_apply,f]
  · have hno : ¬∃ e,j e=i := hi
    have hno' : ∀ e,¬j e=i := fun e he=>hi ⟨e,he⟩
    unfold shift curProbeBase
    simp only [Function.extend_apply' _ _ _ hno]
    simp [hno',shift]

/-- The selected offset configuration equals the shift used by the
arbitrary-time predictor probe. -/
theorem cur_probe_extend_sub {N k : ℕ} (Z : Config N) (j : Fin k↪Fin N) (x : Fin k→Pos) :
    shift Z (Function.extend j x 0)=Z-arrShift (Finset.univ.image j) (scRf N) (Function.extend j x 0) := by
  classical
  funext i
  by_cases hi : i∈Finset.univ.image j
  · simp [shift,arrShift,hi,Prod.ext_iff]
  · have hno : ¬∃ e,j e=i := by rintro ⟨e,he⟩; exact hi (Finset.mem_image.mpr ⟨e,Finset.mem_univ _,he⟩)
    simp [shift,arrShift,hi,Function.extend_apply' _ _ _ hno,Prod.ext_iff]

/-- Convert a fine-event volume bound in the selected coordinates
to the conditional product offset probability, with the exact unit
support and only a uniform per-offset density bound. -/
theorem cur_conditional_volume {N k : ℕ} (j : Fin k↪Fin N)
    (g : Fin N→Pos→ℝ≥0∞) (hg : ∀ i,Measurable (g i))
    (hp : ∀ i,IsProbabilityMeasure (volume.withDensity (g i)))
    (K : ℝ≥0∞) (hK : ∀ i x,g i x≤K)
    (hunit : ∀ i x,1<‖x‖ → g i x=0)
    (A : Set ({i : Fin N // i∈Set.range j}→Pos)) (hA : MeasurableSet A)
    (E : Set (Fin k→Pos)) (B : ℝ≥0∞) (hE : volume E≤B)
    (hsub : ∀ x∈A,(∀ i,‖x i‖≤1)→(fun e : Fin k=>x ⟨j e,⟨e,rfl⟩⟩)∈E) :
    (Measure.pi fun i : {i : Fin N // i∈Set.range j}=>volume.withDensity (g i)) A≤K^k*B := by
  have hC := probe_density_event (ι:={i : Fin N // i∈Set.range j}) (fun i=>g i) (fun i=>hg i)
    (fun i=>hp i) K (fun i x=>hK i x) (fun i x=>hunit i x) A hA
  have hcard : Fintype.card {i : Fin N // i∈Set.range j}=k := by
    rw [←Fintype.card_congr (Equiv.ofInjective j j.injective),Fintype.card_fin]
  rw [hcard] at hC
  have hV : (volume : Measure ({i : Fin N // i∈Set.range j}→Pos)) (A∩{x | ∀ i,‖x i‖≤1})≤B := by
    refine (measure_mono (show A∩{x | ∀ i,‖x i‖≤1}⊆{x | (fun e : Fin k=>x ⟨j e,⟨e,rfl⟩⟩)∈E} from
      fun x hx=>hsub x hx.1 hx.2)).trans ?_
    rw [volume_pi,cur_reindex_active_measure j (volume : Measure Pos) E,←volume_pi]
    exact hE
  exact hC.trans (mul_le_mul_right hV _)

end ChaosF.Proofs
