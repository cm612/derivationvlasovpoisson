module
public import ChaosF.Section7.Proofs.HatTestsBranchOccupation

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set
open scoped ENNReal

/-- Fixed-time inverse-volume bounds give a short-time hit
probability with the exact endpoint atom. In the direct boundary
regime the gain is (σ u + z) z²/R³, rather than merely z²/R².
The trajectory family may be globally coupled. -/
theorem w1_hat_short_occupation {ι Ω E : Type*} [Fintype ι] [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure Ω) [SFinite μ] (Y : ι→Ω×ℝ→E) (hY : ∀ i,Measurable (Y i))
    (a b z u R C : ℝ) (hab : a≤b) (hz : 0<z) (hu : 0<u) (hR : 0<R) (hC : 0≤C)
    (B : Set Ω)
    (hhit : ∀ x∈B,∀ i,∃ t∈Icc a b,‖Y i (x,t)‖≤z)
    (hspeed : ∀ x∈B,∀ i,∀ s∈Icc a b,∀ t∈Icc a b,s≤t→‖Y i (x,t)-Y i (x,s)‖≤u*(t-s))
    (hK : ∀ t : ι→ℝ,(∀ i,t i∈Icc a b)→
      μ {x | ∀ i,‖Y i (x,t i)‖≤2*z}≤∏ _ : ι,ENNReal.ofReal (C*(z/R)^3)) :
    μ B≤∏ _ : ι,ENNReal.ofReal (C*((b-a)*u+z)/R*(z/R)^2) := by
  let δ := z/u
  let ν : ι→Measure ℝ := fun _=>volume.restrict (Icc a b)+ENNReal.ofReal δ • Measure.dirac b
  letI : IsFiniteMeasure (ENNReal.ofReal δ • Measure.dirac b) := ⟨by simp⟩
  letI (i : ι) : IsFiniteMeasure (ν i) := by unfold ν; infer_instance
  let W (i : ι) (x : Ω) := {t | ‖Y i (x,t)‖≤2*z}
  let V (i : ι) (x : Ω) := W i x∩Icc a b
  let D := ((b-a)*u+z)/R
  have hD : 0≤D := by unfold D; positivity [sub_nonneg.mpr hab]
  have hW (i : ι) : MeasurableSet {p : Ω×ℝ | p.2∈W i p.1} := measurableSet_le (hY i).norm measurable_const
  have hV (i : ι) : MeasurableSet {p : Ω×ℝ | p.2∈V i p.1} := (hW i).inter (measurable_snd measurableSet_Icc)
  have H := hat_tests_clock_gain μ ν V hV (fun _=>Icc a b) (fun _=>measurableSet_Icc)
    (fun _ _=>inter_subset_right) B (fun _=>z) (fun _=>u) R C D hR hC hD (fun _=>hz) (fun _=>hu)
  refine (H ?_ ?_ ?_).trans_eq ?_
  · intro x hx i
    have hm : MeasurableSet (W i x) := (measurable_const.prodMk measurable_id) (hW i)
    obtain ⟨t₀,ht₀,ht⟩ := hhit x hx i
    have he : u*δ=z := mul_div_cancel₀ _ hu.ne'
    have hd := hat_tests_atomic_dwell (fun t=>Y i (x,t)) a b δ u z
      (div_nonneg hz.le hu.le) hu.le he.le (hspeed x hx i) hm ht₀ ht
    refine hd.trans_eq ?_
    have hv : MeasurableSet (W i x ∩ Icc a b) := hm.inter measurableSet_Icc
    unfold ν
    rw [add_apply,add_apply,Measure.restrict_apply hm,Measure.restrict_apply hv,
      Set.inter_assoc,Set.inter_self,smul_apply,smul_apply,Measure.dirac_apply' _ hm,Measure.dirac_apply' _ hv]
    by_cases hb : b∈W i x
    · have hb' : b∈W i x∩Icc a b := ⟨hb,hab,le_rfl⟩
      simp [V,hb,hb']
    · have hb' : b∉W i x∩Icc a b := fun h=>hb h.1
      simp [V,hb,hb']
  · intro i
    refine (hat_tests_atomic_clock_le a b δ (Icc a b) measurableSet_Icc).trans ?_
    rw [Real.volume_Icc,←ENNReal.ofReal_add (sub_nonneg.mpr hab) (div_nonneg hz.le hu.le)]
    apply ENNReal.ofReal_le_ofReal
    unfold D
    field_simp [hu.ne',hR.ne']
    <;> ring_nf
    <;> exact le_rfl
  · intro t ht
    exact (measure_mono (show {x | ∀ i,t i∈V i x}⊆{x | ∀ i,‖Y i (x,t i)‖≤2*z} from
      fun x hx i=>(hx i).1)).trans (hK t ht)
  · apply Finset.prod_congr rfl
    intro i _
    congr 1
    unfold D
    ring

end ChaosF.Proofs
