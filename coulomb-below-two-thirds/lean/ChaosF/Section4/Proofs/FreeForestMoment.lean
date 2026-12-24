module
public import ChaosF.Section4.Proofs.FreeForestOrder
public import ChaosF.Level1.Proofs.TreeMean

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

def freeForestEvent {α : Type*} {n : ℕ} (E : α → α → Prop) (p : Fin n → Fin n) :
    Set (Fin n → α) := {z | ∀ i, p i ≠ i → E (z (p i)) (z i)}

theorem free_forest_event_meas {α : Type*} [MeasurableSpace α] {n : ℕ}
    (E : α → α → Prop) (hE : MeasurableSet {q : α × α | E q.1 q.2}) (p : Fin n → Fin n) :
    MeasurableSet (freeForestEvent E p) := by
  have he : freeForestEvent E p = ⋂ i, if p i=i then univ else (fun z => (z (p i),z i)) ⁻¹' {q : α × α | E q.1 q.2} := by
    ext z
    simp only [freeForestEvent,mem_setOf_eq,mem_iInter]
    constructor
    · intro h i
      split_ifs with hi
      · exact mem_univ _
      · exact h i hi
    · intro h i hi
      have hh := h i
      rwa [if_neg hi] at hh
  rw [he]
  apply MeasurableSet.iInter
  intro i
  split_ifs
  · exact MeasurableSet.univ
  · exact hE.preimage ((measurable_pi_apply _).prodMk (measurable_pi_apply _))

theorem free_ordered_forest_moment {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {n : ℕ} (E : α → α → Prop)
    (hE : MeasurableSet {q : α × α | E q.1 q.2}) (ρ : ℝ≥0∞)
    (hρ : ∀ x, μ {y | E x y} ≤ ρ)
    (p : Fin n → Fin n) (hp : ∀ i, (p i).val ≤ i.val) :
    (Measure.pi fun _ : Fin n => μ) (freeForestEvent E p) ≤ ∏ i, if p i=i then 1 else ρ := by
  cases n with
  | zero => simp [freeForestEvent]
  | succ m =>
    let q : Fin m → Fin (m+1) := fun i => if p i.succ=i.succ then 0 else p i.succ
    have hq (i : Fin m) : (q i).val < i.val+1 := by
      unfold q
      split_ifs with hi
      · simp
      · have h := hp i.succ
        have hh : (p i.succ).val ≠ (i.succ).val := fun he => hi (Fin.ext he)
        simp only [Fin.val_succ] at h hh
        omega
    let θ : Fin m → α → α → ℝ≥0∞ := fun i x y => if p i.succ=i.succ then 1 else if E x y then 1 else 0
    have hm (i : Fin m) : Measurable (Function.uncurry (θ i)) := by
      unfold θ Function.uncurry
      split_ifs
      · exact measurable_const
      · exact measurable_const.indicator hE
    let R : Fin m → ℝ≥0∞ := fun i => if p i.succ=i.succ then 1 else ρ
    have hμ (i : Fin m) (x : α) : ∫⁻ y, θ i x y ∂μ ≤ R i := by
      unfold θ R
      by_cases hi : p i.succ=i.succ
      · simp [hi]
      · simp only [hi,if_false]
        have he : (fun y => if E x y then (1:ℝ≥0∞) else 0) = ({y | E x y}).indicator 1 := by
          funext y; by_cases hh : E x y <;> simp [hh]
        have hs : MeasurableSet {y | E x y} := hE.preimage (measurable_const.prodMk measurable_id)
        rw [he,lintegral_indicator_one hs]
        exact hρ x
    have hroot : p 0=0 := Fin.ext (by have := hp 0; simp at this ⊢; omega)
    rw [←lintegral_indicator_one (free_forest_event_meas E hE p)]
    refine (lintegral_mono (g := fun z => ∏ i : Fin m, θ i (z (q i)) (z i.succ)) ?_).trans ?_
    · intro z
      by_cases hz : z ∈ freeForestEvent E p
      · rw [indicator_of_mem hz]
        have hh (i : Fin m) : θ i (z (q i)) (z i.succ)=1 := by
          by_cases hi : p i.succ=i.succ
          · simp [θ,hi]
          · have he := hz i.succ hi
            simp [θ,q,hi,he]
        simp [hh]
      · rw [indicator_of_notMem hz]; exact zero_le
    · exact (tree_mean_bound_proof μ q hq θ hm R hμ).trans_eq (by
        rw [Fin.prod_univ_succ]
        simp [hroot,R])

theorem free_forest_moment {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {n : ℕ} (E : α → α → Prop)
    (hE : MeasurableSet {q : α × α | E q.1 q.2}) (ρ : ℝ≥0∞)
    (hρ : ∀ x, μ {y | E x y} ≤ ρ)
    (p : Fin n → Fin n) (r : Fin n → ℕ) (hr : ∀ i, p i≠i → r (p i)<r i) :
    (Measure.pi fun _ : Fin n => μ) (freeForestEvent E p) ≤
      ρ^((univ.filter fun i => p i≠i).card) := by
  obtain ⟨e,he⟩ := free_forest_order p r hr
  let q : Fin n → Fin n := fun i => e.symm (p (e i))
  have hq (i : Fin n) : q i=i ↔ p (e i)=e i := by
    unfold q
    exact Equiv.symm_apply_eq e
  let P := Measure.pi fun _ : Fin n => μ
  let map := (MeasurableEquiv.piCongrLeft (fun _ : Fin n => α) e).symm
  have hmp : MeasurePreserving map P P := (measurePreserving_piCongrLeft (α := fun _ : Fin n => α) (fun _ => μ) e).symm
  have hs : freeForestEvent E p = map ⁻¹' freeForestEvent E q := by
    ext z
    constructor
    · intro hz i hi
      have hn := fun h => hi ((hq i).mpr h)
      have hx := hz (e i) hn
      change E (z (e (q i))) (z (e i))
      simpa [q] using hx
    · intro hz i hi
      have hh : q (e.symm i) ≠ e.symm i := fun h => hi (by simpa using (hq _).mp h)
      have hx := hz (e.symm i) hh
      change E (z (e (q (e.symm i)))) (z (e (e.symm i))) at hx
      simpa [q] using hx
  rw [hs,hmp.measure_preimage (free_forest_event_meas E hE q).nullMeasurableSet]
  refine (free_ordered_forest_moment μ E hE ρ hρ q he).trans_eq ?_
  simp only [hq]
  rw [e.prod_comp (fun i : Fin n => if p i=i then (1:ℝ≥0∞) else ρ)]
  rw [←Finset.prod_const]
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : p i=i <;> simp [hi]
end ChaosF.Proofs
