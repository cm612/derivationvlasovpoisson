module

public import ChaosF.Section3.SamplingDefs

/-! # Product-measure chain bound for forests (`fc_chain`) -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

variable {α : Type*} [MeasurableSpace α]

/-- The coordinates of `Φ.symm (v, w)`. -/
lemma fc_symm_apply {N : ℕ} (p : Fin N → Prop) [DecidablePred p]
    (v : {i // p i} → α) (w : {i // ¬ p i} → α) (c : Fin N) :
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => α) p).symm (v, w) c =
      if h : p c then v ⟨c, h⟩ else w ⟨c, h⟩ := rfl

/-- Splitting a product measure on `Fin N → α` into the coordinates satisfying `p` and the rest. -/
lemma fc_split (μ : Measure α) [IsProbabilityMeasure μ] {N : ℕ} (p : Fin N → Prop)
    [DecidablePred p] (S : Set (Fin N → α)) (hS : MeasurableSet S) :
    Measure.pi (fun _ : Fin N => μ) S = ∫⁻ w : (∀ i : {i // ¬ p i}, α),
      Measure.pi (fun _ : {i // p i} => μ)
        {v | (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => α) p).symm (v, w) ∈ S}
        ∂Measure.pi (fun _ : {i // ¬ p i} => μ) := by
  set Φ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => α) p with hΦ
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N => μ) p
  have hT : MeasurableSet (Φ.symm ⁻¹' S) := Φ.symm.measurable hS
  have h1 : Measure.pi (fun _ : Fin N => μ) S =
      ((Measure.pi fun _ : {i // p i} => μ).prod (Measure.pi fun _ : {i // ¬ p i} => μ))
        (Φ.symm ⁻¹' S) := by
    rw [← hmp.measure_preimage hT.nullMeasurableSet]
    congr 1
    ext x
    show x ∈ S ↔ Φ.symm (Φ x) ∈ S
    rw [Φ.symm_apply_apply]
  rw [h1, Measure.prod_apply_symm hT]
  rfl

/-- Marginal of the product measure on the coordinates `p` along an injective tuple `t` filling them. -/
lemma fc_marg (μ : Measure α) [IsProbabilityMeasure μ] {N s : ℕ} (p : Fin N → Prop)
    [DecidablePred p] (t : Fin s → Fin N) (ht : Function.Injective t) (hp : ∀ b, p (t b))
    (hsur : ∀ c, p c → ∃ b, t b = c) :
    MeasurePreserving (fun v : {i // p i} → α => fun b : Fin s => v ⟨t b, hp b⟩)
      (Measure.pi fun _ : {i // p i} => μ) (Measure.pi fun _ : Fin s => μ) := by
  have hbij : Function.Bijective (fun b : Fin s => (⟨t b, hp b⟩ : {i // p i})) := by
    refine ⟨fun b b' h => ht (congrArg Subtype.val h), fun c => ?_⟩
    obtain ⟨b, hb⟩ := hsur c.1 c.2
    exact ⟨b, Subtype.ext hb⟩
  let e : Fin s ≃ {i // p i} := Equiv.ofBijective _ hbij
  have hm := (measurePreserving_piCongrLeft (α := fun _ : {i // p i} => α)
    (fun _ : {i // p i} => μ) e).symm
  exact hm

/-- The fibre of the section over fixed outside coordinates: the bound `B` passes to it. -/
lemma fc_sec (μ : Measure α) [IsProbabilityMeasure μ] {N s : ℕ} (p : Fin N → Prop)
    [DecidablePred p] (t : Fin s → Fin N) (ht : Function.Injective t) (hp : ∀ b, p (t b))
    (hsur : ∀ c, p c → ∃ b, t b = c)
    (E : Set ((Fin N → α) × (Fin s → α))) (hE : MeasurableSet E) (B : ℝ≥0∞)
    (hB : ∀ Z : Fin N → α, Measure.pi (fun _ : Fin s => μ) {y | (Z, y) ∈ E} ≤ B)
    (hdepE : ∀ Z Z' : Fin N → α, (∀ c, ¬ p c → Z c = Z' c) → ∀ y, ((Z, y) ∈ E ↔ (Z', y) ∈ E))
    (w : ∀ i : {i // ¬ p i}, α) (v0 : {i // p i} → α) :
    Measure.pi (fun _ : {i // p i} => μ)
      {v | ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => α) p).symm (v, w),
        fun b => (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => α) p).symm (v, w) (t b))
          ∈ E} ≤ B := by
  set Φ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => α) p with hΦ
  set Z0 := Φ.symm (v0, w) with hZ0
  set G : Set (Fin s → α) := {y | (Z0, y) ∈ E} with hG
  have hGm : MeasurableSet G := hE.preimage measurable_prodMk_left
  have hρ := fc_marg μ p t ht hp hsur
  have hset : {v : {i // p i} → α | ((Φ.symm (v, w)),
      fun b => Φ.symm (v, w) (t b)) ∈ E} =
      (fun v : {i // p i} → α => fun b : Fin s => v ⟨t b, hp b⟩) ⁻¹' G := by
    ext v
    have hc : ∀ c, ¬ p c → Φ.symm (v, w) c = Z0 c := by
      intro c hc
      rw [hZ0, fc_symm_apply, fc_symm_apply, dif_neg hc, dif_neg hc]
    have h2 : (fun b => Φ.symm (v, w) (t b)) = fun b : Fin s => v ⟨t b, hp b⟩ := by
      funext b
      rw [fc_symm_apply, dif_pos (hp b)]
    show ((Φ.symm (v, w)), fun b => Φ.symm (v, w) (t b)) ∈ E ↔
      (fun b : Fin s => v ⟨t b, hp b⟩) ∈ G
    rw [h2]
    exact hdepE (Φ.symm (v, w)) Z0 hc _
  rw [hset, hρ.measure_preimage hGm.nullMeasurableSet]
  exact hB Z0

omit [MeasurableSpace α] in
/-- Agreement of the events of `j` when two configurations agree outside the range of `t i`. -/
lemma fc_agree {N n : ℕ} (s : Fin n → ℕ) (t : ∀ i, Fin (s i) → Fin N)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Set.range (t i)) (Set.range (t j)))
    (rk : Fin n → ℕ) (E : ∀ i, Set ((Fin N → α) × (Fin (s i) → α)))
    (hdep : ∀ i, ∀ Z Z' : Fin N → α, (∀ a, (∀ j, rk i ≤ rk j → a ∉ Set.range (t j)) → Z a = Z' a) →
      ∀ y, ((Z, y) ∈ E i ↔ (Z', y) ∈ E i))
    (i j : Fin n) (hji : rk j ≤ rk i) (hij : j ≠ i) (Z Z' : Fin N → α)
    (hZ : ∀ c, c ∉ Set.range (t i) → Z c = Z' c) :
    (Z, fun b => Z (t j b)) ∈ E j ↔ (Z', fun b => Z' (t j b)) ∈ E j := by
  have hA : (fun b => Z (t j b)) = fun b => Z' (t j b) :=
    funext fun b => hZ (t j b) (Set.disjoint_left.mp (hdisj j i hij) (mem_range_self b))
  have hdepj := hdep j Z Z' (fun c hc => hZ c (hc i hji))
  rw [hA]
  exact hdepj _

omit [MeasurableSpace α] in
/-- The event that the tuple of the `i`-th tree, read through `t i`, lies in `E i`. -/
def fcSet {N n : ℕ} {s : Fin n → ℕ} (t : ∀ i, Fin (s i) → Fin N)
    (E : ∀ i, Set ((Fin N → α) × (Fin (s i) → α))) (i : Fin n) : Set (Fin N → α) :=
  {Z | (Z, fun b => Z (t i b)) ∈ E i}

/-- One step: removing an index of maximal rank from a finite family. -/
lemma fc_step (μ : Measure α) [IsProbabilityMeasure μ] {N n : ℕ} (s : Fin n → ℕ)
    (t : ∀ i, Fin (s i) → Fin N) (hinj : ∀ i, Function.Injective (t i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (Set.range (t i)) (Set.range (t j)))
    (rk : Fin n → ℕ) (E : ∀ i, Set ((Fin N → α) × (Fin (s i) → α)))
    (hE : ∀ i, MeasurableSet (E i))
    (hdep : ∀ i, ∀ Z Z' : Fin N → α, (∀ a, (∀ j, rk i ≤ rk j → a ∉ Set.range (t j)) → Z a = Z' a) →
      ∀ y, ((Z, y) ∈ E i ↔ (Z', y) ∈ E i))
    (B : Fin n → ℝ≥0∞)
    (hB : ∀ i (Z : Fin N → α), Measure.pi (fun _ : Fin (s i) => μ) {y | (Z, y) ∈ E i} ≤ B i)
    (a : Fin n) (J : Finset (Fin n)) (ha : a ∉ J) (hmax : ∀ x ∈ J, rk x ≤ rk a) :
    Measure.pi (fun _ : Fin N => μ) ((⋂ i ∈ J, fcSet t E i) ∩ fcSet t E a) ≤
      B a * Measure.pi (fun _ : Fin N => μ) (⋂ i ∈ J, fcSet t E i) := by
  have hAm : ∀ i, MeasurableSet (fcSet t E i) := fun i =>
    (hE i).preimage (measurable_id.prodMk (measurable_pi_iff.mpr fun b => measurable_pi_apply (t i b)))
  have hSm : MeasurableSet (⋂ i ∈ J, fcSet t E i) :=
    Finset.measurableSet_biInter J fun i _ => hAm i
  set S := ⋂ i ∈ J, fcSet t E i with hS
  obtain ⟨p, hp⟩ : ∃ p : Fin N → Prop, p = fun c => c ∈ Set.range (t a) := ⟨_, rfl⟩
  have hpp : ∀ b, p (t a b) := fun b => by rw [hp]; exact mem_range_self b
  have hsur : ∀ c, p c → ∃ b, t a b = c := fun c hc => by rw [hp] at hc; exact hc
  have hdepE : ∀ Z Z' : Fin N → α, (∀ c, ¬ p c → Z c = Z' c) →
      ∀ y, ((Z, y) ∈ E a ↔ (Z', y) ∈ E a) :=
    fun Z Z' hZ y => hdep a Z Z' (fun c hc => hZ c (by rw [hp]; exact hc a le_rfl)) y
  set Φ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => α) p with hΦ
  have hfm : Measurable fun w : (∀ i : {i // ¬ p i}, α) =>
      Measure.pi (fun _ : {i // p i} => μ) {v | Φ.symm (v, w) ∈ S} :=
    measurable_measure_prodMk_right (Φ.symm.measurable hSm)
  have hpt : ∀ w : (∀ i : {i // ¬ p i}, α),
      Measure.pi (fun _ : {i // p i} => μ) {v | Φ.symm (v, w) ∈ S ∩ fcSet t E a} ≤
        B a * Measure.pi (fun _ : {i // p i} => μ) {v | Φ.symm (v, w) ∈ S} := by
    intro w
    by_cases hF : Measure.pi (fun _ : {i // p i} => μ) {v | Φ.symm (v, w) ∈ S} = 0
    · rw [hF, mul_zero]
      exact le_of_le_of_eq (measure_mono fun v hv => hv.1) hF
    · obtain ⟨v0, hv0⟩ := nonempty_of_measure_ne_zero hF
      have hv0' : Φ.symm (v0, w) ∈ S := hv0
      have hagree : ∀ v : {i // p i} → α, ∀ c, c ∉ Set.range (t a) →
          Φ.symm (v0, w) c = Φ.symm (v, w) c := by
        intro v c hc
        have hnc : ¬ p c := by rw [hp]; exact hc
        rw [fc_symm_apply, fc_symm_apply, dif_neg hnc, dif_neg hnc]
      have hall : ∀ v : {i // p i} → α, Φ.symm (v, w) ∈ S := by
        intro v
        rw [hS, Set.mem_iInter₂]
        intro j hj
        have hj' := (Set.mem_iInter₂.mp (hv0' : Φ.symm (v0, w) ∈ ⋂ i ∈ J, fcSet t E i)) j hj
        exact (fc_agree s t hdisj rk E hdep a j (hmax j hj) (fun h => ha (h ▸ hj))
          (Φ.symm (v0, w)) (Φ.symm (v, w)) (hagree v)).mp hj'
      have hset1 : {v : {i // p i} → α | Φ.symm (v, w) ∈ S} = Set.univ :=
        Set.eq_univ_of_forall hall
      have hset2 : {v : {i // p i} → α | Φ.symm (v, w) ∈ S ∩ fcSet t E a} =
          {v | Φ.symm (v, w) ∈ fcSet t E a} := by
        ext v
        simp only [Set.mem_setOf_eq, Set.mem_inter_iff, hall v, true_and]
      rw [hset2, hset1, measure_univ, mul_one]
      exact fc_sec μ p (t a) (hinj a) hpp hsur (E a) (hE a) (B a) (hB a) hdepE w v0
  calc Measure.pi (fun _ : Fin N => μ) (S ∩ fcSet t E a)
      = ∫⁻ w : (∀ i : {i // ¬ p i}, α), Measure.pi (fun _ : {i // p i} => μ)
          {v | Φ.symm (v, w) ∈ S ∩ fcSet t E a} ∂Measure.pi (fun _ : {i // ¬ p i} => μ) :=
        fc_split μ p _ (hSm.inter (hAm a))
    _ ≤ ∫⁻ w : (∀ i : {i // ¬ p i}, α), B a * Measure.pi (fun _ : {i // p i} => μ)
          {v | Φ.symm (v, w) ∈ S} ∂Measure.pi (fun _ : {i // ¬ p i} => μ) :=
        lintegral_mono fun w => hpt w
    _ = B a * ∫⁻ w : (∀ i : {i // ¬ p i}, α), Measure.pi (fun _ : {i // p i} => μ)
          {v | Φ.symm (v, w) ∈ S} ∂Measure.pi (fun _ : {i // ¬ p i} => μ) :=
        lintegral_const_mul _ hfm
    _ = B a * Measure.pi (fun _ : Fin N => μ) S := by rw [fc_split μ p S hSm]

/-- The chain bound (`fc_chain`): the probability that every tuple `Z ∘ t i` lies in `E i`. -/
theorem fc_chain (μ : Measure α) [IsProbabilityMeasure μ] {N n : ℕ} (s : Fin n → ℕ)
    (t : ∀ i, Fin (s i) → Fin N) (hinj : ∀ i, Function.Injective (t i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (Set.range (t i)) (Set.range (t j)))
    (rk : Fin n → ℕ) (hrk : Function.Injective rk)
    (E : ∀ i, Set ((Fin N → α) × (Fin (s i) → α))) (hE : ∀ i, MeasurableSet (E i))
    (hdep : ∀ i, ∀ Z Z' : Fin N → α, (∀ a, (∀ j, rk i ≤ rk j → a ∉ Set.range (t j)) → Z a = Z' a) →
      ∀ y, ((Z, y) ∈ E i ↔ (Z', y) ∈ E i))
    (B : Fin n → ℝ≥0∞)
    (hB : ∀ i (Z : Fin N → α), Measure.pi (fun _ : Fin (s i) => μ) {y | (Z, y) ∈ E i} ≤ B i) :
    Measure.pi (fun _ : Fin N => μ) {Z | ∀ i, (Z, fun a => Z (t i a)) ∈ E i} ≤ ∏ i, B i := by
  have key : ∀ J : Finset (Fin n),
      Measure.pi (fun _ : Fin N => μ) (⋂ i ∈ J, fcSet t E i) ≤ ∏ i ∈ J, B i := by
    intro J
    refine Finset.induction_on_max_value rk J ?_ ?_
    · simp
    · intro a J ha hmax ih
      rw [Finset.set_biInter_insert, Finset.prod_insert ha, Set.inter_comm]
      refine (fc_step μ s t hinj hdisj rk E hE hdep B hB a J ha hmax).trans ?_
      gcongr
  have hset : {Z | ∀ i, (Z, fun a => Z (t i a)) ∈ E i} =
      ⋂ i ∈ (Finset.univ : Finset (Fin n)), fcSet t E i := by
    ext Z
    simp [fcSet]
  rw [hset]
  exact key _

end ChaosF.Proofs
