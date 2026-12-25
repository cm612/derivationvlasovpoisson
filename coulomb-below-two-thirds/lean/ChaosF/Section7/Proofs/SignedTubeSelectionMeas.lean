module
public import ChaosF.Section7.Proofs.SignedSpatialHitMeas

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory

/-- Closed compact-window phase-space hits, with both position and velocity
constraints at the same time. -/
theorem signed_phase_hit_closed {T pad : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {s a b r u : ℝ} (hs : s∈paddedWindow T pad) (hle : a ≤ b)
    (hab : Icc a b ⊆ paddedWindow T pad) :
    IsClosed {p : Phase × Phase | ∃ t∈Icc a b,
      ‖(φ t s p.1).1-(φ t s p.2).1‖ ≤ r ∧ ‖(φ t s p.1).2-(φ t s p.2).2‖ ≤ u} := by
  let c := fun t : ℝ => max a (min t b)
  have hc (t) : c t∈Icc a b := ⟨le_max_left _ _,max_le hle (min_le_right _ _)⟩
  have he (t) (ht : t∈Icc a b) : c t=t := by unfold c; rw [min_eq_left ht.2,max_eq_right ht.1]
  have hcm : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hφc := visit_flow_continuous_on_clock hφ hs c hcm (fun t => hab (hc t))
  let I := Icc a b
  let U := {p : (Phase × Phase) × I |
      ‖(φ (c p.2.val) s p.1.1).1-(φ (c p.2.val) s p.1.2).1‖ ≤ r ∧
      ‖(φ (c p.2.val) s p.1.1).2-(φ (c p.2.val) s p.1.2).2‖ ≤ u}
  have htime : Continuous (fun p : (Phase × Phase) × I => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hX := hφc.comp (continuous_fst.fst.prodMk htime)
  have hY := hφc.comp (continuous_fst.snd.prodMk htime)
  have hU : IsClosed U := (isClosed_le (hX.fst.sub hY.fst).norm continuous_const).inter
    (isClosed_le (hX.snd.sub hY.snd).norm continuous_const)
  haveI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have hF := isClosedMap_fst_of_compactSpace U hU
  convert hF using 1
  ext p
  constructor
  · rintro ⟨t,ht,hHit⟩
    exact ⟨(p,⟨t,ht⟩),by simpa only [U,mem_setOf_eq,he t ht] using hHit,rfl⟩
  · rintro ⟨⟨p',t⟩,hU',rfl⟩
    exact ⟨t.val,t.property,by simpa only [U,mem_setOf_eq,he t.val t.property] using hU'⟩

/-- Testing every reference mark in a compact box is measurable, even
though the receiver weights need not be continuous. A violation is
certified by a finite subset of receivers hit by a common reference mark. -/
theorem signed_uniform_tube_mass_measurable {Ω B ι : Type*}
    [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [TopologicalSpace B] [CompactSpace B] [Fintype ι]
    (H : ι → Set (Ω × B)) (hH : ∀ i, IsClosed (H i))
    (π : Ω → ι → ℝ) (hπ : ∀ i, Measurable (fun x => π x i))
    (hπ₀ : ∀ x i, 0 ≤ π x i) (b : ℝ) :
    open Classical in
    MeasurableSet {x : Ω | ∀ z : B,
      ∑ i∈Finset.univ.filter (fun i => (x,z)∈H i), π x i ≤ b} := by
  classical
  let C := fun J : Finset ι => Prod.fst '' (⋂ i∈J, H i)
  have hC (J : Finset ι) : MeasurableSet (C J) :=
    (isClosedMap_fst_of_compactSpace _ (isClosed_iInter (fun i => isClosed_iInter (fun _ => hH i)))).measurableSet
  have hEq : {x : Ω | ∀ z : B,
      ∑ i∈Finset.univ.filter (fun i => (x,z)∈H i), π x i ≤ b} =
      ⋂ J : Finset ι, (C J)ᶜ ∪ {x : Ω | ∑ i∈J, π x i ≤ b} := by
    ext x
    simp only [mem_setOf_eq,mem_iInter,mem_union,mem_compl_iff]
    constructor
    · intro hx J
      by_cases hc : x∈C J
      · right
        obtain ⟨⟨x',z⟩,hz,rfl⟩ := hc
        apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hπ₀ x' i)) (hx z)
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_iInter.mp (mem_iInter.mp hz i) hi⟩
      · exact Or.inl hc
    · intro hx z
      let J := Finset.univ.filter (fun i => (x,z)∈H i)
      have hmem : x∈C J := ⟨(x,z),mem_iInter.mpr (fun i => mem_iInter.mpr
        (fun hi => (Finset.mem_filter.mp hi).2)),rfl⟩
      exact (hx J).resolve_left (not_not_intro hmem)
  rw [hEq]
  exact MeasurableSet.iInter (fun J => (hC J).compl.union
    (measurableSet_le (Finset.measurable_sum J (fun i _ => hπ i)) measurable_const))

/-- The finite selection can be tested against the literal continuum of
reference marks in the phase box, with a measurable cut for each receiver. -/
theorem signed_box_tube_selection_measurable {T pad : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {s a b : ℝ} (hs : s∈paddedWindow T pad) (hle : a ≤ b)
    (hab : Icc a b ⊆ paddedWindow T pad)
    {N : ℕ} {ι : Type*} (J : Finset ι) (R : ℝ) (y u B : ι → ℝ)
    (π : (Fin N → Phase) → Fin N → ℝ)
    (hπ : ∀ i, Measurable (fun Z => π Z i)) (hπ₀ : ∀ Z i, 0 ≤ π Z i)
    (cut : (Fin N → Phase) → Finset (Fin N))
    (hcut : ∀ i, MeasurableSet {Z | i∈cut Z}) :
    open Classical in
    MeasurableSet {Z : Fin N → Phase | ∀ j∈J, ∀ z : Phase, ‖z‖ ≤ R →
      ∑ i∈(Finset.univ.filter (fun i => ∃ t∈Icc a b,
        ‖(φ t s (Z i)).1-(φ t s z).1‖ ≤ y j ∧
        ‖(φ t s (Z i)).2-(φ t s z).2‖ ≤ u j)) \ cut Z, π Z i ≤ B j} := by
  classical
  let Q := Metric.closedBall (0 : Phase) R
  haveI : CompactSpace Q := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let π' := fun Z i => if i∈cut Z then (0:ℝ) else π Z i
  have hπ' (i) : Measurable (fun Z => π' Z i) :=
    Measurable.ite (hcut i) measurable_const (hπ i)
  have hp' (Z i) : 0 ≤ π' Z i := by unfold π'; split_ifs <;> simp [hπ₀]
  have hEq : {Z : Fin N → Phase | ∀ j∈J, ∀ z : Phase, ‖z‖ ≤ R →
      ∑ i∈(Finset.univ.filter (fun i => ∃ t∈Icc a b,
        ‖(φ t s (Z i)).1-(φ t s z).1‖ ≤ y j ∧
        ‖(φ t s (Z i)).2-(φ t s z).2‖ ≤ u j)) \ cut Z, π Z i ≤ B j} =
      ⋂ j∈J, {Z : Fin N → Phase | ∀ z : Phase, ‖z‖ ≤ R →
      ∑ i∈(Finset.univ.filter (fun i => ∃ t∈Icc a b,
        ‖(φ t s (Z i)).1-(φ t s z).1‖ ≤ y j ∧
        ‖(φ t s (Z i)).2-(φ t s z).2‖ ≤ u j)) \ cut Z, π Z i ≤ B j} := by ext Z; simp
  rw [hEq]
  apply MeasurableSet.biInter J.countable_toSet
  intro j _
  let H := fun i : Fin N => (fun p : (Fin N → Phase) × Q => (p.1 i,p.2.val)) ⁻¹'
    {p : Phase × Phase | ∃ t∈Icc a b,
      ‖(φ t s p.1).1-(φ t s p.2).1‖ ≤ y j ∧ ‖(φ t s p.1).2-(φ t s p.2).2‖ ≤ u j}
  have hH (i) : IsClosed (H i) :=
    (signed_phase_hit_closed hφ hs hle hab).preimage
      (((continuous_apply i).comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  refine (signed_uniform_tube_mass_measurable H hH π' hπ' hp' (B j)).congr ?_
  ext Z
  simp only [mem_setOf_eq]
  have hsum (z : Q) : (∑ i∈Finset.univ.filter (fun i => (Z,z)∈H i), π' Z i) =
      ∑ i∈(Finset.univ.filter (fun i => ∃ t∈Icc a b,
        ‖(φ t s (Z i)).1-(φ t s z.val).1‖≤y j ∧
        ‖(φ t s (Z i)).2-(φ t s z.val).2‖≤u j)) \ cut Z, π Z i := by
    let K := Finset.univ.filter (fun i => (Z,z)∈H i)
    change (∑ i∈K, π' Z i) = ∑ i∈K \ cut Z, π Z i
    have he : K \ cut Z = K.filter (fun i => i∉cut Z) := by ext i; simp
    rw [he]
    conv_rhs => rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hc : i∈cut Z <;> simp [π',hc]
  simp_rw [hsum]
  constructor
  · intro hh z hz
    exact hh ⟨z,by simpa only [Q,Metric.mem_closedBall,dist_zero_right] using hz⟩
  · intro hh z
    exact hh z (by simpa only [Q,Metric.mem_closedBall,dist_zero_right] using z.property)

end ChaosF.S7
