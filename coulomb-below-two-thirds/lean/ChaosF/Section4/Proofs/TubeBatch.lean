module
public import ChaosF.Section4.Proofs.FreeFlight

/-! The Part E launch batch selection proof, generalized to arbitrary finite grids of events. -/

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Classical Filter
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

lemma tube_piFinset_card {n : ℕ} {α : Type*} [DecidableEq α] (G : Finset (α)) (g0 : α) (F : Finset (Finset (Fin n))) :
    (Fintype.piFinset (fun S : Finset (Fin n) => if S ∈ F then G else {g0})).card =
      G.card ^ F.card := by
  rw [Fintype.card_piFinset]
  have h1 : ∀ S : Finset (Fin n), (if S ∈ F then G else ({g0} : Finset (α))).card =
      if S ∈ F then G.card else 1 := by
    intro S; split_ifs <;> simp
  rw [Finset.prod_congr rfl (fun S _ => h1 S), Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const]

/-- A box with one grid point per batch: the labels of the batches of `F` lie in the sets `E (φ S)`.
The probability is at most `P0^(s m)` when the batches are disjoint of size `s`, `m` of them. -/
lemma tube_box_prob_le {n : ℕ} {α : Type*} [DecidableEq α] (μ : Measure Phase) [IsProbabilityMeasure μ] (E : α → Set Phase)
    (P0 : ℝ≥0∞) (hE : ∀ g, μ (E g) ≤ P0) (s m : ℕ) (F : Finset (Finset (Fin n)))
    (φ : Finset (Fin n) → α) (hdisj : (F : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hcard : ∀ S ∈ F, S.card = s) (hm : F.card = m) :
    Measure.pi (fun _ : Fin n => μ) {Z : Config n | ∀ S ∈ F, ∀ i ∈ S, Z i ∈ E (φ S)} ≤
      P0 ^ (s * m) := by
  have hset : {Z : Config n | ∀ S ∈ F, ∀ i ∈ S, Z i ∈ E (φ S)} =
      Set.univ.pi (fun i => ⋂ S ∈ F, if i ∈ S then E (φ S) else univ) := by
    ext Z
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_iInter₂, mem_setOf_eq]
    constructor
    · intro h i S hS
      by_cases hi : i ∈ S
      · simp only [hi, if_true]; exact h S hS i hi
      · simp only [hi, if_false]; exact trivial
    · intro h S hS i hi
      have := h i S hS
      simpa [hi] using this
  rw [hset, Measure.pi_pi]
  have hle : ∀ i : Fin n, μ (⋂ S ∈ F, if i ∈ S then E (φ S) else univ) ≤
      if i ∈ F.biUnion id then P0 else 1 := by
    intro i
    by_cases hi : i ∈ F.biUnion id
    · rw [if_pos hi]
      obtain ⟨S, hS, hiS⟩ := Finset.mem_biUnion.1 hi
      refine le_trans (measure_mono ?_) (hE (φ S))
      intro Z hZ
      have := Set.mem_iInter₂.1 hZ S hS
      simpa [show i ∈ S from hiS] using this
    · rw [if_neg hi]
      exact prob_le_one
  have hU : (F.biUnion id).card = s * m := by
    rw [Finset.card_biUnion hdisj]
    rw [Finset.sum_congr rfl (fun S hS => (show (id S).card = s from hcard S hS))]
    rw [Finset.sum_const, hm, smul_eq_mul, mul_comm]
  calc ∏ i : Fin n, μ (⋂ S ∈ F, if i ∈ S then E (φ S) else univ)
      ≤ ∏ i : Fin n, (if i ∈ F.biUnion id then P0 else 1) :=
        Finset.prod_le_prod' (fun i _ => hle i)
    _ = P0 ^ (F.biUnion id).card := by
        rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    _ = P0 ^ (s * m) := by rw [hU]


theorem tube_batches_omit {N : ℕ} {α : Type*} [DecidableEq α] (Z : Config N) (G : Finset α) (E : α → Set Phase) (K m : ℕ)
    (hK : 1 ≤ K)
    (hfew : ¬ ∃ batches : Finset (Finset (Fin N)), batches.card = m ∧
      (∀ S ∈ batches, S.card = K ∧ ∃ g ∈ G, ∀ i ∈ S, Z i ∈ E g) ∧
      (batches : Set (Finset (Fin N))).PairwiseDisjoint id) :
    ∃ omitted : Finset (Fin N), omitted.card ≤ (m-1)*K ∧ ∀ g ∈ G,
      ((Finset.univ.filter (fun i => i ∉ omitted ∧ Z i ∈ E g)).card:ℕ) < K := by
  set Q : Finset (Finset (Fin N)) → Prop := fun F =>
    (∀ S ∈ F, S.card = K ∧ ∃ g ∈ G, ∀ i ∈ S, Z i ∈ E g) ∧
      (F : Set (Finset (Fin N))).PairwiseDisjoint id with hQ
  obtain ⟨F, hFmem, hFmax⟩ := Finset.exists_max_image (Finset.univ.filter Q) Finset.card
    ⟨∅, by simp [hQ]⟩
  obtain ⟨hFprop, hFdisj⟩ := (Finset.mem_filter.1 hFmem).2
  have hcardF : F.card < m := by
    by_contra h
    push Not at h
    obtain ⟨F', hsub, hcard⟩ := Finset.exists_subset_card_eq h
    exact hfew ⟨F', hcard, fun S hS => hFprop S (hsub hS),
      hFdisj.subset (Finset.coe_subset.2 hsub)⟩
  refine ⟨F.biUnion id, ?_, ?_⟩
  · calc (F.biUnion id).card ≤ ∑ S ∈ F, S.card := Finset.card_biUnion_le
      _ = ∑ S ∈ F, K := Finset.sum_congr rfl fun S hS => (hFprop S hS).1
      _ = F.card * K := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (m-1) * K := Nat.mul_le_mul_right _ (by omega)
  · intro g hg
    by_contra hcon
    push Not at hcon
    obtain ⟨S, hST, hScard⟩ := Finset.exists_subset_card_eq hcon
    have hSprop : ∀ i ∈ S, i ∉ F.biUnion id ∧
        Z i ∈ E g := fun i hi =>
      (Finset.mem_filter.1 (hST hi)).2
    have hSnot : S ∉ F := by
      intro hSF
      have hne : S.Nonempty := by
        rw [← Finset.card_pos]; omega
      obtain ⟨i, hi⟩ := hne
      exact (hSprop i hi).1 (Finset.mem_biUnion.2 ⟨S, hSF, hi⟩)
    have hdisjS : ∀ S' ∈ F, Disjoint S S' := fun S' hS' => by
      rw [Finset.disjoint_left]
      intro i hi hi'
      exact (hSprop i hi).1 (Finset.mem_biUnion.2 ⟨S', hS', hi'⟩)
    have hFins : insert S F ∈ Finset.univ.filter Q := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro S' hS'
        rcases Finset.mem_insert.1 hS' with rfl | h
        · exact ⟨hScard, g, hg, fun i hi => (hSprop i hi).2⟩
        · exact hFprop S' h
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact absurd rfl hxy
        · exact hdisjS y hy
        · exact (hdisjS x hx).symm
        · exact hFdisj hx hy hxy
    have hle := hFmax (insert S F) hFins
    rw [Finset.card_insert_of_notMem hSnot] at hle
    omega


lemma tube_families_card_real (N s m : ℕ) :
    ((Finset.powersetCard m (Finset.powersetCard s (Finset.univ : Finset (Fin N)))).card : ℝ) ≤
      ((N:ℝ)^s / (s.factorial : ℝ))^m := by
  rw [Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have h1 := Nat.choose_le_pow_div (α := ℝ) m (N.choose s)
  have h2 : (1:ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have h3 : ((N.choose s : ℕ) : ℝ) ≤ (N:ℝ)^s / (s.factorial : ℝ) := by
    have := Nat.choose_le_pow_div (α := ℝ) s N
    push_cast at this
    exact this
  calc (((N.choose s).choose m : ℕ) : ℝ)
      ≤ ((N.choose s : ℕ) : ℝ)^m / (m.factorial : ℝ) := h1
    _ ≤ ((N.choose s : ℕ) : ℝ)^m := div_le_self (by positivity) h2
    _ ≤ ((N:ℝ)^s / (s.factorial : ℝ))^m := pow_le_pow_left₀ (Nat.cast_nonneg _) h3 m

lemma tube_batch_bad_le {α : Type*} [DecidableEq α] (g0 : α) (μ : Measure Phase) [IsProbabilityMeasure μ] (N s m : ℕ) (G : Finset α) (E : α → Set Phase) (q : ℝ) (hq0 : 0≤q) (hbound : ∀ g : α, μ (E g) ≤ ENNReal.ofReal q) :
    Measure.pi (fun _ : Fin N => μ) {Z : Config N | ∃ batches : Finset (Finset (Fin N)), batches.card = m ∧
        (∀ S ∈ batches, S.card = s ∧ ∃ g ∈ G, ∀ i ∈ S, Z i ∈ E g) ∧
        (batches : Set (Finset (Fin N))).PairwiseDisjoint id} ≤
      ENNReal.ofReal ((((N:ℝ)^s / (s.factorial:ℝ)) * (G.card:ℝ) *
        q^s) ^ m) := by
  obtain ⟨P, hP⟩ : ∃ P : Finset (Finset (Finset (Fin N))),
      P = Finset.powersetCard m (Finset.powersetCard s (Finset.univ : Finset (Fin N))) := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P' : Finset (Finset (Finset (Fin N))),
      P' = P.filter (fun F : Finset (Finset (Fin N)) => (F : Set (Finset (Fin N))).PairwiseDisjoint id) := ⟨_, rfl⟩
  -- containment in a union of boxes indexed by (family, grid assignment)
  have hsub : {Z : Config N | ∃ batches : Finset (Finset (Fin N)), batches.card = m ∧
        (∀ S ∈ batches, S.card = s ∧ ∃ g ∈ G, ∀ i ∈ S, Z i ∈ E g) ∧
        (batches : Set (Finset (Fin N))).PairwiseDisjoint id} ⊆
      ⋃ F ∈ P', ⋃ φ ∈ Fintype.piFinset (fun S : Finset (Fin N) => if S ∈ F then G else {g0}),
        {Z : Config N | ∀ S ∈ F, ∀ i ∈ S,
          Z i ∈ E (φ S)} := by
    rintro Z ⟨batches, hcard, hSb, hdisj⟩
    have hbP : batches ∈ P' := by
      rw [hP', Finset.mem_filter, hP, Finset.mem_powersetCard]
      refine ⟨⟨fun S hS => ?_, hcard⟩, hdisj⟩
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (hSb S hS).1⟩
    have hsel : ∀ S : Finset (Fin N), ∃ g : α, S ∈ batches → g ∈ G ∧
        ∀ i ∈ S, Z i ∈ E g := by
      intro S
      by_cases hS : S ∈ batches
      · obtain ⟨g, hg, hgS⟩ := (hSb S hS).2
        exact ⟨g, fun _ => ⟨hg, hgS⟩⟩
      · exact ⟨g0, fun h => absurd h hS⟩
    choose φ0 hφ0 using hsel
    obtain ⟨φ, hφdef⟩ : ∃ φ : Finset (Fin N) → α,
        φ = fun S => if S ∈ batches then φ0 S else g0 := ⟨_, rfl⟩
    have hφmem : φ ∈ Fintype.piFinset (fun S : Finset (Fin N) => if S ∈ batches then G else {g0}) := by
      rw [Fintype.mem_piFinset]
      intro S
      by_cases hS : S ∈ batches
      · simp only [hφdef, hS, if_true]
        exact (hφ0 S hS).1
      · simp only [hφdef, hS, if_false, Finset.mem_singleton]
    refine Set.mem_iUnion₂.2 ⟨batches, hbP, Set.mem_iUnion₂.2 ⟨φ, hφmem, fun S hS i hi => ?_⟩⟩
    have hφS : φ S = φ0 S := by rw [hφdef]; simp only [hS, if_true]
    rw [hφS]
    exact (hφ0 S hS).2 i hi
  refine le_trans (measure_mono hsub) ?_
  refine le_trans (measure_biUnion_finset_le _ _) ?_
  refine le_trans (Finset.sum_le_sum fun F _ => measure_biUnion_finset_le _ _) ?_
  have hbox : ∀ F ∈ P', ∀ φ : Finset (Fin N) → α,
      Measure.pi (fun _ : Fin N => μ)
        {Z : Config N | ∀ S ∈ F, ∀ i ∈ S,
          Z i ∈ E (φ S)} ≤
      ENNReal.ofReal q ^ (s*m) := by
    intro F hF φ
    rw [hP', Finset.mem_filter, hP, Finset.mem_powersetCard] at hF
    obtain ⟨⟨hFsub, hFm⟩, hFdisj⟩ := hF
    have hcard : ∀ S ∈ F, S.card = s := fun S hS => (Finset.mem_powersetCard.1 (hFsub hS)).2
    exact tube_box_prob_le μ E
      (ENNReal.ofReal q) hbound s m F φ hFdisj hcard hFm
  have hfin : ∀ F ∈ P', ∑ φ ∈ Fintype.piFinset (fun S : Finset (Fin N) => if S ∈ F then G else {g0}),
      Measure.pi (fun _ : Fin N => μ)
        {Z : Config N | ∀ S ∈ F, ∀ i ∈ S,
          Z i ∈ E (φ S)} ≤
      ((G.card ^ m : ℕ) : ℝ≥0∞) * ENNReal.ofReal q ^ (s*m) := by
    intro F hF
    have hFm : F.card = m := by
      rw [hP', Finset.mem_filter, hP, Finset.mem_powersetCard] at hF
      exact hF.1.2
    calc _ ≤ ∑ φ ∈ Fintype.piFinset (fun S : Finset (Fin N) => if S ∈ F then G else {g0}),
          ENNReal.ofReal q ^ (s*m) :=
            Finset.sum_le_sum fun φ _ => hbox F hF φ
      _ = (Fintype.piFinset (fun S : Finset (Fin N) => if S ∈ F then G else {g0})).card •
            ENNReal.ofReal q ^ (s*m) := Finset.sum_const _
      _ = ((G.card ^ m : ℕ) : ℝ≥0∞) * ENNReal.ofReal q ^ (s*m) := by
            rw [tube_piFinset_card G g0 F, hFm, nsmul_eq_mul]
  refine le_trans (Finset.sum_le_sum hfin) ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcardP : ((P'.card : ℕ) : ℝ) ≤ ((N:ℝ)^s / (s.factorial:ℝ))^m := by
    have h1 : P'.card ≤ P.card := by rw [hP']; exact Finset.card_filter_le _ _
    have h2 := tube_families_card_real N s m
    rw [← hP] at h2
    exact le_trans (Nat.cast_le.2 h1) h2
  have hGnn : (0:ℝ) ≤ (G.card:ℝ) := Nat.cast_nonneg _
  have hreal : ((P'.card : ℕ) : ℝ) * (((G.card ^ m : ℕ) : ℝ) * q^(s*m)) ≤
      ((((N:ℝ)^s / (s.factorial:ℝ)) * (G.card:ℝ) *
        q^s) ^ m) := by
    have hexp : ((((N:ℝ)^s / (s.factorial:ℝ)) * (G.card:ℝ) *
        q^s) ^ m) =
        ((N:ℝ)^s / (s.factorial:ℝ))^m * (((G.card ^ m : ℕ) : ℝ) *
          q^(s*m)) := by
      push_cast
      ring
    rw [hexp]
    exact mul_le_mul_of_nonneg_right hcardP
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _))
  have hL : ((P'.card : ℕ) : ℝ≥0∞) * ((((G.card ^ m : ℕ)) : ℝ≥0∞) *
      ENNReal.ofReal q ^ (s*m)) =
      ENNReal.ofReal (((P'.card : ℕ) : ℝ) * (((G.card ^ m : ℕ) : ℝ) *
        q^(s*m))) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_pow hq0, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rw [hL]
  exact ENNReal.ofReal_le_ofReal hreal


/-- A finite grid's disjoint-heavy-batch event is measurable. -/
theorem tube_batch_bad_meas {α : Type*} [DecidableEq α] (N s m : ℕ)
    (G : Finset α) (E : α → Set Phase) (hE : ∀ g∈G, MeasurableSet (E g)) :
    MeasurableSet {Z : Config N | ∃ batches : Finset (Finset (Fin N)), batches.card = m ∧
        (∀ S ∈ batches, S.card = s ∧ ∃ g ∈ G, ∀ i ∈ S, Z i ∈ E g) ∧
        (batches : Set (Finset (Fin N))).PairwiseDisjoint id} := by
  classical
  let P := (Finset.univ : Finset (Finset (Finset (Fin N)))).filter
    (fun F : Finset (Finset (Fin N)) => F.card=m ∧ (∀ S∈F,S.card=s) ∧ (F : Set (Finset (Fin N))).PairwiseDisjoint id)
  have he : {Z : Config N | ∃ batches : Finset (Finset (Fin N)), batches.card = m ∧
        (∀ S ∈ batches, S.card = s ∧ ∃ g ∈ G, ∀ i ∈ S, Z i ∈ E g) ∧
        (batches : Set (Finset (Fin N))).PairwiseDisjoint id} =
      ⋃ (F : Finset (Finset (Fin N))) (_ : F∈P), ⋂ (S : Finset (Fin N)) (_ : S∈F), ⋃ (g : α) (_ : g∈G), ⋂ (i : Fin N) (_ : i∈S), {Z : Config N | Z i∈E g} := by
    ext Z
    simp only [Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_iInter,Finset.mem_filter,Finset.mem_univ,true_and,exists_prop,P]
    constructor
    · rintro ⟨F,hc,hF,hd⟩
      exact ⟨F,⟨hc,fun S hS => (hF S hS).1,hd⟩,fun S hS => (hF S hS).2⟩
    · rintro ⟨F,⟨hc,hS,hd⟩,hF⟩
      exact ⟨F,hc,fun S h => ⟨hS S h,hF S h⟩,hd⟩
  rw [he]
  apply Finset.measurableSet_biUnion
  intro F _
  apply Finset.measurableSet_biInter
  intro S _
  apply Finset.measurableSet_biUnion
  intro g hg
  apply Finset.measurableSet_biInter
  intro i _
  exact (hE g hg).preimage (measurable_pi_apply i)

end ChaosF.Proofs
