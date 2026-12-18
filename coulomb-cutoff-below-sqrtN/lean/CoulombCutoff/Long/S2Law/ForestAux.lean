module

public import CoulombCutoff.Short.S3Product.OmitUnion
public import CoulombCutoff.Setting.PhaseSpace
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Auxiliary lemmas for Lemma 11 of rev3 (`lem:forest`)

Support for `forest_lemma_general` (rev3 L854-872; node B.2.5).

Route (differs from the paper's, same first-moment principle): instead of a spanning forest of
the marks and their partners, a maximal family of vertex-disjoint (mark, partner) pairs is taken
(`exists_pairs_or_cover`). Either it has at least `s₀ ≈ ε m` pairs, whose probability is at most
`C(N², s₀) (b π)^{s₀}` (`pi_pairs_le`), or its at most `2 (s₀ - 1)` vertices `W` cover all the
partner edges of the other `≥ m - 2(s₀ - 1)` marks, whose probability is at most
`#W · C(N, t₀) (|W| π)^{t₀}` (`pi_cover_le`). Both are depth-one ("star") forests, so a single
Fubini step suffices (`pi_star_le`); the deep forests of the paper and the leaf-by-leaf
integration are not needed. The real-variable estimate of the two terms is `forest_real_bound`.

Main declarations: `pi_star_le`, `IsPairFamily`, `exists_pairs_or_cover`, `pi_pairs_le`,
`pi_cover_le`, `forest_event_le`, `forest_pairs_real`, `forest_covers_real`,
`forest_real_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open scoped ENNReal

/-- **Star bound** (one Fubini step): the coordinates in `R` lie in `S` (mass `≤ b`), and every
coordinate `j ∈ T` is related to one of the coordinates in `W j`, all outside `T` (conditional mass
`≤ π` each). Then the probability is at most `b^{|R|} ∏_{j ∈ T} |W j| π`. -/
theorem pi_star_le {α : Type*} [MeasurableSpace α] {N : ℕ} (μ : Measure α)
    [IsProbabilityMeasure μ] (S : Set α) (hS : MeasurableSet S) (Rel : α → α → Prop)
    (hRel : MeasurableSet {q : α × α | Rel q.1 q.2}) (R T : Finset (Fin N))
    (hRT : Disjoint R T) (W : Fin N → Finset (Fin N)) (hW : ∀ j ∈ T, ∀ w ∈ W j, w ∉ T)
    (b π : ℝ≥0∞) (hb : μ S ≤ b) (hπ : ∀ z, μ {z' | Rel z z'} ≤ π) :
    Measure.pi (fun _ : Fin N => μ)
        {Z | (∀ i ∈ R, Z i ∈ S) ∧ ∀ j ∈ T, ∃ w ∈ W j, Rel (Z w) (Z j)} ≤
      b ^ R.card * ∏ j ∈ T, ((W j).card * π) := by
  classical
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N => μ) (fun j => j ∈ T)
  set Rs : Set (∀ i : {i // ¬ i ∈ T}, α) := {y | ∀ i : {i // ¬ i ∈ T}, (i : Fin N) ∈ R → y i ∈ S}
    with hRs
  let B : Set ((∀ i : {i // i ∈ T}, α) × (∀ i : {i // ¬ i ∈ T}, α)) :=
    {q | q.2 ∈ Rs ∧ ∀ j : {i // i ∈ T}, ∃ w : {w // w ∈ W j},
      Rel (q.2 ⟨w, hW j j.2 w w.2⟩) (q.1 j)}
  have hRsm : MeasurableSet Rs := by
    have : Rs = ⋂ i : {i // ¬ i ∈ T}, {y | (i : Fin N) ∈ R → y i ∈ S} := by
      ext y; simp [hRs]
    rw [this]
    refine MeasurableSet.iInter fun i => ?_
    by_cases hi : (i : Fin N) ∈ R
    · simp only [hi, true_implies]
      exact measurable_pi_apply _ hS
    · simp [hi]
  have hB : MeasurableSet B := by
    have : B = (Prod.snd ⁻¹' Rs) ∩ ⋂ j : {i // i ∈ T}, ⋃ w : {w // w ∈ W j},
        {q : (∀ i : {i // i ∈ T}, α) × (∀ i : {i // ¬ i ∈ T}, α) |
          Rel (q.2 ⟨w, hW j j.2 w w.2⟩) (q.1 j)} := by
      ext q; simp [B]
    rw [this]
    refine (measurable_snd hRsm).inter (MeasurableSet.iInter fun j => MeasurableSet.iUnion fun w => ?_)
    have h1 : Measurable fun q : (∀ i : {i // i ∈ T}, α) × (∀ i : {i // ¬ i ∈ T}, α) =>
        (q.2 ⟨w, hW j j.2 w w.2⟩, q.1 j) :=
      ((measurable_pi_apply _).comp measurable_snd).prodMk
        ((measurable_pi_apply _).comp measurable_fst)
    exact h1 hRel
  have hset : {Z : Fin N → α | (∀ i ∈ R, Z i ∈ S) ∧ ∀ j ∈ T, ∃ w ∈ W j, Rel (Z w) (Z j)} =
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => α) (fun j => j ∈ T)) ⁻¹' B := by
    ext Z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, B, hRs, MeasurableEquiv.piEquivPiSubtypeProd,
      MeasurableEquiv.coe_mk, Equiv.piEquivPiSubtypeProd_apply, Subtype.forall, Subtype.exists]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun i _ hi => h1 i hi, fun j hj => by
        obtain ⟨w, hw, h⟩ := h2 j hj; exact ⟨w, hw, h⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun i hi => h1 i (Finset.disjoint_left.1 hRT hi) hi, fun j hj => by
        obtain ⟨w, hw, h⟩ := h2 j hj; exact ⟨w, hw, h⟩⟩
  rw [hset, hmp.measure_preimage hB.nullMeasurableSet, Measure.prod_apply_symm hB]
  let : Fintype {i // i ∈ T} := Subtype.fintype _
  set K : ℝ≥0∞ := ∏ j ∈ T, ((W j).card * π) with hK
  have key : ∀ y : (∀ i : {i // ¬ i ∈ T}, α),
      Measure.pi (fun _ : {i // i ∈ T} => μ) ((fun x => (x, y)) ⁻¹' B) ≤
        Rs.indicator (fun _ => K) y := by
    intro y
    by_cases hy : y ∈ Rs
    · rw [Set.indicator_of_mem hy]
      have hsub : ((fun x => (x, y)) ⁻¹' B) ⊆ Set.univ.pi (fun j : {i // i ∈ T} =>
          ⋃ w : {w // w ∈ W j}, {z' | Rel (y ⟨w, hW j j.2 w w.2⟩) z'}) := by
        intro x hx
        simp only [Set.mem_preimage, B, Set.mem_ofPred_eq] at hx
        simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_iUnion, Set.mem_ofPred_eq]
        exact hx.2
      refine (measure_mono hsub).trans ?_
      rw [Measure.pi_pi]
      calc ∏ j : {i // i ∈ T}, μ (⋃ w : {w // w ∈ W j}, {z' | Rel (y ⟨w, hW j j.2 w w.2⟩) z'})
          ≤ ∏ j : {i // i ∈ T}, ((W j).card * π) := by
            refine Finset.prod_le_prod fun j _ => ?_
            refine (measure_iUnion_fintype_le _ _).trans ?_
            refine (Finset.sum_le_sum fun w _ => hπ _).trans ?_
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        _ = K := (Finset.prod_subtype T (fun _ => Iff.rfl) fun j => ((W j).card * π)).symm
    · rw [Set.indicator_of_notMem hy]
      have : ((fun x => (x, y)) ⁻¹' B) = ∅ := by
        ext x; simp [B, hy]
      rw [this, measure_empty]
  have hRsle : Measure.pi (fun _ : {i // ¬ i ∈ T} => μ) Rs ≤ b ^ R.card := by
    have hRs' : Rs = Set.univ.pi (fun i : {i // ¬ i ∈ T} =>
        if (i : Fin N) ∈ R then S else Set.univ) := by
      ext y
      simp only [hRs, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
      refine forall_congr' fun i => ?_
      by_cases hi : (i : Fin N) ∈ R <;> simp [hi]
    rw [hRs', Measure.pi_pi]
    have e1 : ∏ i : {i // ¬ i ∈ T}, μ (if (i : Fin N) ∈ R then S else Set.univ) =
        ∏ i ∈ Tᶜ, (if i ∈ R then μ S else 1) := by
      rw [Finset.prod_subtype Tᶜ (fun x => Finset.mem_compl)]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : (i : Fin N) ∈ R <;> simp [hi]
    rw [e1, Finset.prod_ite_mem, Finset.prod_const]
    have e2 : Tᶜ ∩ R = R := by
      ext i
      simp only [Finset.mem_inter, Finset.mem_compl, and_iff_right_iff_imp]
      exact fun hi => Finset.disjoint_left.1 hRT hi
    rw [e2]
    exact pow_le_pow_left₀ zero_le hb _
  refine (lintegral_mono key).trans ?_
  calc ∫⁻ y, Rs.indicator (fun _ => K) y ∂(Measure.pi fun _ : {i // ¬ i ∈ T} => μ)
      = K * Measure.pi (fun _ : {i // ¬ i ∈ T} => μ) Rs := lintegral_indicator_const hRsm K
    _ ≤ K * b ^ R.card := by gcongr
    _ = b ^ R.card * K := mul_comm _ _

/-- A family of vertex-disjoint ordered pairs `(i, j)` of labels: first and second entries are
injective on the family, and no first entry equals a second entry (in particular `i ≠ j`). -/
def IsPairFamily {N : ℕ} (P : Finset (Fin N × Fin N)) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, (p.1 = q.1 → p = q) ∧ (p.2 = q.2 → p = q) ∧ p.1 ≠ q.2

theorem IsPairFamily.mono {N : ℕ} {P Q : Finset (Fin N × Fin N)} (hP : IsPairFamily P)
    (hQ : Q ⊆ P) : IsPairFamily Q :=
  fun p hp q hq => hP p (hQ hp) q (hQ hq)

/-- **Matching or cover** (deterministic step): let every label in `A` have a partner `j ≠ i`
with `E i j`. Either there are `s` vertex-disjoint pairs `(i, j)`, `i ∈ A`, `E i j`, or there is a
set `W` of at most `2 (s - 1)` labels such that every `i ∈ A \ W` has a partner in `W`.
(Take a maximum family of vertex-disjoint pairs; if it has fewer than `s` pairs, its vertex set
covers every partner edge of a label outside it, by maximality.) -/
theorem exists_pairs_or_cover {N : ℕ} (A : Finset (Fin N)) (E : Fin N → Fin N → Prop)
    (hA : ∀ i ∈ A, ∃ j, j ≠ i ∧ E i j) (s : ℕ) :
    (∃ P : Finset (Fin N × Fin N), P.card = s ∧ IsPairFamily P ∧ ∀ p ∈ P, p.1 ∈ A ∧ E p.1 p.2) ∨
    (∃ W : Finset (Fin N), W.card + 2 ≤ 2 * s ∧ ∀ i ∈ A, i ∉ W → ∃ w ∈ W, E i w) := by
  classical
  set F := (Finset.univ : Finset (Finset (Fin N × Fin N))).filter
    (fun P => IsPairFamily P ∧ ∀ p ∈ P, p.1 ∈ A ∧ E p.1 p.2) with hF
  have hne : F.Nonempty := ⟨∅, by simp [hF, IsPairFamily]⟩
  obtain ⟨P, hPF, hmax⟩ := F.exists_max_image Finset.card hne
  simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and] at hPF hmax
  obtain ⟨hP, hPA⟩ := hPF
  by_cases hs : s ≤ P.card
  · obtain ⟨Q, hQP, hQ⟩ := Finset.exists_subset_card_eq hs
    exact Or.inl ⟨Q, hQ, hP.mono hQP, fun p hp => hPA p (hQP hp)⟩
  · right
    refine ⟨P.image Prod.fst ∪ P.image Prod.snd, ?_, ?_⟩
    · have h1 := Finset.card_union_le (P.image Prod.fst) (P.image Prod.snd)
      have h2 := Finset.card_image_le (s := P) (f := Prod.fst)
      have h3 := Finset.card_image_le (s := P) (f := Prod.snd)
      omega
    · intro i hiA hiW
      by_contra hno
      push Not at hno
      obtain ⟨j, hji, hE⟩ := hA i hiA
      have hjW : j ∉ P.image Prod.fst ∪ P.image Prod.snd := fun h => hno j h hE
      simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hiW hjW
      have hijP : (i, j) ∉ P := fun h => hiW.1 _ h rfl
      have hnew : IsPairFamily (insert (i, j) P) := by
        intro p hp q hq
        rw [Finset.mem_insert] at hp hq
        rcases hp with rfl | hp <;> rcases hq with rfl | hq
        · exact ⟨fun _ => rfl, fun _ => rfl, hji.symm⟩
        · refine ⟨fun h => absurd h.symm ?_, fun h => absurd h.symm ?_, fun h => hiW.2 q hq h.symm⟩
          · exact fun h' => hiW.1 q hq h'
          · exact fun h' => hjW.2 q hq h'
        · refine ⟨fun h => absurd h ?_, fun h => absurd h ?_, fun h => hjW.1 p hp h⟩
          · exact fun h' => hiW.1 p hp h'
          · exact fun h' => hjW.2 p hp h'
        · exact hP p hp q hq
      have hle := hmax (insert (i, j) P) ⟨hnew, fun p hp => by
        rw [Finset.mem_insert] at hp
        rcases hp with rfl | hp
        · exact ⟨hiA, hE⟩
        · exact hPA p hp⟩
      rw [Finset.card_insert_of_notMem hijP] at hle
      omega

/-- **Pairs bound**: for a family `P` of vertex-disjoint pairs, the probability that every pair
`(i, j) ∈ P` has `Z i ∈ S` and `Rel (Z i) (Z j)` is at most `(b π)^{|P|}`. -/
theorem pi_pairs_le {α : Type*} [MeasurableSpace α] {N : ℕ} (μ : Measure α)
    [IsProbabilityMeasure μ] (S : Set α) (hS : MeasurableSet S) (Rel : α → α → Prop)
    (hRel : MeasurableSet {q : α × α | Rel q.1 q.2}) {b π : ℝ} (hb0 : 0 ≤ b) (hπ0 : 0 ≤ π)
    (hb : μ S ≤ ENNReal.ofReal b) (hπ : ∀ z, μ {z' | Rel z z'} ≤ ENNReal.ofReal π)
    (P : Finset (Fin N × Fin N)) (hP : IsPairFamily P) :
    Measure.pi (fun _ : Fin N => μ) {Z | ∀ p ∈ P, Z p.1 ∈ S ∧ Rel (Z p.1) (Z p.2)} ≤
      ENNReal.ofReal ((b * π) ^ P.card) := by
  classical
  set R := P.image Prod.fst with hR
  set T := P.image Prod.snd with hT
  set W : Fin N → Finset (Fin N) := fun j => (P.filter (fun p => p.2 = j)).image Prod.fst
    with hWdef
  have hRT : Disjoint R T := by
    rw [Finset.disjoint_left]
    intro i hiR hiT
    simp only [hR, hT, Finset.mem_image] at hiR hiT
    obtain ⟨p, hp, rfl⟩ := hiR
    obtain ⟨q, hq, hq2⟩ := hiT
    exact (hP p hp q hq).2.2 hq2.symm
  have hW : ∀ j ∈ T, ∀ w ∈ W j, w ∉ T := by
    intro j _ w hw hwT
    simp only [hWdef, Finset.mem_image, Finset.mem_filter] at hw
    obtain ⟨p, ⟨hp, -⟩, rfl⟩ := hw
    simp only [hT, Finset.mem_image] at hwT
    obtain ⟨q, hq, hq2⟩ := hwT
    exact (hP p hp q hq).2.2 hq2.symm
  have hsub : {Z : Fin N → α | ∀ p ∈ P, Z p.1 ∈ S ∧ Rel (Z p.1) (Z p.2)} ⊆
      {Z | (∀ i ∈ R, Z i ∈ S) ∧ ∀ j ∈ T, ∃ w ∈ W j, Rel (Z w) (Z j)} := by
    intro Z hZ
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · simp only [hR, Finset.mem_image] at hi
      obtain ⟨p, hp, rfl⟩ := hi
      exact (hZ p hp).1
    · simp only [hT, Finset.mem_image] at hj
      obtain ⟨p, hp, rfl⟩ := hj
      exact ⟨p.1, Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hp, rfl⟩, rfl⟩, (hZ p hp).2⟩
  refine (measure_mono hsub).trans ((pi_star_le μ S hS Rel hRel R T hRT W hW _ _ hb hπ).trans ?_)
  have hRc : R.card = P.card :=
    Finset.card_image_of_injOn fun p hp q hq h => (hP p hp q hq).1 h
  have hTc : T.card = P.card :=
    Finset.card_image_of_injOn fun p hp q hq h => (hP p hp q hq).2.1 h
  have hWc : ∀ j, (W j).card ≤ 1 := by
    intro j
    refine (Finset.card_image_le).trans (Finset.card_le_one.2 fun p hp q hq => ?_)
    simp only [Finset.mem_filter] at hp hq
    exact (hP p hp.1 q hq.1).2.1 (hp.2.trans hq.2.symm)
  have hprod : ∏ j ∈ T, (((W j).card : ℝ≥0∞) * ENNReal.ofReal π) ≤ ENNReal.ofReal π ^ T.card := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod fun j _ => ?_
    calc ((W j).card : ℝ≥0∞) * ENNReal.ofReal π ≤ 1 * ENNReal.ofReal π := by
          gcongr; exact_mod_cast hWc j
      _ = ENNReal.ofReal π := one_mul _
  rw [hRc] at *
  rw [hTc] at hprod
  calc ENNReal.ofReal b ^ P.card * ∏ j ∈ T, (((W j).card : ℝ≥0∞) * ENNReal.ofReal π)
      ≤ ENNReal.ofReal b ^ P.card * ENNReal.ofReal π ^ P.card := by gcongr
    _ = ENNReal.ofReal ((b * π) ^ P.card) := by
        rw [ENNReal.ofReal_pow (mul_nonneg hb0 hπ0), ENNReal.ofReal_mul hb0, mul_pow]

/-- **Cover bound**: for disjoint `W, T`, the probability that every `j ∈ T` is related to some
`w ∈ W` is at most `(|W| π)^{|T|}`. -/
theorem pi_cover_le {α : Type*} [MeasurableSpace α] {N : ℕ} (μ : Measure α)
    [IsProbabilityMeasure μ] (Rel : α → α → Prop)
    (hRel : MeasurableSet {q : α × α | Rel q.1 q.2}) {π : ℝ} (hπ0 : 0 ≤ π)
    (hπ : ∀ z, μ {z' | Rel z z'} ≤ ENNReal.ofReal π)
    (W T : Finset (Fin N)) (hWT : Disjoint W T) :
    Measure.pi (fun _ : Fin N => μ) {Z | ∀ j ∈ T, ∃ w ∈ W, Rel (Z w) (Z j)} ≤
      ENNReal.ofReal ((W.card * π) ^ T.card) := by
  have hsub : {Z : Fin N → α | ∀ j ∈ T, ∃ w ∈ W, Rel (Z w) (Z j)} ⊆
      {Z | (∀ i ∈ (∅ : Finset (Fin N)), Z i ∈ Set.univ) ∧
        ∀ j ∈ T, ∃ w ∈ (fun _ => W) j, Rel (Z w) (Z j)} :=
    fun Z hZ => ⟨fun i hi => absurd hi (Finset.notMem_empty i), hZ⟩
  have hW : ∀ j ∈ T, ∀ w ∈ (fun _ => W) j, w ∉ T :=
    fun _ _ w hw => Finset.disjoint_left.1 hWT hw
  refine (measure_mono hsub).trans ((pi_star_le μ Set.univ MeasurableSet.univ Rel hRel ∅ T
    (Finset.disjoint_empty_left T) (fun _ => W) hW 1 _ prob_le_one hπ).trans ?_)
  rw [Finset.card_empty, pow_zero, one_mul, Finset.prod_const, ENNReal.ofReal_pow
    (mul_nonneg (Nat.cast_nonneg _) hπ0), ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

/-- **Event bound** (first moment over pairs and covers): if `2 s ≤ K + 2` and `t ≤ m - K`, the
probability that at least `m` marks lie in `S` and have a partner `j ≠ i` is at most
`C(N², s) (b π)^s + (K + 1) N^K C(N, t) (K π)^t`. -/
theorem forest_event_le {α : Type*} [MeasurableSpace α] {N : ℕ} (hN : 1 ≤ N) (μ : Measure α)
    [IsProbabilityMeasure μ] (S : Set α) (hS : MeasurableSet S) (Rel : α → α → Prop)
    (hRel : MeasurableSet {q : α × α | Rel q.1 q.2}) (hsymm : ∀ z z', Rel z z' ↔ Rel z' z)
    {b π : ℝ} (hb0 : 0 ≤ b) (hπ0 : 0 ≤ π) (hb : μ S ≤ ENNReal.ofReal b)
    (hπ : ∀ z, μ {z' | Rel z z'} ≤ ENNReal.ofReal π) (m s K t : ℕ) (hsK : 2 * s ≤ K + 2)
    (htK : t ≤ m - K) :
    Measure.pi (fun _ : Fin N => μ)
        {Z | ∃ A : Finset (Fin N), m ≤ A.card ∧ ∀ i ∈ A, Z i ∈ S ∧ ∃ j, j ≠ i ∧ Rel (Z i) (Z j)} ≤
      ENNReal.ofReal (((N * N).choose s : ℝ) * (b * π) ^ s +
        ((K : ℝ) + 1) * (N : ℝ) ^ K * (N.choose t : ℝ) * ((K : ℝ) * π) ^ t) := by
  classical
  set FP := (Finset.powersetCard s (Finset.univ : Finset (Fin N × Fin N))).filter IsPairFamily
    with hFP
  set FT : Finset (Fin N) → Finset (Finset (Fin N)) := fun W =>
    (Finset.powersetCard t (Finset.univ : Finset (Fin N))).filter (fun T => Disjoint W T) with hFT
  set Ea : Set (Fin N → α) := ⋃ P ∈ FP, {Z | ∀ p ∈ P, Z p.1 ∈ S ∧ Rel (Z p.1) (Z p.2)} with hEa
  set Eb : Set (Fin N → α) := ⋃ w ∈ Finset.range (K + 1),
    ⋃ W ∈ Finset.powersetCard w (Finset.univ : Finset (Fin N)),
    ⋃ T ∈ FT W, {Z | ∀ j ∈ T, ∃ w ∈ W, Rel (Z w) (Z j)} with hEb
  have hsub : {Z : Fin N → α | ∃ A : Finset (Fin N), m ≤ A.card ∧
      ∀ i ∈ A, Z i ∈ S ∧ ∃ j, j ≠ i ∧ Rel (Z i) (Z j)} ⊆ Ea ∪ Eb := by
    rintro Z ⟨A, hAm, hA⟩
    rcases exists_pairs_or_cover A (fun i j => Rel (Z i) (Z j)) (fun i hi => (hA i hi).2) s with
      ⟨P, hPc, hP, hPA⟩ | ⟨W, hWc, hW⟩
    · left
      simp only [hEa, Set.mem_iUnion]
      exact ⟨P, Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hPc⟩, hP⟩,
        fun p hp => ⟨(hA p.1 (hPA p hp).1).1, (hPA p hp).2⟩⟩
    · right
      have hcard : t ≤ (A \ W).card := by
        have := Finset.le_card_sdiff W A
        omega
      obtain ⟨T, hTsub, hTc⟩ := Finset.exists_subset_card_eq hcard
      simp only [hEb, Set.mem_iUnion]
      refine ⟨W.card, Finset.mem_range.2 (by omega), W,
        Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩, T,
        Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hTc⟩, ?_⟩, ?_⟩
      · rw [Finset.disjoint_right]
        intro j hj
        exact (Finset.mem_sdiff.1 (hTsub hj)).2
      · intro j hj
        have hj' := Finset.mem_sdiff.1 (hTsub hj)
        obtain ⟨w, hw, hR⟩ := hW j hj'.1 hj'.2
        exact ⟨w, hw, (hsymm _ _).1 hR⟩
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  gcongr
  · -- the pairs
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun P hP =>
      pi_pairs_le μ S hS Rel hRel hb0 hπ0 hb hπ P (Finset.mem_filter.1 hP).2).trans ?_
    have hc : ∀ P ∈ FP, ENNReal.ofReal ((b * π) ^ P.card) = ENNReal.ofReal ((b * π) ^ s) := by
      intro P hP
      rw [(Finset.mem_powersetCard.1 (Finset.mem_filter.1 hP).1).2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    gcongr
    have : FP.card ≤ (N * N).choose s := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    exact_mod_cast this
  · -- the covers
    refine (measure_biUnion_finset_le _ _).trans ?_
    have hw : ∀ w ∈ Finset.range (K + 1),
        Measure.pi (fun _ : Fin N => μ) (⋃ W ∈ Finset.powersetCard w (Finset.univ : Finset (Fin N)),
          ⋃ T ∈ FT W, {Z | ∀ j ∈ T, ∃ w ∈ W, Rel (Z w) (Z j)}) ≤
        ENNReal.ofReal ((N : ℝ) ^ K * ((N.choose t : ℝ) * ((K : ℝ) * π) ^ t)) := by
      intro w hw
      have hwK : w ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hw)
      refine (measure_biUnion_finset_le _ _).trans ?_
      have hW : ∀ W ∈ Finset.powersetCard w (Finset.univ : Finset (Fin N)),
          Measure.pi (fun _ : Fin N => μ) (⋃ T ∈ FT W, {Z | ∀ j ∈ T, ∃ w ∈ W, Rel (Z w) (Z j)}) ≤
          ENNReal.ofReal ((N.choose t : ℝ) * ((K : ℝ) * π) ^ t) := by
        intro W hW
        have hWc : W.card = w := (Finset.mem_powersetCard.1 hW).2
        refine (measure_biUnion_finset_le _ _).trans ?_
        have hT : ∀ T ∈ FT W, Measure.pi (fun _ : Fin N => μ)
            {Z | ∀ j ∈ T, ∃ w ∈ W, Rel (Z w) (Z j)} ≤ ENNReal.ofReal (((K : ℝ) * π) ^ t) := by
          intro T hT
          obtain ⟨hT1, hWT⟩ := Finset.mem_filter.1 hT
          refine (pi_cover_le μ Rel hRel hπ0 hπ W T hWT).trans (ENNReal.ofReal_le_ofReal ?_)
          rw [(Finset.mem_powersetCard.1 hT1).2, hWc]
          have : (w : ℝ) ≤ K := by exact_mod_cast hwK
          gcongr
        refine (Finset.sum_le_sum hT).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        gcongr
        have : (FT W).card ≤ N.choose t := by
          refine (Finset.card_filter_le _ _).trans ?_
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        exact_mod_cast this
      refine (Finset.sum_le_sum hW).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      gcongr
      have h1 : (Finset.powersetCard w (Finset.univ : Finset (Fin N))).card ≤ N ^ K := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        exact (Nat.choose_le_pow N w).trans (Nat.pow_le_pow_right hN hwK)
      exact_mod_cast h1
    refine (Finset.sum_le_sum hw).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply le_of_eq
    congr 1
    push_cast
    ring

/-- Real estimate of the pairs term: `C(N², s)(bπ)^s ≤ (e N² b π / s)^s ≤ N^{-c₂ s/2} ≤ N^{-δ m}`
when `e/ε ≤ N^{c₂/2}`, `N² b π ≤ N^{-c₂} u`, `u ≤ m`, `ε m ≤ s` and `δ ≤ c₂ ε/2`. -/
theorem forest_pairs_real {N s : ℕ} {b π u ε δ c₂ m : ℝ} (hN1 : (1 : ℝ) ≤ N) (hs0 : 1 ≤ s)
    (hb : 0 ≤ b) (hπ : 0 ≤ π) (hε0 : 0 < ε) (hc₂ : 0 < c₂) (hm : 0 ≤ m)
    (hA1 : Real.exp 1 / ε ≤ (N : ℝ) ^ (c₂ / 2)) (hN2 : (N : ℝ) ^ 2 * b * π ≤ (N : ℝ) ^ (-c₂) * u)
    (hum : u ≤ m) (hs1 : ε * m ≤ s) (hδ1 : δ ≤ c₂ * ε / 2) :
    ((N * N).choose s : ℝ) * (b * π) ^ s ≤ (N : ℝ) ^ (-(δ * m)) := by
  have hNpos : (0 : ℝ) < N := by linarith
  have hspos : (0 : ℝ) < s := by exact_mod_cast hs0
  have h1 : ((N * N).choose s : ℝ) ≤ (Real.exp 1 * ((N * N : ℕ) : ℝ) / s) ^ s :=
    choose_le_exp_div (N * N) s hs0
  have h2 : Real.exp 1 * ((N * N : ℕ) : ℝ) / s * (b * π) ≤ (N : ℝ) ^ (-(c₂ / 2)) := by
    have e1 : Real.exp 1 * ((N * N : ℕ) : ℝ) / s * (b * π) =
        Real.exp 1 * ((N : ℝ) ^ 2 * b * π) / s := by push_cast; ring
    rw [e1, div_le_iff₀ hspos]
    have hu_s : u ≤ s / ε := by
      rw [le_div_iff₀ hε0]
      have : u * ε ≤ m * ε := mul_le_mul_of_nonneg_right hum hε0.le
      linarith
    have hNc : 0 ≤ (N : ℝ) ^ (-c₂) := by positivity
    calc Real.exp 1 * ((N : ℝ) ^ 2 * b * π) ≤ Real.exp 1 * ((N : ℝ) ^ (-c₂) * u) := by gcongr
      _ ≤ Real.exp 1 * ((N : ℝ) ^ (-c₂) * (s / ε)) := by gcongr
      _ = (Real.exp 1 / ε) * (N : ℝ) ^ (-c₂) * s := by field_simp
      _ ≤ (N : ℝ) ^ (c₂ / 2) * (N : ℝ) ^ (-c₂) * s := by gcongr
      _ = (N : ℝ) ^ (-(c₂ / 2)) * s := by
          rw [← Real.rpow_add hNpos]; congr 2; ring
  have h3 : δ * m ≤ c₂ / 2 * s := by
    have h31 : δ * m ≤ c₂ * ε / 2 * m := mul_le_mul_of_nonneg_right hδ1 hm
    have h32 : c₂ / 2 * (ε * m) ≤ c₂ / 2 * s := mul_le_mul_of_nonneg_left hs1 (by positivity)
    linarith
  calc ((N * N).choose s : ℝ) * (b * π) ^ s
      ≤ (Real.exp 1 * ((N * N : ℕ) : ℝ) / s) ^ s * (b * π) ^ s := by gcongr
    _ = (Real.exp 1 * ((N * N : ℕ) : ℝ) / s * (b * π)) ^ s := (mul_pow _ _ _).symm
    _ ≤ ((N : ℝ) ^ (-(c₂ / 2))) ^ s := by gcongr
    _ = (N : ℝ) ^ (-(c₂ / 2) * s) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    _ ≤ (N : ℝ) ^ (-(δ * m)) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)

/-- Real estimate of the covers term: `(K+1) N^K C(N, t)(Kπ)^t ≤ N^{-δ m}` when `K ≤ t`,
`m/2 ≤ t`, `K ≤ c₁ m/8`, `K + 1 ≤ 2^m`, `e ≤ N^{c₁/2}`, `2 ≤ N^{c₁/16}`, `N π ≤ N^{-c₁}` and
`δ ≤ c₁/16` (`C(N,t)(Kπ)^t ≤ (eNπ)^t ≤ N^{-c₁ t/2} ≤ N^{-c₁ m/4}`). -/
theorem forest_covers_real {N K t m : ℕ} {π δ c₁ : ℝ} (hN1 : (1 : ℝ) ≤ N) (ht1 : 1 ≤ t)
    (hπ : 0 ≤ π) (hc₁ : 0 < c₁) (hKt : (K : ℝ) ≤ t) (ht2 : (m : ℝ) / 2 ≤ t)
    (hKm : (K : ℝ) ≤ c₁ / 8 * m) (hKm2 : (K : ℝ) + 1 ≤ 2 ^ m)
    (hA2 : Real.exp 1 ≤ (N : ℝ) ^ (c₁ / 2)) (hA3 : 2 ≤ (N : ℝ) ^ (c₁ / 16))
    (hNπ : (N : ℝ) * π ≤ (N : ℝ) ^ (-c₁)) (hδ2 : δ ≤ c₁ / 16) :
    ((K : ℝ) + 1) * (N : ℝ) ^ K * (N.choose t : ℝ) * ((K : ℝ) * π) ^ t ≤
      (N : ℝ) ^ (-(δ * m)) := by
  have hNpos : (0 : ℝ) < N := by linarith
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht1
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have h1 : (N.choose t : ℝ) ≤ (Real.exp 1 * N / t) ^ t := choose_le_exp_div N t ht1
  have h2 : Real.exp 1 * N / t * (K * π) ≤ (N : ℝ) ^ (-(c₁ / 2)) := by
    have e1 : Real.exp 1 * N / t * (K * π) = Real.exp 1 * (N * π) * (K / t) := by ring
    rw [e1]
    have hKt' : (K : ℝ) / t ≤ 1 := by rw [div_le_one htpos]; exact hKt
    have hNπ0 : 0 ≤ (N : ℝ) * π := by positivity
    calc Real.exp 1 * (N * π) * (K / t) ≤ Real.exp 1 * (N * π) * 1 := by gcongr
      _ ≤ Real.exp 1 * (N : ℝ) ^ (-c₁) := by rw [mul_one]; gcongr
      _ ≤ (N : ℝ) ^ (c₁ / 2) * (N : ℝ) ^ (-c₁) := by gcongr
      _ = (N : ℝ) ^ (-(c₁ / 2)) := by rw [← Real.rpow_add hNpos]; congr 1; ring
  have h3 : (N.choose t : ℝ) * ((K : ℝ) * π) ^ t ≤ (N : ℝ) ^ (-(c₁ / 4) * m) := by
    have h31 : -(c₁ / 2) * t ≤ -(c₁ / 4) * m := by
      have : c₁ / 2 * (m / 2) ≤ c₁ / 2 * t := mul_le_mul_of_nonneg_left ht2 (by positivity)
      linarith
    calc (N.choose t : ℝ) * ((K : ℝ) * π) ^ t
        ≤ (Real.exp 1 * N / t) ^ t * ((K : ℝ) * π) ^ t := by gcongr
      _ = (Real.exp 1 * N / t * (K * π)) ^ t := (mul_pow _ _ _).symm
      _ ≤ ((N : ℝ) ^ (-(c₁ / 2))) ^ t := by gcongr
      _ = (N : ℝ) ^ (-(c₁ / 2) * t) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      _ ≤ (N : ℝ) ^ (-(c₁ / 4) * m) := Real.rpow_le_rpow_of_exponent_le hN1 h31
  have h4 : (N : ℝ) ^ K ≤ (N : ℝ) ^ (c₁ / 8 * m) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN1 hKm
  have h5 : (K : ℝ) + 1 ≤ (N : ℝ) ^ (c₁ / 16 * m) := by
    calc (K : ℝ) + 1 ≤ 2 ^ m := hKm2
      _ ≤ ((N : ℝ) ^ (c₁ / 16)) ^ m := by gcongr
      _ = (N : ℝ) ^ (c₁ / 16 * m) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
  have h0 : 0 ≤ (N.choose t : ℝ) * ((K : ℝ) * π) ^ t := by positivity
  have h6 : -(c₁ / 16 * m) ≤ -(δ * m) := by
    have : δ * m ≤ c₁ / 16 * m := mul_le_mul_of_nonneg_right hδ2 hm0
    linarith
  calc ((K : ℝ) + 1) * (N : ℝ) ^ K * (N.choose t : ℝ) * ((K : ℝ) * π) ^ t
      = ((K : ℝ) + 1) * (N : ℝ) ^ K * ((N.choose t : ℝ) * ((K : ℝ) * π) ^ t) := by ring
    _ ≤ (N : ℝ) ^ (c₁ / 16 * m) * (N : ℝ) ^ (c₁ / 8 * m) * (N : ℝ) ^ (-(c₁ / 4) * m) := by
        gcongr
    _ = (N : ℝ) ^ (-(c₁ / 16 * m)) := by
        rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; ring
    _ ≤ (N : ℝ) ^ (-(δ * m)) := Real.rpow_le_rpow_of_exponent_le hN1 h6

/-- **Real-variable estimate** (rev3 L870-872, "summation over `v ≥ u` and `k`"): with
`ε = min(c₁/16, 1/4)`, `m = ⌈u⌉`, `s = ⌈ε m⌉`, `K = 2(s - 1)`, `t = m - K`, and
`N π ≤ N^{-c₁}`, `N² b π ≤ N^{-c₂} u`, the two terms of `forest_event_le` sum to at most
`e^{-c u log N}` for `N ≥ N₀(c₁, c₂)` (`forest_pairs_real`, `forest_covers_real`, and
`2 N^{-δ m} ≤ N^{-δ u/2}`). -/
theorem forest_real_bound {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ b π u : ℝ, 0 ≤ b → 0 ≤ π → 1 ≤ u →
      (N : ℝ) * π ≤ (N : ℝ) ^ (-c₁) → (N : ℝ) ^ 2 * b * π ≤ (N : ℝ) ^ (-c₂) * u →
      ∀ m s : ℕ, m = ⌈u⌉₊ → s = ⌈min (c₁ / 16) (1 / 4) * (m : ℝ)⌉₊ →
        ((N * N).choose s : ℝ) * (b * π) ^ s +
          (((2 * (s - 1) : ℕ) : ℝ) + 1) * (N : ℝ) ^ (2 * (s - 1)) *
            (N.choose (m - 2 * (s - 1)) : ℝ) * (((2 * (s - 1) : ℕ) : ℝ) * π) ^ (m - 2 * (s - 1)) ≤
          Real.exp (-(c * u * Real.log N)) := by
  set ε : ℝ := min (c₁ / 16) (1 / 4) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε1 : ε ≤ c₁ / 16 := min_le_left _ _
  have hε2 : ε ≤ 1 / 4 := min_le_right _ _
  set δ : ℝ := min (c₂ * ε / 2) (c₁ / 16) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ1 : δ ≤ c₂ * ε / 2 := min_le_left _ _
  have hδ2 : δ ≤ c₁ / 16 := min_le_right _ _
  have hlim : ∀ a : ℝ, 0 < a → ∀ M : ℝ, ∀ᶠ N : ℕ in Filter.atTop, M ≤ (N : ℝ) ^ a :=
    fun a ha M => ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop M)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
    ((hlim (c₂ / 2) (by positivity) (Real.exp 1 / ε)).and
    ((hlim (c₁ / 2) (by positivity) (Real.exp 1)).and
    ((hlim (c₁ / 16) (by positivity) 2).and
    ((hlim (δ / 2) (by positivity) 2).and (Filter.eventually_ge_atTop 2)))))
  refine ⟨δ / 2, by positivity, max N₀ 2, le_max_right _ _,
    fun N hN b π u hb hπ hu hNπ hN2 m s hm hs => ?_⟩
  obtain ⟨hA1, hA2, hA3, hA4, hN2'⟩ := hN₀ N (le_trans (le_max_left _ _) hN)
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2'
  have hNpos : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  -- `m`
  have hum : u ≤ m := hm ▸ Nat.le_ceil u
  have hm1 : 1 ≤ m := by
    rw [hm]; exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by linarith)).ne'
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  -- `s`
  have hεm : 0 < ε * m := by positivity
  have hs1 : ε * m ≤ s := hs ▸ Nat.le_ceil _
  have hs2 : (s : ℝ) < ε * m + 1 := hs ▸ Nat.ceil_lt_add_one hεm.le
  have hs0 : 1 ≤ s := by
    rw [hs]; exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hεm).ne'
  set K : ℕ := 2 * (s - 1) with hK
  have hKr : (K : ℝ) = 2 * s - 2 := by
    rw [hK, Nat.cast_mul, Nat.cast_sub hs0]; push_cast; ring
  have hεm2 : ε * m ≤ c₁ / 16 * m := mul_le_mul_of_nonneg_right hε1 (by linarith)
  have hεm3 : ε * m ≤ 1 / 4 * m := mul_le_mul_of_nonneg_right hε2 (by linarith)
  have hK2 : (K : ℝ) ≤ c₁ / 8 * m := by rw [hKr]; linarith
  have hKm : (K : ℝ) ≤ m / 2 := by rw [hKr]; linarith
  have hKmn : K ≤ m := by
    have : (K : ℝ) ≤ m := by linarith
    exact_mod_cast this
  set t : ℕ := m - K with ht
  have htr : (t : ℝ) = m - K := by rw [ht, Nat.cast_sub hKmn]
  have ht2 : (m : ℝ) / 2 ≤ t := by rw [htr]; linarith
  have htpos : (0 : ℝ) < t := by linarith
  have ht1 : 1 ≤ t := by
    have : 0 < t := by exact_mod_cast htpos
    omega
  have hKt : (K : ℝ) ≤ t := by linarith
  have hKm2 : (K : ℝ) + 1 ≤ 2 ^ m := by
    have h52 : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
    have : (m : ℝ) + 1 ≤ 2 ^ m := by exact_mod_cast h52
    linarith
  have hA := forest_pairs_real hN1 hs0 hb hπ hε0 hc₂ (by linarith) hA1 hN2 hum hs1 hδ1
  have hB := forest_covers_real hN1 ht1 hπ hc₁ hKt ht2 hK2 hKm2 hA2 hA3 hNπ hδ2
  have hfin : 2 * (N : ℝ) ^ (-(δ * m)) ≤ Real.exp (-(δ / 2 * u * Real.log N)) := by
    have h0 : δ / 2 + -(δ * m) ≤ -(δ / 2 * u) := by
      have : δ * u ≤ δ * m := mul_le_mul_of_nonneg_left hum hδ0.le
      have : δ * 1 ≤ δ * m := mul_le_mul_of_nonneg_left hmr hδ0.le
      linarith
    have h1 : 2 * (N : ℝ) ^ (-(δ * m)) ≤ (N : ℝ) ^ (-(δ / 2 * u)) := by
      calc 2 * (N : ℝ) ^ (-(δ * m)) ≤ (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ (-(δ * m)) := by gcongr
        _ = (N : ℝ) ^ (δ / 2 + -(δ * m)) := by rw [← Real.rpow_add hNpos]
        _ ≤ (N : ℝ) ^ (-(δ / 2 * u)) := Real.rpow_le_rpow_of_exponent_le hN1 h0
    have e : (N : ℝ) ^ (-(δ / 2 * u)) = Real.exp (-(δ / 2 * u * Real.log N)) := by
      rw [Real.rpow_def_of_pos hNpos]; congr 1; ring
    exact h1.trans e.le
  linarith [hA, hB, hfin]
