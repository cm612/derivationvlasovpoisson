module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# rev3 §5.5: the deletion argument of Lemma `delete` for the multiplicity (node B.5.10)

Generic probabilistic core of `mult_net` (rev3 L1854-1868, "use the deletion argument of
Lemma `delete` for all centres and intervals at once"): i.i.d. marks `Z ∼ μ^{⊗N}`, a fixed centre
`i`, a finite family `Θ` of tests `θ`, each with its own centre label `c θ` (the centre `k`, which
may be `i`), a measurable relation `A θ` on `(z_i, z_{c θ}, z_j)`, a group size `m θ` and a
conditional probability `p θ ≥ N^{-2}` (`μ{z_j : (z_i, z_k, z_j) ∈ A θ} ≤ p θ` for all `z_i, z_k`).

* `multNet_pi_event_le`: conditioning on two coordinates outside a set `T` of leaves (the
  two-coordinate form of `pi_event_le`);
* `multNet_groups_le`: a fixed family of disjoint groups `G_u` of leaves of tests `θ_u` (not
  containing `i`) occurs with probability `≤ ∏_u N² p_u^{|G_u|}` (the leaves that are themselves
  centres cost a factor `p_u^{-1} ≤ N²` each, "the polynomial loss from leaves which are also
  centres as in Lemma `delete`");
* `multNet_delete`: if `2 |Θ| binom(N, m θ) N² p_θ^{m θ} ≤ x^{m θ}` with `x ≤ 1`, then outside
  probability `2 x^{M+1}` there is an omitted set `𝒪` of `≤ M` labels such that every test has
  fewer than `m θ` passing labels `j ∉ 𝒪 ∪ {i, c θ}` (greedy removal of disjoint groups: a family
  of disjoint passing groups of maximal total size has total `> M` unless its union is such an
  `𝒪`; union bound over the families, `∑_F ∏_{u ∈ F} b_u = ∏_u (1 + b_u) ≤ e^{1/2} ≤ 2`).

Differs from the paper: the groups have a prescribed size per test (the paper's
`⌈D_*⌉`), and the union bound is over unordered families of groups (weights `b_u`) rather than
over ordered sequences.

Main declarations: `multNet_pi_event_le`, `multNet_groups_le`, `multNet_delete`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Conditioning on two coordinates** (Fubini): if each coordinate `j ∈ T` must lie in a set
of `μ`-mass `≤ p j` determined by the coordinates `r₁ j, r₂ j ∉ T`, the product measure of the
event is `≤ ∏_{j ∈ T} p j`. -/
theorem multNet_pi_event_le {α : Type*} [MeasurableSpace α] {N : ℕ} (μ : Measure α)
    [IsProbabilityMeasure μ] (T : Finset (Fin N)) (r₁ r₂ : Fin N → Fin N)
    (hr₁ : ∀ j ∈ T, r₁ j ∉ T) (hr₂ : ∀ j ∈ T, r₂ j ∉ T) (A : Fin N → Set (α × α × α))
    (hA : ∀ j ∈ T, MeasurableSet (A j)) (p : Fin N → ℝ)
    (hp : ∀ j ∈ T, ∀ x y, μ {z | (x, y, z) ∈ A j} ≤ ENNReal.ofReal (p j)) :
    Measure.pi (fun _ : Fin N => μ) {Z | ∀ j ∈ T, (Z (r₁ j), Z (r₂ j), Z j) ∈ A j} ≤
      ∏ j ∈ T, ENNReal.ofReal (p j) := by
  classical
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N => μ) (fun j => j ∈ T)
  let B : Set ((∀ i : {i // i ∈ T}, α) × (∀ i : {i // ¬ i ∈ T}, α)) :=
    {q | ∀ j : {i // i ∈ T}, (q.2 ⟨r₁ j, hr₁ j j.2⟩, q.2 ⟨r₂ j, hr₂ j j.2⟩, q.1 j) ∈ A j}
  have hB : MeasurableSet B := by
    have : B = ⋂ j : {i // i ∈ T},
        (fun q : (∀ i : {i // i ∈ T}, α) × (∀ i : {i // ¬ i ∈ T}, α) =>
          (q.2 ⟨r₁ j, hr₁ j j.2⟩, q.2 ⟨r₂ j, hr₂ j j.2⟩, q.1 j)) ⁻¹' (A j) := by
      ext q; simp [B]
    rw [this]
    refine MeasurableSet.iInter fun j => ?_
    have h1 : Measurable fun q : (∀ i : {i // i ∈ T}, α) × (∀ i : {i // ¬ i ∈ T}, α) =>
        (q.2 ⟨r₁ j, hr₁ j j.2⟩, q.2 ⟨r₂ j, hr₂ j j.2⟩, q.1 j) :=
      ((measurable_pi_apply _).comp measurable_snd).prodMk
        (((measurable_pi_apply _).comp measurable_snd).prodMk
          ((measurable_pi_apply _).comp measurable_fst))
    exact h1 (hA j j.2)
  have hset : {Z : Fin N → α | ∀ j ∈ T, (Z (r₁ j), Z (r₂ j), Z j) ∈ A j} =
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => α) (fun j => j ∈ T)) ⁻¹' B := by
    ext Z
    simp [B, MeasurableEquiv.piEquivPiSubtypeProd]
  rw [hset, hmp.measure_preimage hB.nullMeasurableSet, Measure.prod_apply_symm hB]
  let _ : Fintype {i // i ∈ T} := Subtype.fintype _
  have key : ∀ y : (∀ i : {i // ¬ i ∈ T}, α),
      Measure.pi (fun _ : {i // i ∈ T} => μ) ((fun x => (x, y)) ⁻¹' B) ≤
        ∏ j ∈ T, ENNReal.ofReal (p j) := by
    intro y
    have : ((fun x => (x, y)) ⁻¹' B) = Set.pi Set.univ (fun j : {i // i ∈ T} =>
        {z | (y ⟨r₁ j, hr₁ j j.2⟩, y ⟨r₂ j, hr₂ j j.2⟩, z) ∈ A j}) := by
      ext x; simp [B]
    rw [this, Measure.pi_pi]
    calc ∏ j : {i // i ∈ T}, μ {z | (y ⟨r₁ j, hr₁ j j.2⟩, y ⟨r₂ j, hr₂ j j.2⟩, z) ∈ A j}
        ≤ ∏ j : {i // i ∈ T}, ENNReal.ofReal (p j) :=
          Finset.prod_le_prod fun j _ => hp j j.2 _ _
      _ = ∏ j ∈ T, ENNReal.ofReal (p j) :=
          (Finset.prod_subtype T (fun _ => Iff.rfl) fun j => ENNReal.ofReal (p j)).symm
  refine le_trans (b := ∫⁻ _y, ∏ j ∈ T, ENNReal.ofReal (p j)
    ∂(Measure.pi fun _ : {i // ¬ i ∈ T} => μ)) (lintegral_mono fun y => key y) ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- **A fixed family of disjoint groups** (Lemma `delete`, after conditioning on `z_i` and the
centres): for a finite family `F` of pairs `u = (θ_u, G_u)` with pairwise disjoint groups
`G_u ∌ i`, the probability that every `j ∈ G_u` passes the test `θ_u` with the centre `c θ_u` is
`≤ ∏_u N² p_u^{|G_u|}` (`p_u ≥ N^{-2}`: the at most `|F|` leaves that are centres cost `N²`
each). -/
theorem multNet_groups_le {α ι : Type*} [MeasurableSpace α] {N : ℕ} (μ : Measure α)
    [IsProbabilityMeasure μ] (i : Fin N) (c : ι → Fin N) (A : ι → Set (α × α × α))
    (p : ι → ℝ) (F : Finset (ι × Finset (Fin N)))
    (hA : ∀ u ∈ F, MeasurableSet (A u.1))
    (hp : ∀ u ∈ F, ∀ x y, μ {z | (x, y, z) ∈ A u.1} ≤ ENNReal.ofReal (p u.1))
    (hpl : ∀ u ∈ F, ((N : ℝ) ^ 2)⁻¹ ≤ p u.1) (hi : ∀ u ∈ F, i ∉ u.2)
    (hdisj : (F : Set (ι × Finset (Fin N))).PairwiseDisjoint Prod.snd) :
    Measure.pi (fun _ : Fin N => μ) {Z | ∀ u ∈ F, ∀ j ∈ u.2, (Z i, Z (c u.1), Z j) ∈ A u.1} ≤
      ENNReal.ofReal (∏ u ∈ F, ((N : ℝ) ^ 2 * p u.1 ^ u.2.card)) := by
  classical
  have hN1 : (1 : ℝ) ≤ N := by
    have : 0 < N := Fin.pos i
    exact_mod_cast this
  have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN1
  have hN20 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have hp0 : ∀ u ∈ F, 0 < p u.1 := fun u hu => lt_of_lt_of_le (inv_pos.2 hN20) (hpl u hu)
  rcases F.eq_empty_or_nonempty with hF | ⟨u₀, hu₀⟩
  · subst hF
    simp only [Finset.prod_empty, ENNReal.ofReal_one]
    exact prob_le_one
  set C : Finset (Fin N) := F.image (fun u => c u.1) with hC
  set S : Finset (Fin N) := insert i C with hS
  set T : Finset (Fin N) := F.biUnion (fun u => u.2 \ S) with hT
  let own : Fin N → ι × Finset (Fin N) := fun j =>
    if h : ∃ u ∈ F, j ∈ u.2 then h.choose else u₀
  have hown : ∀ u ∈ F, ∀ j ∈ u.2, own j = u := by
    intro u hu j hj
    have h : ∃ u ∈ F, j ∈ u.2 := ⟨u, hu, hj⟩
    simp only [own, h, dite_true]
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj h.choose_spec.1 hu hne) h.choose_spec.2 hj
  have hmemT : ∀ j ∈ T, own j ∈ F ∧ j ∈ (own j).2 ∧ j ∉ S := by
    intro j hj
    obtain ⟨u, hu, hj'⟩ := Finset.mem_biUnion.1 hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_sdiff.1 hj'
    rw [hown u hu j hj1]
    exact ⟨hu, hj1, hj2⟩
  have hsub : {Z : Fin N → α | ∀ u ∈ F, ∀ j ∈ u.2, (Z i, Z (c u.1), Z j) ∈ A u.1} ⊆
      {Z | ∀ j ∈ T, (Z ((fun _ => i) j), Z (c (own j).1), Z j) ∈ A (own j).1} := by
    intro Z hZ j hj
    obtain ⟨h1, h2, -⟩ := hmemT j hj
    exact hZ _ h1 j h2
  have hev := multNet_pi_event_le μ T (fun _ => i) (fun j => c (own j).1)
    (fun j hj hiT => (hmemT i hiT).2.2 (Finset.mem_insert_self _ _))
    (fun j hj hcT => (hmemT _ hcT).2.2
      (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨own j, (hmemT j hj).1, rfl⟩)))
    (fun j => A (own j).1) (fun j hj => hA _ (hmemT j hj).1) (fun j => p (own j).1)
    (fun j hj => hp _ (hmemT j hj).1)
  refine (measure_mono hsub).trans (hev.trans ?_)
  rw [← ENNReal.ofReal_prod_of_nonneg (fun j hj => (hp0 _ (hmemT j hj).1).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  -- the real inequality
  have hdisj' : (F : Set (ι × Finset (Fin N))).PairwiseDisjoint (fun u => u.2 \ S) :=
    hdisj.mono (fun u => Finset.sdiff_subset)
  rw [hT, Finset.prod_biUnion hdisj']
  have each : ∀ u ∈ F, ∏ j ∈ u.2 \ S, p (own j).1 ≤
      ((N : ℝ) ^ 2) ^ (u.2 ∩ S).card * p u.1 ^ u.2.card := by
    intro u hu
    have hc : ∏ j ∈ u.2 \ S, p (own j).1 = p u.1 ^ (u.2 \ S).card := by
      rw [Finset.prod_congr rfl (fun j hj => by rw [hown u hu j (Finset.mem_sdiff.1 hj).1]),
        Finset.prod_const]
    rw [hc]
    have hk : u.2.card = (u.2 \ S).card + (u.2 ∩ S).card := (Finset.card_sdiff_add_card_inter _ _).symm
    have hone : (1 : ℝ) ≤ (N : ℝ) ^ 2 * p u.1 := by
      have := mul_le_mul_of_nonneg_left (hpl u hu) hN20.le
      rwa [mul_inv_cancel₀ hN20.ne'] at this
    have h1 : (1 : ℝ) ≤ ((N : ℝ) ^ 2 * p u.1) ^ (u.2 ∩ S).card := one_le_pow₀ hone
    have h0 : (0 : ℝ) ≤ p u.1 ^ (u.2 \ S).card := (pow_pos (hp0 u hu) _).le
    calc p u.1 ^ (u.2 \ S).card = p u.1 ^ (u.2 \ S).card * 1 := (mul_one _).symm
      _ ≤ p u.1 ^ (u.2 \ S).card * ((N : ℝ) ^ 2 * p u.1) ^ (u.2 ∩ S).card :=
          mul_le_mul_of_nonneg_left h1 h0
      _ = ((N : ℝ) ^ 2) ^ (u.2 ∩ S).card * p u.1 ^ u.2.card := by
          rw [hk, mul_pow, pow_add]; ring
  calc ∏ u ∈ F, ∏ j ∈ u.2 \ S, p (own j).1
      ≤ ∏ u ∈ F, (((N : ℝ) ^ 2) ^ (u.2 ∩ S).card * p u.1 ^ u.2.card) :=
        Finset.prod_le_prod₀ (fun u hu => Finset.prod_nonneg fun j hj =>
          (hp0 _ (hown u hu j (Finset.mem_sdiff.1 hj).1 ▸ hu)).le) each
    _ = ((N : ℝ) ^ 2) ^ (∑ u ∈ F, (u.2 ∩ S).card) * ∏ u ∈ F, p u.1 ^ u.2.card := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    _ ≤ ((N : ℝ) ^ 2) ^ F.card * ∏ u ∈ F, p u.1 ^ u.2.card := by
        have hsum : ∑ u ∈ F, (u.2 ∩ S).card ≤ F.card := by
          have hint : ∀ u ∈ F, u.2 ∩ S = u.2 ∩ C := by
            intro u hu
            ext j
            simp only [Finset.mem_inter, hS, Finset.mem_insert]
            constructor
            · rintro ⟨hj, rfl | hj'⟩
              · exact absurd hj (hi u hu)
              · exact ⟨hj, hj'⟩
            · rintro ⟨hj, hj'⟩; exact ⟨hj, Or.inr hj'⟩
          rw [Finset.sum_congr rfl (fun u hu => by rw [hint u hu]), ← Finset.card_biUnion
            (hdisj.mono (fun u => Finset.inter_subset_left))]
          exact (Finset.card_le_card (Finset.biUnion_subset.2 fun u _ =>
            Finset.inter_subset_right)).trans Finset.card_image_le
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hN2 hsum)
          (Finset.prod_nonneg fun u hu => (pow_pos (hp0 u hu) _).le)
    _ = ∏ u ∈ F, ((N : ℝ) ^ 2 * p u.1 ^ u.2.card) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]

open Classical in
/-- **The deletion argument** (Lemma `delete`, rev3 L876-900, as used in L1854-1868): for i.i.d.
marks, a fixed centre `i` and a finite family `Θ` of tests (centre `c θ`, relation `A θ`, group
size `m θ ≥ 1`, conditional probability `p θ ≥ N^{-2}`) with
`2 |Θ| binom(N, m θ) N² p_θ^{m θ} ≤ x^{m θ}`, `0 ≤ x ≤ 1`, the probability that no set `𝒪` of
`≤ M` labels leaves fewer than `m θ` labels `j ∉ 𝒪 ∪ {i, c θ}` passing each test is
`≤ 2 x^{M+1}`.  Proof: greedy removal of disjoint passing groups (a disjoint family of maximal
total size), the group bound `multNet_groups_le`, and the union bound over the families
(`∑_F ∏_{u ∈ F} b_u = ∏_u (1 + b_u) ≤ e^{1/2} ≤ 2`, `b_u = 1/(2|Θ| binom(N, m θ_u))`). -/
theorem multNet_delete {α ι : Type*} [MeasurableSpace α] {N : ℕ} (μ : Measure α)
    [IsProbabilityMeasure μ] (i : Fin N) (Θ : Finset ι) (c : ι → Fin N)
    (A : ι → Set (α × α × α)) (m : ι → ℕ) (p : ι → ℝ) (x : ℝ) (M : ℕ)
    (hA : ∀ θ ∈ Θ, MeasurableSet (A θ))
    (hp : ∀ θ ∈ Θ, ∀ y z, μ {z' | (y, z, z') ∈ A θ} ≤ ENNReal.ofReal (p θ))
    (hpl : ∀ θ ∈ Θ, ((N : ℝ) ^ 2)⁻¹ ≤ p θ) (hm : ∀ θ ∈ Θ, 1 ≤ m θ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hsmall : ∀ θ ∈ Θ,
      2 * Θ.card * (N.choose (m θ) : ℝ) * ((N : ℝ) ^ 2 * p θ ^ m θ) ≤ x ^ m θ) :
    Measure.pi (fun _ : Fin N => μ) {Z | ¬ ∃ 𝒪 : Finset (Fin N), 𝒪.card ≤ M ∧
      ∀ θ ∈ Θ, (((Finset.univ.erase i \ 𝒪).erase (c θ)).filter
        (fun j => (Z i, Z (c θ), Z j) ∈ A θ)).card < m θ} ≤
      ENNReal.ofReal (2 * x ^ (M + 1)) := by
  have hN1 : (1 : ℝ) ≤ N := by
    have : 0 < N := Fin.pos i
    exact_mod_cast this
  have hN20 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have hp0 : ∀ θ ∈ Θ, 0 < p θ := fun θ hθ => lt_of_lt_of_le (inv_pos.2 hN20) (hpl θ hθ)
  -- the admissible groups
  set 𝒰 : Finset (ι × Finset (Fin N)) := (Θ ×ˢ (Finset.univ : Finset (Finset (Fin N)))).filter
    (fun u => u.2.card = m u.1 ∧ i ∉ u.2 ∧ c u.1 ∉ u.2) with h𝒰
  have hmem𝒰 : ∀ u ∈ 𝒰, u.1 ∈ Θ ∧ u.2.card = m u.1 ∧ i ∉ u.2 ∧ c u.1 ∉ u.2 := by
    intro u hu
    rw [h𝒰, Finset.mem_filter, Finset.mem_product] at hu
    exact ⟨hu.1.1, hu.2⟩
  let tot : Finset (ι × Finset (Fin N)) → ℕ := fun F => ∑ u ∈ F, u.2.card
  let E : Finset (ι × Finset (Fin N)) → Set (Fin N → α) := fun F =>
    {Z | ∀ u ∈ F, ∀ j ∈ u.2, (Z i, Z (c u.1), Z j) ∈ A u.1}
  set Fam := 𝒰.powerset.filter (fun F : Finset (ι × Finset (Fin N)) =>
    (↑F : Set (ι × Finset (Fin N))).PairwiseDisjoint Prod.snd ∧ M + 1 ≤ tot F) with hFam
  -- (1) the greedy cover
  have hcover : {Z : Fin N → α | ¬ ∃ 𝒪 : Finset (Fin N), 𝒪.card ≤ M ∧
      ∀ θ ∈ Θ, (((Finset.univ.erase i \ 𝒪).erase (c θ)).filter
        (fun j => (Z i, Z (c θ), Z j) ∈ A θ)).card < m θ} ⊆ ⋃ F ∈ Fam, E F := by
    intro Z hZ
    set V := 𝒰.powerset.filter (fun F : Finset (ι × Finset (Fin N)) =>
      (↑F : Set (ι × Finset (Fin N))).PairwiseDisjoint Prod.snd ∧ Z ∈ E F) with hV
    have hV0 : (∅ : Finset (ι × Finset (Fin N))) ∈ V := by
      rw [hV, Finset.mem_filter]
      refine ⟨Finset.empty_mem_powerset _, by simp, fun u hu => absurd hu (Finset.notMem_empty _)⟩
    obtain ⟨F, hFV, hFmax⟩ := Finset.exists_max_image V tot ⟨_, hV0⟩
    rw [hV, Finset.mem_filter, Finset.mem_powerset] at hFV
    obtain ⟨hF𝒰, hFd, hFE⟩ := hFV
    by_cases htot : M + 1 ≤ tot F
    · refine Set.mem_iUnion₂.2 ⟨F, ?_, hFE⟩
      rw [hFam, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hF𝒰, hFd, htot⟩
    exfalso
    push Not at htot
    set 𝒪 := F.biUnion Prod.snd with h𝒪
    have h𝒪card : 𝒪.card = tot F := Finset.card_biUnion hFd
    have h𝒪M : 𝒪.card ≤ M := by rw [h𝒪card]; omega
    have hbad := hZ
    push Not at hbad
    obtain ⟨θ, hθ, hθm⟩ := hbad 𝒪 h𝒪M
    obtain ⟨G, hGsub, hGcard⟩ := Finset.exists_subset_card_eq hθm
    have hGmem : ∀ j ∈ G, j ≠ c θ ∧ j ≠ i ∧ j ∉ 𝒪 ∧ (Z i, Z (c θ), Z j) ∈ A θ := by
      intro j hj
      have := hGsub hj
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ,
        and_true] at this
      exact ⟨this.1.1, this.1.2.1, this.1.2.2, this.2⟩
    have hu𝒰 : (θ, G) ∈ 𝒰 := by
      rw [h𝒰, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hθ, Finset.mem_univ _⟩, hGcard, fun h => (hGmem i h).2.1 rfl,
        fun h => (hGmem _ h).1 rfl⟩
    have hGne : G.Nonempty := by
      rw [← Finset.card_pos, hGcard]; exact hm θ hθ
    have hdisjG : ∀ v ∈ F, Disjoint G v.2 := by
      intro v hv
      refine Finset.disjoint_left.2 fun j hjG hjv => (hGmem j hjG).2.2.1 ?_
      exact Finset.mem_biUnion.2 ⟨v, hv, hjv⟩
    have huF : (θ, G) ∉ F := by
      intro h
      obtain ⟨j, hj⟩ := hGne
      exact Finset.disjoint_left.mp (hdisjG _ h) hj hj
    have hV' : insert (θ, G) F ∈ V := by
      rw [hV, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset hu𝒰 hF𝒰, ?_, ?_⟩
      · rw [Finset.coe_insert]
        exact hFd.insert fun v hv _ => hdisjG v hv
      · intro u hu
        rcases Finset.mem_insert.1 hu with rfl | hu
        · exact fun j hj => (hGmem j hj).2.2.2
        · exact hFE u hu
    have := hFmax _ hV'
    have htot' : tot (insert (θ, G) F) = G.card + tot F := Finset.sum_insert huF
    rw [htot', hGcard] at this
    have := hm θ hθ
    omega
  -- (2) the union bound
  refine (measure_mono hcover).trans ((measure_biUnion_finset_le Fam E).trans ?_)
  have hterm : ∀ F ∈ Fam, Measure.pi (fun _ : Fin N => μ) (E F) ≤
      ENNReal.ofReal (∏ u ∈ F, ((N : ℝ) ^ 2 * p u.1 ^ u.2.card)) := by
    intro F hF
    rw [hFam, Finset.mem_filter, Finset.mem_powerset] at hF
    obtain ⟨hF𝒰, hFd, -⟩ := hF
    exact multNet_groups_le μ i c A p F (fun u hu => hA _ (hmem𝒰 u (hF𝒰 hu)).1)
      (fun u hu => hp _ (hmem𝒰 u (hF𝒰 hu)).1) (fun u hu => hpl _ (hmem𝒰 u (hF𝒰 hu)).1)
      (fun u hu => (hmem𝒰 u (hF𝒰 hu)).2.2.1) hFd
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun F hF => Finset.prod_nonneg fun u hu => by
    have := hp0 _ (hmem𝒰 u ((Finset.mem_powerset.1 (Finset.mem_filter.1 hF).1) hu)).1
    positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  -- the weights
  set b : ι → ℝ := fun θ => 1 / (2 * Θ.card * (N.choose (m θ) : ℝ)) with hb
  have hb0 : ∀ θ, 0 ≤ b θ := fun θ => by rw [hb]; positivity
  have hab : ∀ u ∈ 𝒰, (N : ℝ) ^ 2 * p u.1 ^ u.2.card ≤ x ^ u.2.card * b u.1 := by
    intro u hu
    obtain ⟨hθ, hcard, -, -⟩ := hmem𝒰 u hu
    have hΘ : (0 : ℝ) < Θ.card := by exact_mod_cast Finset.card_pos.2 ⟨_, hθ⟩
    have hch : (0 : ℝ) < N.choose (m u.1) := by
      have : m u.1 ≤ N := by
        rw [← hcard]; simpa using Finset.card_le_univ u.2
      exact_mod_cast Nat.choose_pos this
    have hpos : (0 : ℝ) < 2 * Θ.card * (N.choose (m u.1) : ℝ) := by positivity
    rw [hcard, hb]
    simp only
    rw [mul_one_div, le_div_iff₀ hpos]
    have := hsmall u.1 hθ
    linarith
  have hsumb : ∑ u ∈ 𝒰, b u.1 ≤ 1 / 2 := by
    rw [h𝒰, Finset.sum_filter, Finset.sum_product]
    have h1 : ∀ θ ∈ Θ, ∑ G : Finset (Fin N),
        (if G.card = m θ ∧ i ∉ G ∧ c θ ∉ G then b θ else 0) ≤ 1 / (2 * Θ.card) := by
      intro θ hθ
      have hΘ : (0 : ℝ) < Θ.card := by exact_mod_cast Finset.card_pos.2 ⟨_, hθ⟩
      calc ∑ G : Finset (Fin N), (if G.card = m θ ∧ i ∉ G ∧ c θ ∉ G then b θ else 0)
          ≤ ∑ G : Finset (Fin N), (if G.card = m θ then b θ else 0) :=
            Finset.sum_le_sum fun G _ => by
              split_ifs with h1 h2 <;> first | exact le_rfl | exact absurd h1.1 h2 | exact hb0 θ
        _ = (N.choose (m θ) : ℝ) * b θ := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            congr 1
            have : (Finset.univ.filter fun G : Finset (Fin N) => G.card = m θ) =
                Finset.powersetCard (m θ) Finset.univ := by
              rw [Finset.powersetCard_eq_filter, Finset.powerset_univ]
            rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        _ ≤ 1 / (2 * Θ.card) := by
            rw [hb]
            by_cases h0 : (N.choose (m θ) : ℝ) = 0
            · rw [h0, zero_mul]; positivity
            · rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
    calc ∑ θ ∈ Θ, ∑ G : Finset (Fin N), (if G.card = m θ ∧ i ∉ G ∧ c θ ∉ G then b θ else 0)
        ≤ ∑ θ ∈ Θ, 1 / (2 * (Θ.card : ℝ)) := Finset.sum_le_sum h1
      _ ≤ 1 / 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          rcases Nat.eq_zero_or_pos Θ.card with h | h
          · rw [h]; norm_num
          · have : (0 : ℝ) < Θ.card := by exact_mod_cast h
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
  have hprod : ∏ u ∈ 𝒰, (1 + b u.1) ≤ 2 := by
    calc ∏ u ∈ 𝒰, (1 + b u.1) ≤ ∏ u ∈ 𝒰, Real.exp (b u.1) :=
          Finset.prod_le_prod₀ (fun u _ => by linarith [hb0 u.1])
            (fun u _ => by linarith [Real.add_one_le_exp (b u.1)])
      _ = Real.exp (∑ u ∈ 𝒰, b u.1) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 hsumb
      _ ≤ 2 := by
          have := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 2) (by norm_num) (by norm_num)
          norm_num at this ⊢; linarith
  calc ∑ F ∈ Fam, ∏ u ∈ F, ((N : ℝ) ^ 2 * p u.1 ^ u.2.card)
      ≤ ∑ F ∈ Fam, x ^ (M + 1) * ∏ u ∈ F, b u.1 := by
        refine Finset.sum_le_sum fun F hF => ?_
        rw [hFam, Finset.mem_filter, Finset.mem_powerset] at hF
        obtain ⟨hF𝒰, -, htot⟩ := hF
        calc ∏ u ∈ F, ((N : ℝ) ^ 2 * p u.1 ^ u.2.card)
            ≤ ∏ u ∈ F, (x ^ u.2.card * b u.1) :=
              Finset.prod_le_prod₀ (fun u hu => by
                have := hp0 _ (hmem𝒰 u (hF𝒰 hu)).1; positivity) (fun u hu => hab u (hF𝒰 hu))
          _ = x ^ tot F * ∏ u ∈ F, b u.1 := by
              rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
          _ ≤ x ^ (M + 1) * ∏ u ∈ F, b u.1 :=
              mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx0 hx1 htot)
                (Finset.prod_nonneg fun u _ => hb0 u.1)
    _ = x ^ (M + 1) * ∑ F ∈ Fam, ∏ u ∈ F, b u.1 := by rw [Finset.mul_sum]
    _ ≤ x ^ (M + 1) * ∑ F ∈ 𝒰.powerset, ∏ u ∈ F, b u.1 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun F _ _ => Finset.prod_nonneg fun u _ => hb0 u.1)
          (pow_nonneg hx0 _)
    _ = x ^ (M + 1) * ∏ u ∈ 𝒰, (1 + b u.1) := by rw [Finset.prod_one_add]
    _ ≤ x ^ (M + 1) * 2 := mul_le_mul_of_nonneg_left hprod (pow_nonneg hx0 _)
    _ = 2 * x ^ (M + 1) := by ring

end CoulombCutoff
