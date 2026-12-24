module
public import RepulsiveChaos.Blocks.Launch.Chain

/-! Connected launch sets (blueprint BLOCKS-PROOFS, LG2): edge relation on phase pairs, covering of a
connected set by acyclic parent maps (distance potential), and the one-edge bound. Upstream of
`Blocks/Selection.lean`. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical Filter
open scoped ENNReal

/-- The launch-edge relation as a set of pairs of phase points. -/
def edgeRel (δ : ℝ) (N : ℕ) : Set (Phase × Phase) :=
  {q | ‖q.1.1 - q.2.1‖ ≤ 100*blockH N*bumpW δ N ∧ ‖q.1.2 - q.2.2‖ ≤ 100*bumpW δ N}

lemma launchGroupEdge_iff {N : ℕ} (δ : ℝ) (Z : Config N) (i j : Fin N) :
    launchGroupEdge δ Z i j ↔ (Z i, Z j) ∈ edgeRel δ N := Iff.rfl

lemma launchGroupEdge_symm {N : ℕ} (δ : ℝ) (Z : Config N) {i j : Fin N}
    (h : launchGroupEdge δ Z i j) : launchGroupEdge δ Z j i := by
  obtain ⟨h1, h2⟩ := h
  unfold launchGroupEdge pairDist pairSpeed at *
  exact ⟨by rw [norm_sub_rev]; exact h1, by rw [norm_sub_rev]; exact h2⟩

lemma measurableSet_edgeRel (δ : ℝ) (N : ℕ) : MeasurableSet (edgeRel δ N) := by
  unfold edgeRel
  have h1 : Measurable (fun q : Phase × Phase => ‖q.1.1 - q.2.1‖) := by fun_prop
  have h2 : Measurable (fun _ : Phase × Phase => 100*blockH N*bumpW δ N) := measurable_const
  have h3 : Measurable (fun q : Phase × Phase => ‖q.1.2 - q.2.2‖) := by fun_prop
  have h4 : Measurable (fun _ : Phase × Phase => 100*bumpW δ N) := measurable_const
  exact (measurableSet_le h1 h2).inter (measurableSet_le h3 h4)

/-- One-edge bound: if the density integral over every launch box is at most `K`, then the
one-particle law of the partner satisfies `μ{a : (a,b) ∈ edgeRel} ≤ K`. -/
lemma edge_measure_le (δ : ℝ) (N : ℕ) (g : Phase → ℝ≥0∞) (K : ℝ≥0∞)
    (hbd : ∀ z₀ : Phase, (∫⁻ z in {z : Phase | ‖z.1-z₀.1‖ ≤ 100*blockH N*bumpW δ N ∧
      ‖z.2-z₀.2‖ ≤ 100*bumpW δ N}, g z) ≤ K) (b : Phase) :
    (volume.withDensity g) {a | (a, b) ∈ edgeRel δ N} ≤ K := by
  have hset : {a : Phase | (a, b) ∈ edgeRel δ N} =
      {z : Phase | ‖z.1-b.1‖ ≤ 100*blockH N*bumpW δ N ∧ ‖z.2-b.2‖ ≤ 100*bumpW δ N} := rfl
  have h1 : Measurable (fun z : Phase => ‖z.1-b.1‖) := by fun_prop
  have h2 : Measurable (fun _ : Phase => 100*blockH N*bumpW δ N) := measurable_const
  have h3 : Measurable (fun z : Phase => ‖z.2-b.2‖) := by fun_prop
  have h4 : Measurable (fun _ : Phase => 100*bumpW δ N) := measurable_const
  have hm : MeasurableSet {z : Phase | ‖z.1-b.1‖ ≤ 100*blockH N*bumpW δ N ∧
      ‖z.2-b.2‖ ≤ 100*bumpW δ N} :=
    (measurableSet_le h1 h2).inter (measurableSet_le h3 h4)
  rw [hset, withDensity_apply _ hm]
  exact hbd b

/-- Steps of length `k` from `r` in the relation `R`. -/
def stepsTo {N : ℕ} (R : Fin N → Fin N → Prop) (r : Fin N) : ℕ → Fin N → Prop
  | 0, x => x = r
  | k+1, x => ∃ y, stepsTo R r k y ∧ R y x

lemma stepsTo_of_rtg {N : ℕ} {R : Fin N → Fin N → Prop} {r v : Fin N}
    (h : Relation.ReflTransGen R r v) : ∃ k, stepsTo R r k v := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hbc ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k+1, _, hk, hbc⟩

/-- Covering of a connected set by an acyclic parent map: every `v ∈ S \ {r}` has a parent
`h v ∈ S` with `R v (h v)`, and the distance from `r` strictly decreases along parents. -/
lemma cover_parent {N : ℕ} (S : Finset (Fin N)) (r : Fin N) (hr : r ∈ S)
    (R : Fin N → Fin N → Prop) (hRs : ∀ a c, R a c → R c a)
    (hconn : ∀ v ∈ S, Relation.ReflTransGen (fun a c => a ∈ S ∧ c ∈ S ∧ R a c) r v) :
    ∃ h : Fin N → Fin N, (∀ v ∈ S.erase r, h v ∈ S ∧ h v ≠ v) ∧
      (∃ ψ : Fin N → ℕ, ∀ v ∈ S.erase r, ψ (h v) < ψ v) ∧ (∀ v ∉ S.erase r, h v = v) ∧
      (∀ v ∈ S.erase r, R v (h v)) := by
  haveI : Nonempty (Fin N) := ⟨r⟩
  set Q : Fin N → Fin N → Prop := fun a c => a ∈ S ∧ c ∈ S ∧ R a c with hQ
  have hreach : ∀ v ∈ S, ∃ k, stepsTo Q r k v := fun v hv => stepsTo_of_rtg (hconn v hv)
  let D : Fin N → ℕ := fun v => if hv : ∃ k, stepsTo Q r k v then Nat.find hv else 0
  have hDspec : ∀ v ∈ S, stepsTo Q r (D v) v := by
    intro v hv
    have hex := hreach v hv
    have : D v = Nat.find hex := dif_pos hex
    rw [this]
    exact Nat.find_spec hex
  have hDmin : ∀ v ∈ S, ∀ k, stepsTo Q r k v → D v ≤ k := by
    intro v hv k hk
    have hex := hreach v hv
    have : D v = Nat.find hex := dif_pos hex
    rw [this]
    exact Nat.find_min' hex hk
  have hpar : ∀ v, v ∈ S.erase r → ∃ y, Q y v ∧ D y < D v := by
    intro v hv
    have hvS := Finset.mem_of_mem_erase hv
    have hvr := Finset.ne_of_mem_erase hv
    have hD0 : D v ≠ 0 := by
      intro h0
      have h1 := hDspec v hvS
      rw [h0] at h1
      exact hvr h1
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hD0
    have h1 := hDspec v hvS
    rw [hd] at h1
    obtain ⟨y, hy, hQy⟩ := h1
    refine ⟨y, hQy, ?_⟩
    have := hDmin y hQy.1 d hy
    omega
  choose! g hg using hpar
  refine ⟨fun v => if v ∈ S.erase r then g v else v, ?_, ⟨D, ?_⟩, ?_, ?_⟩
  · intro v hv
    simp only [if_pos hv]
    obtain ⟨hq, hlt⟩ := hg v hv
    refine ⟨hq.1, ?_⟩
    intro heq
    rw [heq] at hlt
    omega
  · intro v hv
    simp only [if_pos hv]
    exact (hg v hv).2
  · intro v hv
    simp [hv]
  · intro v hv
    simp only [if_pos hv]
    exact hRs _ _ (hg v hv).1.2.2

/-- Acyclic parent maps: `P(⋂_{v∈W} {(Z v, Z (h v)) ∈ R}) ≤ p0^{|W|}` when every `v ∈ W` has
`h v ≠ v` and the potential `ψ` strictly decreases to parents. -/
lemma tree_chain {m : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (Rset : Set (α × α)) (hR : MeasurableSet Rset) (p0 : ℝ≥0∞) (hp0top : p0 ≠ ⊤)
    (hp0 : ∀ b : α, μ {a | (a, b) ∈ Rset} ≤ p0)
    (h : Fin (m+1) → Fin (m+1)) (ψ : Fin (m+1) → ℕ) (W : Finset (Fin (m+1)))
    (hW : ∀ v ∈ W, h v ≠ v ∧ ψ (h v) < ψ v) :
    Measure.pi (fun _ : Fin (m+1) => μ) (⋂ v ∈ W, {Z : Fin (m+1) → α | (Z v, Z (h v)) ∈ Rset}) ≤
      p0 ^ W.card := by
  revert hW
  induction W using Finset.induction_on_max_value (f := ψ) with
  | empty => intro _; simp
  | insert a s has hmax ih =>
    intro hW
    have hWs : ∀ v ∈ s, h v ≠ v ∧ ψ (h v) < ψ v := fun v hv =>
      hW v (Finset.mem_insert_of_mem hv)
    have ha := hW a (Finset.mem_insert_self a s)
    have ih' := ih hWs
    set A : Set (Fin (m+1) → α) := ⋂ v ∈ s, {Z : Fin (m+1) → α | (Z v, Z (h v)) ∈ Rset} with hAdef
    have hAinv : ∀ Z Z' : Fin (m+1) → α, (∀ j, j ≠ a → Z j = Z' j) → (Z ∈ A ↔ Z' ∈ A) := by
      intro Z Z' hZ
      have key : ∀ v ∈ s, (Z v, Z (h v)) ∈ Rset ↔ (Z' v, Z' (h v)) ∈ Rset := by
        intro v hv
        have hva : v ≠ a := fun e => has (e ▸ hv)
        have hha : h v ≠ a := by
          intro e
          have h1 := hWs v hv
          have h2 := hmax v hv
          rw [e] at h1
          exact lt_irrefl _ (h1.2.trans_le h2)
        rw [hZ v hva, hZ (h v) hha]
      simp only [hAdef, mem_iInter₂, mem_setOf_eq]
      constructor
      · intro hZA v hv; exact (key v hv).1 (hZA v hv)
      · intro hZA v hv; exact (key v hv).2 (hZA v hv)
    have hAm : MeasurableSet A :=
      Finset.measurableSet_biInter s (fun v _ =>
        ((measurable_pi_apply v).prodMk (measurable_pi_apply (h v))) hR)
    have key := chain_pi μ a (h a) ha.1 Rset hR p0 hp0top hp0 A hAm hAinv
    have hset : (⋂ v ∈ insert a s, {Z : Fin (m+1) → α | (Z v, Z (h v)) ∈ Rset}) =
        A ∩ {Z : Fin (m+1) → α | (Z a, Z (h a)) ∈ Rset} := by
      rw [Finset.set_biInter_insert]
      exact inter_comm _ _
    rw [hset, Finset.card_insert_of_notMem has, pow_succ]
    calc Measure.pi (fun _ : Fin (m+1) => μ) (A ∩ {Z : Fin (m+1) → α | (Z a, Z (h a)) ∈ Rset})
        ≤ p0 * Measure.pi (fun _ : Fin (m+1) => μ) A := key
      _ ≤ p0 * p0 ^ s.card := by gcongr
      _ = p0 ^ s.card * p0 := mul_comm _ _

/-- Parent maps of a set `S` rooted at `r`: functions moving only `S \ {r}` inside `S`, acyclic. -/
noncomputable def parentSet {N : ℕ} (S : Finset (Fin N)) (r : Fin N) : Finset (Fin N → Fin N) :=
  Finset.univ.filter (fun h => (∀ v ∈ S.erase r, h v ∈ S ∧ h v ≠ v) ∧
    (∃ ψ : Fin N → ℕ, ∀ v ∈ S.erase r, ψ (h v) < ψ v) ∧ (∀ v ∉ S.erase r, h v = v))

lemma card_parentSet_le {N : ℕ} (S : Finset (Fin N)) (r : Fin N) (hr : r ∈ S) :
    (parentSet S r).card ≤ S.card ^ (S.card - 1) := by
  calc (parentSet S r).card
      ≤ (Fintype.piFinset (fun v : Fin N => if v ∈ S.erase r then S else {v})).card := by
        apply Finset.card_le_card
        intro h hh
        simp only [parentSet, Finset.mem_filter, Finset.mem_univ, true_and] at hh
        rw [Fintype.mem_piFinset]
        intro v
        by_cases hv : v ∈ S.erase r
        · simp only [if_pos hv]; exact (hh.1 v hv).1
        · simp only [if_neg hv, Finset.mem_singleton]; exact hh.2.2 v hv
    _ = S.card ^ (S.erase r).card := by
        rw [Fintype.card_piFinset]
        have hc : ∀ v : Fin N, (if v ∈ S.erase r then S else {v}).card =
            if v ∈ S.erase r then S.card else 1 := by
          intro v; split_ifs <;> simp
        simp only [hc]
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        have hf : Finset.univ.filter (fun v : Fin N => v ∈ S.erase r) = S.erase r := by
          ext x; simp
        rw [hf]
    _ = S.card ^ (S.card - 1) := by rw [Finset.card_erase_of_mem hr]

/-- (LG2) Connected sets: a fixed set `S` of `n ≥ 1` labels that is connected by launch edges inside `S` has probability `≤ n^(n-1) (C H³ W⁶)^(n-1)`
(union over parent functions `S \ {root} → S`, i.e. over at most `n^(n-1)` rooted trees, then condition along the tree from the leaves using LG1 and independence of the marks). -/
theorem connected_set_probability (δ T pad Cdata cdata : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, 2 ≤ N → ∀ t ∈ Icc 0 T, ∀ S : Finset (Fin N), 1 ≤ S.card →
        productLaw f t N {Z : Config N | ∀ i ∈ S, ∀ j ∈ S,
            Relation.ReflTransGen (fun a c => a ∈ S ∧ c ∈ S ∧ launchGroupEdge δ Z a c) i j} ≤
          ENNReal.ofReal ((S.card:ℝ)^(S.card-1)*(C*(blockH N)^3*(bumpW δ N)^6)^(S.card-1)) := by
  obtain ⟨C, hC0, hCbd⟩ := launch_edge_probability δ T pad Cdata cdata
  refine ⟨C, hC0, ?_⟩
  intro f hf N hN t ht S hS
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  obtain ⟨r, hr⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  have := repulsive_isProb hf ht
  have hHnn : 0 ≤ blockH (m+1) := by unfold blockH; exact Real.sqrt_nonneg _
  have hWnn : 0 ≤ bumpW δ (m+1) := by unfold bumpW; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  set p0 : ℝ≥0∞ := ENNReal.ofReal (C*(blockH (m+1))^3*(bumpW δ (m+1))^6) with hp0def
  have hp0top : p0 ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp0 : ∀ b : Phase,
      (volume.withDensity fun z => ENNReal.ofReal (f t z)) {a | (a, b) ∈ edgeRel δ (m+1)} ≤ p0 := by
    intro b
    refine edge_measure_le δ (m+1) _ p0 ?_ b
    intro z₀
    exact hCbd f hf (m+1) hN t ht z₀
  set P := parentSet S r with hP
  have hcover : {Z : Config (m+1) | ∀ i ∈ S, ∀ j ∈ S,
      Relation.ReflTransGen (fun a c => a ∈ S ∧ c ∈ S ∧ launchGroupEdge δ Z a c) i j} ⊆
      ⋃ h ∈ P, ⋂ v ∈ S.erase r, {Z : Config (m+1) | (Z v, Z (h v)) ∈ edgeRel δ (m+1)} := by
    intro Z hZ
    have hconn : ∀ v ∈ S, Relation.ReflTransGen
        (fun a c => a ∈ S ∧ c ∈ S ∧ launchGroupEdge δ Z a c) r v := fun v hv => hZ r hr v hv
    obtain ⟨h, h1, h2, h3, h4⟩ := cover_parent S r hr (launchGroupEdge δ Z)
      (fun a c hac => launchGroupEdge_symm δ Z hac) hconn
    simp only [Set.mem_iUnion]
    refine ⟨h, ?_, ?_⟩
    · rw [hP, parentSet, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, h1, h2, h3⟩
    · simp only [Set.mem_iInter₂, Set.mem_setOf_eq]
      intro v hv
      exact (launchGroupEdge_iff δ Z v (h v)).1 (h4 v hv)
  have hmeasEdge := measurableSet_edgeRel δ (m+1)
  calc productLaw f t (m+1) {Z : Config (m+1) | ∀ i ∈ S, ∀ j ∈ S,
        Relation.ReflTransGen (fun a c => a ∈ S ∧ c ∈ S ∧ launchGroupEdge δ Z a c) i j}
      ≤ productLaw f t (m+1) (⋃ h ∈ P, ⋂ v ∈ S.erase r,
          {Z : Config (m+1) | (Z v, Z (h v)) ∈ edgeRel δ (m+1)}) := measure_mono hcover
    _ ≤ ∑ h ∈ P, productLaw f t (m+1) (⋂ v ∈ S.erase r,
          {Z : Config (m+1) | (Z v, Z (h v)) ∈ edgeRel δ (m+1)}) := measure_biUnion_finset_le _ _
    _ ≤ ∑ h ∈ P, p0 ^ (S.erase r).card := by
        apply Finset.sum_le_sum
        intro h hh
        rw [hP, parentSet, Finset.mem_filter] at hh
        obtain ⟨_, ⟨ψ, hψ⟩, _⟩ := hh.2
        exact tree_chain (volume.withDensity fun z => ENNReal.ofReal (f t z)) (edgeRel δ (m+1))
          hmeasEdge p0 hp0top hp0 h ψ (S.erase r) (fun v hv => ⟨(hh.2.1 v hv).2, hψ v hv⟩)
    _ = P.card * p0 ^ (S.erase r).card := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (S.card ^ (S.card - 1) : ℕ) * p0 ^ (S.erase r).card := by
        gcongr
        exact card_parentSet_le S r hr
    _ = ENNReal.ofReal ((S.card:ℝ)^(S.card-1)*(C*(blockH (m+1))^3*(bumpW δ (m+1))^6)^(S.card-1)) := by
        have hX : 0 ≤ C*(blockH (m+1))^3*(bumpW δ (m+1))^6 :=
          mul_nonneg (mul_nonneg hC0.le (pow_nonneg hHnn 3)) (pow_nonneg hWnn 6)
        rw [Finset.card_erase_of_mem hr, hp0def, ← ENNReal.ofReal_pow hX, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        push_cast
        ring

end RepulsiveChaos
