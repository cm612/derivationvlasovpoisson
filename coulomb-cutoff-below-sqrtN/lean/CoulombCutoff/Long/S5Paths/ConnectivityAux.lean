module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Constructions.Pi
public import CoulombCutoff.Setting.PhaseSpace
public import CoulombCutoff.Setting.Data
public import CoulombCutoff.Setting.Densities

/-!
# rev3 §5.2: graph facts for the time-zero connectivity count (node B.5.3)

Auxiliary lemmas for `initial_components_small` (rev3 L1605-1609, R3.5.2): a connected component
with at least `k` vertices contains a vertex set of size exactly `k` inducing a connected graph, and
hence a tree on exactly `k` vertices all of whose edges are edges of the graph.

Differs from the paper: the paper counts trees on the whole component and uses Cayley's formula;
here a subtree of the fixed size `m_D` is extracted, so a crude bound on the number of graphs on
`m_D` labels replaces Cayley (the size is a constant).

Main declarations: `exists_connected_subset_card`, `exists_tree_card`; for `tree_prob_le` (rev3 L1607-1609):
`pi_fibre_le` (integrating out one label), `parent_event_le` (rooted trees by removal of the highest
rank vertex), `connected_event_le` (connected graph on a finset of labels, BFS parents),
`longDatum_fin_le` and `initialMeasure_ball_le` (the datum is bounded, phase balls have mass `C ρ⁶`).
-/

@[expose] public section

namespace CoulombCutoff

open SimpleGraph MeasureTheory Metric

variable {V : Type*}

/-- A connected component with at least `k ≥ 1` vertices contains a finite set of exactly `k`
vertices inducing a connected graph. -/
theorem exists_connected_subset_card (G : SimpleGraph V) (c : G.ConnectedComponent)
    (k : ℕ) (hk : 1 ≤ k) (hkc : k ≤ c.supp.ncard) :
    ∃ s : Finset V, (↑s : Set V) ⊆ c.supp ∧ s.card = k ∧ (G.induce (↑s : Set V)).Connected := by
  classical
  induction k, hk using Nat.le_induction with
  | base =>
    have hpos : 0 < c.supp.ncard := hkc
    obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
    refine ⟨{v}, by simpa using hv, by simp, ?_⟩
    have : Nonempty (↑(↑({v} : Finset V) : Set V)) := ⟨⟨v, by simp⟩⟩
    have : Subsingleton (↑(↑({v} : Finset V) : Set V)) := ⟨fun a b => by
      apply Subtype.ext
      have ha := a.2
      have hb := b.2
      simp at ha hb
      rw [ha, hb]⟩
    exact ⟨fun u v => by rw [Subsingleton.elim u v]⟩
  | succ k hk ih =>
    obtain ⟨s, hs, hcard, hconn⟩ := ih (by omega)
    have hlt : (↑s : Set V).ncard < c.supp.ncard := by
      rw [Set.ncard_coe_finset]; omega
    obtain ⟨w, hwc, hws⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt
    have hsne : s.Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨x, hx⟩ := hsne
    have hxc : x ∈ c.supp := hs hx
    -- a walk from x to w gives a boundary dart
    have hreach : G.Reachable x w := by
      have h1 := (ConnectedComponent.mem_supp_iff _ _).1 hxc
      have h2 := (ConnectedComponent.mem_supp_iff _ _).1 hwc
      exact ConnectedComponent.exact (h1.trans h2.symm)
    obtain ⟨p⟩ := hreach
    obtain ⟨d, hd, hd1, hd2⟩ := p.exists_boundary_dart (↑s : Set V) (by exact_mod_cast hx) hws
    have hdadj : G.Adj d.fst d.snd := d.adj
    have hd2c : d.snd ∈ c.supp := by
      have h1 := (ConnectedComponent.mem_supp_iff _ _).1 hxc
      have : G.Reachable x d.snd := by
        have := p.dart_snd_mem_support_of_mem_darts hd
        exact ⟨p.takeUntil _ this⟩
      exact (ConnectedComponent.mem_supp_iff _ _).2
        (((ConnectedComponent.eq).2 this).symm.trans h1)
    refine ⟨insert d.snd s, ?_, ?_, ?_⟩
    · intro y hy
      simp only [Finset.coe_insert, Set.mem_insert_iff] at hy
      rcases hy with rfl | hy
      · exact hd2c
      · exact hs hy
    · rw [Finset.card_insert_of_notMem (by exact_mod_cast hd2), hcard]
    · have h := induce_union_connected (G := G) (s := (↑s : Set V)) (t := {d.fst, d.snd})
        hconn.preconnected (induce_pair_connected_of_adj hdadj).preconnected
        ⟨d.fst, hd1, by simp⟩
      have heq : (↑s : Set V) ∪ {d.fst, d.snd} = ↑(insert d.snd s) := by
        ext y
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.coe_insert]
        constructor
        · rintro (h | h | h)
          · right; exact h
          · right; rw [h]; exact_mod_cast hd1
          · left; exact h
        · rintro (h | h)
          · right; right; exact h
          · left; exact h
      rwa [heq] at h

/-- A connected component with at least `k ≥ 1` vertices contains a tree on exactly `k` vertices
all of whose edges are edges of `G`. -/
theorem exists_tree_card (G : SimpleGraph V) (c : G.ConnectedComponent)
    (k : ℕ) (hk : 1 ≤ k) (hkc : k ≤ c.supp.ncard) :
    ∃ s : Finset V, s.card = k ∧ ∃ T : SimpleGraph s, T.IsTree ∧ ∀ a b, T.Adj a b →
      G.Adj (a : V) (b : V) := by
  obtain ⟨s, -, hcard, hconn⟩ := exists_connected_subset_card G c k hk hkc
  obtain ⟨T, hle, hT⟩ := hconn.exists_isTree_le
  refine ⟨s, hcard, T, hT, fun a b hab => ?_⟩
  exact hle hab

/-! ### The integration-from-the-leaves estimate -/

/-- Measurability of the phase distance of two measurable maps. -/
theorem measurable_phaseDist {ι : Type*} [MeasurableSpace ι] {f g : ι → Phase} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => phaseDist (f x) (g x)) := by
  unfold phaseDist
  fun_prop

/-- Integrating out one label: if `A` does not depend on the coordinate `w`, then
`π(A ∩ {d(Z_w, Z_p) ≤ ρ}) ≤ q π(A)` for the product law `π = μ^{⊗N}` (`p ≠ w`). -/
theorem pi_fibre_le {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] (ρ q : ℝ)
    (hq : ∀ z', μ {z | phaseDist z z' ≤ ρ} ≤ ENNReal.ofReal q) (w p : Fin N) (hpw : p ≠ w)
    (A : Set (Fin N → Phase)) (hA : MeasurableSet A)
    (hdep : ∀ Z Z' : Fin N → Phase, (∀ i, i ≠ w → Z i = Z' i) → Z ∈ A → Z' ∈ A) :
    Measure.pi (fun _ : Fin N => μ) (A ∩ {Z | phaseDist (Z w) (Z p) ≤ ρ}) ≤
      ENNReal.ofReal q * Measure.pi (fun _ : Fin N => μ) A := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := Nat.exists_eq_succ_of_ne_zero (Fin.pos w).ne'
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Phase) w with he
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (n + 1) => μ)
      (μ.prod (Measure.pi fun _ : Fin n => μ)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) w
  have heZ : ∀ Z : Fin (n + 1) → Phase, e Z = (Z w, fun j => Z (w.succAbove j)) := fun Z => rfl
  obtain ⟨j₀, hj₀⟩ := Fin.exists_succAbove_eq hpw
  set z₀ : Phase := 0
  set A' : Set (Fin n → Phase) := (fun Y => e.symm (z₀, Y)) ⁻¹' A with hA'
  have hA'm : MeasurableSet A' :=
    hA.preimage (e.symm.measurable.comp (measurable_const.prodMk measurable_id))
  have hagree : ∀ Z : Fin (n + 1) → Phase, ∀ i, i ≠ w →
      e.symm (z₀, (e Z).2) i = Z i := by
    intro Z i hi
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    have h1 := congrArg (fun x => x.2 j) (e.apply_symm_apply (z₀, (e Z).2))
    simpa [heZ] using h1
  have hmem : ∀ Z, Z ∈ A ↔ (e Z).2 ∈ A' := by
    intro Z
    show Z ∈ A ↔ e.symm (z₀, (e Z).2) ∈ A
    constructor
    · exact hdep Z _ (fun i hi => (hagree Z i hi).symm)
    · exact hdep _ Z (fun i hi => hagree Z i hi)
  have hAeq : A = e ⁻¹' (Set.univ ×ˢ A') := by
    ext Z; simp [hmem Z]
  set t : Set (Phase × (Fin n → Phase)) := {x | x.2 ∈ A' ∧ phaseDist x.1 (x.2 j₀) ≤ ρ} with ht
  have htm : MeasurableSet t := by
    have h2 : MeasurableSet {x : Phase × (Fin n → Phase) | phaseDist x.1 (x.2 j₀) ≤ ρ} :=
      measurableSet_le (measurable_phaseDist measurable_fst
      ((measurable_pi_apply j₀).comp measurable_snd)) measurable_const
    exact (measurable_snd hA'm).inter h2
  have hset : A ∩ {Z | phaseDist (Z w) (Z (w.succAbove j₀)) ≤ ρ} = e ⁻¹' t := by
    ext Z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, ht, heZ]
    rw [hmem Z, heZ]
  rw [← hj₀, hset, hmp.measure_preimage_equiv, Measure.prod_apply_symm htm]
  have hA1 : Measure.pi (fun _ : Fin n => μ) A' = Measure.pi (fun _ : Fin (n + 1) => μ) A := by
    rw [hAeq, hmp.measure_preimage_equiv, Measure.prod_prod, measure_univ, one_mul]
  rw [← hA1, ← lintegral_indicator_const hA'm]
  refine lintegral_mono fun Y => ?_
  by_cases hY : Y ∈ A'
  · rw [Set.indicator_of_mem hY]
    refine le_trans (measure_mono ?_) (hq (Y j₀))
    intro z hz
    exact hz.2
  · rw [Set.indicator_of_notMem hY]
    have : (fun x => (x, Y)) ⁻¹' t = ∅ := by
      ext z; simp [ht, hY]
    rw [this]; simp

/-- Parent-structure events: a rooted forest-shaped event has measure `≤ q^m`. -/
theorem parent_event_le {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] (ρ q : ℝ)
    (hq : ∀ z', μ {z | phaseDist z z' ≤ ρ} ≤ ENNReal.ofReal q) :
    ∀ m : ℕ, ∀ (s : Finset (Fin N)) (r₀ : Fin N) (par : Fin N → Fin N) (rk : Fin N → ℕ),
      s.card = m + 1 → r₀ ∈ s → (∀ v ∈ s, v ≠ r₀ → par v ∈ s ∧ rk (par v) < rk v) →
      Measure.pi (fun _ : Fin N => μ)
        {Z | ∀ v ∈ s, v ≠ r₀ → phaseDist (Z v) (Z (par v)) ≤ ρ} ≤ ENNReal.ofReal q ^ m := by
  intro m
  induction m with
  | zero =>
    intro s r₀ par rk _ _ _
    simp only [pow_zero]
    exact prob_le_one
  | succ m ih =>
    intro s r₀ par rk hcard hr₀ hpar
    have hne : (s.erase r₀).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hr₀]; omega
    obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image (s.erase r₀) rk hne
    have hwr : w ≠ r₀ := (Finset.mem_erase.1 hw).1
    have hws : w ∈ s := (Finset.mem_erase.1 hw).2
    set s' := s.erase w with hs'
    have hcard' : s'.card = m + 1 := by rw [hs', Finset.card_erase_of_mem hws]; omega
    have hr₀' : r₀ ∈ s' := Finset.mem_erase.2 ⟨hwr.symm, hr₀⟩
    have hpar' : ∀ v ∈ s', v ≠ r₀ → par v ∈ s' ∧ rk (par v) < rk v := by
      intro v hv hvr
      have hvs : v ∈ s := (Finset.mem_erase.1 hv).2
      obtain ⟨h1, h2⟩ := hpar v hvs hvr
      refine ⟨Finset.mem_erase.2 ⟨?_, h1⟩, h2⟩
      intro hpw
      have := hmax v (Finset.mem_erase.2 ⟨hvr, hvs⟩)
      rw [hpw] at h2
      omega
    obtain ⟨hpws, hrk⟩ := hpar w hws hwr
    have hpw : par w ≠ w := by intro h; rw [h] at hrk; exact lt_irrefl _ hrk
    set E' : Set (Fin N → Phase) := {Z | ∀ v ∈ s', v ≠ r₀ → phaseDist (Z v) (Z (par v)) ≤ ρ} with hE'
    have hE'm : MeasurableSet E' := by
      simp only [hE', Set.ofPred_forall]
      refine MeasurableSet.iInter fun v => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
      exact measurableSet_le (measurable_phaseDist (measurable_pi_apply v)
        (measurable_pi_apply (par v))) measurable_const
    have hdep : ∀ Z Z' : Fin N → Phase, (∀ i, i ≠ w → Z i = Z' i) → Z ∈ E' → Z' ∈ E' := by
      intro Z Z' hZ hZE v hv hvr
      have hvw : v ≠ w := (Finset.mem_erase.1 hv).1
      have hpv : par v ≠ w := by
        intro h
        have := (hpar' v hv hvr).1
        rw [h] at this
        exact (Finset.notMem_erase w s) this
      rw [← hZ v hvw, ← hZ (par v) hpv]
      exact hZE v hv hvr
    have hsub : {Z : Fin N → Phase | ∀ v ∈ s, v ≠ r₀ → phaseDist (Z v) (Z (par v)) ≤ ρ} ⊆
        E' ∩ {Z | phaseDist (Z w) (Z (par w)) ≤ ρ} := by
      intro Z hZ
      exact ⟨fun v hv hvr => hZ v (Finset.mem_erase.1 hv).2 hvr, hZ w hws hwr⟩
    calc _ ≤ Measure.pi (fun _ : Fin N => μ) (E' ∩ {Z | phaseDist (Z w) (Z (par w)) ≤ ρ}) :=
          measure_mono hsub
      _ ≤ ENNReal.ofReal q * Measure.pi (fun _ : Fin N => μ) E' :=
          pi_fibre_le μ ρ q hq w (par w) hpw E' hE'm hdep
      _ ≤ ENNReal.ofReal q * ENNReal.ofReal q ^ m :=
          mul_le_mul_right (ih s' r₀ par rk hcard' hr₀' hpar') _
      _ = ENNReal.ofReal q ^ (m + 1) := by rw [pow_succ']

/-- Connected graphs on a finite label set: event of all edges short has measure `≤ q^{|s|-1}`. -/
theorem connected_event_le {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] (ρ q : ℝ)
    (hq : ∀ z', μ {z | phaseDist z z' ≤ ρ} ≤ ENNReal.ofReal q)
    (s : Finset (Fin N)) (T : SimpleGraph s) (hT : T.Connected) :
    Measure.pi (fun _ : Fin N => μ)
      {Z | ∀ a b, T.Adj a b → phaseDist (Z a) (Z b) ≤ ρ} ≤ ENNReal.ofReal q ^ (s.card - 1) := by
  classical
  obtain ⟨r⟩ := hT.nonempty
  have hex : ∀ v : s, v ≠ r → ∃ u : s, T.Adj v u ∧ T.dist u r < T.dist v r := by
    intro v hv
    obtain ⟨p, hp⟩ := (hT.preconnected v r).exists_walk_length_eq_dist
    cases p with
    | nil => exact absurd rfl hv
    | cons h q =>
      refine ⟨_, h, ?_⟩
      have := SimpleGraph.dist_le q
      rw [SimpleGraph.Walk.length_cons] at hp
      omega
  choose! u hu1 hu2 using hex
  set par : Fin N → Fin N := fun v => if h : v ∈ s then (u ⟨v, h⟩ : Fin N) else v with hpar
  set rk : Fin N → ℕ := fun v => if h : v ∈ s then T.dist ⟨v, h⟩ r else 0 with hrk
  have hscard : 1 ≤ s.card := Finset.card_pos.2 ⟨r, r.2⟩
  obtain ⟨m, hm⟩ : ∃ m, s.card = m + 1 := ⟨s.card - 1, by omega⟩
  rw [hm, Nat.add_sub_cancel]
  refine le_trans (measure_mono ?_) (parent_event_le μ ρ q hq m s r (fun v => par v) rk hm r.2 ?_)
  · intro Z hZ v hv hvr
    have hvr' : (⟨v, hv⟩ : s) ≠ r := fun h => hvr (by rw [← h])
    have := hZ ⟨v, hv⟩ (u ⟨v, hv⟩) (hu1 _ hvr')
    simpa [hpar, hv] using this
  · intro v hv hvr
    have hvr' : (⟨v, hv⟩ : s) ≠ r := fun h => hvr (by rw [← h])
    refine ⟨?_, ?_⟩
    · simp only [hpar, hv, dite_true]; exact (u ⟨v, hv⟩).2
    · simp only [hpar, hrk, hv, dite_true, (u ⟨v, hv⟩).2]
      exact hu2 _ hvr'

/-- Measurability of the phase distance to a fixed point. -/
theorem measurable_phaseDist' {z' : Phase} : Measurable (fun z : Phase => phaseDist z z') := by
  unfold phaseDist; fun_prop

/-- A long datum has a bounded density. -/
theorem longDatum_fin_le {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hD : IsLongDatum W n fin) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, fin z ≤ M := by
  obtain ⟨CW, hCW⟩ := hD.W_decay
  obtain ⟨-, ⟨Ch, hCh⟩, -⟩ := hD.holder (1 / 2) (by norm_num) (by norm_num) (1 / 2)
    (by norm_num) (by norm_num)
  have hW : ∀ z, W z ≤ |CW| := by
    intro z
    have h1 : 1 ≤ Real.sqrt (1 + ‖z.2‖ ^ 2) :=
      Real.one_le_sqrt.2 (by nlinarith [norm_nonneg z.2])
    have hs0 : 0 ≤ Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-n) := Real.rpow_nonneg (Real.sqrt_nonneg _) _
    have hs1 : Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-n) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith [hD.n_gt])
    calc W z ≤ CW * Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-n) := hCW z
      _ ≤ |CW| * Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-n) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hs0
      _ ≤ |CW| := mul_le_of_le_one_right (abs_nonneg _) hs1
  refine ⟨Ch ^ 2 * |CW|, by positivity, fun z => ?_⟩
  have hWz := hD.W_pos z
  have hu0 : 0 ≤ fin z / W z := div_nonneg (hD.nonneg z) hWz.le
  have hb := (hCh z).1
  rw [abs_of_nonneg (Real.rpow_nonneg hu0 _), ← Real.sqrt_eq_rpow] at hb
  have hCh0 : 0 ≤ Ch := (Real.sqrt_nonneg _).trans hb
  have hsq : fin z / W z ≤ Ch ^ 2 := by
    have h1 := Real.sq_sqrt hu0
    nlinarith [Real.sqrt_nonneg (fin z / W z)]
  have h2 : fin z ≤ Ch ^ 2 * W z := by
    rw [div_le_iff₀ hWz] at hsq; exact hsq
  calc fin z ≤ Ch ^ 2 * W z := h2
    _ ≤ Ch ^ 2 * |CW| := mul_le_mul_of_nonneg_left (hW z) (by positivity)

/-- The `initialMeasure` of a phase ball of radius `ρ` is `≤ C ρ⁶`. -/
theorem initialMeasure_ball_le {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ}
    (hD : IsLongDatum W n fin) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 ≤ ρ → ∀ z' : Phase,
      initialMeasure fin {z | phaseDist z z' ≤ ρ} ≤ ENNReal.ofReal (C * ρ ^ 6) := by
  obtain ⟨M, hM0, hM⟩ := longDatum_fin_le hD
  set U : ENNReal := volume (ball (0 : Pos) 1) with hU
  have hUt : U ≠ ⊤ := measure_ball_lt_top.ne
  set Kb : ℝ := U.toReal with hKb
  have hUe : U = ENNReal.ofReal Kb := (ENNReal.ofReal_toReal hUt).symm
  refine ⟨M * Kb ^ 2, by positivity, fun ρ hρ z' => ?_⟩
  have hSm : MeasurableSet {z : Phase | phaseDist z z' ≤ ρ} :=
    measurableSet_le measurable_phaseDist' measurable_const
  have hcb : ∀ x : Pos, volume (closedBall x ρ) = ENNReal.ofReal (ρ ^ 3) * U := by
    intro x
    rw [Measure.addHaar_closedBall volume x hρ, finrank_euclideanSpace_fin]
  have hsub : {z : Phase | phaseDist z z' ≤ ρ} ⊆ closedBall z'.1 ρ ×ˢ closedBall z'.2 ρ := by
    intro z hz
    have h1 : 0 ≤ ‖z.1 - z'.1‖ := norm_nonneg _
    have h2 : 0 ≤ ‖z.2 - z'.2‖ := norm_nonneg _
    have hz : ‖z.1 - z'.1‖ + ‖z.2 - z'.2‖ ≤ ρ := hz
    refine ⟨?_, ?_⟩ <;> simp only [mem_closedBall, dist_eq_norm] <;> linarith
  have hvol : volume {z : Phase | phaseDist z z' ≤ ρ} ≤
      (ENNReal.ofReal (ρ ^ 3) * U) * (ENNReal.ofReal (ρ ^ 3) * U) := by
    refine (measure_mono hsub).trans (le_of_eq ?_)
    rw [Measure.volume_eq_prod, Measure.prod_prod, hcb, hcb]
  unfold initialMeasure
  rw [withDensity_apply _ hSm]
  calc ∫⁻ z in {z : Phase | phaseDist z z' ≤ ρ}, ENNReal.ofReal (fin z)
      ≤ ∫⁻ z in {z : Phase | phaseDist z z' ≤ ρ}, ENNReal.ofReal M :=
        lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hM z)
    _ = ENNReal.ofReal M * volume {z : Phase | phaseDist z z' ≤ ρ} := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal M * ((ENNReal.ofReal (ρ ^ 3) * U) * (ENNReal.ofReal (ρ ^ 3) * U)) :=
        mul_le_mul_right hvol _
    _ = ENNReal.ofReal (M * Kb ^ 2 * ρ ^ 6) := by
        rw [hUe, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

end CoulombCutoff
