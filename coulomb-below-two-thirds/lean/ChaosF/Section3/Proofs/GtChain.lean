module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! # Chains of marks: the measure of a chain of edges (`gg_chain_mean`)

For one-mark sets `S₀` and edge relations `R u` (`u : Fin n`), the product measure of the set of
sequences `y : Fin (n+1) → α` with `y 0 ∈ S₀` and `(y u, y (u+1)) ∈ R u` for all `u` is at most
`μ S₀ * ∏ u, q u`, where `q u` bounds the measure of every section of `R u`. The proof integrates
the last vertex first, after splitting the last coordinate off with `piFinSuccAbove`. -/

@[expose] public section

open MeasureTheory Set Finset Fin
open scoped ENNReal

namespace ChaosF.Proofs

/-- The sequences `y : Fin (n+1) → α` with `y 0 ∈ S₀` and consecutive pairs in the relations `R u`. -/
def gg_chainSet {α : Type*} (S₀ : Set α) {n : ℕ} (R : Fin n → Set (α × α)) : Set (Fin (n + 1) → α) :=
  {y | y 0 ∈ S₀ ∧ ∀ u : Fin n, (y u.castSucc, y u.succ) ∈ R u}

lemma gg_chainSet_meas {α : Type*} [MeasurableSpace α] {n : ℕ} (S₀ : Set α) (hS : MeasurableSet S₀)
    (R : Fin n → Set (α × α)) (hR : ∀ u, MeasurableSet (R u)) :
    MeasurableSet (gg_chainSet S₀ R) := by
  have h1 : MeasurableSet {y : Fin (n + 1) → α | y 0 ∈ S₀} := (measurable_pi_apply 0) hS
  have h2 : MeasurableSet {y : Fin (n + 1) → α | ∀ u : Fin n, (y u.castSucc, y u.succ) ∈ R u} := by
    have : {y : Fin (n + 1) → α | ∀ u : Fin n, (y u.castSucc, y u.succ) ∈ R u}
        = ⋂ u : Fin n, (fun y : Fin (n + 1) → α => (y u.castSucc, y u.succ)) ⁻¹' R u := by
      ext y; simp
    rw [this]
    exact MeasurableSet.iInter fun u =>
      (hR u).preimage ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  exact h1.inter h2

lemma gg_chain_mean_aux {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (n : ℕ) : ∀ (S₀ : Set α), MeasurableSet S₀ → ∀ (R : Fin n → Set (α × α)), (∀ u, MeasurableSet (R u)) →
    ∀ (q : Fin n → ℝ≥0∞), (∀ u z, μ {y | (z, y) ∈ R u} ≤ q u) →
    Measure.pi (fun _ : Fin (n + 1) => μ) (gg_chainSet S₀ R) ≤ μ S₀ * ∏ u, q u := by
  induction n with
  | zero =>
    intro S₀ hS R _ q _
    have h : gg_chainSet S₀ R = Set.univ.pi (fun _ : Fin (0 + 1) => S₀) := by
      ext y
      simp [gg_chainSet, Set.mem_pi, Fin.forall_fin_one]
    rw [h, Measure.pi_pi]
    simp
  | succ n ih =>
    intro S₀ hS R hR q hq
    obtain ⟨A, hAdef⟩ : ∃ A : Set (Fin (n + 1) → α), A = gg_chainSet S₀ (fun u : Fin n => R u.castSucc) :=
      ⟨_, rfl⟩
    have hA : MeasurableSet A := hAdef ▸ gg_chainSet_meas S₀ hS _ (fun u => hR u.castSucc)
    obtain ⟨B, hBdef⟩ : ∃ B : Set (α × (Fin (n + 1) → α)),
        B = {p | p.2 ∈ A ∧ (p.2 (Fin.last n), p.1) ∈ R (Fin.last n)} := ⟨_, rfl⟩
    have hB : MeasurableSet B := by
      rw [hBdef]
      exact (hA.preimage measurable_snd).inter
        ((hR (Fin.last n)).preimage (((measurable_pi_apply (Fin.last n)).comp measurable_snd).prodMk measurable_fst))
    have hsplit := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) => μ) (Fin.last (n + 1))
    have he : ∀ y : Fin (n + 2) → α,
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => α) (Fin.last (n + 1)) y
          = (y (Fin.last (n + 1)), fun j => y j.castSucc) := by
      intro y
      show (y _, fun j => y ((Fin.last (n + 1)).succAbove j)) = _
      rw [Fin.succAbove_last]
    have key : gg_chainSet S₀ R
        = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => α) (Fin.last (n + 1))) ⁻¹' B := by
      ext y
      rw [Set.mem_preimage, he, hBdef, Set.mem_setOf_eq, hAdef]
      unfold gg_chainSet
      simp only [Set.mem_setOf_eq]
      constructor
      · rintro ⟨h0, hc⟩
        refine ⟨⟨by simpa only [Fin.castSucc_zero] using h0, fun u => ?_⟩, ?_⟩
        · simpa only [Fin.succ_castSucc] using hc u.castSucc
        · simpa only [Fin.succ_last] using hc (Fin.last n)
      · rintro ⟨⟨h0, hc⟩, hl⟩
        refine ⟨by simpa only [Fin.castSucc_zero] using h0, fun u => ?_⟩
        induction u using Fin.lastCases with
        | last => simpa only [Fin.succ_last] using hl
        | cast v => simpa only [Fin.succ_castSucc] using hc v
    have hint : ∀ w : Fin (n + 1) → α, μ ((fun x => (x, w)) ⁻¹' B) ≤ A.indicator (fun _ => q (Fin.last n)) w := by
      intro w
      by_cases hw : w ∈ A
      · calc μ ((fun x => (x, w)) ⁻¹' B)
            ≤ μ {y | (w (Fin.last n), y) ∈ R (Fin.last n)} := by
              refine measure_mono (fun x hx => ?_)
              have hx' := hx
              rw [Set.mem_preimage, hBdef, Set.mem_setOf_eq] at hx'
              exact hx'.2
          _ ≤ q (Fin.last n) := hq _ _
          _ = A.indicator (fun _ => q (Fin.last n)) w := (Set.indicator_of_mem hw (fun _ => q (Fin.last n))).symm
      · have : (fun x => (x, w)) ⁻¹' B = ∅ := by
          ext x
          simp [hBdef, hw]
        rw [this, measure_empty, Set.indicator_of_notMem hw]
    rw [key, hsplit.measure_preimage_equiv B, Measure.prod_apply_symm hB]
    calc ∫⁻ w, μ ((fun x => (x, w)) ⁻¹' B) ∂(Measure.pi fun _ : Fin (n + 1) => μ)
        ≤ ∫⁻ w, A.indicator (fun _ => q (Fin.last n)) w ∂(Measure.pi fun _ : Fin (n + 1) => μ) :=
          lintegral_mono fun w => hint w
      _ = q (Fin.last n) * Measure.pi (fun _ : Fin (n + 1) => μ) A := lintegral_indicator_const hA _
      _ ≤ q (Fin.last n) * (μ S₀ * ∏ u : Fin n, q u.castSucc) :=
          by gcongr; rw [hAdef]; exact ih S₀ hS _ (fun u => hR u.castSucc) _ (fun u z => hq u.castSucc z)
      _ = μ S₀ * ∏ u, q u := by
          rw [Fin.prod_univ_castSucc]
          ring

/-- **Chain of marks.** -/
theorem gg_chain_mean {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (n : ℕ) (S₀ : Set α) (hS : MeasurableSet S₀) (R : Fin n → Set (α × α)) (hR : ∀ u, MeasurableSet (R u))
    (q : Fin n → ℝ≥0∞) (hq : ∀ u z, μ {y | (z, y) ∈ R u} ≤ q u) :
    Measure.pi (fun _ : Fin (n + 1) => μ) {y | y 0 ∈ S₀ ∧ ∀ u : Fin n, (y u.castSucc, y u.succ) ∈ R u}
      ≤ μ S₀ * ∏ u, q u :=
  gg_chain_mean_aux μ n S₀ hS R hR q hq

/-- Along a path from `i` to `w`, the first vertex of a set `S` on the path. -/
lemma gg_hit {N : ℕ} {G : SimpleGraph (Fin N)} (S : Set (Fin N)) {a v : Fin N} (p : G.Walk a v) :
    p.IsPath → (∃ x ∈ p.support, x ∈ S) →
      ∃ w ∈ S, ∃ q : G.Walk a w, q.IsPath ∧ (∀ x ∈ q.support, x ∈ p.support) ∧
        ∀ x ∈ q.support, x ∈ S → x = w := by
  induction p with
  | nil =>
    intro _ hx
    obtain ⟨x, hx1, hxS⟩ := hx
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx1
    rw [hx1] at hxS
    refine ⟨_, hxS, .nil, SimpleGraph.Walk.IsPath.nil, fun y hy => hy, fun y hy _ => ?_⟩
    simpa using hy
  | @cons a b c h p ih =>
    intro hp hx
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    by_cases ha : a ∈ S
    · refine ⟨a, ha, .nil, SimpleGraph.Walk.IsPath.nil, ?_, ?_⟩
      · intro y hy
        rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hy
        rw [hy]
        exact SimpleGraph.Walk.start_mem_support _
      · intro y hy _
        rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hy
        exact hy
    · obtain ⟨x, hx1, hxS⟩ := hx
      have hx2 : x ∈ p.support := by
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx1
        rcases hx1 with h1 | h1
        · exact absurd (h1 ▸ hxS) ha
        · exact h1
      obtain ⟨w, hw, q, hq, hsub, huniq⟩ := ih hp.1 ⟨x, hx2, hxS⟩
      refine ⟨w, hw, .cons h q, ?_, ?_, ?_⟩
      · rw [SimpleGraph.Walk.cons_isPath_iff]
        exact ⟨hq, fun hmem => hp.2 (hsub a hmem)⟩
      · intro y hy
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hy ⊢
        rcases hy with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (hsub y h1)
      · intro y hy hyS
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hy
        rcases hy with h1 | h1
        · exact absurd (h1 ▸ hyS) ha
        · exact huniq y h1 hyS

/-- A path `q` from `i` to `w`, followed by an edge `w — e` with `e` off the path: a sequence. -/
lemma gg_seq_of_path {N : ℕ} {G : SimpleGraph (Fin N)} (D : Fin N → Fin N → Prop) {i w e : Fin N}
    (q : G.Walk i w) (hq : q.IsPath) (he : e ∉ q.support) (hadj : G.Adj w e) (hD : D w e) :
    ∃ n : ℕ, ∃ x : Fin (n + 2) → Fin N, Function.Injective x ∧ x 0 = i ∧
      (∀ u : Fin n, G.Adj (x u.castSucc.castSucc) (x u.succ.castSucc)) ∧
      D (x (Fin.last n).castSucc) (x (Fin.last (n + 1))) ∧ ∀ a, G.Reachable i (x a) := by
  refine ⟨q.length, fun t => if (t : ℕ) ≤ q.length then q.getVert t else e, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t hst
    by_cases hs : (s : ℕ) ≤ q.length <;> by_cases ht : (t : ℕ) ≤ q.length
    · simp only [if_pos hs, if_pos ht] at hst
      exact Fin.ext (hq.getVert_injOn (Set.mem_Iic.2 hs) (Set.mem_Iic.2 ht) hst)
    · simp only [if_pos hs, if_neg ht] at hst
      exact absurd (hst ▸ q.getVert_mem_support (s : ℕ)) he
    · simp only [if_neg hs, if_pos ht] at hst
      exact absurd (hst ▸ q.getVert_mem_support (t : ℕ)) he
    · have := s.isLt
      have := t.isLt
      exact Fin.ext (by omega)
  · simp [SimpleGraph.Walk.getVert_zero]
  · intro u
    have hu := u.isLt
    have h1 : ((u.castSucc.castSucc : Fin (q.length + 2)) : ℕ) = u := by simp
    have h2 : ((u.succ.castSucc : Fin (q.length + 2)) : ℕ) = u + 1 := by simp
    simp only [h1, h2, if_pos (show (u : ℕ) ≤ q.length by omega),
      if_pos (show (u : ℕ) + 1 ≤ q.length by omega)]
    exact q.adj_getVert_succ hu
  · have h1 : ((Fin.last q.length).castSucc : ℕ) = q.length := by simp
    have h2 : ((Fin.last (q.length + 1) : Fin (q.length + 2)) : ℕ) = q.length + 1 := by simp
    simp [h1, h2, hD, SimpleGraph.Walk.getVert_length]
  · intro a
    by_cases ha : (a : ℕ) ≤ q.length
    · simp only [if_pos ha]
      exact ⟨q.takeUntil _ (q.getVert_mem_support _)⟩
    · simp only [if_neg ha]
      exact SimpleGraph.Reachable.trans (⟨q⟩ : G.Reachable i w) hadj.reachable

theorem gg_path {N : ℕ} (G : SimpleGraph (Fin N)) (D : Fin N → Fin N → Prop)
    (hDs : ∀ j k, D j k → D k j) (hDG : ∀ j k, D j k → G.Adj j k)
    (i j k : Fin N) (hr : G.Reachable i j) (hjk : j ≠ k) (hD : D j k) :
    ∃ n : ℕ, ∃ x : Fin (n + 2) → Fin N, Function.Injective x ∧ x 0 = i ∧
      (∀ u : Fin n, G.Adj (x u.castSucc.castSucc) (x u.succ.castSucc)) ∧
      D (x (Fin.last n).castSucc) (x (Fin.last (n + 1))) ∧ ∀ a, G.Reachable i (x a) := by
  obtain ⟨p⟩ := hr
  obtain ⟨w, hw, q, hq, hsub, huniq⟩ := gg_hit ({j, k} : Set (Fin N)) p.bypass
    (SimpleGraph.Walk.bypass_isPath p) ⟨j, SimpleGraph.Walk.end_mem_support _, by simp⟩
  have hw' : w = j ∨ w = k := by simpa using hw
  rcases hw' with hwj | hwk
  · subst hwj
    have hk : k ∉ q.support := fun hk => hjk (huniq k hk (by simp)).symm
    exact gg_seq_of_path D q hq hk (hDG _ _ hD) hD
  · subst hwk
    have hj : j ∉ q.support := fun hj => hjk (huniq j hj (by simp))
    exact gg_seq_of_path D q hq hj (hDG _ _ (hDs _ _ hD)) (hDs _ _ hD)

/-- A path `q` from `i` to `w` as a sequence (its vertices `q.getVert t`, `t ≤ length`). -/
lemma gg_walk_seq {N : ℕ} {G : SimpleGraph (Fin N)} {i w : Fin N} (q : G.Walk i w) (hq : q.IsPath) :
    ∃ l : ℕ, ∃ x : Fin (l + 1) → Fin N, Function.Injective x ∧ x 0 = i ∧ x (Fin.last l) = w ∧
      (∀ u : Fin l, G.Adj (x u.castSucc) (x u.succ)) ∧ ∀ a, G.Reachable i (x a) := by
  refine ⟨q.length, fun t => q.getVert t, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t hst
    exact Fin.ext (hq.getVert_injOn (Set.mem_Iic.2 (by have := s.isLt; omega))
      (Set.mem_Iic.2 (by have := t.isLt; omega)) hst)
  · simp [SimpleGraph.Walk.getVert_zero]
  · simp [SimpleGraph.Walk.getVert_length]
  · intro u
    exact q.adj_getVert_succ u.isLt
  · intro a
    exact ⟨q.takeUntil _ (q.getVert_mem_support _)⟩

/-- The concatenated chain of an `AddMedium` pair: a path from `i` to `j`, the edge `j — k`, then
a chain from `k` ending with the edge `D p p'`, with all labels distinct. The edge `u` of the chain
is a graph edge for `u < l` and `l < u ≤ l + n`, the connecting edge for `u = l`, and the last edge
`D` for `u = l + n + 1`. -/
theorem gg_pair_seq {N : ℕ} (G : SimpleGraph (Fin N)) (D : Fin N → Fin N → Prop)
    (hDs : ∀ a b, D a b → D b a) (hDG : ∀ a b, D a b → G.Adj a b)
    (i j k p p' : Fin N) (hij : G.Reachable i j) (hk : ¬ G.Reachable i k)
    (hpr : G.Reachable k p) (hD : D p p') (hpp : p ≠ p') :
    ∃ l n : ℕ, ∃ z : Fin (l + n + 2 + 1) → Fin N, Function.Injective z ∧ z ⟨0, by omega⟩ = i ∧
      (∀ a : Fin (l + n + 2 + 1), (a : ℕ) ≤ l → G.Reachable i (z a)) ∧
      (∀ a : Fin (l + n + 2 + 1), l < (a : ℕ) → G.Reachable k (z a)) ∧
      ∀ u : Fin (l + n + 2),
        ((u : ℕ) < l → G.Adj (z u.castSucc) (z u.succ)) ∧
        ((u : ℕ) = l → z u.castSucc = j ∧ z u.succ = k) ∧
        (l < (u : ℕ) → (u : ℕ) ≤ l + n → G.Adj (z u.castSucc) (z u.succ)) ∧
        ((u : ℕ) = l + n + 1 → D (z u.castSucc) (z u.succ)) := by
  obtain ⟨p0⟩ := hij
  obtain ⟨l, x, hxinj, hx0, hxlast, hxadj, hxreach⟩ :=
    gg_walk_seq p0.bypass (SimpleGraph.Walk.bypass_isPath p0)
  obtain ⟨n, y, hyinj, hy0, hyadj, hyD, hyreach⟩ := gg_path G D hDs hDG k p p' hpr hpp hD
  have hdisj : ∀ a b, x a ≠ y b := by
    intro a b heq
    have h2 : G.Reachable k (x a) := by
      rw [heq]
      exact hyreach b
    exact hk ((hxreach a).trans h2.symm)
  refine ⟨l, n, fun t => if h : (t : ℕ) < l + 1 then x ⟨t, h⟩
    else y ⟨(t : ℕ) - (l + 1), by have := t.isLt; omega⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t hst
    by_cases hs : (s : ℕ) < l + 1 <;> by_cases ht : (t : ℕ) < l + 1
    · simp only [dif_pos hs, dif_pos ht] at hst
      have h3 : (⟨(s : ℕ), hs⟩ : Fin (l + 1)) = ⟨(t : ℕ), ht⟩ := hxinj hst
      exact Fin.ext (Fin.mk.inj h3)
    · simp only [dif_pos hs, dif_neg ht] at hst
      exact absurd hst (hdisj _ _)
    · simp only [dif_neg hs, dif_pos ht] at hst
      exact absurd hst.symm (hdisj _ _)
    · simp only [dif_neg hs, dif_neg ht] at hst
      have := hyinj hst
      have := congrArg Fin.val this
      have := s.isLt
      have := t.isLt
      exact Fin.ext (by simp at *; omega)
  · simp only [Fin.mk_zero, dif_pos (show (0 : ℕ) < l + 1 by omega)]
    exact hx0
  · intro a ha
    simp only [dif_pos (show (a : ℕ) < l + 1 by omega)]
    exact hxreach _
  · intro a ha
    simp only [dif_neg (show ¬ ((a : ℕ) < l + 1) by omega)]
    exact hyreach _
  · intro u
    have hu := u.isLt
    have h1 : ((u.castSucc : Fin (l + n + 2 + 1)) : ℕ) = u := by simp
    have h2 : ((u.succ : Fin (l + n + 2 + 1)) : ℕ) = u + 1 := by simp
    refine ⟨fun hlt => ?_, fun heq => ?_, fun hl1 hl2 => ?_, fun heq => ?_⟩
    · have c1 : (u : ℕ) < l + 1 := by omega
      have c2 : (u : ℕ) + 1 < l + 1 := by omega
      have hadj := hxadj ⟨u, hlt⟩
      simp only [h1, h2, dif_pos c1, dif_pos c2]
      exact hadj
    · have c1 : (u : ℕ) < l + 1 := by omega
      have c2 : ¬ ((u : ℕ) + 1 < l + 1) := by omega
      simp only [h1, h2, dif_pos c1, dif_neg c2]
      constructor
      · rw [← hxlast]
        congr 1
        exact Fin.ext (by simp <;> omega)
      · rw [← hy0]
        congr 1
        exact Fin.ext (by simp <;> omega)
    · have c1 : ¬ ((u : ℕ) < l + 1) := by omega
      have c2 : ¬ ((u : ℕ) + 1 < l + 1) := by omega
      obtain ⟨a, ha⟩ : ∃ a, (u : ℕ) = l + 1 + a := ⟨(u : ℕ) - (l + 1), by omega⟩
      have ha' : a < n := by omega
      have hadj := hyadj ⟨a, ha'⟩
      simp only [h1, h2, dif_neg c1, dif_neg c2]
      convert hadj using 2 <;> first | (ext; simp <;> omega) | (congr 1; ext; simp <;> omega)
    · have c1 : ¬ ((u : ℕ) < l + 1) := by omega
      have c2 : ¬ ((u : ℕ) + 1 < l + 1) := by omega
      simp only [h1, h2, dif_neg c1, dif_neg c2]
      convert hyD using 2 <;> first | (ext; simp <;> omega) | (congr 1; ext; simp <;> omega)

/-- The relation of the edge `t` of an `AddMedium` chain: `Rg` on the graph edges, `Rc` for the
connecting edge `t = l`, and `Rd` for the last edge `t = l + n + 1`. -/
def gg_pairRel {α : Type*} (Rg Rc Rd : Set (α × α)) (l n t : ℕ) : Set (α × α) :=
  if t < l then Rg else if t = l then Rc else if t ≤ l + n then Rg else Rd

/-- The cost of the edge `t` of an `AddMedium` chain. -/
def gg_pairCost (ql qc qd : ℝ≥0∞) (l n t : ℕ) : ℝ≥0∞ :=
  if t < l then ql else if t = l then qc else if t ≤ l + n then ql else qd

lemma gg_pair_prod (ql qc qd : ℝ≥0∞) (l n : ℕ) :
    ∏ u : Fin (l + n + 2), gg_pairCost ql qc qd l n u = ql ^ l * (ql ^ n * qc * qd) := by
  rw [Fin.prod_univ_eq_prod_range (fun t : ℕ => gg_pairCost ql qc qd l n t), Nat.add_assoc,
    Finset.prod_range_add]
  have hA : ∀ x ∈ Finset.range l, gg_pairCost ql qc qd l n x = ql := fun x hx => by
    have := Finset.mem_range.1 hx
    unfold gg_pairCost
    rw [if_pos this]
  have hB : ∀ x ∈ Finset.range n, gg_pairCost ql qc qd l n (l + (x + 1)) = ql := fun x hx => by
    have := Finset.mem_range.1 hx
    unfold gg_pairCost
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have hC : gg_pairCost ql qc qd l n (l + 0) = qc := by
    unfold gg_pairCost
    rw [if_neg (by omega), if_pos (by omega)]
  have hD : gg_pairCost ql qc qd l n (l + (n + 1)) = qd := by
    unfold gg_pairCost
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rw [Finset.prod_congr rfl hA, Finset.prod_range_succ, Finset.prod_range_succ',
    Finset.prod_congr rfl hB, hC, hD]
  simp only [Finset.prod_const, Finset.card_range]

/-- **The chain of an `AddMedium` pair**: the probability of a chain with the relations `Rg`, `Rc`,
`Rd` at the edges of the types of `gg_pair_seq` is at most `μ S₀` times the product of the costs. -/
theorem gg_pair_mean {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (l n : ℕ) (S₀ : Set α) (hS : MeasurableSet S₀) (Rg Rc Rd : Set (α × α))
    (hRg : MeasurableSet Rg) (hRc : MeasurableSet Rc) (hRd : MeasurableSet Rd)
    (ql qc qd : ℝ≥0∞) (hg : ∀ z, μ {y | (z, y) ∈ Rg} ≤ ql) (hc : ∀ z, μ {y | (z, y) ∈ Rc} ≤ qc)
    (hd : ∀ z, μ {y | (z, y) ∈ Rd} ≤ qd) :
    Measure.pi (fun _ : Fin (l + n + 2 + 1) => μ)
        {y | y 0 ∈ S₀ ∧ ∀ u : Fin (l + n + 2), (y u.castSucc, y u.succ) ∈ gg_pairRel Rg Rc Rd l n u}
      ≤ μ S₀ * ∏ u : Fin (l + n + 2), gg_pairCost ql qc qd l n u := by
  have hR : ∀ u : Fin (l + n + 2), MeasurableSet (gg_pairRel Rg Rc Rd l n u) := fun u => by
    unfold gg_pairRel
    split_ifs <;> assumption
  have hq : ∀ (u : Fin (l + n + 2)) (z : α),
      μ {y | (z, y) ∈ gg_pairRel Rg Rc Rd l n u} ≤ gg_pairCost ql qc qd l n u := by
    intro u z
    unfold gg_pairRel gg_pairCost
    split_ifs <;> first | exact hg z | exact hc z | exact hd z
  exact gg_chain_mean μ (l + n + 2) S₀ hS (fun u => gg_pairRel Rg Rc Rd l n u) hR
    (fun u => gg_pairCost ql qc qd l n u) hq

end ChaosF.Proofs
