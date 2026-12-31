module

public import RieszChaos.ProofsB.SignCore.SgwBasic

/-! # SGW G1. Small-root bound for connected edge sets. -/

@[expose] public section
namespace RieszChaos.ProofsB

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Fibre bound: a sum over a cover. -/
theorem sgw1_cover {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] (φ : X → Y)
    (f : Y → ℝ) (g : X → ℝ) (hg : ∀ x, 0 ≤ g x)
    (hcov : ∀ y, f y ≤ ∑ x ∈ Finset.univ.filter (fun x => φ x = y), g x) :
    ∑ y, f y ≤ ∑ x, g x := by
  calc ∑ y, f y ≤ ∑ y, ∑ x ∈ Finset.univ.filter (fun x => φ x = y), g x :=
        Finset.sum_le_sum fun y _ => hcov y
    _ = ∑ x, g x := Finset.sum_fiberwise Finset.univ φ g

theorem sgw1_walk {W : SimpleGraph V} {T : Set V}
    (hT : ∀ x y, W.Adj x y → x ∈ T → y ∈ T) {x y : V} (p : W.Walk x y) (hx : x ∈ T) : y ∈ T :=
  sgw_walk_closed W T hT p hx

/-- Closure: a connected set `G` containing a `G' ⊆ G` with no edge leaving `verts G'` equals `G'`. -/
theorem sgw1_closure {G G' : Finset (Sym2 V)} (hG : SgwConn G) (hsub : G' ⊆ G) {a : V}
    (ha : a ∈ sgwVerts G') (hno : ∀ f ∈ G, f ∉ G' → ∀ z ∈ sgwVerts G', z ∉ f) : G ⊆ G' := by
  have hcl : ∀ x y : V, (SimpleGraph.fromEdgeSet (G : Set (Sym2 V))).Adj x y →
      x ∈ (sgwVerts G' : Set V) → y ∈ (sgwVerts G' : Set V) := by
    intro x y hxy hx
    obtain ⟨hmem, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hxy
    have hmem' : s(x, y) ∈ G := Finset.mem_coe.1 hmem
    simp only [Finset.mem_coe] at hx ⊢
    by_contra hy
    have hnot : s(x, y) ∉ G' := fun h => hy (sgw_mem_verts.2 ⟨s(x, y), h, Sym2.mem_mk_right x y⟩)
    exact hno _ hmem' hnot x hx (Sym2.mem_mk_left x y)
  intro e
  refine Sym2.inductionOn e (fun u v => fun he => ?_)
  by_contra hf
  have hu : u ∈ sgwVerts G := sgw_mem_verts.2 ⟨s(u, v), he, Sym2.mem_mk_left u v⟩
  have ha' : a ∈ sgwVerts G := sgwVerts_mono hsub ha
  have hj : (SimpleGraph.fromEdgeSet (G : Set (Sym2 V))).Reachable a u := hG.2 a ha' u hu
  obtain ⟨p⟩ := hj
  have hwu : u ∈ (sgwVerts G' : Set V) := sgw1_walk hcl p ha
  exact hno _ he hf u hwu (Sym2.mem_mk_left u v)

theorem sgw1_singleton {e : Sym2 V} (hnd : ¬ e.IsDiag) : SgwConn ({e} : Finset (Sym2 V)) := by
  revert hnd
  refine Sym2.inductionOn e (fun x y => fun hnd => ?_)
  have hxy : x ≠ y := fun h => hnd (Sym2.mk_isDiag_iff.2 h)
  refine sgw_conn_of_root (c := x) ?_ ?_
  · intro f hf
    rw [Finset.mem_singleton.1 hf]
    exact hnd
  · intro z hz
    obtain ⟨f, hf, hzf⟩ := sgw_mem_verts.1 hz
    rw [Finset.mem_singleton.1 hf] at hzf
    rcases Sym2.mem_iff.1 hzf with h | h
    · rw [h]; exact SimpleGraph.Reachable.refl _
    · rw [h]; exact sgwJoin_edge (Finset.mem_singleton_self _)

theorem sgw1_insert_touch {G : Finset (Sym2 V)} (hG : SgwConn G) {e : Sym2 V} (hnd : ¬ e.IsDiag)
    (hnot : e ∉ G) {z : V} (hz : z ∈ sgwVerts G) (hze : z ∈ e) : SgwConn (insert e G) := by
  revert hnd hnot hze
  refine Sym2.inductionOn e (fun x y => fun hnd hnot hze => ?_)
  have hxy : x ≠ y := fun h => hnd (Sym2.mk_isDiag_iff.2 h)
  rcases Sym2.mem_iff.1 hze with h | h
  · have hq : x ∈ sgwVerts G := h ▸ hz
    have := sgw_conn_insert hG hxy.symm hq
    rw [Sym2.eq_swap]
    exact this
  · have hq : y ∈ sgwVerts G := h ▸ hz
    exact sgw_conn_insert hG hxy hq

theorem sgw1_grow {G : Finset (Sym2 V)} (hG : SgwConn G) {a : V} (ha : a ∈ sgwVerts G) :
    ∀ k, 1 ≤ k → k ≤ G.card → ∃ G' ⊆ G, G'.card = k ∧ SgwConn G' ∧ a ∈ sgwVerts G' := by
  intro k
  induction k with
  | zero => intro h; exact absurd h (by norm_num)
  | succ k ih =>
    intro _ hkG
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · obtain ⟨e, he, hae⟩ := sgw_mem_verts.1 ha
      refine ⟨{e}, Finset.singleton_subset_iff.2 he, by simp, sgw1_singleton (hG.1 e he), ?_⟩
      exact sgw_mem_verts.2 ⟨e, Finset.mem_singleton_self e, hae⟩
    · obtain ⟨G', hsub, hcard, hconn, haG'⟩ := ih (by omega) (by omega)
      have hex : ∃ f ∈ G, f ∉ G' ∧ ∃ z ∈ sgwVerts G', z ∈ f := by
        by_contra hcon
        have hsub2 : G ⊆ G' := sgw1_closure hG hsub haG'
          (fun f hf hnot z hz hzf => hcon ⟨f, hf, hnot, z, hz, hzf⟩)
        have := Finset.card_le_card hsub2
        omega
      obtain ⟨f, hfG, hfG', z, hz, hzf⟩ := hex
      refine ⟨insert f G', Finset.insert_subset_iff.2 ⟨hfG, hsub⟩, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_eq_ite, if_neg hfG', hcard]
      · exact sgw1_insert_touch hconn (hG.1 f hfG) hfG' hz hzf
      · exact sgwVerts_mono (Finset.subset_insert _ _) haG'

open scoped Classical in
noncomputable def sgwW (ω : Sym2 V → ℝ) (a : V) (k : ℕ) (G : Finset (Sym2 V)) : ℝ :=
  if G.card = k ∧ SgwConn G ∧ a ∈ sgwVerts G then ∏ e ∈ G, ω e else 0

open scoped Classical in
noncomputable def sgwS (ω : Sym2 V → ℝ) (a : V) (k : ℕ) : ℝ :=
  ∑ G : Finset (Sym2 V), sgwW ω a k G

open scoped Classical in
noncomputable def sgwTerm (ω : Sym2 V → ℝ) (a : V) (k : ℕ) (x : Finset (Sym2 V) × Sym2 V) : ℝ :=
  if x.1.card = k ∧ SgwConn x.1 ∧ a ∈ sgwVerts x.1 ∧ x.2 ∉ x.1 ∧ ¬ x.2.IsDiag ∧
      ∃ z ∈ sgwVerts x.1, z ∈ x.2 then ω x.2 * ∏ e ∈ x.1, ω e else 0

open scoped Classical in
noncomputable def sgwTouch (ω : Sym2 V → ℝ) (T : Finset V) (e : Sym2 V) : ℝ :=
  if ¬ e.IsDiag ∧ ∃ z ∈ T, z ∈ e then ω e else 0

theorem sgwTerm_nonneg {ω : Sym2 V → ℝ} (h0 : ∀ e, 0 ≤ ω e) (a : V) (k : ℕ)
    (x : Finset (Sym2 V) × Sym2 V) : 0 ≤ sgwTerm ω a k x := by
  unfold sgwTerm
  split_ifs
  exacts [mul_nonneg (h0 _) (Finset.prod_nonneg fun e _ => h0 e), le_refl 0]

theorem sgwTouch_nonneg {ω : Sym2 V → ℝ} (h0 : ∀ e, 0 ≤ ω e) (T : Finset V) (e : Sym2 V) :
    0 ≤ sgwTouch ω T e := by
  unfold sgwTouch
  split_ifs
  exacts [h0 e, le_refl 0]

/-- Summing the edge weights touching a set `T` of vertices: at most `|T| ρ`. -/
theorem sgw1_touch {ω : Sym2 V → ℝ} {ρ : ℝ} (hE : SgwEdge ω ρ) (T : Finset V) :
    ∑ e : Sym2 V, sgwTouch ω T e ≤ (T.card : ℝ) * ρ := by
  classical
  have h0 := hE.nonneg
  have hcov := sgw1_cover (fun x : V × V => s(x.1, x.2)) (fun e => sgwTouch ω T e)
    (fun x => if x.1 ∈ T ∧ x.2 ≠ x.1 then ω s(x.1, x.2) else 0)
    (fun x => by split_ifs <;> [exact h0 _; exact le_refl 0])
    (by
      intro e
      unfold sgwTouch
      split_ifs with hc
      · obtain ⟨hnd, z, hz, hze⟩ := hc
        revert hnd hze
        refine Sym2.inductionOn e (fun x y => fun hnd hze => ?_)
        have hxy : x ≠ y := fun h => hnd (Sym2.mk_isDiag_iff.2 h)
        rcases Sym2.mem_iff.1 hze with h | h
        · rw [h] at hz
          have hmem : (x, y) ∈ Finset.univ.filter (fun p : V × V => s(p.1, p.2) = s(x, y)) :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
          have hg : (if (x, y).1 ∈ T ∧ (x, y).2 ≠ (x, y).1 then ω s((x, y).1, (x, y).2) else 0)
              = ω s(x, y) := if_pos ⟨hz, hxy.symm⟩
          exact le_trans (le_of_eq hg.symm) (Finset.single_le_sum (f := fun x : V × V =>
            (if x.1 ∈ T ∧ x.2 ≠ x.1 then ω s(x.1, x.2) else 0))
            (fun x _ => by split_ifs <;> [exact h0 _; exact le_refl 0]) hmem)
        · rw [h] at hz
          have hmem : (y, x) ∈ Finset.univ.filter (fun p : V × V => s(p.1, p.2) = s(x, y)) :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, Sym2.eq_swap⟩
          have hg : (if (y, x).1 ∈ T ∧ (y, x).2 ≠ (y, x).1 then ω s((y, x).1, (y, x).2) else 0)
              = ω s(x, y) := by
            rw [if_pos ⟨hz, hxy⟩, Sym2.eq_swap]
          exact le_trans (le_of_eq hg.symm) (Finset.single_le_sum (f := fun x : V × V =>
            (if x.1 ∈ T ∧ x.2 ≠ x.1 then ω s(x.1, x.2) else 0))
            (fun x _ => by split_ifs <;> [exact h0 _; exact le_refl 0]) hmem)
      · exact Finset.sum_nonneg fun x _ => by split_ifs <;> [exact h0 _; exact le_refl 0])
  calc ∑ e, sgwTouch ω T e ≤ ∑ x : V × V, (if x.1 ∈ T ∧ x.2 ≠ x.1 then ω s(x.1, x.2) else 0) := hcov
    _ = ∑ z, ∑ q, (if z ∈ T ∧ q ≠ z then ω s(z, q) else 0) := Fintype.sum_prod_type _
    _ ≤ ∑ z : V, (if z ∈ T then ρ else 0) := Finset.sum_le_sum fun z _ => by
        by_cases hzT : z ∈ T
        · simp only [hzT, true_and, ite_true]
          rw [← Finset.sum_filter, Finset.filter_ne']
          exact hE.row z
        · simp [hzT]
    _ = (T.card : ℝ) * ρ := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

theorem sgwTerm_le_touch {ω : Sym2 V → ℝ} (h0 : ∀ e, 0 ≤ ω e) (a : V) (k : ℕ) (G' : Finset (Sym2 V))
    (e : Sym2 V) : sgwTerm ω a k (G', e) ≤ (∏ x ∈ G', ω x) * sgwTouch ω (sgwVerts G') e := by
  unfold sgwTerm sgwTouch
  dsimp only
  split_ifs with h1 h2
  · exact le_of_eq (mul_comm _ _)
  · exact (h2 ⟨h1.2.2.2.2.1, h1.2.2.2.2.2⟩).elim
  · exact mul_nonneg (Finset.prod_nonneg fun x _ => h0 x) (h0 e)
  · simp

theorem sgw1_step {ω : Sym2 V → ℝ} {ρ : ℝ} (hE : SgwEdge ω ρ) (hρ0 : 0 ≤ ρ) (a : V) (k : ℕ)
    (hk : 1 ≤ k) : sgwS ω a (k + 1) ≤ 2 * k * ρ * sgwS ω a k := by
  classical
  have h0 := hE.nonneg
  have hcov : ∑ G, sgwW ω a (k + 1) G ≤ ∑ x : Finset (Sym2 V) × Sym2 V, sgwTerm ω a k x := by
    refine sgw1_cover (fun x => insert x.2 x.1) (fun G => sgwW ω a (k + 1) G)
      (sgwTerm ω a k) (sgwTerm_nonneg h0 a k) ?_
    intro H
    by_cases hP : H.card = k + 1 ∧ SgwConn H ∧ a ∈ sgwVerts H
    · have hcH := hP.1
      obtain ⟨G', hsub, hcard', hconn', haG'⟩ := sgw1_grow hP.2.1 hP.2.2 k hk (by omega)
      have hex : ∃ f ∈ H, f ∉ G' ∧ ∃ z ∈ sgwVerts G', z ∈ f := by
        by_contra hcon
        have hsub2 : H ⊆ G' := sgw1_closure hP.2.1 hsub haG'
          (fun f hf hnot z hz hzf => hcon ⟨f, hf, hnot, z, hz, hzf⟩)
        have := Finset.card_le_card hsub2
        omega
      obtain ⟨e0, he0H, he0G', z, hz, hzf⟩ := hex
      have hins : insert e0 G' = H := by
        apply Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.2 ⟨he0H, hsub⟩)
        rw [Finset.card_insert_eq_ite, if_neg he0G', hcard']
        omega
      have hval : sgwW ω a (k + 1) H = ω e0 * ∏ e ∈ G', ω e := by
        unfold sgwW
        rw [if_pos hP, ← hins, Finset.prod_insert he0G']
      have hg : sgwTerm ω a k (G', e0) = ω e0 * ∏ e ∈ G', ω e := by
        unfold sgwTerm
        rw [if_pos ⟨hcard', hconn', haG', he0G', hP.2.1.1 e0 he0H, ⟨z, hz, hzf⟩⟩]
      have hmem : (G', e0) ∈ Finset.univ.filter
          (fun x : Finset (Sym2 V) × Sym2 V => insert x.2 x.1 = H) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hins⟩
      rw [hval]
      exact le_trans (le_of_eq hg.symm) (Finset.single_le_sum
        (f := sgwTerm ω a k) (fun x _ => sgwTerm_nonneg h0 a k x) hmem)
    · have hW0 : sgwW ω a (k + 1) H = 0 := by unfold sgwW; rw [if_neg hP]
      rw [hW0]
      exact Finset.sum_nonneg fun x _ => sgwTerm_nonneg h0 a k x
  have hinner : ∀ G' : Finset (Sym2 V),
      ∑ e : Sym2 V, sgwTerm ω a k (G', e) ≤ sgwW ω a k G' * (2 * k * ρ) := by
    intro G'
    by_cases hP : G'.card = k ∧ SgwConn G' ∧ a ∈ sgwVerts G'
    · have hW : sgwW ω a k G' = ∏ e ∈ G', ω e := by unfold sgwW; rw [if_pos hP]
      have hprod : 0 ≤ ∏ e ∈ G', ω e := Finset.prod_nonneg fun e _ => h0 e
      have hc : ((sgwVerts G').card : ℝ) ≤ 2 * k := by
        have := sgw_card_verts G'
        rw [hP.1] at this
        exact_mod_cast this
      have hb : (∑ e : Sym2 V, sgwTouch ω (sgwVerts G') e) ≤ 2 * k * ρ :=
        (sgw1_touch hE _).trans (mul_le_mul_of_nonneg_right hc hρ0)
      rw [hW]
      calc ∑ e, sgwTerm ω a k (G', e)
          ≤ ∑ e : Sym2 V, (∏ x ∈ G', ω x) * sgwTouch ω (sgwVerts G') e :=
            Finset.sum_le_sum fun e _ => sgwTerm_le_touch h0 a k G' e
        _ = (∏ x ∈ G', ω x) * ∑ e : Sym2 V, sgwTouch ω (sgwVerts G') e := by rw [Finset.mul_sum]
        _ ≤ (∏ x ∈ G', ω x) * (2 * k * ρ) := mul_le_mul_of_nonneg_left hb hprod
    · have hW : sgwW ω a k G' = 0 := by unfold sgwW; rw [if_neg hP]
      rw [hW, zero_mul]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro e _
      unfold sgwTerm
      split_ifs with h
      · exact (hP ⟨h.1, h.2.1, h.2.2.1⟩).elim
      · rfl
  calc sgwS ω a (k + 1) = ∑ G, sgwW ω a (k + 1) G := rfl
    _ ≤ ∑ x, sgwTerm ω a k x := hcov
    _ = ∑ G', ∑ e, sgwTerm ω a k (G', e) := Fintype.sum_prod_type _
    _ ≤ ∑ G', sgwW ω a k G' * (2 * k * ρ) := Finset.sum_le_sum fun G' _ => hinner G'
    _ = sgwS ω a k * (2 * k * ρ) := by unfold sgwS; rw [Finset.sum_mul]
    _ = 2 * k * ρ * sgwS ω a k := mul_comm _ _

theorem sgw1_base {ω : Sym2 V → ℝ} {ρ : ℝ} (hE : SgwEdge ω ρ) (a : V) : sgwS ω a 1 ≤ ρ := by
  classical
  have h0 := hE.nonneg
  have hcov : ∑ G, sgwW ω a 1 G ≤ ∑ e : Sym2 V, sgwTouch ω {a} e := by
    refine sgw1_cover (fun e => ({e} : Finset (Sym2 V))) (fun G => sgwW ω a 1 G)
      (sgwTouch ω {a}) (sgwTouch_nonneg h0 {a}) ?_
    intro G
    by_cases hP : G.card = 1 ∧ SgwConn G ∧ a ∈ sgwVerts G
    · obtain ⟨e, rfl⟩ := Finset.card_eq_one.1 hP.1
      have he : e ∈ ({e} : Finset (Sym2 V)) := Finset.mem_singleton_self e
      have hnd : ¬ e.IsDiag := hP.2.1.1 e he
      have hae : a ∈ e := by
        obtain ⟨f, hf, haf⟩ := sgw_mem_verts.1 hP.2.2
        rw [Finset.mem_singleton.1 hf] at haf
        exact haf
      have hW : sgwW ω a 1 {e} = ω e := by
        unfold sgwW; rw [if_pos hP, Finset.prod_singleton]
      have hT : sgwTouch ω {a} e = ω e := by
        unfold sgwTouch; rw [if_pos ⟨hnd, a, Finset.mem_singleton_self a, hae⟩]
      rw [hW]
      exact le_trans (le_of_eq hT.symm) (Finset.single_le_sum (f := sgwTouch ω {a})
        (fun x _ => sgwTouch_nonneg h0 {a} x) (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩))
    · have hW0 : sgwW ω a 1 G = 0 := by unfold sgwW; rw [if_neg hP]
      rw [hW0]
      exact Finset.sum_nonneg fun x _ => sgwTouch_nonneg h0 {a} x
  calc sgwS ω a 1 = ∑ G, sgwW ω a 1 G := rfl
    _ ≤ ∑ e : Sym2 V, sgwTouch ω {a} e := hcov
    _ ≤ (({a} : Finset V).card : ℝ) * ρ := sgw1_touch hE {a}
    _ = ρ := by simp

theorem sgw1_bound {ω : Sym2 V → ℝ} {ρ : ℝ} (hE : SgwEdge ω ρ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (a : V) (j : ℕ) : sgwS ω a (j + 1) ≤ 2 ^ j * (j.factorial : ℝ) * ρ := by
  induction j with
  | zero => simpa using sgw1_base hE a
  | succ j ih =>
    have hs := sgw1_step hE hρ0 a (j + 1) (by omega)
    push_cast at hs
    have hfac : ((j + 1).factorial : ℝ) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    calc sgwS ω a (j + 1 + 1) ≤ 2 * ((j : ℝ) + 1) * ρ * sgwS ω a (j + 1) := hs
      _ ≤ 2 * ((j : ℝ) + 1) * ρ * (2 ^ j * (j.factorial : ℝ) * ρ) :=
          mul_le_mul_of_nonneg_left ih (mul_nonneg (by positivity) hρ0)
      _ = 2 ^ (j + 1) * ((j + 1).factorial : ℝ) * ρ * ρ := by rw [hfac]; ring
      _ ≤ 2 ^ (j + 1) * ((j + 1).factorial : ℝ) * ρ :=
          mul_le_of_le_one_right (mul_nonneg (by positivity) hρ0) hρ1

open scoped Classical in
/-- G1. Small-root bound for connected edge sets. -/
theorem sgw_small (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
    {ω : Sym2 V → ℝ} {ρ : ℝ}, SgwEdge ω ρ → ρ ≤ 1 → ∀ A : Finset V, 2 ≤ A.card →
      sgwAn ω m A ≤ C * ρ := by
  refine ⟨∑ j ∈ Finset.range m, (2 : ℝ) ^ j * (j.factorial : ℝ),
    Finset.sum_nonneg fun j _ => by positivity, fun {V} _ _ {ω} {ρ} hE hρ1 A hA => ?_⟩
  obtain ⟨a, ha⟩ : A.Nonempty := Finset.card_pos.1 (by omega)
  have hρ0 : 0 ≤ ρ := le_trans (Finset.sum_nonneg fun q _ => hE.nonneg _) (hE.row a)
  have hper : ∀ G : Finset (Sym2 V), (if G.card ≤ m ∧ SgwConn G ∧ A ⊆ sgwVerts G then
      ∏ e ∈ G, ω e else 0) ≤ ∑ j ∈ Finset.range m, sgwW ω a (j + 1) G := by
    intro G
    by_cases hP : G.card ≤ m ∧ SgwConn G ∧ A ⊆ sgwVerts G
    · obtain ⟨e, he, -⟩ := sgw_mem_verts.1 (hP.2.2 ha)
      have hpos : 0 < G.card := Finset.card_pos.2 ⟨e, he⟩
      have hm := hP.1
      have hW : sgwW ω a (G.card - 1 + 1) G = ∏ e ∈ G, ω e := by
        unfold sgwW; rw [if_pos ⟨by omega, hP.2.1, hP.2.2 ha⟩]
      rw [if_pos hP, Finset.sum_eq_single (G.card - 1)]
      · exact le_of_eq hW.symm
      · intro j _ hne
        unfold sgwW
        rw [if_neg]
        intro h
        exact hne (by have := h.1; omega)
      · intro h
        exact absurd (Finset.mem_range.2 (by omega)) h
    · rw [if_neg hP]
      exact Finset.sum_nonneg fun j _ => by
        unfold sgwW
        split_ifs
        exacts [Finset.prod_nonneg fun e _ => hE.nonneg e, le_refl 0]
  have hfinal : ∑ G : Finset (Sym2 V), ∑ j ∈ Finset.range m, sgwW ω a (j + 1) G
      = ∑ j ∈ Finset.range m, sgwS ω a (j + 1) := by
    unfold sgwS
    exact Finset.sum_comm
  rw [sgwAn_big hA]
  refine le_trans (Finset.sum_le_sum fun G _ => hper G) ?_
  rw [hfinal, Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => sgw1_bound hE hρ0 hρ1 a j

end RieszChaos.ProofsB
