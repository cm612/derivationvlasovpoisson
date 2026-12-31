module

public import RieszChaos.ProofsB.SignCore.SgwBasic

/-! # SGW G4. Summation over a neighbour. -/

@[expose] public section
namespace RieszChaos.ProofsB

/-- The summand of `sgwAn` for a set of at least two points. -/
noncomputable def sgwG {V : Type} [Fintype V] [DecidableEq V] (ω : Sym2 V → ℝ) (m : ℕ)
    (A : Finset V) (G : Finset (Sym2 V)) : ℝ :=
  open scoped Classical in
  if G.card ≤ m ∧ SgwConn G ∧ A ⊆ sgwVerts G then ∏ e ∈ G, ω e else 0

theorem sgwAn_eq_sum {V : Type} [Fintype V] [DecidableEq V] {ω : Sym2 V → ℝ} {m : ℕ}
    {A : Finset V} (h : 2 ≤ A.card) : sgwAn ω m A = ∑ G : Finset (Sym2 V), sgwG ω m A G :=
  sgwAn_big h

theorem sgwG_nonneg {V : Type} [Fintype V] [DecidableEq V] {ω : Sym2 V → ℝ}
    (h0 : ∀ e, 0 ≤ ω e) (m : ℕ) (A : Finset V) (G : Finset (Sym2 V)) : 0 ≤ sgwG ω m A G := by
  unfold sgwG
  split_ifs
  · exact Finset.prod_nonneg fun e _ => h0 e
  · exact le_refl _

theorem sgw_insert_prod_le {V : Type} [Fintype V] [DecidableEq V] {ω : Sym2 V → ℝ}
    (h0 : ∀ e, 0 ≤ ω e) (h1 : ∀ e, ω e ≤ 1) (e : Sym2 V) (G : Finset (Sym2 V)) :
    ω e * (∏ f ∈ G, ω f) ≤ ∏ f ∈ insert e G, ω f := by
  by_cases h : e ∈ G
  · rw [Finset.insert_eq_of_mem h]
    exact mul_le_of_le_one_left (Finset.prod_nonneg fun f _ => h0 f) (h1 e)
  · rw [Finset.prod_insert h]

/-- G4. Summation over a neighbour. -/
theorem sgw_step (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
    {ω : Sym2 V → ℝ} {ρ : ℝ}, SgwEdge ω ρ → ρ ≤ 1 → (∀ A, sgwAn ω m A ≤ 1) →
      ∀ (p : V) (A : Finset V), ∑ q ∈ Finset.univ.erase p, ω s(p, q) * sgwAn ω m (insert q A)
        ≤ C * sgwAn ω (m + 1) (insert p A) := by
  classical
  refine ⟨(((m + 1) * 2 ^ (m + 1) + 2 : ℕ) : ℝ), by positivity,
    fun {V} _ _ {ω} {ρ} hE hρ hle p A => ?_⟩
  have h0 : ∀ e, 0 ≤ ω e := hE.nonneg
  have h1 : ∀ e, ω e ≤ 1 := hE.le_one
  have hC1 : (1 : ℝ) ≤ (((m + 1) * 2 ^ (m + 1) + 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ (m + 1) * 2 ^ (m + 1) + 2)
  by_cases hI : (insert p A).card ≤ 1
  · rw [sgwAn_small hI, mul_one]
    have hrow : ∑ q ∈ Finset.univ.erase p, ω s(p, q) * sgwAn ω m (insert q A) ≤
        ∑ q ∈ Finset.univ.erase p, ω s(p, q) :=
      Finset.sum_le_sum fun q _ => by
        have := mul_le_mul_of_nonneg_left (hle (insert q A)) (h0 s(p, q))
        simpa only [mul_one] using this
    linarith [hE.row p]
  have hII : 2 ≤ (insert p A).card := by omega
  have hAne : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hII
  -- the summand for a genuine or degenerate neighbour
  have hX : ∀ q ∈ Finset.univ.erase p, ω s(p, q) * sgwAn ω m (insert q A) ≤
      (∑ G' : Finset (Sym2 V), ω s(p, q) *
        (if G'.card ≤ m ∧ SgwConn G' ∧ insert q A ⊆ sgwVerts G' then ∏ e ∈ G', ω e else 0)) +
      (if (insert q A).card ≤ 1 then ω s(p, q) else 0) := by
    intro q _
    by_cases hd : (insert q A).card ≤ 1
    · rw [if_pos hd, sgwAn_small hd, mul_one]
      have : 0 ≤ ∑ G' : Finset (Sym2 V), ω s(p, q) *
          (if G'.card ≤ m ∧ SgwConn G' ∧ insert q A ⊆ sgwVerts G' then ∏ e ∈ G', ω e else 0) :=
        Finset.sum_nonneg fun G' _ => mul_nonneg (h0 _) (by
          split_ifs
          · exact Finset.prod_nonneg fun e _ => h0 e
          · exact le_refl _)
      linarith
    · rw [if_neg hd, sgwAn_big (by omega : 2 ≤ (insert q A).card), Finset.mul_sum, add_zero]
  -- the fibre bound for the genuine part
  have hterm : ∀ q ∈ Finset.univ.erase p, ∀ G' : Finset (Sym2 V),
      ω s(p, q) * (if G'.card ≤ m ∧ SgwConn G' ∧ insert q A ⊆ sgwVerts G' then ∏ e ∈ G', ω e
        else 0) ≤ sgwG ω (m + 1) (insert p A) (insert s(p, q) G') := by
    intro q hq G'
    have hqp : p ≠ q := (Finset.ne_of_mem_erase hq).symm
    by_cases hc : G'.card ≤ m ∧ SgwConn G' ∧ insert q A ⊆ sgwVerts G'
    · have hqv : q ∈ sgwVerts G' := hc.2.2 (Finset.mem_insert_self q A)
      have hconn := sgw_conn_insert hc.2.1 hqp hqv
      have hcard : (insert s(p, q) G').card ≤ m + 1 :=
        (Finset.card_insert_le _ _).trans (by omega)
      have hsub : insert p A ⊆ sgwVerts (insert s(p, q) G') := by
        intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact (sgw_mem_verts_insert _ _ _).2 (Or.inr (Sym2.mem_mk_left z q))
        · exact (sgw_mem_verts_insert _ _ _).2
            (Or.inl (hc.2.2 (Finset.mem_insert_of_mem hz)))
      have hval : sgwG ω (m + 1) (insert p A) (insert s(p, q) G') =
          ∏ e ∈ insert s(p, q) G', ω e := by
        unfold sgwG
        rw [if_pos ⟨hcard, hconn, hsub⟩]
      rw [hval, if_pos hc]
      exact sgw_insert_prod_le h0 h1 s(p, q) G'
    · rw [if_neg hc, mul_zero]
      exact sgwG_nonneg h0 _ _ _
  -- the fibre bound: pairs (q, G') with G' ∪ {s(p,q)} = G
  have hfib : ∑ q ∈ Finset.univ.erase p, ∑ G' : Finset (Sym2 V),
      sgwG ω (m + 1) (insert p A) (insert s(p, q) G') ≤
      ∑ G : Finset (Sym2 V), ((G.card * 2 ^ G.card : ℕ) : ℝ) * sgwG ω (m + 1) (insert p A) G := by
    have key := sgw_fibre (Finset.univ.erase p ×ˢ (Finset.univ : Finset (Finset (Sym2 V))))
      (Finset.univ : Finset (Finset (Sym2 V))) (fun x => insert s(p, x.1) x.2)
      (fun _ _ => Finset.mem_univ _) (fun G => G.card * 2 ^ G.card)
      (fun G _ => by
        set Q := (Finset.univ.erase p).filter (fun q => s(p, q) ∈ G) with hQ
        have hQc : Q.card ≤ G.card := by
          apply Finset.card_le_card_of_injOn (fun q => s(p, q))
          · intro q hq
            exact (Finset.mem_filter.1 hq).2
          · intro q1 _ q2 _ h
            exact Sym2.congr_right.1 h
        calc ((Finset.univ.erase p ×ˢ (Finset.univ : Finset (Finset (Sym2 V)))).filter
                (fun x => insert s(p, x.1) x.2 = G)).card
            ≤ (Q ×ˢ G.powerset).card := by
              apply Finset.card_le_card
              intro x hx
              rw [Finset.mem_filter, Finset.mem_product] at hx
              rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset]
              refine ⟨⟨hx.1.1, ?_⟩, ?_⟩
              · rw [← hx.2]; exact Finset.mem_insert_self _ _
              · rw [← hx.2]; exact Finset.subset_insert _ _
          _ = Q.card * 2 ^ G.card := by rw [Finset.card_product, Finset.card_powerset]
          _ ≤ G.card * 2 ^ G.card := Nat.mul_le_mul_right _ hQc)
      (fun G => sgwG ω (m + 1) (insert p A) G) (fun G => sgwG_nonneg h0 _ _ G)
    rw [Finset.sum_product] at key
    exact key
  have hKG : ∀ G : Finset (Sym2 V), ((G.card * 2 ^ G.card : ℕ) : ℝ) *
      sgwG ω (m + 1) (insert p A) G ≤ (((m + 1) * 2 ^ (m + 1) : ℕ) : ℝ) *
        sgwG ω (m + 1) (insert p A) G := by
    intro G
    unfold sgwG
    split_ifs with hc
    · apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun e _ => h0 e)
      exact_mod_cast Nat.mul_le_mul hc.1 (Nat.pow_le_pow_right (by norm_num) hc.1)
    · simp
  -- the degenerate neighbours
  have hdeg : ∑ q ∈ Finset.univ.erase p, (if (insert q A).card ≤ 1 then ω s(p, q) else 0) ≤
      sgwAn ω (m + 1) (insert p A) := by
    by_cases hD : ∃ q0 ∈ Finset.univ.erase p, (insert q0 A).card ≤ 1
    · obtain ⟨q0, hq0S, hq0⟩ := hD
      have hqp0 : p ≠ q0 := (Finset.ne_of_mem_erase hq0S).symm
      have hcs : SgwConn ({s(p, q0)} : Finset (Sym2 V)) := by
        refine sgw_conn_of_root (c := p) ?_ ?_
        · intro e he
          rw [Finset.mem_singleton.1 he]
          exact fun h => hqp0 (Sym2.mk_isDiag_iff.1 h)
        · intro z hz
          obtain ⟨e, he, hz⟩ := sgw_mem_verts.1 hz
          rw [Finset.mem_singleton.1 he] at hz
          rcases Sym2.mem_iff.1 hz with h | h
          · rw [h]; exact SimpleGraph.Reachable.refl _
          · rw [h]; exact sgwJoin_edge (Finset.mem_singleton_self _)
      have hsub : insert p A ⊆ sgwVerts ({s(p, q0)} : Finset (Sym2 V)) := by
        intro z hz
        rcases Finset.mem_insert.1 hz with h | h
        · rw [h]; exact sgw_mem_verts.2 ⟨s(p, q0), Finset.mem_singleton_self _, Sym2.mem_mk_left _ _⟩
        · have ha : z = q0 := Finset.card_le_one.1 hq0 z (Finset.mem_insert_of_mem h) q0
            (Finset.mem_insert_self q0 A)
          rw [ha]
          exact sgw_mem_verts.2 ⟨s(p, q0), Finset.mem_singleton_self _, Sym2.mem_mk_right _ _⟩
      have hcond : ({s(p, q0)} : Finset (Sym2 V)).card ≤ m + 1 ∧ SgwConn ({s(p, q0)} : Finset (Sym2 V))
          ∧ insert p A ⊆ sgwVerts ({s(p, q0)} : Finset (Sym2 V)) := ⟨by simp, hcs, hsub⟩
      have hsingle : ω s(p, q0) = sgwG ω (m + 1) (insert p A) {s(p, q0)} := by
        unfold sgwG
        rw [if_pos hcond, Finset.prod_singleton]
      rw [Finset.sum_eq_single q0]
      · rw [if_pos hq0, sgwAn_eq_sum hII, hsingle]
        exact Finset.single_le_sum (f := fun G => sgwG ω (m + 1) (insert p A) G)
          (fun G _ => sgwG_nonneg h0 _ _ G) (Finset.mem_univ _)
      · intro q hq hne
        rw [if_neg]
        intro hdeg
        obtain ⟨a, ha⟩ := hAne
        have e1 := Finset.card_le_one.1 hdeg a (Finset.mem_insert_of_mem ha) q
          (Finset.mem_insert_self q A)
        have e2 := Finset.card_le_one.1 hq0 a (Finset.mem_insert_of_mem ha) q0
          (Finset.mem_insert_self q0 A)
        exact hne (e1.symm.trans e2)
      · intro h
        exact absurd hq0S h
    · rw [Finset.sum_eq_zero fun q hq => if_neg fun h => hD ⟨q, hq, h⟩]
      exact sgwAn_nonneg h0 _ _
  have hA1 : ∑ q ∈ Finset.univ.erase p, ∑ G' : Finset (Sym2 V), ω s(p, q) *
      (if G'.card ≤ m ∧ SgwConn G' ∧ insert q A ⊆ sgwVerts G' then ∏ e ∈ G', ω e else 0) ≤
      ∑ q ∈ Finset.univ.erase p, ∑ G' : Finset (Sym2 V),
        sgwG ω (m + 1) (insert p A) (insert s(p, q) G') :=
    Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun G' _ => hterm q hq G'
  have hA3 : ∑ G : Finset (Sym2 V), ((G.card * 2 ^ G.card : ℕ) : ℝ) *
      sgwG ω (m + 1) (insert p A) G ≤ ∑ G : Finset (Sym2 V),
        (((m + 1) * 2 ^ (m + 1) : ℕ) : ℝ) * sgwG ω (m + 1) (insert p A) G :=
    Finset.sum_le_sum fun G _ => hKG G
  have hA4 : ∑ G : Finset (Sym2 V), (((m + 1) * 2 ^ (m + 1) : ℕ) : ℝ) *
      sgwG ω (m + 1) (insert p A) G = (((m + 1) * 2 ^ (m + 1) : ℕ) : ℝ) *
        sgwAn ω (m + 1) (insert p A) := by
    rw [sgwAn_eq_sum hII, Finset.mul_sum]
  have hsplit := Finset.sum_add_distrib (s := Finset.univ.erase p)
    (f := fun q => ∑ G' : Finset (Sym2 V), ω s(p, q) *
      (if G'.card ≤ m ∧ SgwConn G' ∧ insert q A ⊆ sgwVerts G' then ∏ e ∈ G', ω e else 0))
    (g := fun q => if (insert q A).card ≤ 1 then ω s(p, q) else 0)
  have hsumX := Finset.sum_le_sum hX
  have hT0 := sgwAn_nonneg h0 (m + 1) (insert p A)
  have hcast : (((m + 1) * 2 ^ (m + 1) + 2 : ℕ) : ℝ) =
      (((m + 1) * 2 ^ (m + 1) : ℕ) : ℝ) + 2 := by push_cast; ring
  rw [hcast, add_mul]
  linarith

end RieszChaos.ProofsB
