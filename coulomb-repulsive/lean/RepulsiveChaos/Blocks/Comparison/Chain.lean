module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Data.List.Chain
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open Classical

/-- A nonempty consecutive list of forward intervals has telescoping endpoints. -/
theorem lw_chain_facts (β : List (ℝ × ℝ)) (hne : β ≠ [])
    (hch : β.IsChain (fun p q => p.2 = q.1)) (hord : ∀ p ∈ β, p.1 ≤ p.2) :
    (∀ p ∈ β, (β.head?.getD (0,0)).1 ≤ p.1 ∧ p.2 ≤ (β.getLast?.getD (0,0)).2) ∧
    (∀ F : ℝ → ℝ, (β.map (fun p => F p.2 - F p.1)).sum =
      F (β.getLast?.getD (0,0)).2 - F (β.head?.getD (0,0)).1) := by
  induction β with
  | nil => contradiction
  | cons p ps ih =>
    cases ps with
    | nil => simp
    | cons q qs =>
      obtain ⟨hpq,hch'⟩ := List.isChain_cons_cons.mp hch
      have hp := hord p (by simp)
      have hq := hord q (by simp)
      obtain ⟨hb,hs⟩ := ih (by simp) hch' (fun r hr => hord r (by simp [hr]))
      have hqend := (hb q (by simp)).2
      constructor
      · intro r hr
        rcases List.mem_cons.mp hr with rfl|hr
        · simp only [List.head?_cons, Option.getD_some, List.getLast?_cons_cons]
          exact ⟨le_rfl, hpq.le.trans (hq.trans hqend)⟩
        · simp only [List.head?_cons, Option.getD_some, List.getLast?_cons_cons]
          exact ⟨hp.trans (hpq.le.trans (hb r hr).1), (hb r hr).2⟩
      · intro F
        have hS := hs F
        change (F p.2-F p.1) + ((q::qs).map (fun a => F a.2-F a.1)).sum =
          F ((q::qs).getLast?.getD (0,0)).2-F p.1
        rw [hS]
        simp only [List.head?_cons,Option.getD_some]
        rw [hpq]
        ring

/-- Number of intervals in a chain is bounded by total length over the full step
size, plus one; every nonterminal interval is full. -/
theorem lw_chain_count (β : List (ℝ × ℝ)) (H : ℝ) (hH : 0 < H)
    (hch : β.IsChain (fun p q => p.2 = q.1)) (hord : ∀ p ∈ β, p.1 ≤ p.2)
    (hfull : ∀ p ∈ β, ∀ q ∈ β, p.2 = q.1 → p.2-p.1 = H) :
    (β.length:ℝ) ≤ (β.map (fun p => p.2-p.1)).sum/H + 1 := by
  induction β with
  | nil => simp
  | cons p ps ih =>
    cases ps with
    | nil =>
      simp only [List.length_cons,List.length_nil, Nat.zero_add,Nat.cast_one,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      have hp := hord p (by simp)
      linarith [div_nonneg (sub_nonneg.mpr hp) hH.le]
    | cons q qs =>
      obtain ⟨hpq,hch'⟩ := List.isChain_cons_cons.mp hch
      have hp := hfull p (by simp) q (by simp) hpq
      have hi := ih hch' (fun r hr => hord r (by simp [hr]))
        (fun r hr s hs hrs => hfull r (by simp [hr]) s (by simp [hs]) hrs)
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one,List.map_cons,List.sum_cons] at *
      rw [hp,add_div,div_self hH.ne']
      linarith

/-- Abstract clipped time grid, with no phase-space or force dependencies. -/
theorem lw_grid_facts (t H : ℝ) (ht : 0 ≤ t) (hH : 0 < H) (j : ℕ) (hj : j < ⌈t/H⌉₊) :
    min t ((j:ℝ)*H) = (j:ℝ)*H ∧ (j:ℝ)*H < t ∧
      min t ((j:ℝ)*H) ≤ min t (((j:ℝ)+1)*H) ∧
      min t (((j:ℝ)+1)*H)-min t ((j:ℝ)*H) ≤ H := by
  have hj' := (lt_div_iff₀ hH).mp (Nat.lt_ceil.mp hj)
  refine ⟨min_eq_right hj'.le,hj',min_le_min_left _ (by nlinarith),?_⟩
  rw [min_eq_right hj'.le]
  have hh := min_le_right t (((j:ℝ)+1)*H)
  linarith

theorem lw_grid_steps (β : List (ℝ × ℝ)) (H t₀ len : ℝ) (ht₀ : 0 ≤ t₀) (hlen : 0 ≤ len)
    (hne : β ≠ []) (hch : β.IsChain (fun p q => p.2 = q.1))
    (hhead : (β.head?.getD (0,0)).1 = t₀) (hlast : (β.getLast?.getD (0,0)).2 = t₀+len)
    (hmem : ∀ ab ∈ β, ab ∈ (List.range ⌈(t₀+len)/H⌉₊).map
      (fun j : ℕ => (min (t₀+len) ((j:ℝ)*H), min (t₀+len) (((j:ℝ)+1)*H)))) :
    (∀ ab ∈ β, ab.1 ≤ ab.2 ∧ ab.2 - ab.1 ≤ H ∧ 0 ≤ ab.1 - t₀ ∧ ab.2 - t₀ ≤ len) ∧
    (β.map (fun ab => ab.2 - ab.1)).sum = len ∧ (β.length:ℝ) ≤ len/H + 1 := by
  let t := t₀+len
  have ht : 0 ≤ t := add_nonneg ht₀ hlen
  have hH : 0 < H := by
    have hk : 0 < ⌈t/H⌉₊ := by
      by_contra! hn
      have he : ⌈t/H⌉₊ = 0 := by omega
      cases β with
      | nil => exact hne rfl
      | cons p ps =>
        have hm := hmem p (by simp)
        change p ∈ (List.range ⌈t/H⌉₊).map _ at hm
        rw [he] at hm
        simp at hm
    have hd := Nat.ceil_pos.mp hk
    by_contra! hH
    exact (not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos ht hH)) hd
  have hstep (p : ℝ × ℝ) (hp : p ∈ β) :
      ∃ j : ℕ, j < ⌈t/H⌉₊ ∧ p.1 = (j:ℝ)*H ∧ p.1 < t ∧ p.1 ≤ p.2 ∧
        p.2 ≤ t ∧ p.2-p.1 ≤ H ∧ p.2 = min t (((j:ℝ)+1)*H) := by
    have hm := hmem p hp
    change p ∈ (List.range ⌈t/H⌉₊).map _ at hm
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    have hj' := List.mem_range.mp hj
    obtain ⟨ha,hb,hc,hd⟩ := lw_grid_facts t H ht hH j hj'
    exact ⟨j,hj',ha,ha.symm ▸ hb,hc,min_le_left _ _,hd,rfl⟩
  have hord (p : ℝ × ℝ) (hp : p ∈ β) : p.1 ≤ p.2 := (hstep p hp).choose_spec.2.2.2.1
  obtain ⟨hends,hSum⟩ := lw_chain_facts β hne hch hord
  have htSum : (β.map (fun p => p.2-p.1)).sum = len := by
    have hS := hSum id
    simp only [id_eq] at hS
    rw [hhead,hlast] at hS
    linarith
  refine ⟨?_,htSum,?_⟩
  · intro p hp
    obtain ⟨j,_,_,_,hord',hp2,hd,_⟩ := hstep p hp
    have hends' := hends p hp
    rw [hhead,hlast] at hends'
    exact ⟨hord',hd,by linarith [hends'.1],by linarith [hends'.2]⟩
  · rw [← htSum]
    apply lw_chain_count β H hH hch hord
    intro p hp q hq hpq
    obtain ⟨j,hj,hp1,hpt,hord',hp2,hplen,hp2'⟩ := hstep p hp
    obtain ⟨k,hk,hq1,hqt,_,_,_,_⟩ := hstep q hq
    have hpt' : p.2 < t := hpq ▸ hqt
    have hmin : t > ((j:ℝ)+1)*H := by
      by_contra! hc
      rw [hp2',min_eq_left hc] at hpt'
      exact (lt_irrefl _ hpt')
    rw [hp1,hp2',min_eq_right hmin.le]
    ring

end RepulsiveChaos.BlockTestSplit
