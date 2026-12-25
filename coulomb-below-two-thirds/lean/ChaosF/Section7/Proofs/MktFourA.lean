module

public import ChaosF.Section7.Proofs.TasmScale

/-! # Job MKt, step (b) of `mkt_fourth`: counting quadruples (pure finset combinatorics)

A quadruple of the sums of `mkt_fourth` is `(i, j, k, l)` with `i, j, k ∈ S`, `l ∈ S₀`, `j ≠ i`, `k ∉ {i, j}`,
`l ∉ {i, j, k}`, a fine pair `p i j`, a marked pair `m i k`, and a class condition `c i j k l`.
`mkt_quad` is the finite set of such quadruples (as maps `Fin 4 → Fin N`), `mkt_card_quad` identifies the
four-fold count with its cardinality (copy of `tasm_card_triples`), and `mkt_weighted_quad` is the weighted
version (copy of `tasm_weighted_triple`). -/

@[expose] public section

namespace ChaosF.Proofs

open Set Classical

variable {N : ℕ}

/-- The quadruples `τ = (i, j, k, l)` of the sums: `i, j, k ∈ S`, `l ∈ S₀`, injective, `p`, `m`, `c`. -/
noncomputable def mkt_quad (S S₀ : Finset (Fin N)) (p m : Fin N → Fin N → Prop)
    (c : Fin N → Fin N → Fin N → Fin N → Prop) : Finset (Fin 4 → Fin N) :=
  Finset.univ.filter fun τ => Function.Injective τ ∧ τ 0 ∈ S ∧ τ 1 ∈ S ∧ τ 2 ∈ S ∧ τ 3 ∈ S₀ ∧
    p (τ 0) (τ 1) ∧ m (τ 0) (τ 2) ∧ c (τ 0) (τ 1) (τ 2) (τ 3)

/-- **Card identity** for quadruples. -/
theorem mkt_card_quad (S S₀ : Finset (Fin N)) (p m : Fin N → Fin N → Prop)
    (c : Fin N → Fin N → Fin N → Fin N → Prop) :
    (∑ i ∈ S, ∑ j ∈ S.erase i, if p i j then ∑ k ∈ ((S.erase i).erase j).filter (m i),
        ∑ l ∈ ((S₀.erase i).erase j).erase k, (if c i j k l then (1 : ℕ) else 0) else 0) =
      (mkt_quad S S₀ p m c).card := by
  have h : (S.sigma fun i => (S.erase i).sigma fun j =>
      if p i j then ((((S.erase i).erase j).filter (m i)).sigma fun k =>
        (((S₀.erase i).erase j).erase k).filter (c i j k)) else ∅).card = (mkt_quad S S₀ p m c).card := by
    refine Finset.card_bij (fun x _ => ![x.1, x.2.1, x.2.2.1, x.2.2.2]) ?_ ?_ ?_
    · rintro ⟨i, j, k, l⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_erase] at hx
      obtain ⟨hi, ⟨hji, hj⟩, hp⟩ := hx
      split_ifs at hp with hpij
      · simp only [Finset.mem_sigma, Finset.mem_erase, Finset.mem_filter] at hp
        obtain ⟨⟨⟨hkj, hki, hk⟩, hm⟩, ⟨hlk, hlj, hli, hl⟩, hc⟩ := hp
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro a b hab
          fin_cases a <;> fin_cases b <;> first
            | rfl
            | exact absurd hab (Ne.symm hji)
            | exact absurd hab hji
            | exact absurd hab (Ne.symm hki)
            | exact absurd hab hki
            | exact absurd hab (Ne.symm hkj)
            | exact absurd hab hkj
            | exact absurd hab (Ne.symm hli)
            | exact absurd hab hli
            | exact absurd hab (Ne.symm hlj)
            | exact absurd hab hlj
            | exact absurd hab (Ne.symm hlk)
            | exact absurd hab hlk
        · exact hi
        · exact hj
        · exact hk
        · exact hl
        · exact hpij
        · exact hm
        · exact hc
      · simp at hp
    · rintro ⟨i, j, k, l⟩ _ ⟨i', j', k', l'⟩ _ h
      have h0 : i = i' := congrFun h 0
      have h1 : j = j' := congrFun h 1
      have h2 : k = k' := congrFun h 2
      have h3 : l = l' := congrFun h 3
      subst h0 h1 h2 h3
      rfl
    · intro τ hτ
      obtain ⟨-, hinj, hi, hj, hk, hl, hp, hm, hc⟩ := Finset.mem_filter.1 hτ
      have h10 : τ 1 ≠ τ 0 := fun h => absurd (hinj h) (by decide)
      have h20 : τ 2 ≠ τ 0 := fun h => absurd (hinj h) (by decide)
      have h21 : τ 2 ≠ τ 1 := fun h => absurd (hinj h) (by decide)
      have h30 : τ 3 ≠ τ 0 := fun h => absurd (hinj h) (by decide)
      have h31 : τ 3 ≠ τ 1 := fun h => absurd (hinj h) (by decide)
      have h32 : τ 3 ≠ τ 2 := fun h => absurd (hinj h) (by decide)
      refine ⟨⟨τ 0, τ 1, τ 2, τ 3⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_erase, Finset.mem_filter, ite_eq_left hp]
        exact ⟨hi, ⟨h10, hj⟩, ⟨⟨h21, h20, hk⟩, hm⟩, ⟨⟨h32, h31, h30, hl⟩, hc⟩⟩
      · funext a; fin_cases a <;> rfl
  rw [← h, Finset.card_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.card_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.card_filter]
  · simp

/-- **Weighted count** for quadruples: if every quadruple with positive weight lies in a class `e ∈ E`
with `w ≤ W e`, the weighted sum is at most `∑ e, W e · card (quadruples of the class e)`. -/
theorem mkt_weighted_quad {ι : Type*} (S S₀ : Finset (Fin N)) (p m : Fin N → Fin N → Prop)
    (E : Finset ι) (c : ι → Fin N → Fin N → Fin N → Fin N → Prop)
    (w : Fin N → Fin N → Fin N → Fin N → ℝ) (W : ι → ℝ) (hW : ∀ e ∈ E, 0 ≤ W e)
    (hw : ∀ i j k l, 0 ≤ w i j k l)
    (hcov : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∀ l ∈ S₀, j ≠ i → k ≠ i → k ≠ j → l ≠ i → l ≠ j → l ≠ k →
      p i j → m i k → 0 < w i j k l → ∃ e ∈ E, c e i j k l ∧ w i j k l ≤ W e) :
    (∑ i ∈ S, ∑ j ∈ S.erase i, if p i j then ∑ k ∈ ((S.erase i).erase j).filter (m i),
        ∑ l ∈ ((S₀.erase i).erase j).erase k, w i j k l else 0) ≤
      ∑ e ∈ E, W e * ((mkt_quad S S₀ p m (c e)).card : ℝ) := by
  have hT : ∀ e, (∑ i ∈ S, ∑ j ∈ S.erase i, if p i j then ∑ k ∈ ((S.erase i).erase j).filter (m i),
      ∑ l ∈ ((S₀.erase i).erase j).erase k, (if c e i j k l then W e else 0) else 0) =
      W e * ((mkt_quad S S₀ p m (c e)).card : ℝ) := by
    intro e
    rw [← mkt_card_quad S S₀ p m (c e)]
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Nat.cast_ite, Finset.mul_sum, mul_ite,
      mul_one, mul_zero]
  have hpt : ∀ i ∈ S, ∀ j ∈ S.erase i, ((if p i j then ∑ k ∈ ((S.erase i).erase j).filter (m i),
      ∑ l ∈ ((S₀.erase i).erase j).erase k, w i j k l else 0 : ℝ)) ≤
      ∑ e ∈ E, ((if p i j then ∑ k ∈ ((S.erase i).erase j).filter (m i),
        ∑ l ∈ ((S₀.erase i).erase j).erase k, (if c e i j k l then W e else 0) else 0 : ℝ)) := by
    intro i hi j hj
    by_cases hp : p i j
    · simp only [hp, ite_true]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun k hk => ?_
      obtain ⟨hk', hm⟩ := Finset.mem_filter.1 hk
      obtain ⟨hkj, hk1⟩ := Finset.mem_erase.1 hk'
      obtain ⟨hki, hkS⟩ := Finset.mem_erase.1 hk1
      have hjS : j ∈ S := (Finset.mem_erase.1 hj).2
      have hji : j ≠ i := (Finset.mem_erase.1 hj).1
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun l hl => ?_
      obtain ⟨hlk, hl1⟩ := Finset.mem_erase.1 hl
      obtain ⟨hlj, hl2⟩ := Finset.mem_erase.1 hl1
      obtain ⟨hli, hlS⟩ := Finset.mem_erase.1 hl2
      rcases (hw i j k l).eq_or_lt with h0 | hpos
      · rw [← h0]
        exact Finset.sum_nonneg fun e he => by
          split_ifs
          exacts [(hW e he), le_rfl]
      · obtain ⟨e, he, hc, hwe⟩ := hcov i hi j hjS k hkS l hlS hji hki hkj hli hlj hlk hp hm hpos
        have h1 := Finset.single_le_sum (f := fun e => if c e i j k l then W e else 0)
          (fun e he => by split_ifs; exacts [hW e he, le_rfl]) he
        simp only [ite_true, hc] at h1
        exact hwe.trans h1
    · simp [hp]
  calc (∑ i ∈ S, ∑ j ∈ S.erase i, if p i j then ∑ k ∈ ((S.erase i).erase j).filter (m i),
        ∑ l ∈ ((S₀.erase i).erase j).erase k, w i j k l else 0)
      ≤ ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ e ∈ E, (if p i j then ∑ k ∈ ((S.erase i).erase j).filter (m i),
        ∑ l ∈ ((S₀.erase i).erase j).erase k, (if c e i j k l then W e else 0) else 0) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpt i hi j hj
    _ = ∑ i ∈ S, ∑ e ∈ E, ∑ j ∈ S.erase i, (if p i j then ∑ k ∈ ((S.erase i).erase j).filter (m i),
        ∑ l ∈ ((S₀.erase i).erase j).erase k, (if c e i j k l then W e else 0) else 0) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ e ∈ E, ∑ i ∈ S, ∑ j ∈ S.erase i, (if p i j then ∑ k ∈ ((S.erase i).erase j).filter (m i),
        ∑ l ∈ ((S₀.erase i).erase j).erase k, (if c e i j k l then W e else 0) else 0) :=
        Finset.sum_comm
    _ = ∑ e ∈ E, W e * ((mkt_quad S S₀ p m (c e)).card : ℝ) := Finset.sum_congr rfl fun e _ => hT e

end ChaosF.Proofs
