module

public import ChaosF.Section4.Proofs.PrcCellE

/-! # Part F, Section 4: the sum of the triple prices by dyadic cells (`S:prices`)

Proof of `prc_cell_sum_triples`.  A triple `(i,j,k)` with `near i j`, `pr i k ≤ d` has the weight
`W = h pb_ij pb_ik / pr_ij`; its cell is the pair of the cells of `(i,j)` and `(i,k)`.  In one cell
`W ≤ 32 W₀`, and the triples of the cell meet the covering set `O` of the representative, at most
`3Λ²|O|` of them (`prc_inn_triple_count`). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open ChaosF
open Finset

/-- The weight `h pb_ij pb_ik / pr_ij` in one cell: `W ≤ 32 W₀`. -/
lemma prc_cell_w4 {q h r u r' u' r₀ u₀ r₀' u₀' : ℝ} (hh : 0 < h) (hr : 0 < r) (hu : 0 < u) (hr' : 0 < r')
    (hu' : 0 < u') (hr₀ : 0 < r₀) (hu₀ : 0 < u₀) (hr₀' : 0 < r₀') (hu₀' : 0 < u₀')
    (h1 : r₀ ≤ 2 * r) (h2 : u₀ ≤ 2 * u) (h3 : r₀' ≤ 2 * r') (h4 : u₀' ≤ 2 * u') :
    h * (q / (r * u)) * (q / (r' * u')) / r ≤ 32 * (h * (q / (r₀ * u₀)) * (q / (r₀' * u₀')) / r₀) := by
  have hr0 := hr.ne'
  have hu0 := hu.ne'
  have hr'0 := hr'.ne'
  have hu'0 := hu'.ne'
  have hr₀0 := hr₀.ne'
  have hu₀0 := hu₀.ne'
  have hr₀'0 := hr₀'.ne'
  have hu₀'0 := hu₀'.ne'
  have e1 : h * (q / (r * u)) * (q / (r' * u')) / r = h * q ^ 2 / (r ^ 2 * u * (r' * u')) := by
    field_simp <;> ring
  have e2 : h * (q / (r₀ * u₀)) * (q / (r₀' * u₀')) / r₀ = h * q ^ 2 / (r₀ ^ 2 * u₀ * (r₀' * u₀')) := by
    field_simp <;> ring
  rw [e1, e2]
  have hA : 0 < r ^ 2 * u * (r' * u') := by positivity
  have hA₀ : 0 < r₀ ^ 2 * u₀ * (r₀' * u₀') := by positivity
  have hA0 : r₀ ^ 2 * u₀ * (r₀' * u₀') ≤ 32 * (r ^ 2 * u * (r' * u')) := by
    have a1 : r₀ ^ 2 ≤ (2 * r) ^ 2 := by gcongr
    have a2 : u₀ ≤ 2 * u := h2
    have a3 : r₀' * u₀' ≤ (2 * r') * (2 * u') := mul_le_mul h3 h4 hu₀'.le (by positivity)
    calc r₀ ^ 2 * u₀ * (r₀' * u₀') ≤ (2 * r) ^ 2 * (2 * u) * ((2 * r') * (2 * u')) :=
          mul_le_mul (mul_le_mul a1 a2 hu₀.le (by positivity)) a3 (by positivity) (by positivity)
      _ = 32 * (r ^ 2 * u * (r' * u')) := by ring
  have hq : 0 ≤ h * q ^ 2 := mul_nonneg hh.le (sq_nonneg q)
  rw [← mul_div_assoc, div_le_div_iff₀ hA hA₀]
  nlinarith [mul_le_mul_of_nonneg_left hA0 hq]

variable {N : ℕ} {E : Env} {I : Step N} {back : Bool} {Z : Config N} {C : ℝ} {m : ℕ}

/-- The triples `(i,j,k)` of `S` with `near i j` and `pr i k ≤ d`, as sigma triples. -/
noncomputable def prcTripT (E : Env) (I : Step N) (back : Bool) (Z : Config N) (S : Finset (Fin N)) (d : ℝ) :
    Finset (Σ _ : (Σ _ : Fin N, Fin N), Fin N) :=
  (prcPairT E I back Z S).sigma fun x => ((S.erase x.1).erase x.2).filter fun k => I.pr E back (Z x.1) (Z k) ≤ d

/-- The cell of a triple: the cells of `(i,j)` and `(i,k)`. -/
noncomputable def prcTripCell (E : Env) (I : Step N) (back : Bool) (Z : Config N)
    (y : Σ _ : (Σ _ : Fin N, Fin N), Fin N) : (ℕ × ℕ) × (ℕ × ℕ) :=
  (prcPairCell E I back Z y.1, prcPairCell E I back Z ⟨y.1.1, y.2⟩)

lemma prc_triple_mem (S : Finset (Fin N)) (d : ℝ) (y : Σ _ : (Σ _ : Fin N, Fin N), Fin N)
    (hy : y ∈ prcTripT E I back Z S d) :
    y.1.1 ∈ S ∧ y.1.2 ∈ S ∧ y.1.1 ≠ y.1.2 ∧ I.near E back (Z y.1.1) (Z y.1.2) ∧ y.2 ∈ S ∧
      y.2 ≠ y.1.1 ∧ y.2 ≠ y.1.2 ∧ I.pr E back (Z y.1.1) (Z y.2) ≤ d := by
  obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 hy
  obtain ⟨a1, a2, a3, a4⟩ := prc_cell_mem E I back Z S y.1 h1
  obtain ⟨hm, hpr⟩ := Finset.mem_filter.1 h2
  obtain ⟨hne2, hm2⟩ := Finset.mem_erase.1 hm
  obtain ⟨hne1, hS⟩ := Finset.mem_erase.1 hm2
  exact ⟨a1, a2, a3, a4, hS, hne1, hne2, hpr⟩

/-- Two values in one cell (for the pair `(a,b)` with `b = pu`): factors `2` on `pr` and `pu`. -/
lemma prc_cell_eq_bounds {ε h a b a0 b0 : ℝ} (hε : 0 < ε) (hh : 0 < h) (ha : ε ≤ a) (hb : a / h ≤ b)
    (ha0 : ε ≤ a0) (hb0 : a0 / h ≤ b0) (c1 : prcIdx ε a = prcIdx ε a0)
    (c2 : prcIdx (ε / h) b = prcIdx (ε / h) b0) :
    a ≤ 2 * a0 ∧ a0 ≤ 2 * a ∧ b ≤ 2 * b0 ∧ b0 ≤ 2 * b := by
  have hb1 := prc_cell_bounds hε ha ha0 c1
  have hεh : ε / h ≤ b := le_trans (by gcongr) hb
  have hεh0 : ε / h ≤ b0 := le_trans (by gcongr) hb0
  have hb2 := prc_cell_bounds (div_pos hε hh) hεh hεh0 c2
  exact ⟨hb1.1, hb1.2, hb2.1, hb2.2⟩

/-- The count step: `|O| W₀ ≤ 4097 C L^m B` from the covering bound and the two admissible bounds. -/
lemma prc_cell_card_aux {card A P p W B CL : ℝ} (hO : card ≤ CL * (A + p)) (hA : A ≤ 4096 * P)
    (hWP : W * P ≤ B) (hWp : W * p ≤ B) (hW : 0 ≤ W) (hCL : 0 ≤ CL) : card * W ≤ 4097 * (CL * B) := by
  have h1 : card * W ≤ CL * (A + p) * W := mul_le_mul_of_nonneg_right hO hW
  have h4 : CL * (A * W) ≤ CL * (4096 * B) := by
    apply mul_le_mul_of_nonneg_left _ hCL
    calc A * W ≤ 4096 * P * W := mul_le_mul_of_nonneg_right hA hW
      _ = 4096 * (W * P) := by ring
      _ ≤ 4096 * B := by linarith
  have h5 : CL * (p * W) ≤ CL * B := by
    apply mul_le_mul_of_nonneg_left _ hCL
    linarith [mul_comm p W]
  calc card * W ≤ CL * (A + p) * W := h1
    _ = CL * (A * W) + CL * (p * W) := by ring
    _ ≤ CL * (4096 * B) + CL * B := add_le_add h4 h5
    _ = 4097 * (CL * B) := by ring

/-- The triples of `S` (with `near i j`, `near i k`, distinct) which meet `O`. -/
noncomputable def prcTripMeet (E : Env) (I : Step N) (back : Bool) (Z : Config N) (S O : Finset (Fin N)) :
    Finset (Fin N × Fin N × Fin N) :=
  ((S ×ˢ S ×ˢ S).filter fun t => (t.1 ≠ t.2.1 ∧ I.near E back (Z t.1) (Z t.2.1)) ∧
    (t.1 ≠ t.2.2 ∧ I.near E back (Z t.1) (Z t.2.2))).filter fun t => t.1 ∈ O ∨ t.2.1 ∈ O ∨ t.2.2 ∈ O

/-- The sum of the triple weights over one cell is at most `393312 Λ² C L^m B`. -/
theorem prc_cell_triple_cell_bound (hs : PrcCellScales E I) (hC : 0 ≤ C) (hcov : PrcTripleAt E I back Z C m)
    (d : ℝ) (hd : d ≤ I.h) (hdd : d ≤ dPlus I.h N) (hdp : dPlus I.h N ≤ I.h)
    (S : Finset (Fin N)) (Λ B : ℝ) (hΛ : 0 ≤ Λ) (hB : 0 ≤ B)
    (hsp : ∀ i ∈ S, ‖(Z i).2‖ ≤ logScale N ^ 2)
    (hdeg : ∀ i ∈ S, (((S.erase i).filter fun j => I.near E back (Z i) (Z j)).card : ℝ) ≤ Λ)
    (hX : ∀ r u r' u', PrcAdm E I I.h r u → PrcAdm E I d r' u' →
      I.h * (charge N / (r * u)) * (charge N / (r' * u')) / r *
        ((N : ℝ) ^ 3 * ((I.h * r ^ 2 * u ^ 4) * (I.h * r' ^ 2 * u' ^ 4))) ≤ B)
    (hp : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k → j ≠ k → I.near E back (Z i) (Z j) →
      I.pr E back (Z i) (Z k) ≤ d →
      I.h * I.pb E back (Z i) (Z j) * I.pb E back (Z i) (Z k) / I.pr E back (Z i) (Z j) * likelihoodScale N ≤ B)
    (c : (ℕ × ℕ) × (ℕ × ℕ)) :
    ∑ y ∈ (prcTripT E I back Z S d).filter (fun y => prcTripCell E I back Z y = c),
        I.h * I.pb E back (Z y.1.1) (Z y.1.2) * I.pb E back (Z y.1.1) (Z y.2) / I.pr E back (Z y.1.1) (Z y.1.2)
      ≤ 393312 * Λ ^ 2 * (C * logScale N ^ m * B) := by
  classical
  have hN := hs.two_le
  have hL := prc_logScale_ge_one hN
  have hh := hs.h_pos
  have hLpos : 0 ≤ logScale N ^ m := pow_nonneg (by linarith) _
  have hCL : 0 ≤ C * logScale N ^ m := mul_nonneg hC hLpos
  have hεpos : 0 < E.ε N := lt_of_lt_of_le (inv_pos.2 (by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith)) hs.eps_lower
  have hK : 0 ≤ 393312 * Λ ^ 2 * (C * logScale N ^ m * B) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg Λ)) (mul_nonneg hCL hB)
  by_cases hne : ((prcTripT E I back Z S d).filter (fun y => prcTripCell E I back Z y = c)).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
    exact hK
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨hy₀T, hy₀c⟩ := Finset.mem_filter.1 hy₀
  obtain ⟨hi₀, hj₀, hne₀, hnear₀, hk₀, hik₀, hjk₀, hpr₀d⟩ := prc_triple_mem S d y₀ hy₀T
  have hpr₀h : I.pr E back (Z y₀.1.1) (Z y₀.1.2) ≤ I.h := hnear₀.trans hdp
  have hpr₀kh : I.pr E back (Z y₀.1.1) (Z y₀.2) ≤ I.h := hpr₀d.trans hd
  obtain ⟨f1, f2, f3⟩ := prc_cell_pair_facts hs (Z y₀.1.1) (Z y₀.1.2) (hsp _ hi₀) (hsp _ hj₀) hpr₀h
  obtain ⟨g1, g2, g3⟩ := prc_cell_pair_facts hs (Z y₀.1.1) (Z y₀.2) (hsp _ hi₀) (hsp _ hk₀) hpr₀kh
  have hpr₀pos : 0 < I.pr E back (Z y₀.1.1) (Z y₀.1.2) := lt_of_lt_of_le hεpos f1
  have hpu₀pos : 0 < I.pu E back (Z y₀.1.1) (Z y₀.1.2) := lt_of_lt_of_le (div_pos hpr₀pos hh) f2
  have hpr₀'pos : 0 < I.pr E back (Z y₀.1.1) (Z y₀.2) := lt_of_lt_of_le hεpos g1
  have hpu₀'pos : 0 < I.pu E back (Z y₀.1.1) (Z y₀.2) := lt_of_lt_of_le (div_pos hpr₀'pos hh) g2

  have hq : (0 : ℝ) ≤ charge N := by unfold RepulsiveChaos.charge; positivity
  have hW₀ : 0 ≤ I.h * I.pb E back (Z y₀.1.1) (Z y₀.1.2) * I.pb E back (Z y₀.1.1) (Z y₀.2) /
      I.pr E back (Z y₀.1.1) (Z y₀.1.2) := by
    unfold Step.pb
    apply div_nonneg _ hpr₀pos.le
    apply mul_nonneg (mul_nonneg hh.le (div_nonneg hq (mul_pos hpr₀pos hpu₀pos).le))
    exact div_nonneg hq (mul_pos hpr₀'pos hpu₀'pos).le
  -- the covering set of the representative
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = min (2 * I.pu E back (Z y₀.1.1) (Z y₀.1.2)) (2 * logScale N ^ 2) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = min (2 * I.pr E back (Z y₀.1.1) (Z y₀.1.2)) (I.h * U) := ⟨_, rfl⟩
  obtain ⟨U', hU'⟩ : ∃ U : ℝ, U = min (2 * I.pu E back (Z y₀.1.1) (Z y₀.2)) (2 * logScale N ^ 2) := ⟨_, rfl⟩
  obtain ⟨R', hR'⟩ : ∃ R : ℝ, R = min (2 * I.pr E back (Z y₀.1.1) (Z y₀.2)) (I.h * U') := ⟨_, rfl⟩
  obtain ⟨hR1, hR2, hR3, hU3⟩ := prc_cell_RU hs f1 hpr₀h f2 hU hR
  obtain ⟨hR1', hR2', hR3', hU3'⟩ := prc_cell_RU hs g1 hpr₀kh g2 hU' hR'
  obtain ⟨O, hOc, hOcov⟩ := hcov R U R' U' hR1 hR2 hR3 hU3 hR1' hR2' hR3' hU3'
  have hR0 : 0 ≤ R := by linarith
  have hU0 : 0 ≤ U := by rw [hU]; exact le_min (by linarith) (by positivity)
  have hR0' : 0 ≤ R' := by linarith
  have hU0' : 0 ≤ U' := by rw [hU']; exact le_min (by linarith) (by positivity)
  -- the cell bounds of the triples of the cell
  have hq : (0 : ℝ) ≤ charge N := by unfold RepulsiveChaos.charge; positivity
  have hW₀ : 0 ≤ I.h * I.pb E back (Z y₀.1.1) (Z y₀.1.2) * I.pb E back (Z y₀.1.1) (Z y₀.2) /
      I.pr E back (Z y₀.1.1) (Z y₀.1.2) := by
    unfold Step.pb
    apply div_nonneg _ hpr₀pos.le
    apply mul_nonneg (mul_nonneg hh.le (div_nonneg hq (mul_pos hpr₀pos hpu₀pos).le))
    exact div_nonneg hq (mul_pos hpr₀'pos hpu₀'pos).le
  -- the covering set of the representative
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = min (2 * I.pu E back (Z y₀.1.1) (Z y₀.1.2)) (2 * logScale N ^ 2) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = min (2 * I.pr E back (Z y₀.1.1) (Z y₀.1.2)) (I.h * U) := ⟨_, rfl⟩
  obtain ⟨U', hU'⟩ : ∃ U : ℝ, U = min (2 * I.pu E back (Z y₀.1.1) (Z y₀.2)) (2 * logScale N ^ 2) := ⟨_, rfl⟩
  obtain ⟨R', hR'⟩ : ∃ R : ℝ, R = min (2 * I.pr E back (Z y₀.1.1) (Z y₀.2)) (I.h * U') := ⟨_, rfl⟩
  obtain ⟨hR1, hR2, hR3, hU3⟩ := prc_cell_RU hs f1 hpr₀h f2 hU hR
  obtain ⟨hR1', hR2', hR3', hU3'⟩ := prc_cell_RU hs g1 hpr₀kh g2 hU' hR'
  obtain ⟨O, hOc, hOcov⟩ := hcov R U R' U' hR1 hR2 hR3 hU3 hR1' hR2' hR3' hU3'
  have hR0 : 0 ≤ R := by linarith
  have hU0 : 0 ≤ U := by rw [hU]; exact le_min (by linarith) (by positivity)
  have hR0' : 0 ≤ R' := by linarith
  have hU0' : 0 ≤ U' := by rw [hU']; exact le_min (by linarith) (by positivity)
  -- the cell bounds of the triples of the cell
  have hbnd : ∀ y ∈ (prcTripT E I back Z S d).filter (fun y => prcTripCell E I back Z y = c),
      (I.pr E back (Z y.1.1) (Z y.1.2) ≤ 2 * I.pr E back (Z y₀.1.1) (Z y₀.1.2) ∧
        I.pr E back (Z y₀.1.1) (Z y₀.1.2) ≤ 2 * I.pr E back (Z y.1.1) (Z y.1.2) ∧
        I.pu E back (Z y.1.1) (Z y.1.2) ≤ 2 * I.pu E back (Z y₀.1.1) (Z y₀.1.2) ∧
        I.pu E back (Z y₀.1.1) (Z y₀.1.2) ≤ 2 * I.pu E back (Z y.1.1) (Z y.1.2)) ∧
      (I.pr E back (Z y.1.1) (Z y.2) ≤ 2 * I.pr E back (Z y₀.1.1) (Z y₀.2) ∧
        I.pr E back (Z y₀.1.1) (Z y₀.2) ≤ 2 * I.pr E back (Z y.1.1) (Z y.2) ∧
        I.pu E back (Z y.1.1) (Z y.2) ≤ 2 * I.pu E back (Z y₀.1.1) (Z y₀.2) ∧
        I.pu E back (Z y₀.1.1) (Z y₀.2) ≤ 2 * I.pu E back (Z y.1.1) (Z y.2)) := by
    intro y hy
    obtain ⟨hyT, hyc⟩ := Finset.mem_filter.1 hy
    obtain ⟨i1, j1, _, nr1, k1, _, _, pr1⟩ := prc_triple_mem S d y hyT
    have hpr1h : I.pr E back (Z y.1.1) (Z y.1.2) ≤ I.h := nr1.trans hdp
    have hpr2h : I.pr E back (Z y.1.1) (Z y.2) ≤ I.h := pr1.trans hd
    obtain ⟨p1, p2, _⟩ := prc_cell_pair_facts hs (Z y.1.1) (Z y.1.2) (hsp _ i1) (hsp _ j1) hpr1h
    obtain ⟨q1, q2, _⟩ := prc_cell_pair_facts hs (Z y.1.1) (Z y.2) (hsp _ i1) (hsp _ k1) hpr2h
    have hcy : prcTripCell E I back Z y = prcTripCell E I back Z y₀ := hyc.trans hy₀c.symm
    simp only [prcTripCell, prcPairCell, Prod.mk.injEq] at hcy
    obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hcy
    exact ⟨prc_cell_eq_bounds hεpos hh p1 p2 f1 f2 c1 c2, prc_cell_eq_bounds hεpos hh q1 q2 g1 g2 c3 c4⟩
  -- the covering of the triples of the cell
  have hmeetT : ∀ y ∈ (prcTripT E I back Z S d).filter (fun y => prcTripCell E I back Z y = c),
      y.1.1 ∈ O ∨ y.1.2 ∈ O ∨ y.2 ∈ O := by
    intro y hy
    obtain ⟨hyT, _⟩ := Finset.mem_filter.1 hy
    obtain ⟨i1, j1, ne1, nr1, k1, ne2, ne3, pr1⟩ := prc_triple_mem S d y hyT
    have hpr1h : I.pr E back (Z y.1.1) (Z y.1.2) ≤ I.h := nr1.trans hdp
    have hpr2h : I.pr E back (Z y.1.1) (Z y.2) ≤ I.h := pr1.trans hd
    obtain ⟨b1, _, b3, _⟩ := (hbnd y hy).1
    obtain ⟨b5, _, b7, _⟩ := (hbnd y hy).2
    have hpu1U : I.pu E back (Z y.1.1) (Z y.1.2) ≤ U := by
      rw [hU]
      exact le_min b3 (prc_cell_pu_le E I back (Z y.1.1) (Z y.1.2) hL hh hpr1h (hsp _ i1) (hsp _ j1))
    have hpr1R : I.pr E back (Z y.1.1) (Z y.1.2) ≤ R := by
      rw [hR]
      apply le_min b1
      exact le_trans (prc_cell_pr_le_pu I E back (Z y.1.1) (Z y.1.2) hh) (mul_le_mul_of_nonneg_left hpu1U hh.le)
    have hpu2U : I.pu E back (Z y.1.1) (Z y.2) ≤ U' := by
      rw [hU']
      exact le_min b7 (prc_cell_pu_le E I back (Z y.1.1) (Z y.2) hL hh hpr2h (hsp _ i1) (hsp _ k1))
    have hpr2R : I.pr E back (Z y.1.1) (Z y.2) ≤ R' := by
      rw [hR']
      apply le_min b5
      exact le_trans (prc_cell_pr_le_pu I E back (Z y.1.1) (Z y.2) hh) (mul_le_mul_of_nonneg_left hpu2U hh.le)
    exact hOcov y.1.1 y.1.2 y.2 ne1 ne2.symm ne3.symm (hsp _ i1) (hsp _ j1) (hsp _ k1) hpr1R hpu1U hpr2R hpu2U
  -- the weights of the cell
  have hw : ∀ y ∈ (prcTripT E I back Z S d).filter (fun y => prcTripCell E I back Z y = c),
      I.h * I.pb E back (Z y.1.1) (Z y.1.2) * I.pb E back (Z y.1.1) (Z y.2) / I.pr E back (Z y.1.1) (Z y.1.2)
        ≤ 32 * (I.h * I.pb E back (Z y₀.1.1) (Z y₀.1.2) * I.pb E back (Z y₀.1.1) (Z y₀.2) /
          I.pr E back (Z y₀.1.1) (Z y₀.1.2)) := by
    intro y hy
    obtain ⟨hyT, _⟩ := Finset.mem_filter.1 hy
    obtain ⟨i1, j1, _, nr1, k1, _, _, pr1⟩ := prc_triple_mem S d y hyT
    have hpr1h : I.pr E back (Z y.1.1) (Z y.1.2) ≤ I.h := nr1.trans hdp
    have hpr2h : I.pr E back (Z y.1.1) (Z y.2) ≤ I.h := pr1.trans hd
    obtain ⟨p1, p2, _⟩ := prc_cell_pair_facts hs (Z y.1.1) (Z y.1.2) (hsp _ i1) (hsp _ j1) hpr1h
    obtain ⟨q1, q2, _⟩ := prc_cell_pair_facts hs (Z y.1.1) (Z y.2) (hsp _ i1) (hsp _ k1) hpr2h
    obtain ⟨b1, b2, b3, b4⟩ := (hbnd y hy).1
    obtain ⟨b5, b6, b7, b8⟩ := (hbnd y hy).2
    have hpr1pos : 0 < I.pr E back (Z y.1.1) (Z y.1.2) := lt_of_lt_of_le hεpos p1
    have hpu1pos : 0 < I.pu E back (Z y.1.1) (Z y.1.2) := lt_of_lt_of_le (div_pos hpr1pos hh) p2
    have hpr2pos : 0 < I.pr E back (Z y.1.1) (Z y.2) := lt_of_lt_of_le hεpos q1
    have hpu2pos : 0 < I.pu E back (Z y.1.1) (Z y.2) := lt_of_lt_of_le (div_pos hpr2pos hh) q2
    exact prc_cell_w4 hh hpr1pos hpu1pos hpr2pos hpu2pos hpr₀pos hpu₀pos hpr₀'pos hpu₀'pos b2 b4 b6 b8
  -- the count of the triples of the cell
  have hcount : (((prcTripT E I back Z S d).filter (fun y => prcTripCell E I back Z y = c)).card : ℝ) ≤
      3 * Λ ^ 2 * (O.card : ℝ) := by
    have hc1 : ((prcTripT E I back Z S d).filter (fun y => prcTripCell E I back Z y = c)).card ≤
        (prcTripMeet E I back Z S O).card := by
      apply Finset.card_le_card_of_injOn (fun y : Σ _ : (Σ _ : Fin N, Fin N), Fin N => (y.1.1, y.1.2, y.2))
      · intro y hy
        have hy' := Finset.mem_coe.1 hy
        obtain ⟨hyT, _⟩ := Finset.mem_filter.1 hy'
        obtain ⟨i1, j1, ne1, nr1, k1, ne2, ne3, pr1⟩ := prc_triple_mem S d y hyT
        rw [Finset.mem_coe]
        exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨i1, Finset.mem_product.2 ⟨j1, k1⟩⟩,
          ⟨ne1, nr1⟩, ⟨ne2.symm, pr1.trans hdd⟩⟩, hmeetT y hy'⟩
      · intro y _ z _ hyz
        simp only [Prod.mk.injEq] at hyz
        obtain ⟨h1, h2, h3⟩ := hyz
        exact Sigma.ext (Sigma.ext h1 (heq_of_eq h2)) (heq_of_eq h3)
    have hdeg' : ∀ x ∈ S, ((S.filter fun y => (x ≠ y ∧ I.near E back (Z x) (Z y))).card : ℝ) ≤ Λ := by
      intro x hx
      have e : S.filter (fun y => (x ≠ y ∧ I.near E back (Z x) (Z y))) =
          (S.erase x).filter (fun y => I.near E back (Z x) (Z y)) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨Ne.symm h2, h1⟩, h3⟩, fun ⟨⟨h2, h1⟩, h3⟩ => ⟨h1, Ne.symm h2, h3⟩⟩
      rw [e]
      exact hdeg x hx
    have hc2 : ((prcTripMeet E I back Z S O).card : ℝ) ≤ 3 * Λ ^ 2 * ((O.filter fun x => x ∈ S).card : ℝ) :=
      prc_inn_triple_count S (fun x y => x ≠ y ∧ I.near E back (Z x) (Z y)) Λ hΛ
        (fun x y h => ⟨Ne.symm h.1, prc_cell_near_symm I E back (Z x) (Z y) h.2⟩) hdeg' O
    have hc3 : (((prcTripT E I back Z S d).filter (fun y => prcTripCell E I back Z y = c)).card : ℝ) ≤
        ((prcTripMeet E I back Z S O).card : ℝ) := by exact_mod_cast hc1
    have hc4 : ((O.filter fun x => x ∈ S).card : ℝ) ≤ (O.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le O _
    exact hc3.trans (hc2.trans (mul_le_mul_of_nonneg_left hc4 (by positivity)))
  -- the bound on `|O| W₀`
  have hadm1 : PrcAdm E I I.h (I.pr E back (Z y₀.1.1) (Z y₀.1.2)) (I.pu E back (Z y₀.1.1) (Z y₀.1.2)) :=
    ⟨f1, hpr₀h, f2, f3⟩
  have hadm2 : PrcAdm E I d (I.pr E back (Z y₀.1.1) (Z y₀.2)) (I.pu E back (Z y₀.1.1) (Z y₀.2)) :=
    ⟨g1, hpr₀d, g2, g3⟩
  have hXW := hX _ _ _ _ hadm1 hadm2
  have hpW := hp _ hi₀ _ hj₀ _ hk₀ hne₀ hik₀.symm hjk₀.symm hnear₀ hpr₀d
  have hone1 := prc_cell_one_bound hh.le hR0 (by rw [hR]; exact min_le_left _ _) hU0
    (by rw [hU]; exact min_le_left _ _)
  have hone2 := prc_cell_one_bound hh.le hR0' (by rw [hR']; exact min_le_left _ _) hU0'
    (by rw [hU']; exact min_le_left _ _)
  have hprod : (I.h * R ^ 2 * U ^ 4) * (I.h * R' ^ 2 * U' ^ 4) ≤ 4096 * ((I.h * (I.pr E back (Z y₀.1.1) (Z y₀.1.2)) ^ 2 * (I.pu E back (Z y₀.1.1) (Z y₀.1.2)) ^ 4) * (I.h * (I.pr E back (Z y₀.1.1) (Z y₀.2)) ^ 2 * (I.pu E back (Z y₀.1.1) (Z y₀.2)) ^ 4)) := by
    have h0 := mul_le_mul hone1 hone2 (mul_nonneg (mul_nonneg hh.le (sq_nonneg R')) (by positivity))
      (mul_nonneg (by positivity) (by positivity))
    calc (I.h * R ^ 2 * U ^ 4) * (I.h * R' ^ 2 * U' ^ 4)
        ≤ (64 * (I.h * (I.pr E back (Z y₀.1.1) (Z y₀.1.2)) ^ 2 * (I.pu E back (Z y₀.1.1) (Z y₀.1.2)) ^ 4)) *
          (64 * (I.h * (I.pr E back (Z y₀.1.1) (Z y₀.2)) ^ 2 * (I.pu E back (Z y₀.1.1) (Z y₀.2)) ^ 4)) := h0
      _ = 4096 * ((I.h * (I.pr E back (Z y₀.1.1) (Z y₀.1.2)) ^ 2 * (I.pu E back (Z y₀.1.1) (Z y₀.1.2)) ^ 4) * (I.h * (I.pr E back (Z y₀.1.1) (Z y₀.2)) ^ 2 * (I.pu E back (Z y₀.1.1) (Z y₀.2)) ^ 4)) := by ring
  have hN3 : (0 : ℝ) ≤ (N : ℝ) ^ 3 := by positivity
  have hA := mul_le_mul_of_nonneg_left hprod hN3
  have hOf := prc_cell_card_aux hOc (A := (N : ℝ) ^ 3 * ((I.h * R ^ 2 * U ^ 4) * (I.h * R' ^ 2 * U' ^ 4)))
    (by
      calc (N : ℝ) ^ 3 * ((I.h * R ^ 2 * U ^ 4) * (I.h * R' ^ 2 * U' ^ 4))
          ≤ (N : ℝ) ^ 3 * (4096 * ((I.h * (I.pr E back (Z y₀.1.1) (Z y₀.1.2)) ^ 2 * (I.pu E back (Z y₀.1.1) (Z y₀.1.2)) ^ 4) *
              (I.h * (I.pr E back (Z y₀.1.1) (Z y₀.2)) ^ 2 * (I.pu E back (Z y₀.1.1) (Z y₀.2)) ^ 4))) := hA
        _ = 4096 * ((N : ℝ) ^ 3 * ((I.h * (I.pr E back (Z y₀.1.1) (Z y₀.1.2)) ^ 2 * (I.pu E back (Z y₀.1.1) (Z y₀.1.2)) ^ 4) *
              (I.h * (I.pr E back (Z y₀.1.1) (Z y₀.2)) ^ 2 * (I.pu E back (Z y₀.1.1) (Z y₀.2)) ^ 4))) := by ring)
    hXW hpW hW₀ (mul_nonneg hC hLpos)
  -- assembly
  calc ∑ y ∈ (prcTripT E I back Z S d).filter (fun y => prcTripCell E I back Z y = c),
          I.h * I.pb E back (Z y.1.1) (Z y.1.2) * I.pb E back (Z y.1.1) (Z y.2) / I.pr E back (Z y.1.1) (Z y.1.2)
      ≤ ∑ _y ∈ (prcTripT E I back Z S d).filter (fun y => prcTripCell E I back Z y = c),
          32 * (I.h * I.pb E back (Z y₀.1.1) (Z y₀.1.2) * I.pb E back (Z y₀.1.1) (Z y₀.2) /
            I.pr E back (Z y₀.1.1) (Z y₀.1.2)) := Finset.sum_le_sum hw
    _ = (((prcTripT E I back Z S d).filter (fun y => prcTripCell E I back Z y = c)).card : ℝ) *
          (32 * (I.h * I.pb E back (Z y₀.1.1) (Z y₀.1.2) * I.pb E back (Z y₀.1.1) (Z y₀.2) /
            I.pr E back (Z y₀.1.1) (Z y₀.1.2))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * Λ ^ 2 * (O.card : ℝ)) * (32 * (I.h * I.pb E back (Z y₀.1.1) (Z y₀.1.2) * I.pb E back (Z y₀.1.1) (Z y₀.2) /
            I.pr E back (Z y₀.1.1) (Z y₀.1.2))) :=
        mul_le_mul_of_nonneg_right hcount (mul_nonneg (by norm_num) hW₀)
    _ = 96 * Λ ^ 2 * ((O.card : ℝ) * (I.h * I.pb E back (Z y₀.1.1) (Z y₀.1.2) * I.pb E back (Z y₀.1.1) (Z y₀.2) /
            I.pr E back (Z y₀.1.1) (Z y₀.1.2))) := by ring
    _ ≤ 96 * Λ ^ 2 * (4097 * (C * logScale N ^ m * B)) := mul_le_mul_of_nonneg_left hOf (by positivity)
    _ = 393312 * Λ ^ 2 * (C * logScale N ^ m * B) := by ring

end ChaosF.Proofs
