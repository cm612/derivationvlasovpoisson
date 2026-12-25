module

public import ChaosF.Section4.Proofs.PrcCellD

/-! # Part F, Section 4: the sum of the pair prices by dyadic cells (`S:prices`)

Proof of `prc_cell_sum_pairs`: the pairs are split by their cells; in one cell all prices are at most
`32` times the price of a representative `(i₀,j₀)`, the pairs of the cell meet the covering set `O` of the
representative (at most `2Λ|O|` of them), and `|O| f₀ ≤ 65 C L^m B` by the bounds of the representative. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open ChaosF
open Finset

/-- The sum of the pair prices over one cell is at most `4160 Λ C L^m B`. -/
theorem prc_cell_pair_cell_bound {N : ℕ} {E : Env} {I : Step N} {back : Bool} {Z : Config N} {C : ℝ} {m : ℕ}
    (hs : PrcCellScales E I) (hC : 0 ≤ C) (hcov : PrcPairAt E I back Z C m) (hdp : dPlus I.h N ≤ I.h)
    (S : Finset (Fin N)) (Λ B : ℝ) (hΛ : 0 ≤ Λ) (hB : 0 ≤ B)
    (hsp : ∀ i ∈ S, ‖(Z i).2‖ ≤ logScale N ^ 2)
    (hdeg : ∀ i ∈ S, (((S.erase i).filter fun j => I.near E back (Z i) (Z j)).card : ℝ) ≤ Λ)
    (hX : ∀ r u, PrcAdm E I I.h r u → (charge N / (r * u)) ^ 2 / u * ((N : ℝ) ^ 2 * (I.h * r ^ 2 * u ^ 4)) ≤ B)
    (hp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → I.near E back (Z i) (Z j) →
      I.pb E back (Z i) (Z j) ^ 2 / I.pu E back (Z i) (Z j) * likelihoodScale N ≤ B)
    (c : ℕ × ℕ) :
    ∑ x ∈ (prcPairT E I back Z S).filter (fun x => prcPairCell E I back Z x = c),
        I.pb E back (Z x.1) (Z x.2) ^ 2 / I.pu E back (Z x.1) (Z x.2)
      ≤ 4160 * Λ * (C * logScale N ^ m * B) := by
  classical
  have hN := hs.two_le
  have hL := prc_logScale_ge_one hN
  have hh := hs.h_pos
  have hLpos : 0 ≤ logScale N ^ m := pow_nonneg (by linarith) _
  have hCL : 0 ≤ C * logScale N ^ m := mul_nonneg hC hLpos
  have hεpos : 0 < E.ε N := lt_of_lt_of_le (inv_pos.2 (by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith)) hs.eps_lower
  have hK : 0 ≤ 4160 * Λ * (C * logScale N ^ m * B) :=
    mul_nonneg (mul_nonneg (by norm_num) hΛ) (mul_nonneg hCL hB)
  by_cases hne : ((prcPairT E I back Z S).filter (fun x => prcPairCell E I back Z x = c)).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
    exact hK
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨hx₀T, hx₀c⟩ := Finset.mem_filter.1 hx₀
  obtain ⟨hi₀, hj₀, hne₀, hnear₀⟩ := prc_cell_mem E I back Z S x₀ hx₀T
  have hpr₀h : I.pr E back (Z x₀.1) (Z x₀.2) ≤ I.h := hnear₀.trans hdp
  obtain ⟨f1, f2, f3⟩ := prc_cell_pair_facts hs (Z x₀.1) (Z x₀.2) (hsp _ hi₀) (hsp _ hj₀) hpr₀h
  have hpr₀pos : 0 < I.pr E back (Z x₀.1) (Z x₀.2) := lt_of_lt_of_le hεpos f1
  have hpu₀pos : 0 < I.pu E back (Z x₀.1) (Z x₀.2) := lt_of_lt_of_le (div_pos hpr₀pos hh) f2
  have hf₀ : 0 ≤ I.pb E back (Z x₀.1) (Z x₀.2) ^ 2 / I.pu E back (Z x₀.1) (Z x₀.2) :=
    div_nonneg (sq_nonneg _) hpu₀pos.le
  -- the covering set of the representative
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = min (2 * I.pu E back (Z x₀.1) (Z x₀.2)) (2 * logScale N ^ 2) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = min (2 * I.pr E back (Z x₀.1) (Z x₀.2)) (I.h * U) := ⟨_, rfl⟩
  obtain ⟨hR1, hR2, hR3, hU3⟩ := prc_cell_RU hs f1 hpr₀h f2 hU hR
  obtain ⟨O, hOc, hOcov⟩ := hcov R U hR1 hR2 hR3 hU3
  have hR0 : 0 ≤ R := by linarith
  have hU0 : 0 ≤ U := by rw [hU]; exact le_min (by linarith) (by positivity)
  -- the cell bounds of a pair of the cell
  have hbnd : ∀ x ∈ (prcPairT E I back Z S).filter (fun x => prcPairCell E I back Z x = c),
      (I.pr E back (Z x.1) (Z x.2) ≤ 2 * I.pr E back (Z x₀.1) (Z x₀.2) ∧
        I.pr E back (Z x₀.1) (Z x₀.2) ≤ 2 * I.pr E back (Z x.1) (Z x.2)) ∧
      (I.pu E back (Z x.1) (Z x.2) ≤ 2 * I.pu E back (Z x₀.1) (Z x₀.2) ∧
        I.pu E back (Z x₀.1) (Z x₀.2) ≤ 2 * I.pu E back (Z x.1) (Z x.2)) := by
    intro x hx
    obtain ⟨hxT, hxc⟩ := Finset.mem_filter.1 hx
    obtain ⟨hx1, hx2, _, hxn⟩ := prc_cell_mem E I back Z S x hxT
    have hpr_h : I.pr E back (Z x.1) (Z x.2) ≤ I.h := hxn.trans hdp
    obtain ⟨g1, g2, _⟩ := prc_cell_pair_facts hs (Z x.1) (Z x.2) (hsp _ hx1) (hsp _ hx2) hpr_h
    have hcx : prcPairCell E I back Z x = prcPairCell E I back Z x₀ := hxc.trans hx₀c.symm
    simp only [prcPairCell, Prod.mk.injEq] at hcx
    obtain ⟨c1, c2⟩ := hcx
    have hb1 := prc_cell_bounds hεpos g1 f1 c1
    have hεh_x : E.ε N / I.h ≤ I.pr E back (Z x.1) (Z x.2) / I.h := by gcongr
    have hεh_0 : E.ε N / I.h ≤ I.pr E back (Z x₀.1) (Z x₀.2) / I.h := by gcongr
    have hb2 := prc_cell_bounds (div_pos hεpos hh) (le_trans hεh_x g2) (le_trans hεh_0 f2) c2
    exact ⟨hb1, hb2⟩
  -- the pairs of the cell meet `O`
  have hmeet : ∀ x ∈ (prcPairT E I back Z S).filter (fun x => prcPairCell E I back Z x = c),
      x.1 ∈ O ∨ x.2 ∈ O := by
    intro x hx
    obtain ⟨hxT, _⟩ := Finset.mem_filter.1 hx
    obtain ⟨hx1, hx2, hxne, hxn⟩ := prc_cell_mem E I back Z S x hxT
    have hpr_h : I.pr E back (Z x.1) (Z x.2) ≤ I.h := hxn.trans hdp
    obtain ⟨hb1, hb2⟩ := hbnd x hx
    have hpuU : I.pu E back (Z x.1) (Z x.2) ≤ U := by
      rw [hU]
      exact le_min hb2.1 (prc_cell_pu_le E I back (Z x.1) (Z x.2) hL hh hpr_h (hsp _ hx1) (hsp _ hx2))
    have hprR : I.pr E back (Z x.1) (Z x.2) ≤ R := by
      rw [hR]
      apply le_min hb1.1
      exact le_trans (prc_cell_pr_le_pu I E back (Z x.1) (Z x.2) hh)
        (mul_le_mul_of_nonneg_left hpuU hh.le)
    exact hOcov x.1 x.2 hxne (hsp _ hx1) (hsp _ hx2) hprR hpuU
  -- the count of the pairs of the cell
  have hcount : ((((prcPairT E I back Z S).filter (fun x => prcPairCell E I back Z x = c)).card : ℕ) : ℝ)
      ≤ 2 * Λ * (O.card : ℝ) := by
    have hc1 : ((prcPairT E I back Z S).filter (fun x => prcPairCell E I back Z x = c)).card ≤
        (((S ×ˢ S).filter fun p => (p.1 ≠ p.2 ∧ I.near E back (Z p.1) (Z p.2)) ∧
          (p.1 ∈ O ∨ p.2 ∈ O))).card := by
      apply Finset.card_le_card_of_injOn (fun x : Σ _ : Fin N, Fin N => (x.1, x.2))
      · intro x hx
        have hx' := Finset.mem_coe.1 hx
        obtain ⟨hx1, hx2, hxne, hxn⟩ := prc_cell_mem E I back Z S x (Finset.mem_filter.1 hx').1
        rw [Finset.mem_coe]
        exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx1, hx2⟩, ⟨hxne, hxn⟩, hmeet x hx'⟩
      · intro x hx y hy hxy
        simp only [Prod.mk.injEq] at hxy
        exact Sigma.ext hxy.1 (heq_of_eq hxy.2)
    have hdeg' : ∀ x ∈ S, ((S.filter fun y => (x ≠ y ∧ I.near E back (Z x) (Z y))).card : ℝ) ≤ Λ := by
      intro x hx
      have e : S.filter (fun y => (x ≠ y ∧ I.near E back (Z x) (Z y))) =
          (S.erase x).filter (fun y => I.near E back (Z x) (Z y)) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨Ne.symm h2, h1⟩, h3⟩, fun ⟨⟨h2, h1⟩, h3⟩ => ⟨h1, Ne.symm h2, h3⟩⟩
      rw [e]
      exact hdeg x hx
    have hc2 := prc_pair_meet_count S (fun x y => x ≠ y ∧ I.near E back (Z x) (Z y)) Λ hΛ
      (fun x y h => ⟨Ne.symm h.1, prc_cell_near_symm I E back (Z x) (Z y) h.2⟩) hdeg' O
    have hc3 : ((((prcPairT E I back Z S).filter (fun x => prcPairCell E I back Z x = c)).card : ℕ) : ℝ) ≤
        ((((S ×ˢ S).filter fun p => (p.1 ≠ p.2 ∧ I.near E back (Z p.1) (Z p.2)) ∧
          (p.1 ∈ O ∨ p.2 ∈ O))).card : ℝ) := by exact_mod_cast hc1
    exact hc3.trans hc2
  -- the prices of the cell
  have hsum_le : ∀ x ∈ (prcPairT E I back Z S).filter (fun x => prcPairCell E I back Z x = c),
      I.pb E back (Z x.1) (Z x.2) ^ 2 / I.pu E back (Z x.1) (Z x.2) ≤
        32 * (I.pb E back (Z x₀.1) (Z x₀.2) ^ 2 / I.pu E back (Z x₀.1) (Z x₀.2)) := by
    intro x hx
    obtain ⟨hxT, _⟩ := Finset.mem_filter.1 hx
    obtain ⟨hx1, hx2, _, hxn⟩ := prc_cell_mem E I back Z S x hxT
    have hpr_h : I.pr E back (Z x.1) (Z x.2) ≤ I.h := hxn.trans hdp
    obtain ⟨g1, g2, _⟩ := prc_cell_pair_facts hs (Z x.1) (Z x.2) (hsp _ hx1) (hsp _ hx2) hpr_h
    obtain ⟨hb1, hb2⟩ := hbnd x hx
    have hpr_pos : 0 < I.pr E back (Z x.1) (Z x.2) := lt_of_lt_of_le hεpos g1
    have hpu_pos : 0 < I.pu E back (Z x.1) (Z x.2) := lt_of_lt_of_le (div_pos hpr_pos hh) g2
    exact prc_cell_w2 (q := charge N) hpr_pos hpu_pos hpr₀pos hpu₀pos hb1.2 hb2.2
  -- the bound on `|O| f₀`
  have hOf : (O.card : ℝ) * (I.pb E back (Z x₀.1) (Z x₀.2) ^ 2 / I.pu E back (Z x₀.1) (Z x₀.2)) ≤
      65 * (C * logScale N ^ m * B) := by
    have hadm : PrcAdm E I I.h (I.pr E back (Z x₀.1) (Z x₀.2)) (I.pu E back (Z x₀.1) (Z x₀.2)) :=
      ⟨f1, hpr₀h, f2, f3⟩
    have hXf : I.pb E back (Z x₀.1) (Z x₀.2) ^ 2 / I.pu E back (Z x₀.1) (Z x₀.2) *
        ((N : ℝ) ^ 2 * (I.h * (I.pr E back (Z x₀.1) (Z x₀.2)) ^ 2 * (I.pu E back (Z x₀.1) (Z x₀.2)) ^ 4)) ≤ B :=
      hX _ _ hadm
    have hpf : I.pb E back (Z x₀.1) (Z x₀.2) ^ 2 / I.pu E back (Z x₀.1) (Z x₀.2) *
        likelihoodScale N ≤ B := hp _ hi₀ _ hj₀ hne₀ hnear₀
    have hscale := prc_cell_scale_bound hh.le hR0 (by rw [hR]; exact min_le_left _ _) hU0
      (by rw [hU]; exact min_le_left _ _) hpr₀pos.le hpu₀pos.le (N := N)
    have hO1 : (O.card : ℝ) ≤ C * logScale N ^ m *
        (64 * ((N : ℝ) ^ 2 * (I.h * (I.pr E back (Z x₀.1) (Z x₀.2)) ^ 2 * (I.pu E back (Z x₀.1) (Z x₀.2)) ^ 4))
          + likelihoodScale N) := by
      refine hOc.trans (mul_le_mul_of_nonneg_left ?_ hCL)
      linarith
    calc (O.card : ℝ) * (I.pb E back (Z x₀.1) (Z x₀.2) ^ 2 / I.pu E back (Z x₀.1) (Z x₀.2))
        ≤ C * logScale N ^ m *
          (64 * ((N : ℝ) ^ 2 * (I.h * (I.pr E back (Z x₀.1) (Z x₀.2)) ^ 2 * (I.pu E back (Z x₀.1) (Z x₀.2)) ^ 4))
            + likelihoodScale N) * (I.pb E back (Z x₀.1) (Z x₀.2) ^ 2 / I.pu E back (Z x₀.1) (Z x₀.2)) :=
          mul_le_mul_of_nonneg_right hO1 hf₀
      _ = 64 * (C * logScale N ^ m) * (I.pb E back (Z x₀.1) (Z x₀.2) ^ 2 / I.pu E back (Z x₀.1) (Z x₀.2) *
            ((N : ℝ) ^ 2 * (I.h * (I.pr E back (Z x₀.1) (Z x₀.2)) ^ 2 * (I.pu E back (Z x₀.1) (Z x₀.2)) ^ 4)))
          + (C * logScale N ^ m) * (I.pb E back (Z x₀.1) (Z x₀.2) ^ 2 / I.pu E back (Z x₀.1) (Z x₀.2) *
            likelihoodScale N) := by ring
      _ ≤ 64 * (C * logScale N ^ m) * B + (C * logScale N ^ m) * B :=
          add_le_add (mul_le_mul_of_nonneg_left hXf (by positivity)) (mul_le_mul_of_nonneg_left hpf hCL)
      _ = 65 * (C * logScale N ^ m * B) := by ring
  -- assembly
  calc ∑ x ∈ (prcPairT E I back Z S).filter (fun x => prcPairCell E I back Z x = c),
          I.pb E back (Z x.1) (Z x.2) ^ 2 / I.pu E back (Z x.1) (Z x.2)
      ≤ ∑ _x ∈ (prcPairT E I back Z S).filter (fun x => prcPairCell E I back Z x = c),
          32 * (I.pb E back (Z x₀.1) (Z x₀.2) ^ 2 / I.pu E back (Z x₀.1) (Z x₀.2)) :=
        Finset.sum_le_sum hsum_le
    _ = (((prcPairT E I back Z S).filter (fun x => prcPairCell E I back Z x = c)).card : ℝ) *
          (32 * (I.pb E back (Z x₀.1) (Z x₀.2) ^ 2 / I.pu E back (Z x₀.1) (Z x₀.2))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Λ * (O.card : ℝ)) * (32 * (I.pb E back (Z x₀.1) (Z x₀.2) ^ 2 / I.pu E back (Z x₀.1) (Z x₀.2))) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = 64 * Λ * ((O.card : ℝ) * (I.pb E back (Z x₀.1) (Z x₀.2) ^ 2 / I.pu E back (Z x₀.1) (Z x₀.2))) := by ring
    _ ≤ 64 * Λ * (65 * (C * logScale N ^ m * B)) := mul_le_mul_of_nonneg_left hOf (by positivity)
    _ = 4160 * Λ * (C * logScale N ^ m * B) := by ring

variable {N : ℕ} {E : Env} {I : Step N} {back : Bool} {Z : Config N} {C : ℝ} {m : ℕ}

/-- **Sum of the pair prices.** -/
theorem prc_cell_sum_pairs_proof (hs : PrcCellScales E I) (hC : 0 ≤ C) (hcov : PrcPairAt E I back Z C m)
    (hdp : dPlus I.h N ≤ I.h) (S : Finset (Fin N)) (Λ B : ℝ) (hΛ : 0 ≤ Λ) (hB : 0 ≤ B)
    (hsp : ∀ i ∈ S, ‖(Z i).2‖ ≤ logScale N ^ 2)
    (hdeg : ∀ i ∈ S, (((S.erase i).filter fun j => I.near E back (Z i) (Z j)).card : ℝ) ≤ Λ)
    (hX : ∀ r u, PrcAdm E I I.h r u → (charge N / (r * u)) ^ 2 / u * ((N : ℝ) ^ 2 * (I.h * r ^ 2 * u ^ 4)) ≤ B)
    (hp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → I.near E back (Z i) (Z j) →
      I.pb E back (Z i) (Z j) ^ 2 / I.pu E back (Z i) (Z j) * likelihoodScale N ≤ B) :
    ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => I.near E back (Z i) (Z j)),
        I.pb E back (Z i) (Z j) ^ 2 / I.pu E back (Z i) (Z j)
      ≤ 10 ^ 6 * C * Λ * logScale N ^ (m + 2) * B := by
  classical
  have hN := hs.two_le
  have hL := prc_logScale_ge_one hN
  have hLpos : 0 ≤ logScale N ^ m := pow_nonneg (by linarith) _
  have hCL : 0 ≤ C * logScale N ^ m := mul_nonneg hC hLpos
  have hsum : ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => I.near E back (Z i) (Z j)),
      I.pb E back (Z i) (Z j) ^ 2 / I.pu E back (Z i) (Z j) =
      ∑ x ∈ prcPairT E I back Z S, I.pb E back (Z x.1) (Z x.2) ^ 2 / I.pu E back (Z x.1) (Z x.2) := by
    unfold prcPairT
    rw [Finset.sum_sigma']
  have hmaps : ∀ x ∈ prcPairT E I back Z S, prcPairCell E I back Z x ∈
      range (prcGrid N) ×ˢ range (prcGrid N) := by
    intro x hx
    obtain ⟨hx1, hx2, _, hxn⟩ := prc_cell_mem E I back Z S x hx
    have hpr_h : I.pr E back (Z x.1) (Z x.2) ≤ I.h := hxn.trans hdp
    obtain ⟨f1, f2, f3⟩ := prc_cell_pair_facts hs (Z x.1) (Z x.2) (hsp _ hx1) (hsp _ hx2) hpr_h
    obtain ⟨g1, g2⟩ := prc_cell_idx hs f1 hpr_h f2 f3
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨g1, g2⟩
  rw [hsum, ← Finset.sum_fiberwise_of_maps_to hmaps]
  have hK : 0 ≤ 4160 * Λ * (C * logScale N ^ m * B) :=
    mul_nonneg (mul_nonneg (by norm_num) hΛ) (mul_nonneg hCL hB)
  calc ∑ c ∈ range (prcGrid N) ×ˢ range (prcGrid N),
        ∑ x ∈ (prcPairT E I back Z S).filter (fun x => prcPairCell E I back Z x = c),
          I.pb E back (Z x.1) (Z x.2) ^ 2 / I.pu E back (Z x.1) (Z x.2)
      ≤ ∑ _c ∈ range (prcGrid N) ×ˢ range (prcGrid N), 4160 * Λ * (C * logScale N ^ m * B) :=
        Finset.sum_le_sum fun c _ => prc_cell_pair_cell_bound hs hC hcov hdp S Λ B hΛ hB hsp hdeg
          (fun r u h => hX r u h) hp c
    _ = ((prcGrid N * prcGrid N : ℕ) : ℝ) * (4160 * Λ * (C * logScale N ^ m * B)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_range]
    _ ≤ 16 * logScale N ^ 2 * (4160 * Λ * (C * logScale N ^ m * B)) := by
        apply mul_le_mul_of_nonneg_right _ hK
        have hn4 := prc_grid_le hL
        have hn0 : (0 : ℝ) ≤ prcGrid N := Nat.cast_nonneg _
        push_cast
        nlinarith
    _ = 10 ^ 6 * C * Λ * logScale N ^ (m + 2) * B * (66560 / 10 ^ 6) := by
        rw [pow_add]; ring
    _ ≤ 10 ^ 6 * C * Λ * logScale N ^ (m + 2) * B := by
        have hpos : 0 ≤ 10 ^ 6 * C * Λ * logScale N ^ (m + 2) * B := by
          have : 0 ≤ logScale N ^ (m + 2) := pow_nonneg (by linarith) _
          have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 10 ^ 6) hC) hΛ) this
          exact mul_nonneg this hB
        nlinarith

end ChaosF.Proofs
