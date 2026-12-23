module

public import VPFPChaos.Hierarchy.Defs
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Group W: weight bracket bound (blueprint `HIERARCHY.md`, W1)

Lower bound of the interaction potential `I.g` on both geometries (the whole space: exact
Coulomb form; the torus: the singular part of `g_singular` near the origin, and compactness
away from the lattice), the elementary facts on the scales `rStarE`, `rd`, `Uij`, and the
weight bracket bound `weight_bracket_bound` (statement verbatim from the blueprint).

Main declarations: `g_lower`, `rStarE_nonneg`, `rd_nonneg`, `Uij_nonneg`, `rd_self`,
`weight_bracket_bound`.
-/

@[expose] public section

namespace VPFPChaos.Hierarchy

open CoulombCutoff MeasureTheory Metric Set Filter Topology
open VPFPChaos

/-- A nonzero lattice point has norm at least one. -/
theorem lattice_norm_ge (n : Pos) (hn : n ∈ Geometry.lattice) (h0 : n ≠ 0) : 1 ≤ ‖n‖ := by
  obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (by ext i; simpa using h i)
  obtain ⟨m, hm⟩ := hn i
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hi (by simp [hm])
  have h1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ m ^ 2 := by
      have := Int.one_le_abs hm0
      nlinarith [sq_abs m]
    exact_mod_cast this
  have h2 : (n i) ^ 2 ≤ ‖n‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have := Finset.single_le_sum (f := fun j => ‖n j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    simpa [Real.norm_eq_abs, sq_abs] using this
  have h3 : (1 : ℝ) ≤ ‖n‖ ^ 2 := by
    rw [hm] at h2
    exact le_trans h1 (by simpa [hm] using h2)
  nlinarith [norm_nonneg n]

/-- Every point is within `9/10` of a lattice point. -/
theorem exists_lattice_near (x : Pos) : ∃ n ∈ Geometry.lattice, ‖x - n‖ ≤ 9 / 10 := by
  let n : Pos := WithLp.toLp 2 (fun i : Fin 3 => (round (x i) : ℝ))
  have hn : n ∈ Geometry.lattice := fun i => ⟨round (x i), rfl⟩
  refine ⟨n, hn, ?_⟩
  rw [EuclideanSpace.norm_eq]
  have hc : ∀ i, (x - n) i = x i - round (x i) := fun i => by simp [n]
  have hsum : ∑ i, ‖(x - n) i‖ ^ 2 ≤ 81 / 100 := by
    have hb : ∀ i, ‖(x - n) i‖ ^ 2 ≤ 1 / 4 := by
      intro i
      rw [hc, Real.norm_eq_abs, sq_abs]
      have h1 := abs_sub_round (x i)
      calc (x i - round (x i)) ^ 2 = |x i - round (x i)| ^ 2 := (sq_abs _).symm
        _ ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = 1 / 4 := by norm_num
    calc ∑ i, ‖(x - n) i‖ ^ 2 ≤ ∑ _i : Fin 3, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ => hb i
      _ = 3 / 4 := by simp; norm_num
      _ ≤ 81 / 100 := by norm_num
  rw [Real.sqrt_le_left (by norm_num)]
  linarith [hsum]


/-- Lower bound of the potential away from its singularities, on the torus. -/
theorem g_lower_torus (I : Interaction) (hT : I.geom = .torus) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Pos, 0 < Metric.infDist x I.geom.periods →
      -(I.c / Metric.infDist x I.geom.periods) - C ≤ I.g x := by
  obtain ⟨r, hr, h, hhD, hgh⟩ := I.g_singular hT
  have hsub : closedBall (0 : Pos) (r / 2) ⊆ ball 0 r := closedBall_subset_ball (by linarith)
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : Pos) (r / 2)).exists_bound_of_continuousOn
    (hhD.continuousOn.mono hsub)
  set K : Set Pos := closedBall (0 : Pos) (9 / 10) ∩ {y | r / 2 ≤ ‖y‖} with hKdef
  have hKc : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hgs : ContinuousOn I.g K := by
    have hs := I.g_smooth
    rw [hT] at hs
    refine hs.continuousOn.mono ?_
    intro y hy
    show y ∉ Geometry.lattice
    intro hyL
    have h9 : ‖y‖ ≤ 9 / 10 := by simpa using hy.1
    have hy0 : y ≠ 0 := by
      intro h0
      have : r / 2 ≤ 0 := by simpa [h0] using hy.2
      linarith
    have := lattice_norm_ge y hyL hy0
    linarith
  obtain ⟨M2, hM2⟩ := hKc.exists_bound_of_continuousOn hgs
  refine ⟨|M1| + |M2|, by positivity, fun x hx => ?_⟩
  have hL : Geometry.periods .torus = Geometry.lattice := rfl
  rw [hT] at hx ⊢
  rw [hL] at hx ⊢
  obtain ⟨n, hnL, hn9⟩ := exists_lattice_near x
  set y : Pos := x - n with hy
  have hgxy : I.g x = I.g y := by
    have := I.g_periodic hT y n hnL
    rw [sub_add_cancel] at this
    exact this
  have hd_le : Metric.infDist x Geometry.lattice ≤ ‖y‖ := by
    have := Metric.infDist_le_dist_of_mem (x := x) hnL
    rwa [dist_eq_norm] at this
  set d := Metric.infDist x Geometry.lattice with hd
  have hdpos : 0 < d := hx
  rw [hgxy]
  have hy_ne : y ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hd_le
    linarith
  have hypos : 0 < ‖y‖ := norm_pos_iff.2 hy_ne
  have hc : 0 < I.c := I.c_pos
  by_cases hA : ‖y‖ < r / 2
  · -- near the singularity: explicit formula
    have hyb : y ∈ ball (0 : Pos) r := by
      rw [mem_ball_zero_iff]; linarith
    have hgy := hgh y hyb hy_ne
    have hyc : y ∈ closedBall (0 : Pos) (r / 2) := by
      rw [mem_closedBall_zero_iff]; linarith
    have hhy := hM1 y hyc
    have hε : -1 ≤ I.ε := by rcases I.ε_eq with h | h <;> linarith
    have hcn : 0 ≤ I.c / ‖y‖ := by positivity
    have h1 : -(I.c / ‖y‖) ≤ I.ε * I.c / ‖y‖ := by
      rw [show I.ε * I.c / ‖y‖ = I.ε * (I.c / ‖y‖) by ring]
      nlinarith
    have h2 : I.c / ‖y‖ ≤ I.c / d := div_le_div_of_nonneg_left hc.le hdpos hd_le
    have h3 : |h y| ≤ |M1| := by
      have := hhy
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_abs_self M1)
    have h4 : -|M1| ≤ h y := by linarith [neg_abs_le (h y)]
    rw [hgy]
    have := abs_nonneg M2
    linarith
  · -- away from the singularities: bounded on the compact set `K`
    push Not at hA
    have hyK : y ∈ K := ⟨by rw [mem_closedBall_zero_iff]; exact hn9, hA⟩
    have hb := hM2 y hyK
    rw [Real.norm_eq_abs] at hb
    have hcd : 0 ≤ I.c / d := by positivity
    have := (abs_le.mp hb).1
    have : -(I.c / d) - (|M1| + |M2|) ≤ I.g y := by
      have : |M2| ≥ 0 := abs_nonneg _
      have : M1 ≤ |M1| := le_abs_self M1
      linarith [abs_le.mp hb, abs_nonneg M1, le_abs_self M2]
    exact this


/-- Lower bound of the potential on both geometries. -/
theorem g_lower (I : Interaction) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Pos, 0 < Metric.infDist x I.geom.periods →
      -(I.c / Metric.infDist x I.geom.periods) - C ≤ I.g x := by
  by_cases hG : I.geom = .whole
  · refine ⟨0, le_rfl, fun x hx => ?_⟩
    have hp : I.geom.periods = {0} := by rw [hG]; rfl
    rw [hp, Metric.infDist_singleton, dist_zero_right] at hx ⊢
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    rw [I.g_whole hG x hx0]
    have hε : -1 ≤ I.ε := by rcases I.ε_eq with h | h <;> linarith
    have hcn : 0 ≤ I.c / ‖x‖ := by have := I.c_pos; positivity
    have h1 : -(I.c / ‖x‖) ≤ I.ε * I.c / ‖x‖ := by
      rw [show I.ε * I.c / ‖x‖ = I.ε * (I.c / ‖x‖) by ring]
      nlinarith
    linarith
  · have key : ∀ G : Geometry, G ≠ .whole → G = .torus := by
      intro G h
      cases G
      · exact absurd rfl h
      · rfl
    exact g_lower_torus I (key _ hG)

/-- The cutoff radius `r_*` of the scales is nonnegative for `N ≥ 1`. -/
theorem rStarE_nonneg (N : ℕ) [NeZero N] (ε : ℝ) : 0 ≤ rStarE N ε := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hN1
  unfold rStarE rStar
  split_ifs
  · exact inv_nonneg.2 (mul_nonneg (by positivity) (sq_nonneg _))
  · exact inv_nonneg.2 (mul_nonneg (by positivity) hlog)

/-- The distance `rd` is nonnegative. -/
theorem rd_nonneg (G : Geometry) (x y : Pos) : 0 ≤ rd G x y := Metric.infDist_nonneg

/-- The row weight `Uij` is nonnegative. -/
theorem Uij_nonneg (G : Geometry) (N : ℕ) (x y : Pos) : 0 ≤ Uij G N x y :=
  inv_nonneg.2 (mul_nonneg (Nat.cast_nonneg _) (rd_nonneg G x y))

/-- The distance from a point to itself vanishes. -/
theorem rd_self (G : Geometry) (x : Pos) : rd G x x = 0 := by
  unfold rd
  rw [sub_self]
  have h0 : (0 : Pos) ∈ G.periods := by
    cases G
    · exact Set.mem_singleton _
    · exact fun i => ⟨0, by simp⟩
  exact Metric.infDist_zero_of_mem h0


/-- **W1. The bracket of `eq:test`** (blueprint `HIERARCHY.md`, statement verbatim). -/
theorem weight_bracket_bound (I : Interaction) (A Cs l0 κ : ℝ)
    (hl0 : 0 < l0) (h2c : 2 * I.c * l0 ≤ 1) (hκ : (4 * I.σ + 2 * 256) * l0 + 1 ≤ κ) (hCs : 2 * I.c * κ * l0 ≤ 256 * Cs) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ (N : ℕ) [NeZero N] {k : ℕ} (hk : 0 < k) (hkN : k ≤ N),
      ∀ (t : ℝ), 0 ≤ t → t ≤ Real.log 2 / κ → ∀ (z : Fin k → Phase),
      (∀ i j, i ≠ j → rStarE N I.ε < rd I.geom (z i).1 (z j).1) →
      (∀ i, ∑ j ∈ Finset.univ.erase i, (if Rr N ≤ rd I.geom (z i).1 (z j).1 then Uij I.geom N (z i).1 (z j).1 else 0) ≤ 1 + A) →
      (∀ i j j', j ≠ i → j' ≠ i → j ≠ j' → ¬ (rd I.geom (z i).1 (z j).1 ≤ Rr N ∧ rd I.geom (z i).1 (z j').1 ≤ Rr N)) →
      (-(κ * lam l0 κ t) * Hk I N z
        + (6 * I.σ * lam l0 κ t) * k + (4 * I.σ * lam l0 κ t ^ 2 + 2 * 256 * lam l0 κ t ^ 2) * ∑ i, ‖(z i).2‖ ^ 2
        + ∑ i, ‖(z i).2‖ - 256 * Wk I.geom N k Cs z) ≤ Cb * k := by
  obtain ⟨C, hC0, hgC⟩ := g_lower I
  have hσ := I.σ_pos
  have hc := I.c_pos
  have hκ0' : 0 ≤ (4 * I.σ + 2 * 256) * l0 := mul_nonneg (by linarith) hl0.le
  have hκ0 : 0 < κ := by linarith
  refine ⟨1 / (2 * l0) + 6 * I.σ * l0 + 2 * κ * l0 * C + 2 * I.c * κ * l0 * |1 + A|, ?_, ?_⟩
  · have h1 : 0 ≤ 1 / (2 * l0) := by positivity
    have h2 : 0 ≤ 6 * I.σ * l0 := by positivity
    have h3 : 0 ≤ 2 * κ * l0 * C :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hκ0.le) hl0.le) hC0
    have h4 : 0 ≤ 2 * I.c * κ * l0 * |1 + A| :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hc.le) hκ0.le) hl0.le) (abs_nonneg _)
    exact add_nonneg (add_nonneg (add_nonneg h1 h2) h3) h4
  intro N _ k hk hkN t ht0 htκ z hpair hrow _hmatch
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hkN' : (k : ℝ) ≤ N := by exact_mod_cast hkN
  have hkpos : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hRr : 0 < Rr N := Real.rpow_pos_of_pos hNpos _
  -- the time profile
  have hexp1 : Real.exp (-κ * t) ≤ 1 := Real.exp_le_one_iff.2 (by
    have := mul_nonneg hκ0.le ht0; linarith)
  have hκt : κ * t ≤ Real.log 2 := by
    rw [le_div_iff₀ hκ0] at htκ
    linarith
  have hexp2 : 1 / 2 ≤ Real.exp (-κ * t) := by
    have h := Real.exp_le_exp.2 (show -Real.log 2 ≤ -κ * t by linarith)
    rw [Real.exp_neg, Real.exp_log two_pos] at h
    linarith [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
  have hlm1 : l0 / 2 ≤ lam l0 κ t := by
    unfold lam
    have := mul_le_mul_of_nonneg_left hexp2 hl0.le
    linarith
  have hlm2 : lam l0 κ t ≤ l0 := by
    unfold lam
    exact mul_le_of_le_one_right hl0.le hexp1
  have hlmpos : 0 < lam l0 κ t := by linarith
  set lm := lam l0 κ t with hlmdef
  -- the energy and its pair part
  set S := ∑ i, ‖(z i).2‖ ^ 2 with hSdef
  set V := ∑ i, ‖(z i).2‖ with hVdef
  set D := ∑ i, ∑ j, (if i < j then I.g ((z i).1 - (z j).1) else 0) with hDdef
  have hHk : Hk I N z = S + 2 / (N : ℝ) * D := rfl
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hpairb : ∀ i j : Fin k,
      -(if i < j then 2 * I.c * Uij I.geom N (z i).1 (z j).1 + 2 * C / N else 0)
        ≤ 2 / (N : ℝ) * (if i < j then I.g ((z i).1 - (z j).1) else 0) := by
    intro i j
    by_cases h : i < j
    · simp only [if_pos h]
      have hr : 0 < rd I.geom (z i).1 (z j).1 :=
        lt_of_le_of_lt (rStarE_nonneg N I.ε) (hpair i j h.ne)
      have hg := hgC _ hr
      have h2N : 0 ≤ 2 / (N : ℝ) := by positivity
      have key : 2 / (N : ℝ) * (-(I.c / Metric.infDist ((z i).1 - (z j).1) I.geom.periods) - C)
          = -(2 * I.c * Uij I.geom N (z i).1 (z j).1 + 2 * C / N) := by
        simp only [Uij, rd]
        field_simp
        ring
      have := mul_le_mul_of_nonneg_left hg h2N
      rw [key] at this
      exact this
    · simp [h]
  have hsumD : -(∑ i, ∑ j, (if i < j then 2 * I.c * Uij I.geom N (z i).1 (z j).1 + 2 * C / N else 0))
      ≤ 2 / (N : ℝ) * D := by
    calc -(∑ i, ∑ j, (if i < j then 2 * I.c * Uij I.geom N (z i).1 (z j).1 + 2 * C / N else 0))
        = ∑ i, ∑ j, -(if i < j then 2 * I.c * Uij I.geom N (z i).1 (z j).1 + 2 * C / N else 0) := by
          simp [Finset.sum_neg_distrib]
      _ ≤ ∑ i, ∑ j, 2 / (N : ℝ) * (if i < j then I.g ((z i).1 - (z j).1) else 0) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpairb i j
      _ = 2 / (N : ℝ) * D := by simp [hDdef, Finset.mul_sum]
  -- splitting the pair sums
  set X := ∑ i, ∑ j, (if i < j then Uij I.geom N (z i).1 (z j).1 else 0) with hXdef
  set P : ℝ := ∑ i : Fin k, ∑ j : Fin k, (if i < j then (1 : ℝ) else 0) with hPdef
  have hterm : ∀ i j : Fin k, (if i < j then 2 * I.c * Uij I.geom N (z i).1 (z j).1 + 2 * C / N else 0)
      = 2 * I.c * (if i < j then Uij I.geom N (z i).1 (z j).1 else 0)
        + 2 * C / N * (if i < j then (1 : ℝ) else 0) := fun i j => by
    split_ifs <;> ring
  have hF : ∑ i, ∑ j, (if i < j then 2 * I.c * Uij I.geom N (z i).1 (z j).1 + 2 * C / N else 0)
      = 2 * I.c * X + 2 * C / N * P := by
    rw [hXdef, hPdef]
    simp only [hterm, Finset.sum_add_distrib, Finset.mul_sum]
  have hP : P ≤ (k : ℝ) * k := by
    have : P ≤ ∑ _i : Fin k, ∑ _j : Fin k, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by split_ifs <;> norm_num
    simpa [Finset.sum_const, Finset.card_univ] using this
  have hPk : 2 * C / N * P ≤ 2 * C * k := by
    have hkN2 : (k : ℝ) / N ≤ 1 := (div_le_one hNpos).2 hkN'
    have h2C : 0 ≤ 2 * C / N := by positivity
    calc 2 * C / N * P ≤ 2 * C / N * ((k : ℝ) * k) := mul_le_mul_of_nonneg_left hP h2C
      _ = 2 * C * k * ((k : ℝ) / N) := by ring
      _ ≤ 2 * C * k * 1 := mul_le_mul_of_nonneg_left hkN2
          (mul_nonneg (mul_nonneg zero_le_two hC0) hkpos)
      _ = 2 * C * k := mul_one _
  have hκl : 0 ≤ κ * lm := mul_nonneg hκ0.le hlmpos.le
  have hT1 : -(κ * lm) * Hk I N z ≤ -(κ * lm) * S + 2 * I.c * κ * lm * X + 2 * κ * l0 * C * k := by
    rw [hHk]
    have h := mul_le_mul_of_nonneg_left hsumD hκl
    rw [hF] at h
    have hPb : κ * lm * (2 * C / N * P) ≤ κ * lm * (2 * C * k) :=
      mul_le_mul_of_nonneg_left hPk hκl
    have hlC : κ * lm * (2 * C * k) ≤ κ * l0 * (2 * C * k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlm2 hκ0.le)
        (mul_nonneg (mul_nonneg zero_le_two hC0) hkpos)
    linarith
  -- the split of `X` into the part below and above the radius `R`
  set X1 := ∑ i, ∑ j, (if i < j ∧ rd I.geom (z i).1 (z j).1 ≤ Rr N then Uij I.geom N (z i).1 (z j).1 else 0) with hX1def
  set X2 := ∑ i, ∑ j, (if i < j ∧ ¬ (rd I.geom (z i).1 (z j).1 ≤ Rr N) then Uij I.geom N (z i).1 (z j).1 else 0) with hX2def
  have hsplit : X = X1 + X2 := by
    rw [hXdef, hX1def, hX2def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : i < j <;> by_cases h2 : rd I.geom (z i).1 (z j).1 ≤ Rr N <;> simp [h1, h2]
  have hWk : Wk I.geom N k Cs z = Cs * X1 := rfl
  have hX1nn : 0 ≤ X1 := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
    split_ifs
    · exact Uij_nonneg _ _ _ _
    · exact le_rfl
  have hX2 : X2 ≤ k * (1 + A) := by
    have hY : ∀ i : Fin k, ∑ j, (if Rr N ≤ rd I.geom (z i).1 (z j).1 then Uij I.geom N (z i).1 (z j).1 else 0)
        ≤ 1 + A := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hii : (if Rr N ≤ rd I.geom (z i).1 (z i).1 then Uij I.geom N (z i).1 (z i).1 else 0) = 0 := by
        rw [rd_self, if_neg (not_le.2 (by linarith))]
      rw [hii, zero_add]
      exact hrow i
    calc X2 ≤ ∑ i, ∑ j, (if Rr N ≤ rd I.geom (z i).1 (z j).1 then Uij I.geom N (z i).1 (z j).1 else 0) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          by_cases h : i < j ∧ ¬ (rd I.geom (z i).1 (z j).1 ≤ Rr N)
          · rw [if_pos h, if_pos (le_of_lt (not_le.1 h.2))]
          · rw [if_neg h]
            split_ifs
            · exact Uij_nonneg _ _ _ _
            · exact le_rfl
      _ ≤ ∑ _i : Fin k, (1 + A) := Finset.sum_le_sum fun i _ => hY i
      _ = k * (1 + A) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- the kinetic part
  have hkin_each : ∀ i : Fin k, ‖(z i).2‖ - lm * ‖(z i).2‖ ^ 2 ≤ 1 / (2 * l0) := by
    intro i
    have ha : 0 ≤ ‖(z i).2‖ := norm_nonneg _
    have hlo : (l0 / 2) * ‖(z i).2‖ ^ 2 ≤ lm * ‖(z i).2‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hlm1 (sq_nonneg _)
    have hq : 0 ≤ (l0 / 2) * (‖(z i).2‖ - 1 / l0) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hd : (l0 / 2) * (‖(z i).2‖ - 1 / l0) ^ 2 = (l0 / 2) * ‖(z i).2‖ ^ 2 - ‖(z i).2‖ + 1 / (2 * l0) := by
      field_simp
      ring
    rw [hd] at hq
    linarith
  have hkin : V - lm * S ≤ 1 / (2 * l0) * k := by
    calc V - lm * S = ∑ i, (‖(z i).2‖ - lm * ‖(z i).2‖ ^ 2) := by
          rw [hVdef, hSdef, Finset.sum_sub_distrib, Finset.mul_sum]
      _ ≤ ∑ _i : Fin k, 1 / (2 * l0) := Finset.sum_le_sum fun i _ => hkin_each i
      _ = 1 / (2 * l0) * k := by simp [Finset.sum_const, mul_comm]
  -- the `S`-coefficient
  have hSterm : (4 * I.σ * lm ^ 2 + 2 * 256 * lm ^ 2) * S - κ * lm * S ≤ -(lm * S) := by
    have hcoef : 0 ≤ 4 * I.σ + 2 * 256 := by linarith
    have hm : 0 ≤ κ - (4 * I.σ + 2 * 256) * lm - 1 := by
      have := mul_le_mul_of_nonneg_left hlm2 hcoef
      linarith
    have hid : -(lm * S) - ((4 * I.σ * lm ^ 2 + 2 * 256 * lm ^ 2) * S - κ * lm * S)
        = (lm * S) * (κ - (4 * I.σ + 2 * 256) * lm - 1) := by ring
    have hnn := mul_nonneg (mul_nonneg hlmpos.le hS0) hm
    linarith
  have hT2 : 6 * I.σ * lm * k ≤ 6 * I.σ * l0 * k :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlm2 (by linarith)) hkpos
  -- the flux part
  have h2cκ : 0 ≤ 2 * I.c * κ := mul_nonneg (mul_nonneg zero_le_two hc.le) hκ0.le
  have hlm3 : 2 * I.c * κ * lm ≤ 256 * Cs :=
    (mul_le_mul_of_nonneg_left hlm2 h2cκ).trans (by linarith [hCs])
  have hA2 : 2 * I.c * κ * lm * X2 ≤ 2 * I.c * κ * lm * (k * (1 + A)) :=
    mul_le_mul_of_nonneg_left hX2 (mul_nonneg h2cκ hlmpos.le)
  have hA3 : 2 * I.c * κ * lm * (k * (1 + A)) ≤ 2 * I.c * κ * l0 * (k * |1 + A|) := by
    have hY : (k : ℝ) * (1 + A) ≤ |(k : ℝ) * (1 + A)| := le_abs_self _
    have hab : |(k : ℝ) * (1 + A)| = k * |1 + A| := by rw [abs_mul, abs_of_nonneg hkpos]
    calc 2 * I.c * κ * lm * (k * (1 + A)) ≤ 2 * I.c * κ * lm * |(k : ℝ) * (1 + A)| :=
          mul_le_mul_of_nonneg_left hY (mul_nonneg h2cκ hlmpos.le)
      _ ≤ 2 * I.c * κ * l0 * |(k : ℝ) * (1 + A)| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlm2 h2cκ) (abs_nonneg _)
      _ = 2 * I.c * κ * l0 * (k * |1 + A|) := by rw [hab]
  have hA4 : (2 * I.c * κ * lm - 256 * Cs) * X1 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hX1nn
  have hflux : 2 * I.c * κ * lm * X - 256 * (Cs * X1) ≤ 2 * I.c * κ * l0 * (k * |1 + A|) := by
    rw [hsplit]
    linarith
  rw [hWk]
  linarith [hT1, hT2, hSterm, hkin, hflux, hPk]


end VPFPChaos.Hierarchy
