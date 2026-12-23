module

public import VPFPChaos.Hierarchy.Weight

/-!
# Group F, geometry of the flux estimate (blueprint `HIERARCHY.md`, F1 step 1)

Lower bounds for the potential and for the energy increment when one particle is added:

* `g_lower_rep`: for `ε = 1` the potential is bounded below by a constant (no `-c/r` loss);
* `Hk_snoc`: splitting of the energy `H_{k+1}` of `Fin.snoc z yu` into `H_k z`, the new kinetic
  term and the new pair terms;
* `pair_lower_neg`, `pair_lower_pos`: lower bounds for the new pair terms, using the row bound
  (`Qf`, `1/(N r) ≤ Qf + 1` for `r > Rr N`), the matching condition (at most one neighbour within
  `Rr N`) and the cutoff `rStar` (for `ε = -1`);
* `Hk_diff_lower_neg`, `Hk_diff_lower_pos`: `H_{k+1} - H_k ≥ |u|² - C_A - 2cL 1_U(y)` (`ε = -1`)
  and `H_{k+1} - H_k ≥ |u|² - C_A` (`ε = 1`), where `U = {y : rd(x_h, y) < 1/N for some h}`.

Main declarations: `g_lower_rep`, `rd_comm`, `Qf_eq`, `inv_le_of_Rr_lt`, `Hk_snoc`,
`pair_lower_neg`, `pair_lower_pos`, `Hk_diff_lower_neg`, `Hk_diff_lower_pos`.
-/

@[expose] public section

namespace VPFPChaos.Hierarchy

open CoulombCutoff MeasureTheory Metric Set Filter Topology
open VPFPChaos

theorem g_lower_rep (I : Interaction) (hε : I.ε = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Pos, 0 < Metric.infDist x I.geom.periods → -C ≤ I.g x := by
  by_cases hG : I.geom = .whole
  · refine ⟨0, le_rfl, fun x hx => ?_⟩
    have hp : I.geom.periods = {0} := by rw [hG]; rfl
    rw [hp, Metric.infDist_singleton, dist_zero_right] at hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    rw [I.g_whole hG x hx0, hε]
    have : 0 ≤ I.c / ‖x‖ := by have := I.c_pos; positivity
    linarith [show 1 * I.c / ‖x‖ = I.c / ‖x‖ by ring]
  · have hT : I.geom = .torus := by
      cases h : I.geom
      · exact absurd h hG
      · rfl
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
    rw [hT, hL] at hx
    obtain ⟨n, hnL, hn9⟩ := exists_lattice_near x
    set y : Pos := x - n with hy
    have hgxy : I.g x = I.g y := by
      have := I.g_periodic hT y n hnL
      rw [sub_add_cancel] at this
      exact this
    rw [hgxy]
    by_cases hA : ‖y‖ < r / 2
    · have hyb : y ∈ ball (0 : Pos) r := by
        rw [mem_ball_zero_iff]; linarith
      have hy_ne : y ≠ 0 := by
        intro h0
        have hxn : x = n := by rw [hy] at h0; exact sub_eq_zero.1 h0
        rw [hxn] at hx
        have : Metric.infDist (n : Pos) Geometry.lattice = 0 :=
          Metric.infDist_zero_of_mem hnL
        linarith
      have hgy := hgh y hyb hy_ne
      have hyc : y ∈ closedBall (0 : Pos) (r / 2) := by
        rw [mem_closedBall_zero_iff]; linarith
      have hhy := hM1 y hyc
      rw [hgy, hε]
      have hcn : 0 ≤ I.c / ‖y‖ := by have := I.c_pos; positivity
      have h3 : |h y| ≤ |M1| := by
        have := hhy
        rw [Real.norm_eq_abs] at this
        exact this.trans (le_abs_self M1)
      have h4 : -|M1| ≤ h y := by linarith [neg_abs_le (h y)]
      rw [show (1:ℝ) * I.c / ‖y‖ = I.c / ‖y‖ by ring]
      linarith [abs_nonneg M1, abs_nonneg M2]
    · push Not at hA
      have hyK : y ∈ K := ⟨by rw [mem_closedBall_zero_iff]; exact hn9, hA⟩
      have hb := hM2 y hyK
      rw [Real.norm_eq_abs] at hb
      have := (abs_le.mp hb).1
      linarith [abs_nonneg M1, le_abs_self M2]

theorem rd_comm (G : Geometry) (x y : Pos) : rd G x y = rd G y x := by
  unfold rd
  have hneg : Neg.neg '' G.periods = G.periods := by
    cases G
    · ext w; simp [Geometry.periods]
    · ext w
      simp only [Geometry.periods, Set.mem_image, Geometry.lattice, Set.mem_setOf_eq]
      constructor
      · rintro ⟨v, hv, rfl⟩ i
        obtain ⟨n, hn⟩ := hv i
        exact ⟨-n, by simp [hn]⟩
      · intro hw
        refine ⟨-w, ?_, by simp⟩
        intro i
        obtain ⟨n, hn⟩ := hw i
        exact ⟨-n, by simp [hn]⟩
  have hi : Metric.infDist (-(x - y)) (Neg.neg '' G.periods) = Metric.infDist (x - y) G.periods :=
    Metric.infDist_image isometry_neg
  rw [hneg] at hi
  rw [← hi, neg_sub]

theorem Qf_eq (N : ℕ) (a : ℝ) : Qf N a = ((max a (Dd N)) ^ 2)⁻¹ := by
  have hm : 0 ≤ max a (Dd N) :=
    le_trans (Real.rpow_nonneg (Nat.cast_nonneg _) _) (le_max_right _ _)
  unfold Qf
  rw [Real.rpow_neg hm, Real.rpow_two]

theorem Qf_nonneg (N : ℕ) (a : ℝ) : 0 ≤ Qf N a := by
  rw [Qf_eq]; positivity

theorem Dd_sq_le_Rr (N : ℕ) [NeZero N] : Dd N ^ 2 ≤ Rr N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  unfold Dd Rr
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  apply Real.rpow_le_rpow_of_exponent_le hN1
  norm_num

theorem Rr_pos_aux (N : ℕ) [NeZero N] : 0 < Rr N := by
  unfold Rr
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  exact Real.rpow_pos_of_pos (by linarith) _

theorem inv_le_of_Rr_lt (N : ℕ) [NeZero N] {a : ℝ} (ha : Rr N < a) :
    1 / (N * a) ≤ (Qf N a + 1) / N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hNpos : (0 : ℝ) < N := by linarith
  have hQ : 0 ≤ Qf N a := Qf_nonneg N a
  have key : 1 / a ≤ Qf N a + 1 := by
    rw [Qf_eq]
    rcases le_total 1 a with h1 | h1
    · have h2 : 1 / a ≤ 1 := by rw [div_le_one (by linarith)]; exact h1
      have : 0 ≤ ((max a (Dd N)) ^ 2)⁻¹ := by positivity
      linarith
    · have ha0 : 0 < a := by linarith [Rr_pos_aux N]
      have hsq : Dd N ^ 2 ≤ a := le_trans (Dd_sq_le_Rr N) ha.le
      have hm2 : max a (Dd N) ^ 2 ≤ a := by
        rcases le_total a (Dd N) with h2 | h2
        · rw [max_eq_right h2]; exact hsq
        · rw [max_eq_left h2]; nlinarith
      have hmpos : 0 < max a (Dd N) ^ 2 := by
        have : 0 < max a (Dd N) := lt_max_of_lt_left ha0
        positivity
      have h3 : 1 / a ≤ 1 / max a (Dd N) ^ 2 := one_div_le_one_div_of_le hmpos hm2
      have h4 : (max a (Dd N) ^ 2)⁻¹ = 1 / max a (Dd N) ^ 2 := (one_div _).symm
      linarith
  calc 1 / ((N:ℝ) * a) = (1 / a) / N := by rw [div_div, mul_comm]
    _ ≤ (Qf N a + 1) / N := by gcongr


theorem Hk_snoc (I : Interaction) (N : ℕ) {k : ℕ} (z : Fin k → Phase) (yu : Phase) :
    Hk I N (Fin.snoc (α := fun _ => Phase) z yu) =
      Hk I N z + ‖yu.2‖ ^ 2 + 2 / (N : ℝ) * ∑ h : Fin k, I.g ((z h).1 - yu.1) := by
  unfold Hk
  have hin : ∀ i : Fin k, (∑ j : Fin (k + 1), if Fin.castSucc i < j then
      I.g ((Fin.snoc (α := fun _ => Phase) z yu (Fin.castSucc i)).1 -
        (Fin.snoc (α := fun _ => Phase) z yu j).1) else 0) =
      (∑ j : Fin k, if i < j then I.g ((z i).1 - (z j).1) else 0) + I.g ((z i).1 - yu.1) := by
    intro i
    rw [Fin.sum_univ_castSucc]
    simp [Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last]
  have hsq : ∑ i : Fin (k + 1), ‖(Fin.snoc (α := fun _ => Phase) z yu i).2‖ ^ 2 =
      ∑ i : Fin k, ‖(z i).2‖ ^ 2 + ‖yu.2‖ ^ 2 := by
    rw [Fin.sum_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last]
  have hpair : (∑ i : Fin (k + 1), ∑ j : Fin (k + 1), if i < j then
      I.g ((Fin.snoc (α := fun _ => Phase) z yu i).1 - (Fin.snoc (α := fun _ => Phase) z yu j).1)
      else 0) = (∑ i : Fin k, ∑ j : Fin k, if i < j then I.g ((z i).1 - (z j).1) else 0) +
      ∑ h : Fin k, I.g ((z h).1 - yu.1) := by
    rw [Fin.sum_univ_castSucc]
    have hl : (∑ j : Fin (k + 1), if (Fin.last k) < j then
        I.g ((Fin.snoc (α := fun _ => Phase) z yu (Fin.last k)).1 -
          (Fin.snoc (α := fun _ => Phase) z yu j).1) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      simp [not_lt.2 (Fin.le_last j)]
    rw [hl, add_zero, Finset.sum_congr rfl (fun i _ => hin i), Finset.sum_add_distrib]
  rw [hsq, hpair]
  ring


theorem sum_ite_card_le_one {k : ℕ} (p : Fin k → Prop) [DecidablePred p]
    (hp : ∀ h h', p h → p h' → h = h') (f : Fin k → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ h, p h → f h ≤ B) : ∑ h, (if p h then f h else 0) ≤ B := by
  by_cases hex : ∃ h0, p h0
  · obtain ⟨h0, hh0⟩ := hex
    rw [Finset.sum_eq_single_of_mem h0 (Finset.mem_univ h0)]
    · simpa [hh0] using hf h0 hh0
    · intro h _ hne
      have : ¬ p h := fun hph => hne (hp h h0 hph hh0)
      simp [this]
  · push Not at hex
    simp [hex, hB]

theorem rStarE_neg (N : ℕ) (ε : ℝ) (hε : ε = -1) : rStarE N ε = rStar N := by
  unfold rStarE
  rw [if_neg (by rw [hε]; norm_num)]

theorem inv_le_small_neg (N : ℕ) [NeZero N] (hN : 2 ≤ N) {a : ℝ} (ha : rStar N < a) (ha1 : a < 1 / N) :
    1 / (N * a) ≤ Lg N := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0 < Real.log N := Real.log_pos (by linarith)
  have hNpos : (0 : ℝ) < N := by linarith
  have h1 : 1 / ((N : ℝ) * Real.log N) < a := by
    have : rStar N = 1 / ((N : ℝ) * Real.log N) := by unfold rStar; rw [one_div]
    rw [← this]; exact ha
  rw [div_lt_iff₀ (mul_pos hNpos hL)] at h1
  have hapos : 0 < a := by
    by_contra hneg
    push Not at hneg
    nlinarith [mul_pos hNpos hL]
  have hpos : 0 < (N : ℝ) * a := mul_pos hNpos hapos
  unfold Lg
  rw [div_le_iff₀ hpos]
  nlinarith


theorem pt_bound_neg (N : ℕ) [NeZero N] (hN : 2 ≤ N) {a : ℝ} (hA : rStar N < a) :
    1 / ((N : ℝ) * a) ≤ (if Rr N < a then (Qf N a + 1) / N else 0) +
      (if a ≤ Rr N then 1 + (if a < 1 / N then Lg N else 0) else 0) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0 : ℝ) < N := by linarith
  have hL : 0 ≤ Lg N := by unfold Lg; exact Real.log_nonneg (by linarith)
  by_cases hR : Rr N < a
  · rw [if_pos hR, if_neg (not_le.2 hR), add_zero]
    exact inv_le_of_Rr_lt N hR
  · have hR' : a ≤ Rr N := not_lt.1 hR
    rw [if_neg hR, if_pos hR', zero_add]
    by_cases ha1 : a < 1 / N
    · rw [if_pos ha1]
      have := inv_le_small_neg N hN hA ha1
      linarith
    · rw [if_neg ha1]
      have ha2 : 1 / (N : ℝ) ≤ a := not_lt.1 ha1
      have hapos : 0 < (N : ℝ) * a := by
        have : 0 < a := lt_of_lt_of_le (by positivity) ha2
        positivity
      rw [div_le_iff₀ hapos]
      have : 1 ≤ (N : ℝ) * a := by
        rw [div_le_iff₀ hNpos] at ha2
        linarith
      linarith

theorem pair_lower_neg (I : Interaction) (hε : I.ε = -1) (N : ℕ) [NeZero N] (hN : 2 ≤ N)
    (A C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ w : Pos, 0 < Metric.infDist w I.geom.periods → -(I.c / Metric.infDist w I.geom.periods) - C ≤ I.g w)
    {k : ℕ} (hkN : k < N) (x : Fin k → Pos) (y : Pos)
    (hpos : ∀ h, rStarE N I.ε < rd I.geom (x h) y)
    (hrow : ∑ h, Qf N (rd I.geom (x h) y) < A * N)
    (hmatch : ∀ h h', rd I.geom (x h) y ≤ Rr N → rd I.geom (x h') y ≤ Rr N → h = h') :
    -(2 * I.c * (A + 2) + 2 * C) - 2 * I.c * (if ∃ h, rd I.geom (x h) y < 1 / N then Lg N else 0)
      ≤ 2 / (N : ℝ) * ∑ h, I.g (x h - y) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hkN' : (k : ℝ) ≤ N := by exact_mod_cast hkN.le
  have hc : 0 < I.c := I.c_pos
  have hrs : ∀ h, rStar N < rd I.geom (x h) y := fun h => by
    have := hpos h; rwa [rStarE_neg N I.ε hε] at this
  have hapos : ∀ h, 0 < rd I.geom (x h) y := fun h => by
    have := hpos h; have := rStarE_nonneg N I.ε; linarith [hpos h]
  have hLnn : 0 ≤ Lg N := by unfold Lg; exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  -- reciprocal sum
  have hS1 : ∑ h, (if Rr N < rd I.geom (x h) y then (Qf N (rd I.geom (x h) y) + 1) / N else 0) ≤ A + 1 := by
    calc ∑ h, (if Rr N < rd I.geom (x h) y then (Qf N (rd I.geom (x h) y) + 1) / N else 0)
        ≤ ∑ h, (Qf N (rd I.geom (x h) y) + 1) / N := by
          apply Finset.sum_le_sum
          intro h _
          split_ifs
          · exact le_rfl
          · have := Qf_nonneg N (rd I.geom (x h) y); positivity
      _ = (∑ h, Qf N (rd I.geom (x h) y) + k) / N := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]; simp
      _ ≤ A + 1 := by
          rw [div_le_iff₀ hNpos]
          nlinarith
  set Lind : ℝ := if ∃ h, rd I.geom (x h) y < 1 / N then Lg N else 0 with hLind
  have hLind0 : 0 ≤ Lind := by rw [hLind]; split_ifs <;> linarith
  have hS2 : ∑ h, (if rd I.geom (x h) y ≤ Rr N then 1 + (if rd I.geom (x h) y < 1 / N then Lg N else 0) else 0)
      ≤ 1 + Lind := by
    apply sum_ite_card_le_one (fun h => rd I.geom (x h) y ≤ Rr N)
      (fun h h' h1 h2 => hmatch h h' h1 h2) _ _ (by linarith)
    intro h hh
    by_cases hlt : rd I.geom (x h) y < 1 / N
    · have hex : ∃ h, rd I.geom (x h) y < 1 / N := ⟨h, hlt⟩
      rw [if_pos hlt, hLind, if_pos hex]
    · rw [if_neg hlt]; linarith
  have hS : ∑ h, 1 / ((N : ℝ) * rd I.geom (x h) y) ≤ A + 2 + Lind := by
    have := Finset.sum_le_sum (fun h (_ : h ∈ Finset.univ) =>
      pt_bound_neg N hN (hrs h))
    rw [Finset.sum_add_distrib] at this
    linarith
  -- termwise lower bound of the potential
  have hg : ∑ h, (2 / (N : ℝ)) * (-(I.c / rd I.geom (x h) y) - C) ≤ 2 / (N : ℝ) * ∑ h, I.g (x h - y) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro h _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact hC _ (hapos h)
  have he : ∀ h, (2 / (N : ℝ)) * (-(I.c / rd I.geom (x h) y) - C) =
      -(2 * I.c) * (1 / ((N : ℝ) * rd I.geom (x h) y)) - 2 * C / N := by
    intro h
    have := hapos h
    field_simp
  rw [Finset.sum_congr rfl (fun h _ => he h), Finset.sum_sub_distrib, ← Finset.mul_sum] at hg
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hg
  have hk2 : 2 * C * (k : ℝ) / N ≤ 2 * C := by
    rw [div_le_iff₀ hNpos]
    nlinarith
  have h2 : 2 * C / N * (k : ℝ) = 2 * C * k / N := by ring
  nlinarith


theorem pair_lower_pos (I : Interaction) (hε : I.ε = 1) (N : ℕ) [NeZero N] (hN : 1 ≤ N)
    (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ w : Pos, 0 < Metric.infDist w I.geom.periods → -C ≤ I.g w)
    {k : ℕ} (hkN : k < N) (x : Fin k → Pos) (y : Pos)
    (hpos : ∀ h, 0 < rd I.geom (x h) y) :
    -(2 * C) ≤ 2 / (N : ℝ) * ∑ h, I.g (x h - y) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hkN' : (k : ℝ) ≤ N := by exact_mod_cast hkN.le
  have hsum : -(C * k) ≤ ∑ h, I.g (x h - y) := by
    have := Finset.sum_le_sum (fun h (_ : h ∈ Finset.univ) => hC _ (hpos h))
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] using this
  have h2 : 0 ≤ 2 / (N : ℝ) := by positivity
  have h3 : 2 / (N : ℝ) * (-(C * k)) ≤ 2 / (N : ℝ) * ∑ h, I.g (x h - y) :=
    mul_le_mul_of_nonneg_left hsum h2
  have h4 : -(2 * C) ≤ 2 / (N : ℝ) * (-(C * k)) := by
    rw [show 2 / (N : ℝ) * (-(C * k)) = -(2 * C * k / N) by ring]
    have : 2 * C * (k : ℝ) / N ≤ 2 * C := by
      rw [div_le_iff₀ hNpos]; nlinarith
    linarith
  linarith

theorem Hk_diff_lower_neg (I : Interaction) (hε : I.ε = -1) (N : ℕ) [NeZero N] (hN : 2 ≤ N)
    (A C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ w : Pos, 0 < Metric.infDist w I.geom.periods → -(I.c / Metric.infDist w I.geom.periods) - C ≤ I.g w)
    {k : ℕ} (hkN : k < N) (z : Fin k → Phase) (yu : Phase)
    (hpos : ∀ h, rStarE N I.ε < rd I.geom (z h).1 yu.1)
    (hrow : ∑ h, Qf N (rd I.geom (z h).1 yu.1) < A * N)
    (hmatch : ∀ h h', rd I.geom (z h).1 yu.1 ≤ Rr N → rd I.geom (z h').1 yu.1 ≤ Rr N → h = h') :
    -(2 * I.c * (A + 2) + 2 * C) - 2 * I.c * (if ∃ h, rd I.geom (z h).1 yu.1 < 1 / N then Lg N else 0)
      + ‖yu.2‖ ^ 2 ≤ Hk I N (Fin.snoc (α := fun _ => Phase) z yu) - Hk I N z := by
  rw [Hk_snoc]
  have := pair_lower_neg I hε N hN A C hC0 hC hkN (fun h => (z h).1) yu.1 hpos hrow hmatch
  unfold Hk
  linarith

theorem Hk_diff_lower_pos (I : Interaction) (hε : I.ε = 1) (N : ℕ) [NeZero N] (hN : 1 ≤ N)
    (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ w : Pos, 0 < Metric.infDist w I.geom.periods → -C ≤ I.g w)
    {k : ℕ} (hkN : k < N) (z : Fin k → Phase) (yu : Phase)
    (hpos : ∀ h, rStarE N I.ε < rd I.geom (z h).1 yu.1) :
    -(2 * C) + ‖yu.2‖ ^ 2 ≤ Hk I N (Fin.snoc (α := fun _ => Phase) z yu) - Hk I N z := by
  rw [Hk_snoc]
  have hpos' : ∀ h, 0 < rd I.geom (z h).1 yu.1 := fun h => by
    have := hpos h; have := rStarE_nonneg N I.ε; linarith [hpos h]
  have := pair_lower_pos I hε N hN C hC0 hC hkN (fun h => (z h).1) yu.1 hpos'
  unfold Hk
  linarith

end VPFPChaos.Hierarchy
