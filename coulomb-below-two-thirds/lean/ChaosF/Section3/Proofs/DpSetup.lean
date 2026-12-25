module

public import ChaosF.Section3.Proofs.DpPick
public import ChaosF.Section3.Proofs.RbDyad

/-! # Part F, Section 3: `dp_pick` in the Setup form (prefix `dps_`)

`dps_pick_setup` is `dp_pick` with the usual prefix of constants, `N₀`, and the quantifiers of the Setup form
(`D.Ready`, `H.IsHistory D`, `H.Prefix D n t`). The hypotheses of `dp_pick` are discharged here:
the crude bound `Amax ≤ 16 N³` (from `dp_F_bound`), the box bound on the speeds, `dp_sep`, and the smallness
for large `N`. The upper bounds `2^lf sc ed0 N ≤ sc (eD EStar) N` and `2^lg sc ed0 N ≤ sc (eD EStar) N` come from
`IsHistory.complete`: a displaced label outside the current set has `Amax < sc (eD (g₀ i))`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

lemma dps_sc_pos {n : ℕ} (hn : 2 ≤ n) (e : ℝ) : 0 < sc e n := by
  unfold sc
  exact Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) e

lemma dps_sc_mono {n : ℕ} (hn : 1 ≤ n) {e e' : ℝ} (h : e ≤ e') : sc e n ≤ sc e' n := by
  unfold sc
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) h

lemma dps_sc_add {n : ℕ} (hn : 1 ≤ n) (e e' : ℝ) : sc (e + e') n = sc e n * sc e' n := by
  unfold sc
  exact Real.rpow_add (by exact_mod_cast (by omega : 0 < n)) e e'

lemma dps_sc_nat (n k : ℕ) : sc (k : ℝ) n = (n : ℝ) ^ k := by
  unfold sc
  rw [Real.rpow_natCast]

lemma dps_eP_pos : 0 < eP := by
  unfold eP eta
  norm_num

lemma dps_sc_le_one {n : ℕ} (hn : 1 ≤ n) {e : ℝ} (he : e ≤ 0) : sc e n ≤ 1 := by
  have h := dps_sc_mono hn he
  have h0 : sc 0 n = 1 := by unfold sc; simp
  linarith

lemma dps_logScale_ge {N : ℕ} (hN : 3 ≤ N) : 1 ≤ logScale N := by
  show 1 ≤ Real.log (2 * N)
  rw [Real.le_log_iff_exp_le (by positivity)]
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have := Real.exp_one_lt_d9
  linarith

/-- `N^y ≤ 2^Lb` for `y ≤ K log 2` when `K log(2N) ≤ Lb`. -/
lemma dps_pow_le {n : ℕ} (hn : 2 ≤ n) {K : ℝ} (hK : 0 ≤ K) {Lb : ℕ} (hLb : K * logScale n ≤ Lb)
    (y : ℝ) (hy : y ≤ K * Real.log 2) : sc y n ≤ 2 ^ Lb := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hKl : 0 ≤ K * Real.log 2 := mul_nonneg hK hlog2.le
  have hy'0 : 0 ≤ max y 0 := le_max_right _ _
  have hy'K : max y 0 ≤ K * Real.log 2 := max_le hy hKl
  have hlogn : Real.log n ≤ Real.log (2 * n) := Real.log_le_log hn0 (by linarith)
  have hL0 : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by linarith)
  have hL : logScale n = Real.log (2 * n) := rfl
  calc sc y n ≤ sc (max y 0) n := dps_sc_mono (by omega) (le_max_left _ _)
    _ = Real.exp (Real.log n * max y 0) := by unfold sc; rw [Real.rpow_def_of_pos hn0]
    _ ≤ Real.exp (Real.log (2 * n) * (K * Real.log 2)) := by
        apply Real.exp_le_exp.2
        nlinarith [mul_le_mul_of_nonneg_right hlogn hy'0, mul_le_mul_of_nonneg_left hy'K hL0]
    _ = (2 : ℝ) ^ (K * logScale n) := by
        rw [hL, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
    _ ≤ (2 : ℝ) ^ (Lb : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hLb
    _ = 2 ^ Lb := Real.rpow_natCast 2 Lb

/-- `sc e N ≤ 2^Lb sc e' N` when `e ≤ e' + K log 2`. -/
lemma dps_lb {n : ℕ} (hn : 2 ≤ n) {K : ℝ} (hK : 0 ≤ K) {Lb : ℕ} (hLb : K * logScale n ≤ Lb)
    {e e' : ℝ} (he : e ≤ e' + K * Real.log 2) : sc e n ≤ 2 ^ Lb * sc e' n := by
  have h1 : sc e n = sc (e - e') n * sc e' n := by
    rw [← dps_sc_add (by omega)]
    congr 1
    ring
  rw [h1]
  exact mul_le_mul_of_nonneg_right (dps_pow_le hn hK hLb _ (by linarith)) (dps_sc_pos hn e').le

/-- The constant `K` with `K log 2 = |6 - ed0| + |3 - eU| + |EStar eP| + 1`. -/
noncomputable def dpsK : ℝ := (|6 - ed0| + |3 - eU| + |EStar * eP| + 1) / Real.log 2

lemma dpsK_nonneg : 0 ≤ dpsK := by
  unfold dpsK
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

lemma dpsK_facts : 6 ≤ ed0 + dpsK * Real.log 2 ∧ 3 ≤ eU + dpsK * Real.log 2 ∧
    EStar * eP ≤ dpsK * Real.log 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmul : dpsK * Real.log 2 = |6 - ed0| + |3 - eU| + |EStar * eP| + 1 := by
    unfold dpsK
    field_simp
  rw [hmul]
  have h1 := le_abs_self (6 - ed0)
  have h2 := le_abs_self (3 - eU)
  have h3 := le_abs_self (EStar * eP)
  have h4 := abs_nonneg (6 - ed0)
  have h5 := abs_nonneg (3 - eU)
  have h6 := abs_nonneg (EStar * eP)
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The number of dyadic levels, `⌈K logScale N⌉`. -/
noncomputable def dpsLb (N : ℕ) : ℕ := ⌈dpsK * logScale N⌉₊

lemma dpsLb_facts {N : ℕ} (hN : 3 ≤ N) :
    dpsK * logScale N ≤ (dpsLb N : ℝ) ∧ (dpsLb N : ℝ) < dpsK * logScale N + 1 := by
  have hL : 0 ≤ logScale N := by linarith [dps_logScale_ge hN]
  have hK0 : 0 ≤ dpsK * logScale N := mul_nonneg dpsK_nonneg hL
  exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one hK0⟩

lemma dps_g0_le (D : Block N) (k : Fin N) : eD (D.g₀ k) ≤ eD EStar := by
  have heP := dps_eP_pos
  unfold Block.g₀ eD
  split_ifs
  · exact le_rfl
  · unfold aStar EStar
    nlinarith

lemma dps_delta_le {n : ℕ} (hn : 1 ≤ n) (D : Block n) (k : Fin n) : D.δ₀ k ≤ sc (eD EStar) n := by
  have heP := dps_eP_pos
  unfold Block.δ₀
  split_ifs
  · apply dps_sc_mono hn
    unfold eD
    nlinarith [mul_pos (show (0:ℝ) < EStar by unfold EStar; norm_num) heP]
  · apply dps_sc_mono hn
    unfold eD lStar EStar
    nlinarith

/-- A bounded `F`: `F ≤ 8 N²` on `[0, tf]` (`charge ≤ 1`, `ε ≥ 1/N`). -/
lemma dps_F_nonneg (D : Block N) (u : ℝ) (a b : Fin N) : 0 ≤ D.F u a b := by
  show 0 ≤ charge N * ‖coreForce D.ζ D.ε ((D.γ u a).1 - (D.γ u b).1)‖
  exact mul_nonneg (by unfold charge; positivity) (norm_nonneg _)

lemma dps_F_le (D : Block N) (hD : D.Physical T pad f) (hn : 2 ≤ N) (u : ℝ) (a b : Fin N) :
    D.F u a b ≤ 8 * (N : ℝ) ^ 2 := by
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  obtain ⟨-, hβ2⟩ := hD.beta
  have hβ1 : D.β ≤ 1 := by linarith
  have hεn : 1 ≤ (N : ℝ) * D.ε := by
    have hε : D.ε = (N : ℝ) ^ (-D.β) := rfl
    have hm : (N : ℝ) * (N : ℝ) ^ (-D.β) = (N : ℝ) ^ (1 - D.β) := by
      rw [show (1 : ℝ) - D.β = 1 + (-D.β) by ring, Real.rpow_add hn0, Real.rpow_one]
    rw [hε, hm]
    exact Real.one_le_rpow hn1 (by linarith)
  have hq : charge N ≤ 1 := by
    unfold charge
    exact inv_le_one_of_one_le₀ hn1
  have hr0 : 0 ≤ D.r u a b := by
    unfold Block.r
    exact norm_nonneg _
  have hε0 : 0 < D.ε := block_eps_pos D hn
  have hX : 8 / (D.ε + D.r u a b) ^ 2 ≤ 8 * (N : ℝ) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : D.ε ^ 2 ≤ (D.ε + D.r u a b) ^ 2 := pow_le_pow_left₀ hε0.le (by linarith) 2
    have h2 : 1 ≤ ((N : ℝ) * D.ε) ^ 2 := one_le_pow₀ hεn
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (N : ℝ)), sq_nonneg (N : ℝ)]
  have hF := dp_F_bound D hD hn u a b
  have hX0 : 0 ≤ 8 / (D.ε + D.r u a b) ^ 2 := by positivity
  calc D.F u a b ≤ charge N * (8 / (D.ε + D.r u a b) ^ 2) := hF
    _ ≤ 1 * (8 / (D.ε + D.r u a b) ^ 2) := mul_le_mul_of_nonneg_right hq hX0
    _ ≤ 8 * (N : ℝ) ^ 2 := by rw [one_mul]; exact hX

/-- The crude bound `A_j(v) ≤ 16 N³` on `[0, tf]`. -/
lemma dps_A_le (D : Block N) (H : Entries N) (hD : D.Physical T pad f) (hn : 2 ≤ N) (hH : H.IsHistory D)
    (v : ℝ) (hv : v ∈ Icc 0 D.tf) (j : Fin N) : H.A D v j ≤ 16 * (N : ℝ) ^ 3 := by
  have htf0 : 0 ≤ D.tf := hD.range.1
  have hm0 : 0 ≤ min v (H.entry D j) := le_min hv.1 (entry_nonneg D htf0 H hH.range j)
  have hmtf : min v (H.entry D j) ≤ D.tf := (min_le_left _ _).trans hv.2
  have heH : eH ≤ 0 := by unfold eH eta; norm_num
  have hm2 : min v (H.entry D j) ≤ 2 := by
    have h1 : D.tf ≤ 2 * sc eH N := hD.range.2
    have h2 := dps_sc_le_one (by omega : 1 ≤ N) heH
    linarith
  have hint : IntegrableOn (fun u => ∑ i ∈ (H.cur D u).filter (fun i => i ≠ j ∧ D.r u i j ≤ D.bj j),
      D.F u i j) (Icc 0 (min v (H.entry D j))) :=
    (A_integrable D hD hn H j).mono_set (Icc_subset_Icc le_rfl hmtf)
  have hint' : IntervalIntegrable (fun u => ∑ i ∈ (H.cur D u).filter (fun i => i ≠ j ∧ D.r u i j ≤ D.bj j),
      D.F u i j) volume 0 (min v (H.entry D j)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hm0).2 hint
  have hpt : ∀ u ∈ Icc (0 : ℝ) (min v (H.entry D j)), ∑ i ∈ (H.cur D u).filter
      (fun i => i ≠ j ∧ D.r u i j ≤ D.bj j), D.F u i j ≤ 8 * (N : ℝ) ^ 3 := by
    intro u hu
    calc ∑ i ∈ (H.cur D u).filter (fun i => i ≠ j ∧ D.r u i j ≤ D.bj j), D.F u i j
        ≤ ∑ i ∈ (Finset.univ : Finset (Fin N)), D.F u i j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun i _ _ => dps_F_nonneg D u i j)
      _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin N)), 8 * (N : ℝ) ^ 2 :=
          Finset.sum_le_sum (fun i _ => dps_F_le D hD hn u i j)
      _ = 8 * (N : ℝ) ^ 3 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  unfold Entries.A
  calc ∫ u in (0 : ℝ)..min v (H.entry D j), ∑ i ∈ (H.cur D u).filter (fun i => i ≠ j ∧ D.r u i j ≤ D.bj j),
        D.F u i j
      ≤ ∫ u in (0 : ℝ)..min v (H.entry D j), (8 * (N : ℝ) ^ 3) :=
        intervalIntegral.integral_mono_on hm0 hint' intervalIntegrable_const hpt
    _ = min v (H.entry D j) * (8 * (N : ℝ) ^ 3) := by simp; ring
    _ ≤ 2 * (8 * (N : ℝ) ^ 3) := mul_le_mul_of_nonneg_right hm2 (by positivity)
    _ = 16 * (N : ℝ) ^ 3 := by ring

lemma dps_Amax_le (D : Block N) (H : Entries N) (hD : D.Physical T pad f) (hn : 2 ≤ N) (hH : H.IsHistory D)
    (v : ℝ) (hv : v ∈ Icc 0 D.tf) (j : Fin N) : H.Amax D v j ≤ 16 * (N : ℝ) ^ 3 := by
  unfold Entries.Amax
  refine Real.sSup_le ?_ (by positivity)
  rintro x ⟨i, -, rfl⟩
  exact dps_A_le D H hD hn hH v hv i

/-- `IsHistory.complete`: a label outside the current set at a time `u ∈ [0, tf]` has `𝒜 < sc (eD g₀)`. -/
lemma dps_imp (D : Block N) (H : Entries N) (hH : H.IsHistory D) (j : Fin N) (u : ℝ)
    (hu : u ∈ Icc 0 D.tf) (hk : D.kind j ≠ Cls.secondary) (hnc : j ∉ H.cur D u) :
    H.Amax D u j < sc (eD (D.g₀ j)) N := by
  have hc := hH.complete u hu j hnc
  have hI := hc.2.2.2
  by_contra hle
  push_neg at hle
  exact hI ⟨hk, Or.inl hle⟩

/-- Before the entry of `j`, `j` is not current. -/
lemma dps_notcur (D : Block N) (H : Entries N) (hD : D.Physical T pad f) (hH : H.IsHistory D) (j : Fin N)
    (v : ℝ) (hv0 : 0 ≤ v) (hvj : v < H.entry D j) : j ∉ H.cur D v := by
  intro hj
  have hbdd : BddBelow ({D.tf + 1} ∪ {t | ∃ i < H.len, j ∈ D.grp (H.rep i) ∧ t = H.time i}) := by
    refine ⟨0, ?_⟩
    rintro x (hx | ⟨k, hk, -, rfl⟩)
    · rw [Set.mem_singleton_iff.1 hx]
      linarith [hD.range.1]
    · exact (hH.range k hk).1
  unfold Entries.cur at hj
  rw [Finset.mem_union] at hj
  rcases hj with hO | hj
  · have h0 : H.entry D j = 0 := by unfold Entries.entry; rw [if_pos hO]
    linarith
  · rw [Finset.mem_biUnion] at hj
    obtain ⟨i, hi, hji⟩ := hj
    rw [Finset.mem_filter, Finset.mem_range] at hi
    have hle : H.entry D j ≤ H.time i := by
      unfold Entries.entry
      split_ifs with hO
      · exact (hH.range i hi.1).1
      · exact csInf_le hbdd (Or.inr ⟨i, hi.1, hji, rfl⟩)
    linarith [hi.2]

lemma dps_Amax_lt (D : Block N) (H : Entries N) (hD : D.Physical T pad f) (hH : H.IsHistory D) (j : Fin N)
    (hk : D.kind j ≠ Cls.secondary) (v : ℝ) (hv : v ∈ Icc 0 D.tf) (hvj : v < H.entry D j) :
    H.Amax D v j < sc (eD (D.g₀ j)) N :=
  dps_imp D H hH j v hv hk (dps_notcur D H hD hH j v hv.1 hvj)

/-- Continuity-from-the-left: a bound on `[0, uj)` for `𝒜` gives the bound at `uj`. -/
lemma dps_Amax_top (D : Block N) (H : Entries N) (hD : D.Physical T pad f) (hn : 2 ≤ N) (hH : H.IsHistory D)
    (j : Fin N) (uj : ℝ) (huj : uj ∈ Icc 0 D.tf) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ v ∈ Ico 0 uj, H.Amax D v j ≤ c) : H.Amax D uj j ≤ c := by
  unfold Entries.Amax
  refine Real.sSup_le ?_ hc0
  rintro x ⟨i, hi, rfl⟩
  show H.A D uj i ≤ c
  have hi' : i ∈ D.grp j := Finset.mem_coe.1 hi
  rcases eq_or_lt_of_le huj.1 with h0 | hpos
  · rw [← h0]
    have hmin : min 0 (H.entry D i) = 0 := min_eq_left (entry_nonneg D hD.range.1 H hH.range i)
    unfold Entries.A
    rw [hmin, intervalIntegral.integral_same]
    exact hc0
  · apply ContinuousWithinAt.closure_le (x := uj) (s := Ico 0 uj) (f := fun v => H.A D v i)
      (g := fun _ => c)
    · rw [closure_Ico hpos.ne]
      exact ⟨huj.1, le_rfl⟩
    · exact ((A_contOn D hD hn H hH.range i).continuousWithinAt huj).mono
        (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl huj.2))
    · exact continuousWithinAt_const
    · intro y hy
      have hyle : H.A D y i ≤ H.Amax D y j := by
        unfold Entries.Amax
        exact le_csSup ((D.grp j).finite_toSet.image _).bddAbove
          (Set.mem_image_of_mem _ (Finset.mem_coe.2 hi'))
      exact le_trans hyle (hc y hy)

/-- The constant comparison: `c A B/(L² s) ≤ A B/(32π M s)` when `c 32π M ≤ L²`. -/
lemma dps_alg (c A B L s M : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 0 < s) (hL : 0 < L) (hM : 0 < M)
    (hkey : c * (32 * Real.pi) * M ≤ L ^ 2) :
    c * A * B / (L ^ 2 * s) ≤ A * B / (32 * Real.pi * M * s) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [div_le_div_iff₀ (mul_pos (pow_pos hL 2) hs) (mul_pos (mul_pos (mul_pos (by norm_num) hpi) hM) hs)]
  have hstep : c * A * B * (32 * Real.pi * M * s) = (A * B * s) * (c * (32 * Real.pi) * M) := by ring
  have hstep2 : A * B * (L ^ 2 * s) = (A * B * s) * L ^ 2 := by ring
  rw [hstep, hstep2]
  exact mul_le_mul_of_nonneg_left hkey (mul_nonneg (mul_nonneg hA hB) hs.le)

set_option maxHeartbeats 600000 in
/-- The partners of a recipient, `dp_pick` with the Setup constants. -/
theorem dps_pick_setup (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (hpadpos : 0 < pad)
    (K CR : ℝ) (hK : RegK T pad Cf cf K) (hCR : 1 ≤ CR) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N →
      ∀ D : Block N, D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
      ∀ j : Fin N, D.kind j ≠ Cls.secondary → ∀ uj ∈ Icc 0 t, uj ≤ H.entry D j →
      D.δ₀ j + H.Amax D uj j ≤ H.Cimp D uj j → ∀ b' : ℝ, 0 < b' → b' ≤ sc eb N →
      (∫ u in (0 : ℝ)..uj, ∑ i ∈ Finset.univ.filter (fun i => H.Displaced D u i ∧ i ∉ D.grp j ∧
          b' < D.r u i j ∧ D.r u i j ≤ sc eb N), D.F u i j ≤ (D.δ₀ j + H.Amax D uj j) / 2) →
      ∃ lg lf lU : ℕ, (lg : ℝ) ≤ C₁ * logScale N ∧ (lf : ℝ) ≤ C₁ * logScale N ∧ (lU : ℝ) ≤ C₁ * logScale N ∧
        ∃ (Pn : Finset (Fin N)) (τ : Fin N → ℝ), DpPartners D H j uj lg lf lU b'
          (c₂ * (2 ^ lg * sc ed0 N) * (2 ^ lU * sc eU N) / (logScale N ^ 2 * (charge N / D.ε))) Pn τ ∧
          2 ^ lf * sc ed0 N ≤ sc (eD EStar) N ∧ 2 ^ lg * sc ed0 N ≤ sc (eD EStar) N := by
  obtain ⟨Ns, hsep⟩ := dp_sep T pad Cf cf
  obtain ⟨Np, hpadN⟩ := mk_pad pad hpadpos
  have hedsU : eds < eUm := by unfold eds eUm eU lStar eP eta; norm_num
  have hHU : eH < eUm := by unfold eH eUm eU lStar eP eta; norm_num
  obtain ⟨Nh1, hh1⟩ := rg_pow_small eds eUm 8 (1 / 200) hedsU (by norm_num) (by norm_num)
  obtain ⟨Nh2, hh2⟩ := rg_pow_small eH eUm (4 * max Cf 0) (1 / 200) hHU (by positivity) (by norm_num)
  refine ⟨dpsK + 2, by linarith [dpsK_nonneg], 1 / (32 * Real.pi * (dpsK + 2) ^ 2), by
      have := dpsK_nonneg; positivity,
    max (max Ns Np) (max (max Nh1 Nh2) 3), fun f N hN hN2 D _hζD hR H hH n t hP j hj uj huj hje hcim b'
      hb0 hbb hdisc => ?_⟩
  have hNs : Ns ≤ N := ((le_max_left Ns Np).trans (le_max_left _ _)).trans hN
  have hNp : Np ≤ N := ((le_max_right Ns Np).trans (le_max_left _ _)).trans hN
  have hNh1 : Nh1 ≤ N := (((le_max_left Nh1 Nh2).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hN
  have hNh2 : Nh2 ≤ N := (((le_max_right Nh1 Nh2).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hN
  have hN3 : 3 ≤ N := ((le_max_right (max Nh1 Nh2) 3).trans (le_max_right _ _)).trans hN
  have hn2 : 2 ≤ N := by omega
  have hn1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hPhys := hR.physical
  have htf : t ≤ D.tf := hP.1.2.2.1
  have ht0 : 0 ≤ t := hP.1.2.1
  have huj' : uj ∈ Icc 0 D.tf := ⟨huj.1, huj.2.trans htf⟩
  have hpadD : D.tf < pad := lt_of_le_of_lt hPhys.range.2 (hpadN N hNp hn2)
  have hsm : 8 * sc eds N + 4 * max Cf 0 * sc eH N ≤ 1 / 100 * sc eUm N := by
    have h1 := hh1 N hNh1
    have h2 := hh2 N hNh2
    linarith
  obtain ⟨hLb1, hLb2⟩ := dpsLb_facts hN3
  obtain ⟨hf1, hf2, hf3⟩ := dpsK_facts
  have hL1 : 1 ≤ logScale N := dps_logScale_ge hN3
  have hL0 : 0 < logScale N := by linarith
  -- the crude bound `16 N³ ≤ 2^Lb sc ed0 N`
  have h6 : 16 * (N : ℝ) ^ 3 ≤ 2 ^ dpsLb N * sc ed0 N := by
    have hA : sc 6 N ≤ 2 ^ dpsLb N * sc ed0 N := dps_lb hn2 dpsK_nonneg hLb1 hf1
    have h6e : sc 6 N = (N : ℝ) ^ 6 := by simpa using dps_sc_nat N 6
    have hN3R : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    have h16 : (16 : ℝ) ≤ (N : ℝ) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hN3R 3
      norm_num at this
      linarith
    have hpow : (N : ℝ) ^ 6 = (N : ℝ) ^ 3 * (N : ℝ) ^ 3 := by ring
    nlinarith [pow_pos hN0 3]
  have hAm : ∀ i : Fin N, ∀ u ∈ Icc 0 uj, H.Amax D u i ≤ 2 ^ dpsLb N * sc ed0 N := by
    intro i u hu
    exact (dps_Amax_le D H hPhys hn2 hH u ⟨hu.1, hu.2.trans huj'.2⟩ i).trans h6
  have hMx : max (D.δ₀ j) (H.Amax D uj j) ≤ 2 ^ dpsLb N * sc ed0 N := by
    apply max_le
    · refine (dps_delta_le hn1 D j).trans (dps_lb hn2 dpsK_nonneg hLb1 ?_)
      unfold eD
      linarith [hf3]
    · exact (dps_Amax_le D H hPhys hn2 hH uj huj' j).trans h6
  have hV : ∀ i : Fin N, ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ 2 ^ dpsLb N * sc eU N := by
    intro i
    have hbi := hR.box i
    have hbj := hR.box j
    have h1 : ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ 2 * (N : ℝ) ^ 2 := by
      calc ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ ‖(D.γ 0 i).2‖ + ‖(D.γ 0 j).2‖ := norm_sub_le _ _
        _ ≤ ‖D.γ 0 i‖ + ‖D.γ 0 j‖ := add_le_add (norm_snd_le _) (norm_snd_le _)
        _ ≤ 2 * (N : ℝ) ^ 2 := by linarith
    have hN2R : (2 : ℝ) ≤ N := by exact_mod_cast hn2
    have h2 : 2 * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by nlinarith
    have h3 : sc 3 N = (N : ℝ) ^ 3 := by simpa using dps_sc_nat N 3
    have h4 : sc 3 N ≤ 2 ^ dpsLb N * sc eU N := dps_lb hn2 dpsK_nonneg hLb1 hf2
    linarith
  have hSep : ∀ i : Fin N, D.kind i ≠ Cls.secondary → i ∉ D.grp j → ∀ u ∈ Icc 0 D.tf,
      u ≤ H.entry D i → u ≤ H.entry D j → D.r u i j ≤ sc eb N →
      10 * sc eU N ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ :=
    fun i hi hgi u hu hui huj'' hr => hsep f hR.data N hNs D H hPhys hpadD hH i j hi hj hgi u hu hui huj'' hr
  obtain ⟨lg, lf, lU, hlg, hlf, hlU, Pn, τ, hPart⟩ :=
    dp_pick hR.data hn2 hsm D H hH hPhys hpadD j hj huj' hje hcim b' hb0 hbb hdisc (dpsLb N) hAm hMx hV hSep
  -- positivity of the bound and a partner
  have hchpos : 0 < charge N := by unfold charge; exact inv_pos.2 hN0
  have hε0 : 0 < D.ε := block_eps_pos D hn2
  have hs : 0 < charge N / D.ε := div_pos hchpos hε0
  have hMpos : 0 < (2 ^ lg * sc ed0 N) * (2 ^ lU * sc eU N) /
      (32 * Real.pi * ((dpsLb N : ℝ) + 1) ^ 2 * (charge N / D.ε)) :=
    div_pos (mul_pos (mul_pos (by positivity) (dps_sc_pos hn2 _))
      (mul_pos (by positivity) (dps_sc_pos hn2 _)))
      (mul_pos (mul_pos (by positivity) (by positivity)) hs)
  have hcard : 0 < (Pn.card : ℝ) := lt_of_lt_of_le hMpos hPart.card
  obtain ⟨i0, hi0⟩ : Pn.Nonempty := Finset.card_pos.1 (by exact_mod_cast hcard)
  -- the upper bounds from `IsHistory.complete`
  have hτ0 : τ i0 ∈ Icc 0 D.tf := ⟨(hPart.time i0 hi0).1, (hPart.time i0 hi0).2.trans huj'.2⟩
  have hdisp := hPart.disp i0 hi0
  have hk0 : D.kind i0 ≠ Cls.secondary := hdisp.1.1
  have hnc0 : i0 ∉ H.cur D (τ i0) := hdisp.1.2.1
  have hU1 : 2 ^ lf * sc ed0 N ≤ sc (eD EStar) N :=
    (hPart.level i0 hi0).1.trans ((dps_imp D H hH i0 (τ i0) hτ0 hk0 hnc0).le.trans
      (dps_sc_mono hn1 (dps_g0_le D i0)))
  have hU2 : 2 ^ lg * sc ed0 N ≤ sc (eD EStar) N := by
    refine hPart.own.1.trans (max_le (dps_delta_le hn1 D j) ?_)
    refine dps_Amax_top D H hPhys hn2 hH j uj huj' (sc (eD EStar) N) (dps_sc_pos hn2 _).le ?_
    intro v hv
    have hvT : v ∈ Icc 0 D.tf := ⟨hv.1, hv.2.le.trans huj'.2⟩
    exact (dps_Amax_lt D H hPhys hH j hj v hvT (lt_of_lt_of_le hv.2 hje)).le.trans
      (dps_sc_mono hn1 (dps_g0_le D j))
  -- the constants
  have hLs : (dpsLb N : ℝ) + 1 ≤ (dpsK + 2) * logScale N := by
    have h3 : (dpsK + 2) * logScale N = dpsK * logScale N + 2 * logScale N := by ring
    linarith
  have hkey : 1 / (32 * Real.pi * (dpsK + 2) ^ 2) * (32 * Real.pi) * ((dpsLb N : ℝ) + 1) ^ 2
      ≤ logScale N ^ 2 := by
    have hc : 1 / (32 * Real.pi * (dpsK + 2) ^ 2) * (32 * Real.pi) = 1 / (dpsK + 2) ^ 2 := by
      have : (0 : ℝ) < 32 * Real.pi := by positivity
      field_simp
    have hK2 : 0 < (dpsK + 2) ^ 2 := by have := dpsK_nonneg; positivity
    rw [hc, div_mul_eq_mul_div, div_le_iff₀ hK2]
    have hpos : 0 ≤ (dpsLb N : ℝ) + 1 := by positivity
    have hsq := pow_le_pow_left₀ hpos hLs 2
    have h' : ((dpsK + 2) * logScale N) ^ 2 = logScale N ^ 2 * (dpsK + 2) ^ 2 := by ring
    linarith
  have hA : 0 ≤ 2 ^ lg * sc ed0 N := (mul_pos (by positivity) (dps_sc_pos hn2 _)).le
  have hB : 0 ≤ 2 ^ lU * sc eU N := (mul_pos (by positivity) (dps_sc_pos hn2 _)).le
  have hMle := dps_alg (1 / (32 * Real.pi * (dpsK + 2) ^ 2)) (2 ^ lg * sc ed0 N) (2 ^ lU * sc eU N)
    (logScale N) (charge N / D.ε) (((dpsLb N : ℝ) + 1) ^ 2) hA hB hs hL0 (by positivity) hkey
  have hP' : DpPartners D H j uj lg lf lU b' (1 / (32 * Real.pi * (dpsK + 2) ^ 2) * (2 ^ lg * sc ed0 N) *
      (2 ^ lU * sc eU N) / (logScale N ^ 2 * (charge N / D.ε))) Pn τ :=
    ⟨le_trans hMle hPart.card, hPart.time, hPart.disp, hPart.close, hPart.level, hPart.speed, hPart.own⟩
  refine ⟨lg, lf, lU, ?_, ?_, ?_, Pn, τ, hP', hU1, hU2⟩
  · have : (lg : ℝ) ≤ (dpsLb N : ℝ) := by exact_mod_cast hlg
    linarith
  · have : (lf : ℝ) ≤ (dpsLb N : ℝ) := by exact_mod_cast hlf
    linarith
  · have : (lU : ℝ) ≤ (dpsLb N : ℝ) := by exact_mod_cast hlU
    linarith

end ChaosF.Proofs
