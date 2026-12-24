module

public import RieszChaos.Proofs.TbVol

/-!
# Encounter sets: boundedness, disjointness, and the union bound (brief File 3, `TbVol`)

* `tb_tbS_subset`: the initial pairs of `tbS P σ r` lie in a fixed ball (backward flow bound).
* `tb_good_contra`, `tb_disj_time`, `tb_disj_scale`: the encounter sets at different
  times (distance `≥ 8 r`) or scales (`r' > 8 r`) are disjoint.
* `tb_vol_union`: the union over `k < ⌊t/(16 r)⌋` of the sets at the times
  `σ_k = t/4 + 8 r k` has measure at least `c t r²`.
-/

@[expose] public section

open MeasureTheory Filter Topology Metric Set
open scoped InnerProductSpace RealInnerProductSpace ENNReal

namespace RieszChaos

variable {T : ℝ} {f : ℝ → Phase → ℝ} {D : LinearisedPropagatorData 2 T f}

/-- The norm of a pair in `Pos × Pos` is at most the sum of the component norms. -/
lemma tb_pair_norm_le (a b : Pos) : ‖((a, b) : Phase)‖ ≤ ‖a‖ + ‖b‖ := by
  rw [Prod.norm_def]
  exact max_le (by simp only; linarith [norm_nonneg a, norm_nonneg b])
    (by simp only; linarith [norm_nonneg a, norm_nonneg b])

/-- Backward bound: a point whose image at time `σ` has velocity within `R` lies within
`R + C_E` of its image. -/
lemma tb_back_bound (h : PathLossProfile T f) {t₁ : ℝ} (ht : t₁ ≤ T) (ht1 : t₁ ≤ 1)
    (ht₀ : 0 < t₁) {CE : ℝ} (hCE0 : 0 ≤ CE)
    (hCE : ∀ u ∈ profileTimeInterval T, ∀ x : Pos, ‖rieszField 2 f u x‖ ≤ CE)
    {σ : ℝ} (hσ : σ ∈ Icc 0 t₁) (z : Phase) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ‖(D.Φ σ 0 z).2‖ ≤ R) :
    ‖z‖ ≤ ‖D.Φ σ 0 z‖ + (R + CE) := by
  have h0 : (0 : ℝ) ∈ Icc 0 t₁ := ⟨le_rfl, ht₀.le⟩
  have key := tb_traj_dist D.frame h ht ht1 hCE0 hCE z hR0 hR h0 hσ
  have hid : D.Φ 0 0 z = z := D.frame.characteristics.identity 0 (tb_zero_mem h.hT) z
  rw [hid] at key
  have hle : (R + CE) * t₁ ≤ R + CE := by
    have : 0 ≤ R + CE := by linarith
    nlinarith
  have hdiff : ‖z - D.Φ σ 0 z‖ ≤ R + CE := le_trans key hle
  linarith [norm_sub_norm_le z (D.Φ σ 0 z)]

/-- The initial pairs of `tbS P σ r` lie in a fixed ball, uniformly in `σ ∈ [0,t₁]` and
`r ∈ [0,1]`. -/
lemma tb_tbS_subset (h : PathLossProfile T f) (P : TbData D) :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ σ ∈ Icc (0 : ℝ) P.t₁, ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      ∀ p ∈ tbS P σ r, p.1 ∈ closedBall (0 : Phase) R₀ ∧ p.2 ∈ closedBall (0 : Phase) R₀ := by
  obtain ⟨CE, hCE0, hCE⟩ := tb_field_bound h
  have hn := norm_nonneg P.x₀
  have hv := norm_nonneg P.v
  have hv' := norm_nonneg P.v'
  refine ⟨‖P.x₀‖ + 2 * ‖P.v‖ + 2 * ‖P.v'‖ + 4 + CE, by linarith, ?_⟩
  intro σ hσ r hr0 hr1 p hp
  have hσT : σ ∈ profileTimeInterval T := ⟨hσ.1, by linarith [hσ.2, P.ht₁T]⟩
  have hst : (D.Φ σ 0 p.1, D.Φ σ 0 p.2) ∈ tbStates P.x₀ P.v P.v' P.e (P.δ / 2) r := hp
  have hδ2 : P.δ / 2 ≤ 1 := by linarith [P.hδ1, P.hδ]
  obtain ⟨-, -, -, hb⟩ := tb_states_bounds P.he hr0 hδ2 hst
  -- first point: image within δ/2 of (x₀, v)
  have h1 : ‖D.Φ σ 0 p.1 - (P.x₀, P.v)‖ ≤ 1 := by linarith [hst.1]
  have hA : ‖D.Φ σ 0 p.1‖ ≤ ‖P.x₀‖ + ‖P.v‖ + 1 := by
    have := norm_sub_norm_le (D.Φ σ 0 p.1) (P.x₀, P.v)
    have h2 := tb_pair_norm_le P.x₀ P.v
    linarith
  have hv1 : ‖(D.Φ σ 0 p.1).2‖ ≤ ‖P.v‖ + 1 := by
    have e := norm_snd_le (D.Φ σ 0 p.1 - (P.x₀, P.v))
    simp only [Prod.snd_sub] at e
    have := norm_sub_norm_le (D.Φ σ 0 p.1).2 P.v
    linarith
  -- second point: image within δ/2 + 2r of (x₀, v')
  have hB : ‖D.Φ σ 0 p.2‖ ≤ ‖P.x₀‖ + ‖P.v'‖ + 3 := by
    have := norm_sub_norm_le (D.Φ σ 0 p.2) (P.x₀, P.v')
    have h2 := tb_pair_norm_le P.x₀ P.v'
    have hb' : ‖D.Φ σ 0 p.2 - (P.x₀, P.v')‖ ≤ 3 := by linarith [P.hδ1, P.hδ]
    linarith
  have hv2 : ‖(D.Φ σ 0 p.2).2‖ ≤ ‖P.v'‖ + 1 := by
    have e := norm_snd_le (D.Φ σ 0 p.2 - (P.x₀, P.v'))
    have hh : ‖(D.Φ σ 0 p.2).2 - P.v'‖ ≤ 1 := by
      have := hst.2.1
      linarith [P.hδ1, P.hδ]
    have := norm_sub_norm_le (D.Φ σ 0 p.2).2 P.v'
    linarith
  have hσ' : σ ∈ Icc 0 P.t₁ := hσ
  have b1 := tb_back_bound h P.ht₁T P.ht₁1 P.ht₁ hCE0 hCE hσ' p.1 (by positivity) hv1
  have b2 := tb_back_bound h P.ht₁T P.ht₁1 P.ht₁ hCE0 hCE hσ' p.2 (by positivity) hv2
  constructor
  · rw [mem_closedBall_zero_iff]
    linarith
  · rw [mem_closedBall_zero_iff]
    linarith

/-- Two good pairs at `(σ, r)` and `(σ', r')` with `8 r < r' + |σ - σ'|` cannot coexist. -/
lemma tb_good_contra (P : TbData D) {t σ σ' r r' : ℝ} (ht : t ∈ Ioc 0 P.t₁)
    (hσ : σ ∈ Icc (t / 4) (3 * t / 4)) (hσ' : σ' ∈ Icc (t / 4) (3 * t / 4))
    {z z' : Phase} (g1 : tbGood P t σ r z z') (g2 : tbGood P t σ' r' z z')
    (hd : 8 * r < r' + |σ - σ'|) : False := by
  have hσI : σ ∈ Icc 0 t := ⟨by linarith [hσ.1, ht.1], by linarith [hσ.2, ht.1]⟩
  have h1 := g1.2.2
  have h2 := g2.2.1 σ hσI
  linarith

/-- Encounter sets at distinct times `σ, σ'` with `|σ - σ'| ≥ 8 r` are disjoint. -/
lemma tb_disj_time (P : TbData D) {t σ σ' r : ℝ} (ht : t ∈ Ioc 0 P.t₁)
    (hσ : σ ∈ Icc (t / 4) (3 * t / 4)) (hσ' : σ' ∈ Icc (t / 4) (3 * t / 4))
    (hr : r ∈ Ioc 0 (P.c₁ * t)) (hd : 8 * r ≤ |σ - σ'|) :
    Disjoint (tbS P σ r) (tbS P σ' r) := by
  refine Set.disjoint_left.2 (fun p hp hp' => ?_)
  refine tb_good_contra P ht hσ hσ' (tb_good_of_mem P ht hσ hr hp)
    (tb_good_of_mem P ht hσ' hr hp') ?_
  have := hr.1
  linarith

/-- Encounter sets at scales `r < r'` with `r' > 8 r` are disjoint, at any two times. -/
lemma tb_disj_scale (P : TbData D) {t σ σ' r r' : ℝ} (ht : t ∈ Ioc 0 P.t₁)
    (hσ : σ ∈ Icc (t / 4) (3 * t / 4)) (hσ' : σ' ∈ Icc (t / 4) (3 * t / 4))
    (hr : r ∈ Ioc 0 (P.c₁ * t)) (hr' : r' ∈ Ioc 0 (P.c₁ * t)) (hrr : 8 * r < r') :
    Disjoint (tbS P σ r) (tbS P σ' r') := by
  refine Set.disjoint_left.2 (fun p hp hp' => ?_)
  refine tb_good_contra P ht hσ hσ' (tb_good_of_mem P ht hσ hr hp)
    (tb_good_of_mem P ht hσ' hr' hp') ?_
  have := abs_nonneg (σ - σ')
  linarith

lemma tbS_measurable (P : TbData D) {σ : ℝ} (hσ : σ ∈ profileTimeInterval T) (r : ℝ) :
    MeasurableSet (tbS P σ r) :=
  (tbStates_measurable _ _ _ _ _ _).preimage
    ((D.frame.pushes_measure σ hσ).measurable.prodMap (D.frame.pushes_measure σ hσ).measurable)

/-- The union of the encounter sets at the times `σ_k = t/4 + 8 r k`, `k < ⌊t/(16 r)⌋`,
has measure at least `c t r²`. -/
theorem tb_vol_union (h : PathLossProfile T f) (P : TbData D) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Ioc 0 P.t₁, ∀ r : ℝ, 0 < r → r ≤ P.c₁ * t → r ≤ t / 64 →
      ENNReal.ofReal (c * (t * r ^ 2)) ≤
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))
          (⋃ k ∈ Finset.range ⌊t / (16 * r)⌋₊, tbS P (t / 4 + 8 * r * k) r) := by
  obtain ⟨c, hc, hvol⟩ := tb_vol_S h P
  refine ⟨c / 32, div_pos hc (by norm_num), ?_⟩
  intro t ht r hr hrc hr64
  have ht0 : 0 < t := ht.1
  have htt₁ : t ≤ P.t₁ := ht.2
  have hr1 : r ≤ 1 := by
    have : P.c₁ * t ≤ t := mul_le_of_le_one_left ht0.le P.hc₁1
    linarith [P.ht₁1]
  have hx4 : 4 ≤ t / (16 * r) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hnle : ((⌊t / (16 * r)⌋₊ : ℕ) : ℝ) ≤ t / (16 * r) := Nat.floor_le (by positivity)
  have hnge : t / (16 * r) - 1 ≤ ((⌊t / (16 * r)⌋₊ : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one (t / (16 * r)); linarith
  have hn32 : t / (32 * r) ≤ ((⌊t / (16 * r)⌋₊ : ℕ) : ℝ) := by
    have e : t / (32 * r) = (t / (16 * r)) / 2 := by field_simp <;> ring
    rw [e]; linarith
  set n := ⌊t / (16 * r)⌋₊ with hn
  -- the times lie in [t/4, 3t/4]
  have hmem : ∀ k ∈ Finset.range n, t / 4 + 8 * r * k ∈ Icc (t / 4) (3 * t / 4) := by
    intro k hk
    have hk' : (k : ℝ) ≤ t / (16 * r) := by
      have : k < n := Finset.mem_range.mp hk
      have : (k : ℝ) ≤ n := by exact_mod_cast this.le
      linarith
    have e : 8 * r * (t / (16 * r)) = t / 2 := by field_simp <;> ring
    have : 8 * r * (k : ℝ) ≤ t / 2 := by
      rw [← e]; exact mul_le_mul_of_nonneg_left hk' (by positivity)
    constructor <;> nlinarith [mul_nonneg hr.le (Nat.cast_nonneg k)]
  have hσin : ∀ k ∈ Finset.range n, t / 4 + 8 * r * k ∈ Icc (0 : ℝ) P.t₁ := by
    intro k hk
    have := hmem k hk
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hdisj : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint
      (fun k : ℕ => tbS P (t / 4 + 8 * r * k) r) := by
    intro k hk k' hk' hne
    simp only [Finset.coe_range, Set.mem_Iio] at hk hk'
    have hk1 : (1 : ℝ) ≤ |(k : ℝ) - (k' : ℝ)| := by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have : (k : ℝ) + 1 ≤ k' := by exact_mod_cast hlt
        exact le_abs.2 (Or.inr (by linarith))
      · have : (k' : ℝ) + 1 ≤ k := by exact_mod_cast hlt
        exact le_abs.2 (Or.inl (by linarith))
    have hdiff : |(t / 4 + 8 * r * k) - (t / 4 + 8 * r * k')| = 8 * r * |(k : ℝ) - (k' : ℝ)| := by
      rw [show (t / 4 + 8 * r * k) - (t / 4 + 8 * r * k') = 8 * r * ((k : ℝ) - (k' : ℝ)) by ring,
        abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8 * r)]
    refine tb_disj_time P ht (hmem k (Finset.mem_range.2 hk)) (hmem k' (Finset.mem_range.2 hk'))
      ⟨by positivity, hrc⟩ ?_
    rw [hdiff]
    nlinarith
  have hmeas : ∀ k ∈ Finset.range n, MeasurableSet (tbS P (t / 4 + 8 * r * k) r) := by
    intro k hk
    exact tbS_measurable P (⟨(hσin k hk).1, by linarith [(hσin k hk).2, P.ht₁T]⟩) r
  rw [measure_biUnion_finset hdisj hmeas]
  calc ENNReal.ofReal (c / 32 * (t * r ^ 2))
      ≤ ENNReal.ofReal (n * (c * r ^ 3)) := by
        apply ENNReal.ofReal_le_ofReal
        have e : c / 32 * (t * r ^ 2) = t / (32 * r) * (c * r ^ 3) := by
          field_simp <;> ring
        rw [e]
        exact mul_le_mul_of_nonneg_right hn32 (by positivity)
    _ = ∑ k ∈ Finset.range n, ENNReal.ofReal (c * r ^ 3) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range n, ((vlasovMeasure f 0).prod (vlasovMeasure f 0))
          (tbS P (t / 4 + 8 * r * k) r) :=
        Finset.sum_le_sum (fun k hk => hvol _ (hσin k hk) r hr.le hr1)

end RieszChaos
