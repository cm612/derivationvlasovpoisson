module
public import RepulsiveChaos.Blocks.Launch.Forest
public import RepulsiveChaos.Blocks.Launch.Ball

/-! Large launch groups (blueprint BLOCKS-PROOFS, LG3): union bound over spanning forests of the
set of labels in large groups. Upstream of `Blocks/Selection.lean`. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical Filter
open scoped ENNReal

/-- A candidate forest on `U` (identity off `U`): a potential decreasing along non-fixed labels,
and at most `U.card / (m₀+1)` fixed labels. -/
def GoodIdx {n : ℕ} (m₀ : ℕ) (U : Finset (Fin n)) (h : Fin n → Fin n) : Prop :=
  (∃ ψ : Fin n → ℕ, ∀ v ∈ U.filter (fun v => h v ≠ v), ψ (h v) < ψ v) ∧
    (m₀ + 1) * (U.filter (fun v => h v = v)).card ≤ U.card

/-- The edge event of a candidate forest: every non-fixed label of `U` is joined to its parent. -/
def idxEvent (δ : ℝ) (n : ℕ) (U : Finset (Fin n)) (h : Fin n → Fin n) : Set (Fin n → Phase) :=
  ⋂ v ∈ U.filter (fun v => h v ≠ v), {Z | (Z v, Z (h v)) ∈ edgeRel δ n}

lemma idx_prob {m : ℕ} (δ : ℝ) (μ : Measure Phase) [IsProbabilityMeasure μ] (c0 : ℝ)
    (hμ : ∀ b : Phase, μ {a | (a, b) ∈ edgeRel δ (m+1)} ≤ ENNReal.ofReal c0)
    (m₀ : ℕ) (U : Finset (Fin (m+1))) (h : Fin (m+1) → Fin (m+1)) (hg : GoodIdx m₀ U h) :
    Measure.pi (fun _ : Fin (m+1) => μ) (idxEvent δ (m+1) U h) ≤
      ENNReal.ofReal c0 ^ (U.filter (fun v => h v ≠ v)).card := by
  obtain ⟨⟨ψ, hψ⟩, _⟩ := hg
  exact tree_chain μ (edgeRel δ (m+1)) (measurableSet_edgeRel δ (m+1)) (ENNReal.ofReal c0)
    ENNReal.ofReal_ne_top hμ h ψ _ (fun v hv => ⟨(Finset.mem_filter.1 hv).2, hψ v hv⟩)

/-- Counting consequence of `GoodIdx`: `m₀ · |U| ≤ (m₀+1) · |non-fixed labels|`. -/
lemma good_count {n : ℕ} (m₀ : ℕ) (U : Finset (Fin n)) (h : Fin n → Fin n) (hg : GoodIdx m₀ U h) :
    m₀ * U.card ≤ (m₀ + 1) * (U.filter (fun v => h v ≠ v)).card := by
  obtain ⟨_, hfix⟩ := hg
  have hsplit : (U.filter (fun v => h v = v)).card + (U.filter (fun v => h v ≠ v)).card = U.card := by
    have := Finset.card_filter_add_card_filter_not (s := U) (fun v => h v = v)
    simpa [ne_eq] using this
  nlinarith

/-- Real bound: a `c0`-probability per non-fixed label, with `c0 ≤ 1`, gives
`c0^w ≤ (exp (θ log c0))^M` whenever `θ M ≤ w`. -/
lemma pow_le_exp_pow {c0 θ : ℝ} (hc0 : 0 < c0) (hc1 : c0 ≤ 1) (hθ : 0 ≤ θ) {M w : ℕ}
    (hw : θ * M ≤ w) :
    c0 ^ w ≤ (Real.exp (θ * Real.log c0)) ^ M := by
  have hlog : Real.log c0 ≤ 0 := Real.log_nonpos hc0.le hc1
  have e1 : c0 ^ w = Real.exp ((w : ℝ) * Real.log c0) := by
    rw [Real.exp_nat_mul, Real.exp_log hc0]
  have e2 : (Real.exp (θ * Real.log c0)) ^ M = Real.exp ((M : ℝ) * (θ * Real.log c0)) :=
    (Real.exp_nat_mul _ _).symm
  rw [e1, e2]
  apply Real.exp_le_exp.2
  have hw' : (θ * M : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  nlinarith

/-- Candidate subsets `U` of labels with `L < |U|`. -/
noncomputable def ufam (L : ℝ) (n : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ.powerset).filter (fun U => L < (U.card : ℝ))

/-- Candidate forests on `U`: functions that are the identity off `U` and good. -/
noncomputable def innerFam (m₀ : ℕ) {n : ℕ} (U : Finset (Fin n)) : Finset (Fin n → Fin n) :=
  (Fintype.piFinset (fun v => if v ∈ U then U else {v})).filter (fun h => GoodIdx m₀ U h)

noncomputable def candidates (m₀ : ℕ) (L : ℝ) (n : ℕ) : Finset (Σ _ : Finset (Fin n), Fin n → Fin n) :=
  (ufam L n).sigma (innerFam m₀)

/-- Witness: the forest of parents restricted to the large labels is a candidate whose edge event
contains `Z`. -/
lemma witness {m : ℕ} (δ : ℝ) (m₀ : ℕ) (L : ℝ) (Z : Config (m+1))
    (hZ : L < ((Finset.univ.filter (fun i => m₀ < (launchGroup δ Z i).card)).card : ℝ)) :
    ∃ p ∈ candidates m₀ L (m+1), Z ∈ idxEvent δ (m+1) p.1 p.2 := by
  set U := Finset.univ.filter (fun i => m₀ < (launchGroup δ Z i).card) with hUdef
  set h' : Fin (m+1) → Fin (m+1) := fun v => if v ∈ U then parent δ Z v else v with hh'
  have hmemU : ∀ v, v ∈ U ↔ m₀ < (launchGroup δ Z v).card := by
    intro v; rw [hUdef, Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have hpar_mem : ∀ v ∈ U, parent δ Z v ∈ U := by
    intro v hv
    rw [hmemU] at hv ⊢
    rw [forest_launchGroup_eq_of_same δ Z (parent_same δ Z v)]
    exact hv
  have hU_mem : U ∈ ufam L (m+1) := by
    unfold ufam
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_powerset.2 (Finset.subset_univ _), hZ⟩
  have hh'_mem : h' ∈ innerFam m₀ U := by
    unfold innerFam
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun v => ?_, ?_⟩
    · by_cases hv : v ∈ U
      · simp only [hh', hv, if_true, if_pos]
        exact hpar_mem v hv
      · simp only [hh', hv, if_false]
        exact Finset.mem_singleton_self v
    · constructor
      · refine ⟨depth δ Z, fun v hv => ?_⟩
        rw [Finset.mem_filter] at hv
        obtain ⟨hvU, hne⟩ := hv
        have hpar : h' v = parent δ Z v := by simp only [hh', if_pos hvU]
        have hr : v ≠ root δ Z v := fun hr => hne (by rw [hpar]; exact (parent_eq_self_iff δ Z v).2 hr)
        rw [hpar] at hne ⊢
        exact parent_depth_lt δ Z hr
      · have hfilt : U.filter (fun v => h' v = v) = U.filter (fun v => v = root δ Z v) := by
          apply Finset.filter_congr
          intro v hv
          have hpar : h' v = parent δ Z v := by simp only [hh', if_pos hv]
          rw [hpar]
          exact parent_eq_self_iff δ Z v
        rw [hfilt]
        exact card_roots_le δ Z m₀
  refine ⟨⟨U, h'⟩, Finset.mem_sigma.2 ⟨hU_mem, hh'_mem⟩, ?_⟩
  show Z ∈ idxEvent δ (m+1) U h'
  unfold idxEvent
  refine Set.mem_iInter₂.2 (fun v hv => ?_)
  rw [Finset.mem_filter] at hv
  obtain ⟨hvU, hne⟩ := hv
  have hpar : h' v = parent δ Z v := by simp only [hh', if_pos hvU]
  have hr : v ≠ root δ Z v := fun hr => hne (by rw [hpar]; exact (parent_eq_self_iff δ Z v).2 hr)
  show (Z v, Z (h' v)) ∈ edgeRel δ (m+1)
  rw [hpar, ← launchGroupEdge_iff]
  exact launchGroupEdge_symm δ Z (parent_edge δ Z hr)

lemma piFinset_card_eq {n : ℕ} (U : Finset (Fin n)) :
    (Fintype.piFinset (fun v : Fin n => if v ∈ U then U else {v})).card = U.card ^ U.card := by
  rw [Fintype.card_piFinset]
  have h1 : ∀ v : Fin n, (if v ∈ U then U else {v}).card = if v ∈ U then U.card else 1 := by
    intro v; split_ifs <;> simp
  rw [Finset.prod_congr rfl (fun v _ => h1 v), Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const]

lemma inner_card_le {n : ℕ} (m₀ : ℕ) (U : Finset (Fin n)) :
    (innerFam m₀ U).card ≤ U.card ^ U.card := by
  rw [← piFinset_card_eq U]
  exact Finset.card_filter_le _ _

lemma choose_pow_bound (n k : ℕ) :
    ((n.choose k : ℕ) : ℝ) * (k : ℝ) ^ k ≤ (n : ℝ) ^ k * Real.exp 1 ^ k := by
  have h1 : ((n.choose k : ℕ) : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) :=
    Nat.choose_le_pow_div (α := ℝ) k n
  have h2 : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  have h3 : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  calc ((n.choose k : ℕ) : ℝ) * (k : ℝ) ^ k ≤ (n : ℝ) ^ k / (k.factorial : ℝ) * (k : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (n : ℝ) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by ring
    _ ≤ (n : ℝ) ^ k * Real.exp (k : ℝ) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (n : ℝ) ^ k * Real.exp 1 ^ k := by rw [h3]

/-- (LG3, union bound) Probability of more than `L` labels in large launch groups. -/
lemma large_union {m : ℕ} (δ : ℝ) (μ : Measure Phase) [IsProbabilityMeasure μ] (c0 : ℝ)
    (hc0 : 0 < c0) (hc1 : c0 ≤ 1)
    (hμ : ∀ b : Phase, μ {a | (a, b) ∈ edgeRel δ (m+1)} ≤ ENNReal.ofReal c0)
    (m₀ : ℕ) (L : ℝ)
    (hq : ((m+1 : ℕ) : ℝ) * Real.exp 1 *
      Real.exp ((m₀ : ℝ) / ((m₀ : ℝ) + 1) * Real.log c0) ≤ 1) :
    Measure.pi (fun _ : Fin (m+1) => μ)
      {Z : Config (m+1) | L < ((Finset.univ.filter (fun i => m₀ < (launchGroup δ Z i).card)).card : ℝ)} ≤
      ENNReal.ofReal ((((m+1 : ℕ) : ℝ) + 1) *
        (((m+1 : ℕ) : ℝ) * Real.exp 1 * Real.exp ((m₀ : ℝ) / ((m₀ : ℝ) + 1) * Real.log c0)) ^ L) := by
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = (m₀ : ℝ) / ((m₀ : ℝ) + 1) := ⟨_, rfl⟩
  obtain ⟨d, hddef⟩ : ∃ d : ℝ, d = Real.exp (θ * Real.log c0) := ⟨_, rfl⟩
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = ((m+1 : ℕ) : ℝ) * Real.exp 1 * d := ⟨_, rfl⟩
  rw [← hθdef, ← hddef, ← hqdef] at hq ⊢
  have hqpos : 0 < q := by rw [hqdef, hddef]; positivity
  have hθ0 : 0 ≤ θ := by rw [hθdef]; positivity
  have hcover : {Z : Config (m+1) | L < ((Finset.univ.filter
      (fun i => m₀ < (launchGroup δ Z i).card)).card : ℝ)} ⊆
      ⋃ p ∈ candidates m₀ L (m+1), idxEvent δ (m+1) p.1 p.2 := by
    intro Z hZ
    obtain ⟨p, hp, hZp⟩ := witness δ m₀ L Z hZ
    exact Set.mem_iUnion₂.2 ⟨p, hp, hZp⟩
  have hidx : ∀ p ∈ candidates m₀ L (m+1),
      Measure.pi (fun _ : Fin (m+1) => μ) (idxEvent δ (m+1) p.1 p.2) ≤
        ENNReal.ofReal (d ^ p.1.card) := by
    rintro ⟨U, h⟩ hp
    obtain ⟨_, hh⟩ := Finset.mem_sigma.1 hp
    have hg : GoodIdx m₀ U h := (Finset.mem_filter.1 hh).2
    refine (idx_prob δ μ c0 hμ m₀ U h hg).trans ?_
    rw [← ENNReal.ofReal_pow hc0.le]
    apply ENNReal.ofReal_le_ofReal
    have hcount := good_count m₀ U h hg
    have hw : θ * (U.card : ℝ) ≤ ((U.filter (fun v => h v ≠ v)).card : ℝ) := by
      have hcast : ((m₀ * U.card : ℕ) : ℝ) ≤ (((m₀ + 1) * (U.filter (fun v => h v ≠ v)).card : ℕ) : ℝ) := by
        exact_mod_cast hcount
      push_cast at hcast
      rw [hθdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [hcast]
    rw [hddef]
    exact pow_le_exp_pow hc0 hc1 hθ0 hw
  have hsum_inner : ∀ U ∈ ufam L (m+1), ∑ h ∈ innerFam m₀ U, ENNReal.ofReal (d ^ U.card) ≤
      ENNReal.ofReal (((U.card : ℝ)) ^ U.card * d ^ U.card) := by
    intro U _
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hcardI : ((innerFam m₀ U).card : ℝ) ≤ (U.card : ℝ) ^ U.card := by
      exact_mod_cast inner_card_le m₀ U
    have hdn : (0 : ℝ) ≤ d ^ U.card := by rw [hddef]; positivity
    nlinarith [mul_le_mul_of_nonneg_right hcardI hdn]
  have hdisj_term : ∀ k ∈ Finset.range (m+1+1), ((m+1).choose k) • (if L < (k : ℝ) then
      ENNReal.ofReal ((k : ℝ) ^ k * d ^ k) else 0) ≤ ENNReal.ofReal (q ^ L) := by
    intro k _
    split_ifs with hL
    · rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have hdk : (0 : ℝ) ≤ d ^ k := by rw [hddef]; positivity
      calc (((m+1).choose k : ℕ) : ℝ) * ((k : ℝ) ^ k * d ^ k)
          = (((m+1).choose k : ℕ) : ℝ) * (k : ℝ) ^ k * d ^ k := by ring
        _ ≤ ((m+1 : ℕ) : ℝ) ^ k * Real.exp 1 ^ k * d ^ k :=
            mul_le_mul_of_nonneg_right (choose_pow_bound (m+1) k) hdk
        _ = q ^ k := by rw [hqdef, mul_pow, mul_pow]
        _ = q ^ (k : ℝ) := (Real.rpow_natCast q k).symm
        _ ≤ q ^ L := Real.rpow_le_rpow_of_exponent_ge hqpos hq hL.le
    · simp
  calc Measure.pi (fun _ : Fin (m+1) => μ) {Z : Config (m+1) | L < ((Finset.univ.filter
        (fun i => m₀ < (launchGroup δ Z i).card)).card : ℝ)}
      ≤ Measure.pi (fun _ : Fin (m+1) => μ)
          (⋃ p ∈ candidates m₀ L (m+1), idxEvent δ (m+1) p.1 p.2) := measure_mono hcover
    _ ≤ ∑ p ∈ candidates m₀ L (m+1), Measure.pi (fun _ : Fin (m+1) => μ)
          (idxEvent δ (m+1) p.1 p.2) := measure_biUnion_finset_le _ _
    _ ≤ ∑ p ∈ candidates m₀ L (m+1), ENNReal.ofReal (d ^ p.1.card) := Finset.sum_le_sum hidx
    _ = ∑ U ∈ ufam L (m+1), ∑ h ∈ innerFam m₀ U, ENNReal.ofReal (d ^ U.card) := by
        unfold candidates; rw [Finset.sum_sigma]
    _ ≤ ∑ U ∈ ufam L (m+1), ENNReal.ofReal (((U.card : ℝ)) ^ U.card * d ^ U.card) :=
        Finset.sum_le_sum hsum_inner
    _ = ∑ U ∈ Finset.univ.powerset, (if L < (U.card : ℝ) then
          ENNReal.ofReal (((U.card : ℝ)) ^ U.card * d ^ U.card) else 0) := by
        unfold ufam; rw [Finset.sum_filter]
    _ = ∑ k ∈ Finset.range (m+1+1), ((m+1).choose k) • (if L < (k : ℝ) then
          ENNReal.ofReal ((k : ℝ) ^ k * d ^ k) else 0) :=
        by
          have h := Finset.sum_powerset_apply_card (f := fun k : ℕ => if L < (k : ℝ) then
            ENNReal.ofReal ((k : ℝ) ^ k * d ^ k) else 0) (x := (Finset.univ : Finset (Fin (m+1))))
          rw [Finset.card_univ, Fintype.card_fin] at h
          exact h
    _ ≤ ∑ _k ∈ Finset.range (m+1+1), ENNReal.ofReal (q ^ L) := Finset.sum_le_sum hdisj_term
    _ = ENNReal.ofReal ((((m+1 : ℕ) : ℝ) + 1) * q ^ L) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        push_cast
        ring

lemma blockH_pos {N : ℕ} (hN : 2 ≤ N) : 0 < blockH N := by
  unfold blockH spacingD
  exact Real.sqrt_pos.2 (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) _)

lemma bumpW_pos (δ : ℝ) {N : ℕ} (hN : 2 ≤ N) : 0 < bumpW δ N := by
  unfold bumpW
  exact Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) _

lemma log_c0_formula (δ C : ℝ) {N : ℕ} (hN : 2 ≤ N) (hC : 0 < C) :
    Real.log (C * (blockH N) ^ 3 * (bumpW δ N) ^ 6) =
      Real.log C - (1 + 6 * δ / 100) * Real.log N := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hb := blockH_pos hN
  have hw := bumpW_pos δ hN
  rw [Real.log_mul (mul_ne_zero hC.ne' (pow_ne_zero 3 hb.ne')) (pow_ne_zero 6 hw.ne'),
    Real.log_mul hC.ne' (pow_ne_zero 3 hb.ne'), Real.log_pow, Real.log_pow]
  have hlb : Real.log (blockH N) = -(Real.log N) / 6 := by
    unfold blockH spacingD
    rw [Real.log_sqrt (Real.rpow_nonneg hN0.le _), Real.log_rpow hN0]
    ring
  have hlw : Real.log (bumpW δ N) = (-1/12 - δ/100) * Real.log N := by
    unfold bumpW
    rw [Real.log_rpow hN0]
  rw [hlb, hlw]
  push_cast
  ring

/-- Threshold (in `log N`) beyond which the numerical estimates of LG3 hold. -/
noncomputable def largeThreshold (δ C a : ℝ) (m₀ : ℕ) : ℝ :=
  (2 / (1/6 - δ/8) + |1 + (m₀ : ℝ) / ((m₀ : ℝ) + 1) * Real.log C| + a + 1) /
    ((m₀ : ℝ) / ((m₀ : ℝ) + 1) * (1 + 6 * δ / 100) - 1) + |Real.log C|

/-- Numerical estimates for LG3: the edge constant is at most `1`, the effective base `q` is at most
`1`, and the union bound is at most `exp(-(a+1) L)`. -/
lemma large_numeric (δ C a : ℝ) (m₀ : ℕ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hm : 2 ≤ (6 * δ / 100) * m₀) (hC : 0 < C) (ha : 1 ≤ a) {N : ℕ} (hN : 2 ≤ N)
    (hlg : largeThreshold δ C a m₀ ≤ Real.log N) :
    C * (blockH N) ^ 3 * (bumpW δ N) ^ 6 ≤ 1 ∧
    ((N : ℝ) * Real.exp 1 * Real.exp ((m₀ : ℝ) / ((m₀ : ℝ) + 1) *
      Real.log (C * (blockH N) ^ 3 * (bumpW δ N) ^ 6))) ≤ 1 ∧
    ((N : ℝ) + 1) * (((N : ℝ) * Real.exp 1 * Real.exp ((m₀ : ℝ) / ((m₀ : ℝ) + 1) *
      Real.log (C * (blockH N) ^ 3 * (bumpW δ N) ^ 6))) ^ likelihoodScale δ N) ≤
      Real.exp (-(a + 1) * likelihoodScale δ N) := by
  unfold largeThreshold at hlg
  have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hLog := log_c0_formula δ C hN hC
  have hc0pos : 0 < C * (blockH N) ^ 3 * (bumpW δ N) ^ 6 :=
    mul_pos (mul_pos hC (pow_pos (blockH_pos hN) 3)) (pow_pos (bumpW_pos δ hN) 6)
  obtain ⟨c0, hc0def⟩ : ∃ c0 : ℝ, c0 = C * (blockH N) ^ 3 * (bumpW δ N) ^ 6 := ⟨_, rfl⟩
  rw [← hc0def] at hLog hc0pos ⊢
  obtain ⟨lam, hlam⟩ : ∃ l : ℝ, l = Real.log N := ⟨_, rfl⟩
  rw [← hlam] at hLog hlg
  obtain ⟨ε, hεdef⟩ : ∃ e : ℝ, e = 1/6 - δ/8 := ⟨_, rfl⟩
  obtain ⟨θ, hθdef⟩ : ∃ t : ℝ, t = (m₀ : ℝ) / ((m₀ : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hθdef] at hlg ⊢
  rw [← hεdef] at hlg
  have hε : 0 < ε := by rw [hεdef]; linarith
  have hm0 : (0:ℝ) < m₀ := by
    by_contra hcon
    push_neg at hcon
    nlinarith [Nat.cast_nonneg (α := ℝ) m₀]
  have hθpos : 0 < θ := by rw [hθdef]; exact div_pos hm0 (by positivity)
  obtain ⟨γ, hγdef⟩ : ∃ g : ℝ, g = θ * (1 + 6 * δ / 100) - 1 := ⟨_, rfl⟩
  rw [← hγdef] at hlg
  have hγ : 0 < γ := by
    have hm1 : (0:ℝ) < (m₀ : ℝ) + 1 := by positivity
    have hm1' : (m₀ : ℝ) + 1 ≠ 0 := hm1.ne'
    have key : γ * ((m₀ : ℝ) + 1) = (6 * δ / 100) * m₀ - 1 := by
      rw [hγdef, hθdef]; field_simp; ring
    nlinarith
  obtain ⟨κ, hκdef⟩ : ∃ k : ℝ, k = 1 + θ * Real.log C := ⟨_, rfl⟩
  rw [← hκdef] at hlg
  have hX : 2 / ε + |κ| + a + 1 ≤ lam * γ := by
    have h0 : (2 / ε + |κ| + a + 1) / γ ≤ lam := by
      linarith [abs_nonneg (Real.log C)]
    have := (div_le_iff₀ hγ).1 h0
    linarith
  have hlamC : |Real.log C| ≤ lam := by
    have h1 : 0 ≤ (2 / ε + |κ| + a + 1) / γ := by
      apply div_nonneg _ hγ.le
      have := abs_nonneg κ
      have : 0 < 2 / ε := by positivity
      linarith
    linarith
  have hlam0 : 0 ≤ lam := le_trans (abs_nonneg _) hlamC
  have hc01 : c0 ≤ 1 := by
    have hle : Real.log c0 ≤ 0 := by
      rw [hLog]
      nlinarith [le_abs_self (Real.log C), mul_nonneg (show (0:ℝ) ≤ 6 * δ / 100 by positivity) hlam0]
    have := (Real.exp_log hc0pos).symm
    rw [this]
    exact Real.exp_le_one_iff.2 hle
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = (N : ℝ) * Real.exp 1 * Real.exp (θ * Real.log c0) := ⟨_, rfl⟩
  rw [← hqdef]
  have hqpos : 0 < q := by
    rw [hqdef]; exact mul_pos (mul_pos hN0 (Real.exp_pos 1)) (Real.exp_pos _)
  have hlogq : Real.log q = κ - γ * lam := by
    rw [hqdef, Real.log_mul (mul_ne_zero hN0.ne' (Real.exp_pos 1).ne') (Real.exp_pos _).ne',
      Real.log_mul hN0.ne' (Real.exp_pos 1).ne']
    simp only [Real.log_exp]
    rw [← hlam, hLog, hγdef, hκdef]
    ring
  have hq1 : q ≤ 1 := by
    have hle : Real.log q ≤ 0 := by
      rw [hlogq]
      nlinarith [le_abs_self κ, show (0:ℝ) < 2 / ε by positivity]
    calc q = Real.exp (Real.log q) := (Real.exp_log hqpos).symm
      _ ≤ 1 := Real.exp_le_one_iff.2 hle
  refine ⟨hc01, hq1, ?_⟩
  obtain ⟨Lv, hLvdef⟩ : ∃ L : ℝ, L = (N : ℝ) ^ ε := ⟨_, rfl⟩
  have hLvpos : 0 < Lv := by rw [hLvdef]; exact Real.rpow_pos_of_pos hN0 _
  have hLv_eq : likelihoodScale δ N = Lv := by
    unfold likelihoodScale; rw [hLvdef, hεdef]
  rw [hLv_eq]
  have hεl : ε * lam ≤ Lv := by
    have h1 : Lv = Real.exp (lam * ε) := by
      rw [hLvdef, Real.rpow_def_of_pos hN0, ← hlam]
    have h2 := Real.add_one_le_exp (lam * ε)
    rw [h1]
    linarith
  have hqL : q ^ Lv = Real.exp (Real.log q * Lv) := Real.rpow_def_of_pos hqpos _
  have hlogN1 : Real.log ((N : ℝ) + 1) ≤ 2 * lam := by
    have h1 : Real.log ((N : ℝ) + 1) ≤ Real.log ((N : ℝ) ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith [show (2:ℝ) ≤ N from by exact_mod_cast hN])
    rw [Real.log_pow, ← hlam] at h1
    push_cast at h1
    linarith
  have hkey : Real.log ((N : ℝ) + 1) + Real.log q * Lv ≤ -(a + 1) * Lv := by
    rw [hlogq]
    have h2 : 2 * lam ≤ 2 / ε * Lv := by
      have h4 : lam ≤ Lv / ε := by rw [le_div_iff₀ hε]; linarith
      calc 2 * lam ≤ 2 * (Lv / ε) := by linarith
        _ = 2 / ε * Lv := by ring
    have h3 : (2 / ε + κ + a + 1) * Lv ≤ (lam * γ) * Lv :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self κ]) hLvpos.le
    nlinarith [hlogN1, h2, h3]
  rw [← Real.exp_log (show (0:ℝ) < (N:ℝ) + 1 by positivity), hqL, ← Real.exp_add]
  exact Real.exp_le_exp.2 hkey

/-- (LG3) Labels in large groups (forest of large launch groups): choose `m₀ > 1 + 1/(0.06 δ)` (depends on `δ` only); each launch edge costs `N·H³W⁶ = N^{-0.06δ}`,
a group of `n > m₀` labels needs `n-1` edges but only `1` factor `N` for its root count: `P(#{labels in groups of size > m₀} ≥ p) ≤ exp(-(a+1) p)` for `N ≥ N₀(a)`
(union over unions of connected sets, `choose N n ≤ N^n/n!`, LG2).  The statement is for the product law at ANY fixed time `t ∈ [0,T]`. -/
theorem large_group_tail (δ T pad Cdata cdata : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ a : ℝ, 1 ≤ a → ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Icc 0 T,
        productLaw f t N {Z : Config N | likelihoodScale δ N <
          ((Finset.univ.filter (fun i => m₀ < (launchGroup δ Z i).card)).card:ℝ)} ≤
          ENNReal.ofReal (Real.exp (-(a+1)*likelihoodScale δ N)) := by
  obtain ⟨C, hC0, hCbd⟩ := launch_edge_probability δ T pad Cdata cdata
  have hρ : 0 < 6 * δ / 100 := by positivity
  obtain ⟨m₀, hm₀def⟩ : ∃ m₀ : ℕ, m₀ = ⌈2 / (6 * δ / 100)⌉₊ := ⟨_, rfl⟩
  have hm₀1 : 1 ≤ m₀ := by rw [hm₀def]; exact Nat.ceil_pos.2 (by positivity)
  have hm : 2 ≤ (6 * δ / 100) * m₀ := by
    have h1 := Nat.le_ceil (2 / (6 * δ / 100))
    rw [← hm₀def, div_le_iff₀ hρ] at h1
    linarith [mul_comm (6 * δ / 100) (m₀ : ℝ)]
  refine ⟨m₀, hm₀1, fun a ha => ?_⟩
  refine ⟨⌈Real.exp (largeThreshold δ C a m₀)⌉₊ + 2, fun f hf N hN t ht => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have hN2 : 2 ≤ m + 1 := by omega
  have hthr : largeThreshold δ C a m₀ ≤ Real.log ((m + 1 : ℕ) : ℝ) := by
    have h1 : Real.exp (largeThreshold δ C a m₀) ≤ ((m + 1 : ℕ) : ℝ) := by
      push_cast
      have h2 : ((⌈Real.exp (largeThreshold δ C a m₀)⌉₊ + 2 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) :=
        Nat.cast_le.2 hN
      have h3 := Nat.le_ceil (Real.exp (largeThreshold δ C a m₀))
      push_cast at h2
      linarith
    have h4 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h4
  obtain ⟨hc01, hq1, hbound⟩ := large_numeric δ C a m₀ hδ hδ' hm hC0 ha hN2 hthr
  have := repulsive_isProb hf ht
  have hedge : ∀ b : Phase,
      (volume.withDensity fun z => ENNReal.ofReal (f t z)) {y | (y, b) ∈ edgeRel δ (m+1)} ≤
        ENNReal.ofReal (C * (blockH (m+1)) ^ 3 * (bumpW δ (m+1)) ^ 6) := by
    intro b
    refine edge_measure_le δ (m+1) _ _ ?_ b
    intro z₀
    exact hCbd f hf (m+1) hN2 t ht z₀
  have hc0pos : 0 < C * (blockH (m+1)) ^ 3 * (bumpW δ (m+1)) ^ 6 :=
    mul_pos (mul_pos hC0 (pow_pos (blockH_pos hN2) 3)) (pow_pos (bumpW_pos δ hN2) 6)
  rw [productLaw_eq_pi]
  refine (large_union δ (volume.withDensity fun z => ENNReal.ofReal (f t z))
    (C * (blockH (m+1)) ^ 3 * (bumpW δ (m+1)) ^ 6) hc0pos hc01 hedge m₀
    (likelihoodScale δ (m+1)) hq1).trans ?_
  exact ENNReal.ofReal_le_ofReal hbound

end RepulsiveChaos
