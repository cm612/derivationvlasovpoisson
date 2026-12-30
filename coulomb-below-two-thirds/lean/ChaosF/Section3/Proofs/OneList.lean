module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section3.Proofs.VisitCounts
public import ChaosF.Section3.SamplingDefs

/-! # Lists of test paths without omission (`one_list_counts`, L2738-2750)

A list of at most `k` tests is approximated test by test by grid tests (`vc_disc_all`); the grid
lists of cardinality at most `⌊k⌋₊` are counted by a union bound over label sets, which needs no
omission because the batch sizes beat the `exp(O(k L))` number of lists. -/

@[expose] public section

open MeasureTheory Set Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3 VisitTest

/-- The statement of `group_visit_mean` (`Sampling.lean`), taken as a hypothesis. -/
def GroupVisitMean : Prop :=
  ∀ (T pad Cf cf K c₁ : ℝ) (hK : 0 < K) (hc₁ : 0 < c₁) (m m₀ : ℕ),
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∀ n : ℕ, n < m₀ → ∀ parent : Fin n → Fin (n + 1), (∀ u, (parent u).val < u.val + 1) →
      ∀ i₁ i₂ : Fin (n + 1), ∀ τ τ' : VisitTest, τ.Ok φ t₀ N m → τ'.Ok φ t₀ N m →
        let μ := Measure.pi fun _ : Fin (n + 1) => markLaw f t₀
        let tree : Set (Fin (n + 1) → Phase) := {y | ∀ u : Fin n, Linked φ N t₀ (y (parent u)) (y u.succ)}
        (∀ D' : ℝ, sc (2 * eH) N * (N : ℝ) ^ c₁ ≤ D' →
          (N : ℝ≥0∞) ^ (n + 1) * μ (tree ∩ {y | τ.Hit₂ φ t₀ K D' τ' (y i₁) (y i₂)}) ≤ ENNReal.ofReal (C * N * τ.mean₂ D' τ' * (N : ℝ) ^ (-c * n))) ∧
        ∀ (v : Pos) (R : ℝ), 0 < R →
          (N : ℝ≥0∞) ^ (n + 1) * μ (tree ∩ {y | ‖(y i₁).2 - v‖ ≤ R ∧ ∃ u, τ.Hit φ t₀ K u (y i₂)}) ≤
            ENNReal.ofReal (C * N * (τ.len * τ.B ^ 2 * τ.U * R ^ 3) * (N : ℝ) ^ (-c * n))

/-- The product of a set `S` over the coordinates of `A` (hulls of `S` on `A`, the whole space elsewhere) has the measure `μ S ^ |A|`. -/
lemma ol_pi_box {α : Type*} [MeasurableSpace α] {N : ℕ} (μ : Measure α) [IsProbabilityMeasure μ]
    (S : Set α) (A : Finset (Fin N)) :
    (Measure.pi fun _ : Fin N => μ) (univ.pi fun j => if j ∈ A then toMeasurable μ S else univ) = μ S ^ A.card := by
  rw [Measure.pi_pi]
  simp only [apply_ite μ, measure_toMeasurable, measure_univ]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

lemma ol_box_meas {α : Type*} [MeasurableSpace α] {N : ℕ} (μ : Measure α) (S : Set α) (A : Finset (Fin N)) :
    MeasurableSet (univ.pi fun j => if j ∈ A then toMeasurable μ S else univ) := by
  refine MeasurableSet.univ_pi fun j => ?_
  by_cases h : j ∈ A
  · simp only [h, ite_true]; exact measurableSet_toMeasurable _ _
  · simp only [h, ite_false]; exact MeasurableSet.univ


/-- The bad set of a single index: some `b` labels lie in the hull of `S`. -/
noncomputable def ol_bad {α : Type*} [MeasurableSpace α] {N : ℕ} (μ : Measure α) (S : Set α) (b : ℕ) : Set (Fin N → α) :=
  ⋃ A ∈ Finset.powersetCard b (Finset.univ : Finset (Fin N)), univ.pi fun j => if j ∈ A then toMeasurable μ S else univ

lemma ol_bad_meas {α : Type*} [MeasurableSpace α] {N : ℕ} (μ : Measure α) (S : Set α) (b : ℕ) :
    MeasurableSet (ol_bad (N := N) μ S b) :=
  Finset.measurableSet_biUnion _ fun A _ => ol_box_meas μ S A

lemma ol_mem_bad {α : Type*} [MeasurableSpace α] {N : ℕ} (μ : Measure α) (S : Set α) (b : ℕ) (Z : Fin N → α)
    (h : b ≤ (Finset.univ.filter fun j => Z j ∈ S).card) : Z ∈ ol_bad (N := N) μ S b := by
  obtain ⟨A, hAL, hAc⟩ := Finset.exists_subset_card_eq h
  refine mem_biUnion (x := A) (by simp [Finset.mem_powersetCard, hAc]) ?_
  rw [mem_univ_pi]
  intro j
  by_cases hj : j ∈ A
  · simp only [hj, ite_true]
    have := (Finset.mem_filter.1 (hAL hj)).2
    exact subset_toMeasurable _ _ this
  · simp only [hj, ite_false]; exact mem_univ _

lemma ol_not_bad {α : Type*} [MeasurableSpace α] {N : ℕ} (μ : Measure α) (S : Set α) (b : ℕ) (Z : Fin N → α)
    (h : Z ∉ ol_bad (N := N) μ S b) : (Finset.univ.filter fun j => Z j ∈ S).card < b := by
  by_contra hc
  exact h (ol_mem_bad μ S b Z (not_lt.1 hc))

/-- The measure of the bad set: `C(N,b) q^b`. -/
lemma ol_bad_measure {α : Type*} [MeasurableSpace α] {N : ℕ} (μ : Measure α) [IsProbabilityMeasure μ]
    (S : Set α) (q : ℝ) (hq : 0 ≤ q) (hS : μ S ≤ ENNReal.ofReal q) (b : ℕ) :
    (Measure.pi fun _ : Fin N => μ) (ol_bad (N := N) μ S b) ≤
      ENNReal.ofReal (((N.choose b : ℕ) : ℝ) * q ^ b) := by
  calc (Measure.pi fun _ : Fin N => μ) (ol_bad (N := N) μ S b)
      ≤ ∑ A ∈ Finset.powersetCard b (Finset.univ : Finset (Fin N)),
          (Measure.pi fun _ : Fin N => μ) (univ.pi fun j => if j ∈ A then toMeasurable μ S else univ) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ A ∈ Finset.powersetCard b (Finset.univ : Finset (Fin N)), ENNReal.ofReal (q ^ b) := by
        refine Finset.sum_le_sum fun A hA => ?_
        have hc : A.card = b := (Finset.mem_powersetCard.1 hA).2
        rw [ol_pi_box, hc, ENNReal.ofReal_pow hq]
        exact pow_le_pow_left₀ zero_le hS b
    _ = ENNReal.ofReal (((N.choose b : ℕ) : ℝ) * q ^ b) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- The number of families of at most `d` tests from a finite set of size `M` is at most `(2(M+1))^d`. -/
lemma ol_card_sub (Gam : Finset VisitTest) (d : ℕ) :
    (Gam.powerset.filter fun σ => σ.card ≤ d).card ≤ (2 * (Gam.card + 1)) ^ d := by
  classical
  have hsub : Gam.powerset.filter (fun σ => σ.card ≤ d) ⊆
      (Finset.range (d + 1)).biUnion (fun i => Gam.powersetCard i) := by
    intro σ hσ
    rw [Finset.mem_filter, Finset.mem_powerset] at hσ
    rw [Finset.mem_biUnion]
    exact ⟨σ.card, Finset.mem_range.2 (by omega), Finset.mem_powersetCard.2 ⟨hσ.1, rfl⟩⟩
  calc (Gam.powerset.filter fun σ => σ.card ≤ d).card
      ≤ ((Finset.range (d + 1)).biUnion (fun i => Gam.powersetCard i)).card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ Finset.range (d + 1), (Gam.powersetCard i).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ Finset.range (d + 1), (Gam.card + 1) ^ d := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.card_powersetCard]
        have hi' : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        calc Gam.card.choose i ≤ Gam.card ^ i := Nat.choose_le_pow _ _
          _ ≤ (Gam.card + 1) ^ i := Nat.pow_le_pow_left (by omega) _
          _ ≤ (Gam.card + 1) ^ d := Nat.pow_le_pow_right (by omega) hi'
    _ = (d + 1) * (Gam.card + 1) ^ d := by simp
    _ ≤ 2 ^ d * (Gam.card + 1) ^ d :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt Nat.lt_two_pow_self)
    _ = (2 * (Gam.card + 1)) ^ d := (mul_pow 2 _ d).symm

/-- A list of at most `k` tests is approximated by a sub-family of `Gam`, with total mean at most `128` times. -/
lemma ol_approx {φ : ℝ → ℝ → Phase → Phase} {t₀ : ℝ} {N m : ℕ} {K K1 : ℝ} (Gam : Finset VisitTest)
    (hgrid : ∀ τ : VisitTest, τ.Ok φ t₀ N m → ∃ γ ∈ Gam, (∀ u z, τ.Hit φ t₀ K u z → γ.Hit φ t₀ K1 u z) ∧
      γ.mean ≤ 128 * τ.mean ∧ 0 ≤ γ.mean) (Lst : Finset VisitTest) (hL : ∀ τ ∈ Lst, τ.Ok φ t₀ N m) :
    ∃ σ : Finset VisitTest, σ ⊆ Gam ∧ σ.card ≤ Lst.card ∧ ∑ γ ∈ σ, γ.mean ≤ 128 * ∑ τ ∈ Lst, τ.mean ∧
      ∀ τ ∈ Lst, ∃ γ ∈ σ, ∀ u z, τ.Hit φ t₀ K u z → γ.Hit φ t₀ K1 u z := by
  classical
  induction Lst using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp, by simp⟩
  | @insert τ₀ Lst hτ₀ ih =>
    have hL' : ∀ τ ∈ Lst, τ.Ok φ t₀ N m := fun τ hτ => hL τ (Finset.mem_insert_of_mem hτ)
    obtain ⟨σ, hσG, hσc, hσs, hσc'⟩ := ih hL'
    obtain ⟨γ, hγG, hγh, hγm, hγ0⟩ := hgrid τ₀ (hL τ₀ (Finset.mem_insert_self _ _))
    refine ⟨insert γ σ, Finset.insert_subset hγG hσG, ?_, ?_, ?_⟩
    · calc (insert γ σ).card ≤ σ.card + 1 := Finset.card_insert_le _ _
        _ ≤ Lst.card + 1 := by omega
        _ = (insert τ₀ Lst).card := (Finset.card_insert_of_notMem hτ₀).symm
    · have h1 : ∑ x ∈ insert γ σ, x.mean ≤ γ.mean + ∑ x ∈ σ, x.mean := by
        by_cases hm : γ ∈ σ
        · rw [Finset.insert_eq_of_mem hm]; linarith
        · rw [Finset.sum_insert hm]
      rw [Finset.sum_insert hτ₀]
      linarith
    · intro τ hτ
      rcases Finset.mem_insert.1 hτ with rfl | hτ
      · exact ⟨γ, Finset.mem_insert_self _ _, hγh⟩
      · obtain ⟨γ', hγ', h⟩ := hσc' τ hτ
        exact ⟨γ', Finset.mem_insert_of_mem hγ', h⟩

/-- The thresholds on `N` for the grid approximation (as in `visit_counts_proof`). -/
lemma ol_thresh (pad Cf : ℝ) (hCf : 0 < Cf) : ∃ NT : ℕ, ∀ N : ℕ, NT ≤ N → 2 ≤ N → 0 < pad →
    3 * sc eH N ≤ 1 ∧ 3 * sc eH N < pad ∧ max 1 Cf * (3 * sc eH N) ≤ 1 / 21 ∧ 0 ≤ sc eH N := by
  obtain ⟨NH, hNH⟩ := vp_sc_small (min (1 / 3) (1 / (63 * max 1 |Cf|)))
    (lt_min (by norm_num) (by
      apply div_pos one_pos
      have : (0 : ℝ) < max 1 |Cf| := lt_of_lt_of_le one_pos (le_max_left _ _)
      positivity))
  obtain ⟨NP, hNP⟩ : ∃ NP : ℕ, 0 < pad → ∀ N : ℕ, NP ≤ N → sc eH N ≤ pad / 4 := by
    by_cases hpad : 0 < pad
    · obtain ⟨NP, h⟩ := vp_sc_small (pad / 4) (by linarith)
      exact ⟨NP, fun _ N hN => h N hN⟩
    · exact ⟨0, fun h => absurd h hpad⟩
  refine ⟨max NH NP, fun N hN hN2 hpad => ?_⟩
  have hNH' : NH ≤ N := by omega
  have hNP' : NP ≤ N := by omega
  have hsc : sc eH N ≤ min (1 / 3) (1 / (63 * max 1 |Cf|)) := hNH N hNH'
  have hscP : sc eH N ≤ pad / 4 := hNP hpad N hNP'
  have hscpos : 0 < sc eH N := by
    unfold sc
    exact Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) _
  have habs : max 1 |Cf| = max 1 Cf := by rw [abs_of_pos hCf]
  have hH1 : 3 * sc eH N ≤ 1 := by
    have : min (1 / 3) (1 / (63 * max 1 |Cf|)) ≤ 1 / 3 := min_le_left _ _
    linarith
  have hHg : max 1 Cf * (3 * sc eH N) ≤ 1 / 21 := by
    have hM : (0 : ℝ) < max 1 Cf := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hε : min (1 / 3) (1 / (63 * max 1 |Cf|)) ≤ 1 / (63 * max 1 Cf) := by
      rw [habs]; exact min_le_right _ _
    have h3 : 3 * sc eH N ≤ 1 / (21 * max 1 Cf) := by
      have e : 3 * (1 / (63 * max 1 Cf)) = 1 / (21 * max 1 Cf) := by
        field_simp
        ring
      linarith
    calc max 1 Cf * (3 * sc eH N) ≤ max 1 Cf * (1 / (21 * max 1 Cf)) :=
          mul_le_mul_of_nonneg_left h3 hM.le
      _ = 1 / 21 := by field_simp
  refine ⟨hH1, by linarith, hHg, hscpos.le⟩

lemma ol_nat_key (c X Y : ℕ) (h1 : c ≤ 2 * X) (h2 : 1 ≤ X) (h3 : 4 ≤ Y) : c + 1 ≤ X * Y := by
  nlinarith

/-- The numerical bound: `2(2n+2)^10 + 1 ≤ (2N)^(40m+62)` for `n = N^(4m+5)+1`. -/
lemma ol_numeric (N m : ℕ) (hN : 2 ≤ N) :
    2 * (2 * (N ^ (4 * m + 5) + 1) + 2) ^ 10 + 1 ≤ (2 * N) ^ (40 * m + 62) := by
  have hQ4 : 4 ≤ 2 * N := by omega
  have hj : 2 * (N ^ (4 * m + 5) + 1) + 2 ≤ (2 * N) ^ (4 * m + 6) := by
    have h1 : N ^ (4 * m + 5) ≤ (2 * N) ^ (4 * m + 5) := Nat.pow_le_pow_left (by omega) _
    have h2 : 4 ≤ (2 * N) ^ (4 * m + 5) := le_trans hQ4 (Nat.le_self_pow (by omega) _)
    have h3 : (2 * N) ^ (4 * m + 6) = (2 * N) ^ (4 * m + 5) * (2 * N) := pow_succ _ _
    have h4 : (2 * N) ^ (4 * m + 5) * 3 ≤ (2 * N) ^ (4 * m + 5) * (2 * N) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [h3]
    linarith
  have hX : (2 * (N ^ (4 * m + 5) + 1) + 2) ^ 10 ≤ (2 * N) ^ (40 * m + 60) := by
    calc (2 * (N ^ (4 * m + 5) + 1) + 2) ^ 10 ≤ ((2 * N) ^ (4 * m + 6)) ^ 10 := Nat.pow_le_pow_left hj 10
      _ = (2 * N) ^ (40 * m + 60) := by rw [← pow_mul]; congr 1; ring
  have hXpos : 1 ≤ (2 * N) ^ (40 * m + 60) := Nat.one_le_pow _ _ (by omega)
  have hsplit : (2 * N) ^ (40 * m + 62) = (2 * N) ^ (40 * m + 60) * ((2 * N) * (2 * N)) := by
    rw [show 40 * m + 62 = (40 * m + 60) + 2 by ring, pow_add]; ring
  have hQQ : 4 ≤ (2 * N) * (2 * N) := le_trans (by norm_num) (Nat.mul_le_mul hQ4 hQ4)
  rw [hsplit]
  have h5 : 2 * (2 * (N ^ (4 * m + 5) + 1) + 2) ^ 10 ≤ 2 * (2 * N) ^ (40 * m + 60) :=
    Nat.mul_le_mul_left 2 hX
  exact ol_nat_key _ _ _ h5 hXpos hQQ

/-- The number of grid tests with the constant of `visit_counts`: `M + 1 ≤ (2N)^(40m+62)`. -/
lemma ol_card_grid (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N m : ℕ) (hN : 2 ≤ N) :
    (vc_Gam φ t₀ N m (vc_eps N m) (3 * sc eH N) (vc_nn N m)).card + 1 ≤ (2 * N) ^ (40 * m + 62) := by
  have hG := vc_Gam_card_le φ t₀ N m (vc_eps N m) (3 * sc eH N) (vc_nn N m)
  have hb : 2 * (2 * vc_nn N m + 2) ^ 10 + 1 ≤ (2 * N) ^ (40 * m + 62) := by
    rw [vc_nn_eq N m hN]; exact ol_numeric N m hN
  exact le_trans (Nat.add_le_add_right hG 1) hb

/-- `Q^n = exp(n L)` for `Q = 2N` and `L = logScale N = log Q`. -/
lemma ol_pow_exp (N n : ℕ) (hN : 1 ≤ N) : ((2 * N : ℕ) : ℝ) ^ n = Real.exp (n * logScale N) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hQ : (0 : ℝ) < 2 * (N : ℝ) := by linarith
  have hc : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
  have hL : logScale N = Real.log (2 * (N : ℝ)) := rfl
  rw [hc, hL]
  calc (2 * (N : ℝ)) ^ n = (Real.exp (Real.log (2 * (N : ℝ)))) ^ n := by rw [Real.exp_log hQ]
    _ = Real.exp (n * Real.log (2 * (N : ℝ))) := by rw [← Real.exp_natCast_mul]

/-- The probability of a binomial tail: `C(N,b) q^b ≤ e^{-b}` when `e² N q ≤ b`. -/
lemma ol_term (N b : ℕ) (q : ℝ) (hq : 0 ≤ q) (hb : 1 ≤ b) (hbq : Real.exp 2 * ((N : ℝ) * q) ≤ b) :
    ((N.choose b : ℕ) : ℝ) * q ^ b ≤ Real.exp (-(b : ℝ)) := by
  have h := vc_pf_term (N := N) q hq b hb hbq
  have h1 : Real.exp ((b : ℝ) / 2) * Real.exp (-(b : ℝ) / 2) = 1 := by
    rw [← Real.exp_add, show (b : ℝ) / 2 + -(b : ℝ) / 2 = 0 by ring, Real.exp_zero]
  calc ((N.choose b : ℕ) : ℝ) * q ^ b
      = (((N.choose b : ℕ) : ℝ) * (q ^ b * Real.exp ((b : ℝ) / 2))) * Real.exp (-(b : ℝ) / 2) := by
        calc ((N.choose b : ℕ) : ℝ) * q ^ b
            = ((N.choose b : ℕ) : ℝ) * q ^ b * (Real.exp ((b : ℝ) / 2) * Real.exp (-(b : ℝ) / 2)) := by
              rw [h1, mul_one]
          _ = _ := by ring
    _ ≤ Real.exp (-(b : ℝ) / 2) * Real.exp (-(b : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = Real.exp (-(b : ℝ)) := by rw [← Real.exp_add]; congr 1; ring

/-- The abstract omission-free bound: sets `S i` of mass at most `q i`, with batches `b i` large enough, have their
bad sets of total mass at most `∑ e^{-b i}`; off the bad sets, each `S i` contains fewer than `b i` labels. -/
theorem ol_abstract {α : Type*} [MeasurableSpace α] {N : ℕ} (μ : Measure α) [IsProbabilityMeasure μ]
    {ι : Type*} [Fintype ι] (S : ι → Set α) (q : ι → ℝ) (b : ι → ℕ)
    (hq : ∀ i, 0 ≤ q i) (hS : ∀ i, μ (S i) ≤ ENNReal.ofReal (q i))
    (hb1 : ∀ i, 1 ≤ b i) (hb : ∀ i, Real.exp 2 * ((N : ℝ) * q i) ≤ b i) :
    ∃ G : Set (Fin N → α), MeasurableSet G ∧
      (Measure.pi fun _ : Fin N => μ) Gᶜ ≤ ENNReal.ofReal (∑ i, Real.exp (-(b i : ℝ))) ∧
      ∀ Z ∈ G, ∀ i, (Finset.univ.filter fun j => Z j ∈ S i).card < b i := by
  refine ⟨(⋃ i, ol_bad (N := N) μ (S i) (b i))ᶜ, (MeasurableSet.iUnion fun i => ol_bad_meas μ (S i) (b i)).compl,
    ?_, ?_⟩
  · rw [compl_compl]
    calc (Measure.pi fun _ : Fin N => μ) (⋃ i, ol_bad (N := N) μ (S i) (b i))
        ≤ ∑ i, (Measure.pi fun _ : Fin N => μ) (ol_bad (N := N) μ (S i) (b i)) :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ i, ENNReal.ofReal (Real.exp (-(b i : ℝ))) :=
          Finset.sum_le_sum fun i _ =>
            (ol_bad_measure μ (S i) (q i) (hq i) (hS i) (b i)).trans
              (ENNReal.ofReal_le_ofReal (ol_term N (b i) (q i) (hq i) (hb1 i) (hb i)))
      _ = ENNReal.ofReal (∑ i, Real.exp (-(b i : ℝ))) :=
          (ENNReal.ofReal_sum_of_nonneg fun i _ => (Real.exp_pos _).le).symm
  · intro Z hZ i
    exact ol_not_bad μ (S i) (b i) Z (fun h => hZ (Set.mem_iUnion.2 ⟨i, h⟩))

/-- The index family of the lists: the sub-families of `Gam` of cardinality at most `d`. -/
abbrev OlIdx (Gam : Finset VisitTest) (d : ℕ) := ↥(Gam.powerset.filter fun σ => σ.card ≤ d)

/-- The sum over the lists of `exp(-8 L⁴ d)` is at most `exp(-a p)` when `p ≤ 2d` (with `L = logScale N` large). -/
lemma ol_exp_sum (N m d : ℕ) (hN : 2 ≤ N) (Gam : Finset VisitTest) (hG : Gam.card + 1 ≤ (2 * N) ^ (40 * m + 62))
    (a p : ℝ) (ha : 0 < a) (hp0 : 0 ≤ p) (hpd : p ≤ 2 * d) (hd1 : 1 ≤ d)
    (hL : a + (40 * (m : ℝ) + 63) ≤ logScale N) :
    ∑ _σ : OlIdx Gam d, Real.exp (-(8 * logScale N ^ 4 * (d : ℝ))) ≤ Real.exp (-(a * p)) := by
  set L := logScale N with hLdef
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hL1 : 1 ≤ L := by linarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hcardN : (Fintype.card (OlIdx Gam d) : ℝ) ≤ Real.exp ((40 * (m : ℝ) + 63) * d * L) := by
    have h1 : Fintype.card (OlIdx Gam d) ≤ (2 * (Gam.card + 1)) ^ d := by
      rw [Fintype.card_coe]; exact ol_card_sub Gam d
    have hQ2 : 2 ≤ 2 * N := by omega
    have h2 : 2 * (Gam.card + 1) ≤ (2 * N) ^ (40 * m + 63) := by
      calc 2 * (Gam.card + 1) ≤ 2 * (2 * N) ^ (40 * m + 62) := Nat.mul_le_mul_left 2 hG
        _ ≤ (2 * N) ^ (40 * m + 62) * (2 * N) := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hQ2
        _ = (2 * N) ^ (40 * m + 63) := (pow_succ _ _).symm
    have h3 : (2 * (Gam.card + 1)) ^ d ≤ ((2 * N) ^ (40 * m + 63)) ^ d := Nat.pow_le_pow_left h2 d
    have h4 : (Fintype.card (OlIdx Gam d) : ℝ) ≤ ((((2 * N) ^ (40 * m + 63)) ^ d : ℕ) : ℝ) := by
      exact_mod_cast h1.trans h3
    rw [Nat.cast_pow, Nat.cast_pow, ← pow_mul] at h4
    have h5 := ol_pow_exp N ((40 * m + 63) * d) (by omega)
    rw [h5] at h4
    refine h4.trans (le_of_eq ?_)
    congr 1
    push_cast
    ring
  have hfin_key : (40 * (m : ℝ) + 63) * d * L - 8 * L ^ 4 * d ≤ -(a * p) := by
    have hc : 40 * (m : ℝ) + 63 ≤ L := by linarith
    have fC : L ≤ L ^ 4 := by
      calc L = L * 1 := (mul_one L).symm
        _ ≤ L * L ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ hL1) (by linarith)
        _ = L ^ 4 := by ring
    have fE : L * L ≤ L ^ 4 := by
      calc L * L = (L * L) * 1 := (mul_one _).symm
        _ ≤ (L * L) * (L * L) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        _ = L ^ 4 := by ring
    have h1 : (40 * (m : ℝ) + 63) * L * d ≤ L ^ 4 * d := by
      calc (40 * (m : ℝ) + 63) * L * d = ((40 * (m : ℝ) + 63) * L) * d := by ring
        _ ≤ (L * L) * d := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by linarith)) hd0
        _ ≤ L ^ 4 * d := mul_le_mul_of_nonneg_right fE hd0
    have haL : a ≤ L ^ 4 := by linarith
    have h2 : a * p ≤ L ^ 4 * (2 * d) := by
      calc a * p ≤ L ^ 4 * p := mul_le_mul_of_nonneg_right haL hp0
        _ ≤ L ^ 4 * (2 * d) := mul_le_mul_of_nonneg_left hpd (by positivity)
    have h3 : 0 ≤ L ^ 4 * d := by positivity
    nlinarith
  calc ∑ _σ : OlIdx Gam d, Real.exp (-(8 * L ^ 4 * (d : ℝ)))
      = (Fintype.card (OlIdx Gam d) : ℝ) * Real.exp (-(8 * L ^ 4 * (d : ℝ))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ Real.exp ((40 * (m : ℝ) + 63) * d * L) * Real.exp (-(8 * L ^ 4 * (d : ℝ))) :=
        mul_le_mul_of_nonneg_right hcardN (Real.exp_pos _).le
    _ = Real.exp ((40 * (m : ℝ) + 63) * d * L - 8 * L ^ 4 * d) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(a * p)) := Real.exp_le_exp.2 hfin_key

/-- **`one_list_counts`** (L2738-2750): the one-visit test for lists of at most `k` tests, without omission. -/
theorem one_list_counts_proof (T pad Cf cf a K C₁ : ℝ) (ha : 0 < a) (hK : 0 < K) (hC₁ : 1 ≤ C₁) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∀ k : ℝ, likelihoodScale N ≤ k → k ≤ C₁ * likelihoodScale N →
        ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧ ∀ Z ∈ G, OneListOK φ t₀ k Z m K C := by
  rcases lt_or_ge 0 Cf with hCf | hCf
  swap
  · exact ⟨1, one_pos, 0, fun f hf => absurd hf.C_pos (not_lt.2 hCf)⟩
  obtain ⟨Cv, hCv, N₁, hprob⟩ := visit_probability_proof T pad Cf cf (K + 1) (by linarith) (m + 1)
  obtain ⟨NT, hNT⟩ := ol_thresh pad Cf hCf
  obtain ⟨NL, hNL⟩ : ∃ NL : ℕ, NL = ⌈Real.exp (a + (40 * (m : ℝ) + 63))⌉₊ := ⟨_, rfl⟩
  refine ⟨9 + 1024 * Cv, by linarith, max (max N₁ NT) (max NL 2), ?_⟩
  intro f hf φ hφ N hN hN2 t₀ ht k hk1 hk2
  have hN1 : N₁ ≤ N := by omega
  have hNT' : NT ≤ N := by omega
  have hNL' : NL ≤ N := by omega
  have hpad : 0 < pad := hf.pad_pos
  obtain ⟨hH1, hHpad, hHg, hH0⟩ := hNT N hNT' hN2 hpad
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hp1 : 1 ≤ likelihoodScale N := by
    unfold likelihoodScale
    exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by unfold eta; norm_num)
  have hp0 : 0 ≤ likelihoodScale N := by linarith
  have hk0 : 0 ≤ k := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hLbig : a + (40 * (m : ℝ) + 63) ≤ logScale N := by
    have hexp : Real.exp (a + (40 * (m : ℝ) + 63)) ≤ (N : ℝ) := by
      have h1 : Real.exp (a + (40 * (m : ℝ) + 63)) ≤ (NL : ℝ) := by
        rw [hNL]; exact Nat.le_ceil _
      have h2 : (NL : ℝ) ≤ N := by exact_mod_cast hNL'
      linarith
    have h := Real.log_le_log (Real.exp_pos _)
      (show Real.exp (a + (40 * (m : ℝ) + 63)) ≤ 2 * (N : ℝ) by linarith)
    rw [Real.log_exp] at h
    have hLd : logScale N = Real.log (2 * (N : ℝ)) := rfl
    rw [hLd]; exact h
  have hL1 : 1 ≤ logScale N := by linarith
  have hP1 : 1 ≤ logScale N ^ 4 := one_le_pow₀ hL1
  have hP0 : 0 ≤ logScale N ^ 4 := by linarith
  haveI hμ : IsProbabilityMeasure (RepulsiveChaos.markLaw f t₀) :=
    (dns_markLaw_facts hf.toDensData t₀ (vc_t0_win hpad ht)).1
  have hprodEq : RepulsiveChaos.productLaw f t₀ N =
      Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f t₀) :=
    (dns_markLaw_facts hf.toDensData t₀ (vc_t0_win hpad ht)).2 N
  have hpr := (hprob f hf φ hφ N hN1 t₀ ht).1
  obtain ⟨Gam, hGam⟩ : ∃ Gam : Finset VisitTest,
      Gam = vc_Gam φ t₀ N m (vc_eps N m) (3 * sc eH N) (vc_nn N m) := ⟨_, rfl⟩
  have hGamOk : ∀ γ ∈ Gam, γ.Ok φ t₀ N (m + 1) := by
    rw [hGam]; exact fun γ hγ => vc_Gam_ok hγ
  have hGamCard : Gam.card + 1 ≤ (2 * N) ^ (40 * m + 62) := by
    rw [hGam]; exact ol_card_grid φ t₀ N m hN2
  have hgrid : ∀ τ : VisitTest, τ.Ok φ t₀ N m → ∃ γ ∈ Gam,
      (∀ u z, τ.Hit φ t₀ K u z → γ.Hit φ t₀ (K + 1) u z) ∧ γ.mean ≤ 128 * τ.mean ∧ 0 ≤ γ.mean := by
    intro τ hτ
    obtain ⟨σ, hσ, hhit, hl1, hl2, hB1, hB2, hU1, hU2⟩ :=
      vc_disc_all hf hφ ht hN2 hK hH1 hHpad hHg hH0 τ hτ
    obtain ⟨h0, hU0, hB0⟩ := vc_ok_facts hN2 hτ
    have hσ0 : 0 ≤ σ.len := by linarith
    have hσB : 0 ≤ σ.B := by linarith
    have hσU : 0 ≤ σ.U := by linarith
    exact ⟨σ, by rw [hGam]; exact hσ, hhit, vc_mean_ratio τ σ h0 hU0 hl2 hσ0 hB2 hσB hU2 hσU,
      vp_mean_nonneg σ hσ0 hσU⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = ⌊k⌋₊ := ⟨_, rfl⟩
  have hd1 : 1 ≤ d := by
    rw [hd]; apply Nat.le_floor; norm_num; linarith
  have hdk : k < d + 1 := by rw [hd]; exact Nat.lt_floor_add_one k
  have hdk' : (d : ℝ) ≤ k := by rw [hd]; exact Nat.floor_le hk0
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hpd : likelihoodScale N ≤ 2 * (d : ℝ) := by linarith
  -- the index family and the sets, weights and batch sizes
  have hmemG : ∀ i : OlIdx Gam d, ∀ γ ∈ i.1, γ ∈ Gam := fun i γ hγ =>
    (Finset.mem_powerset.1 (Finset.mem_filter.1 i.2).1) hγ
  have hmeanG : ∀ i : OlIdx Gam d, ∀ γ ∈ i.1, 0 ≤ γ.mean := fun i γ hγ => by
    obtain ⟨h0, hU0, _⟩ := vc_ok_facts hN2 (hGamOk γ (hmemG i γ hγ))
    exact vp_mean_nonneg γ h0 hU0.le
  obtain ⟨E, hE⟩ : ∃ E : VisitTest → Set Phase, ∀ γ, E γ = {z | ∃ u, γ.Hit φ t₀ (K + 1) u z} :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : OlIdx Gam d → Set Phase, ∀ i, S i = ⋃ γ ∈ i.1, E γ := ⟨_, fun _ => rfl⟩
  obtain ⟨qv, hqv⟩ : ∃ qv : OlIdx Gam d → ℝ, ∀ i, qv i = Cv * ∑ γ ∈ i.1, γ.mean := ⟨_, fun _ => rfl⟩
  obtain ⟨bb, hbb⟩ : ∃ bb : OlIdx Gam d → ℕ,
      ∀ i, bb i = ⌈8 * logScale N ^ 4 * ((d : ℝ) + N * qv i)⌉₊ := ⟨_, fun _ => rfl⟩
  have hqnn : ∀ i, 0 ≤ qv i := by
    intro i
    rw [hqv i]
    exact mul_nonneg hCv.le (Finset.sum_nonneg fun γ hγ => hmeanG i γ hγ)
  have hSm : ∀ i : OlIdx Gam d, RepulsiveChaos.markLaw f t₀ (S i) ≤ ENNReal.ofReal (qv i) := by
    intro i
    rw [hS i, hqv i]
    calc RepulsiveChaos.markLaw f t₀ (⋃ γ ∈ i.1, E γ)
        ≤ ∑ γ ∈ i.1, RepulsiveChaos.markLaw f t₀ (E γ) := measure_biUnion_finset_le _ _
      _ ≤ ∑ γ ∈ i.1, ENNReal.ofReal (Cv * γ.mean) := by
          refine Finset.sum_le_sum fun γ hγ => ?_
          rw [hE γ]
          exact hpr γ (hGamOk γ (hmemG i γ hγ))
      _ = ENNReal.ofReal (∑ γ ∈ i.1, Cv * γ.mean) :=
          (ENNReal.ofReal_sum_of_nonneg fun γ hγ => mul_nonneg hCv.le (hmeanG i γ hγ)).symm
      _ = ENNReal.ofReal (Cv * ∑ γ ∈ i.1, γ.mean) := by rw [Finset.mul_sum]
  have hbone : ∀ i : OlIdx Gam d, 1 ≤ bb i ∧ Real.exp 2 * ((N : ℝ) * qv i) ≤ bb i ∧
      8 * logScale N ^ 4 * (d : ℝ) ≤ bb i := by
    intro i
    have hW : 0 ≤ (N : ℝ) * qv i := mul_nonneg hN0 (hqnn i)
    have hx : (bb i : ℝ) ≥ 8 * logScale N ^ 4 * ((d : ℝ) + N * qv i) := by
      rw [hbb i]; exact Nat.le_ceil _
    have e1 : Real.exp 2 * ((N : ℝ) * qv i) ≤ 8 * ((N : ℝ) * qv i) :=
      mul_le_mul_of_nonneg_right vc_exp2_le hW
    have e2 : 8 * ((N : ℝ) * qv i) ≤ 8 * logScale N ^ 4 * ((N : ℝ) * qv i) := by
      have h := le_mul_of_one_le_left hW hP1
      linarith
    have e3 : 8 * logScale N ^ 4 * ((N : ℝ) * qv i) ≤ 8 * logScale N ^ 4 * ((d : ℝ) + N * qv i) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    have e4 : 8 * logScale N ^ 4 * (d : ℝ) ≤ 8 * logScale N ^ 4 * ((d : ℝ) + N * qv i) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    have e5 : (1 : ℝ) ≤ 8 * logScale N ^ 4 * (d : ℝ) := by nlinarith
    refine ⟨?_, ?_, ?_⟩
    · have : (1 : ℝ) ≤ bb i := by linarith
      exact_mod_cast this
    · linarith
    · linarith
  obtain ⟨G, hGm, hGbd, hGcov⟩ := ol_abstract (N := N) (RepulsiveChaos.markLaw f t₀) S qv bb hqnn hSm
    (fun i => (hbone i).1) (fun i => (hbone i).2.1)
  refine ⟨G, ?_, ?_⟩
  · unfold SampleGood
    refine ⟨hGm, ?_⟩
    rw [hprodEq, one_mul]
    refine hGbd.trans (ENNReal.ofReal_le_ofReal ?_)
    have e : -a * likelihoodScale N = -(a * likelihoodScale N) := by ring
    rw [e]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_)
      (ol_exp_sum N m d hN2 Gam hGamCard a (likelihoodScale N) ha hp0 hpd hd1 hLbig)
    exact Real.exp_le_exp.2 (by linarith [(hbone i).2.2])
  · intro Z hZ
    unfold OneListOK
    intro Lst hLc hLok
    obtain ⟨σ0, hσ0G, hσ0c, hσ0s, hcov⟩ := ol_approx Gam hgrid Lst hLok
    have hσ0d : σ0.card ≤ d := by
      rw [hd]
      apply Nat.le_floor
      have : (σ0.card : ℝ) ≤ Lst.card := by exact_mod_cast hσ0c
      linarith
    let s0 : OlIdx Gam d := ⟨σ0, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hσ0G, hσ0d⟩⟩
    have hsub : (Finset.univ.filter fun j => ∃ τ ∈ Lst, ∃ u, τ.Hit φ t₀ K u (Z j)) ⊆
        Finset.univ.filter fun j => Z j ∈ S s0 := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      obtain ⟨_, τ, hτ, u, hu⟩ := hj
      obtain ⟨γ, hγ, hγh⟩ := hcov τ hτ
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hS s0]
      refine Set.mem_biUnion (x := γ) hγ ?_
      rw [hE γ]
      exact ⟨u, hγh u (Z j) hu⟩
    have hlt : (Finset.univ.filter fun j => Z j ∈ S s0).card < bb s0 := hGcov Z hZ s0
    have hcnt : ((Finset.univ.filter fun j => ∃ τ ∈ Lst, ∃ u, τ.Hit φ t₀ K u (Z j)).card : ℝ) < (bb s0 : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans_lt hlt
    rw [hbb s0] at hcnt
    have hx0 : 0 ≤ 8 * logScale N ^ 4 * ((d : ℝ) + N * qv s0) :=
      mul_nonneg (by linarith) (add_nonneg hd0 (mul_nonneg hN0 (hqnn s0)))
    have hceil := Nat.ceil_lt_add_one hx0
    have hfin := lt_of_lt_of_le hcnt hceil.le
    have hqs0 : qv s0 = Cv * ∑ γ ∈ σ0, γ.mean := hqv s0
    rw [hqs0] at hfin
    have hS' : 0 ≤ ∑ τ ∈ Lst, τ.mean :=
      Finset.sum_nonneg fun τ hτ => by
        obtain ⟨h0, hU0, _⟩ := vc_ok_facts hN2 (hLok τ hτ)
        exact vp_mean_nonneg τ h0 hU0.le
    have hY : ∑ γ ∈ σ0, γ.mean ≤ 128 * ∑ τ ∈ Lst, τ.mean := hσ0s
    have f1 : logScale N ^ 4 * (d : ℝ) ≤ logScale N ^ 4 * k := mul_le_mul_of_nonneg_left hdk' hP0
    have f2 : logScale N ^ 4 * ((N : ℝ) * (Cv * ∑ γ ∈ σ0, γ.mean)) ≤
        logScale N ^ 4 * ((N : ℝ) * (Cv * (128 * ∑ τ ∈ Lst, τ.mean))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY hCv.le) hN0) hP0
    have f3 : 1 ≤ logScale N ^ 4 * k := one_le_mul_of_one_le_of_one_le hP1 (by linarith)
    have f4 : 0 ≤ logScale N ^ 4 * ((N : ℝ) * ∑ τ ∈ Lst, τ.mean) :=
      mul_nonneg hP0 (mul_nonneg hN0 hS')
    have f5 : 0 ≤ logScale N ^ 4 * (Cv * k) := mul_nonneg hP0 (mul_nonneg hCv.le hk0)
    linarith [hfin, f1, f2, f3, f4, f5]

end ChaosF.Proofs
