module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section3.Proofs.ForestOneLevelAux
public import ChaosF.Section3.Proofs.ForestOne
public import ChaosF.Section3.Proofs.ForestGridOk

/-! # The mean bound of the second forest estimate (`fo2_mean`) -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3 VisitTest

/-- The tree visits of the lists `σ l`, `l < nl`, at the hit radius `K`. -/
def fo2_D (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N : ℕ) (K : ℝ) (σ : ℕ → Finset VisitTest) (nl n : ℕ) :
    Set (Fin (n + 1) → Phase) :=
  {y | (∃ p : Fin n → Fin (n + 1), (∀ u, (p u).val < u.val + 1) ∧
      ∀ u : Fin n, Linked φ N t₀ (y (p u)) (y u.succ)) ∧
    ∃ l < nl, ∃ j, ∃ τ ∈ σ l, ∃ u, τ.Hit φ t₀ K u (y j)}

/-- The second event: a tree of `fo2_D` (with `toMeasurable`) with a member near the velocity. -/
def fo2_E (μ₁ : Measure Phase) (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N : ℕ) (K : ℝ)
    (σ : ℕ → Finset VisitTest) (nl n : ℕ) : Set (Pos × (Fin (n + 1) → Phase)) :=
  {q | q.2 ∈ toMeasurable (Measure.pi fun _ : Fin (n + 1) => μ₁) (fo2_D φ t₀ N K σ nl n) ∧
    ∃ i, ‖(q.2 i).2 - q.1‖ ≤ K * sc (-(v1 EStar) * eP) N}

lemma fo2_near_meas (N : ℕ) (K : ℝ) (n : ℕ) :
    MeasurableSet {q : Pos × (Fin (n + 1) → Phase) | ∃ i, ‖(q.2 i).2 - q.1‖ ≤ K * sc (-(v1 EStar) * eP) N} := by
  have h : ∀ i : Fin (n + 1), MeasurableSet
      {q : Pos × (Fin (n + 1) → Phase) | ‖(q.2 i).2 - q.1‖ ≤ K * sc (-(v1 EStar) * eP) N} :=
    fun i => measurableSet_le (by fun_prop) measurable_const
  have : {q : Pos × (Fin (n + 1) → Phase) | ∃ i, ‖(q.2 i).2 - q.1‖ ≤ K * sc (-(v1 EStar) * eP) N}
      = ⋃ i, {q | ‖(q.2 i).2 - q.1‖ ≤ K * sc (-(v1 EStar) * eP) N} := by
    ext q; simp
  rw [this]
  exact MeasurableSet.iUnion h

lemma fo2_E_meas (μ₁ : Measure Phase) [IsProbabilityMeasure μ₁] (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ)
    (N : ℕ) (K : ℝ) (σ : ℕ → Finset VisitTest) (nl n : ℕ) :
    MeasurableSet (fo2_E μ₁ φ t₀ N K σ nl n) := by
  have h1 : MeasurableSet {q : Pos × (Fin (n + 1) → Phase) |
      q.2 ∈ toMeasurable (Measure.pi fun _ : Fin (n + 1) => μ₁) (fo2_D φ t₀ N K σ nl n)} :=
    measurable_snd (measurableSet_toMeasurable _ _)
  exact h1.inter (fo2_near_meas N K n)

/-- The section of `fo2_E` at a velocity `v` is bounded by the sum of the `fo_E` sections. -/
lemma fo2_section (μ₁ : Measure Phase) [IsProbabilityMeasure μ₁] (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ)
    (N : ℕ) (K : ℝ) (σ : ℕ → Finset VisitTest) (nl n : ℕ) (v : Pos) :
    Measure.pi (fun _ : Fin (n + 1) => μ₁) {y | (v, y) ∈ fo2_E μ₁ φ t₀ N K σ nl n} ≤
      ∑ l ∈ range nl, Measure.pi (fun _ : Fin (n + 1) => μ₁)
        (fo_E φ t₀ N K EStar (σ l) {v} n) := by
  set s : Set (Fin (n + 1) → Phase) := {y | ∃ i, ‖(y i).2 - v‖ ≤ K * sc (-(v1 EStar) * eP) N} with hs_def
  have hsm : MeasurableSet s := by
    have h : ∀ i : Fin (n + 1), MeasurableSet
        {y : Fin (n + 1) → Phase | ‖(y i).2 - v‖ ≤ K * sc (-(v1 EStar) * eP) N} :=
      fun i => measurableSet_le (by fun_prop) measurable_const
    have : s = ⋃ i, {y : Fin (n + 1) → Phase | ‖(y i).2 - v‖ ≤ K * sc (-(v1 EStar) * eP) N} := by
      ext y; simp [hs_def]
    rw [this]; exact MeasurableSet.iUnion h
  have hset : {y | (v, y) ∈ fo2_E μ₁ φ t₀ N K σ nl n} =
      toMeasurable (Measure.pi fun _ : Fin (n + 1) => μ₁) (fo2_D φ t₀ N K σ nl n) ∩ s := by
    ext y
    simp only [fo2_E, Set.mem_setOf_eq, mem_inter_iff, hs_def]
  rw [hset, Measure.measure_toMeasurable_inter_of_sfinite hsm]
  refine (measure_mono ?_).trans
    (measure_biUnion_finset_le (range nl)
      (fun l => fo_E φ t₀ N K EStar (σ l) {v} n))
  intro y hy
  obtain ⟨hD, i, hi⟩ := hy
  obtain ⟨⟨p, hp, hlink⟩, l, hl, j, τ, hτ, u, hh⟩ := hD
  refine mem_iUnion₂.2 ⟨l, Finset.mem_range.2 hl, ?_⟩
  exact ⟨⟨p, hp, hlink⟩, ⟨i, v, mem_singleton_self v, hi⟩, ⟨j, τ, hτ, u, hh⟩⟩

/-- The mean bound of the second estimate, for lists at the level `E_*`. -/
theorem fo2_mean : ∃ κ₂ : ℝ, 0 < κ₂ ∧ ∀ (T pad Cf cf K C₁ Λ₀ : ℝ), 0 < K → 1 ≤ C₁ → 0 < Λ₀ →
    ∀ m m₀ : ℕ, ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ t₀ ∈ Icc 0 T, ∀ β : ℝ, BetaRange β → ∀ k : ℝ,
      likelihoodScale N ≤ k → k ≤ C₁ * likelihoodScale N →
      ∀ (σ : ℕ → Finset VisitTest) (nl : ℕ), nl ≤ Nat.log 2 (N ^ (m + 2)) + 1 →
      (∀ l < nl, σ l ⊆ fo_Gam N m EStar K ((2 : ℝ) ^ l * (sc (-(v2 EStar) * eP) N / 2)) ∧
        ((σ l).card : ℝ) ≤ forestListSize β N k EStar ((2 : ℝ) ^ l * (sc (-(v2 EStar) * eP) N / 2))
          (Λ₀ * logScale N ^ m) ∧
        ((2 : ℝ) ^ l * (sc (-(v2 EStar) * eP) N / 2) ≤ (N : ℝ) ^ m ∨ σ l = ∅)) →
      ∃ b : ℕ → ℝ≥0∞, (∀ n < m₀, ∀ v : Pos,
        Measure.pi (fun _ : Fin (n + 1) => RepulsiveChaos.markLaw f t₀)
          {y | (v, y) ∈ fo2_E (RepulsiveChaos.markLaw f t₀) φ t₀ N (K + 1) σ nl n} ≤ b n) ∧
        ∑ n ∈ range m₀, (N : ℝ≥0∞) ^ (n + 1) * b n ≤ ENNReal.ofReal (sc (-κ₂ * eP) N) := by
  obtain ⟨κ, hκ, hmean⟩ := fo_mean
  have hgE : EStar ∈ Icc cStar EStar := ⟨by unfold cStar EStar; norm_num, le_refl _⟩
  have hEP : 0 < eP := by unfold eP eta; norm_num
  obtain ⟨κ₂, hκ₂⟩ : ∃ κ₂ : ℝ, κ₂ = (EStar - 2 * cStar) / 2 := ⟨_, rfl⟩
  have hκ₂pos : 0 < κ₂ := by rw [hκ₂]; unfold EStar cStar; norm_num
  refine ⟨κ₂, hκ₂pos, ?_⟩
  intro T pad Cf cf K C₁ Λ₀ hK hC₁ hΛ m m₀
  obtain ⟨C, hC, N₀m, hmeanN⟩ :=
    hmean T pad Cf cf (K + 1) (K + 1) (by linarith) (by linarith) (m + 2) m₀
  obtain ⟨N₀t, hisT⟩ := fo_isTest m K hK
  obtain ⟨N₁, hpoly⟩ := fl_polylog (m + 1)
    ((m₀ : ℝ) * (2 * (m : ℝ) + 5) * C * Λ₀ * C₁)
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (by positivity)) hC.le) hΛ.le) (by linarith))
    (κ₂ * eP) (mul_pos hκ₂pos hEP)
  refine ⟨N₀t + N₀m + N₁ + 2, fun f hf φ hφ N hN hN2 t₀ ht β hβ k hk1 hk2 σ nl hnl hσ => ?_⟩
  have hNa : N₀t ≤ N := by omega
  have hNb : N₀m ≤ N := by omega
  have hNc : N₁ ≤ N := by omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hsc_pos : ∀ e : ℝ, 0 < sc e N := fun e => by unfold sc; exact Real.rpow_pos_of_pos hN0 _
  have hL1 : 1 ≤ logScale N := by
    rw [fo_logScale, show (1 : ℝ) = Real.log (Real.exp 1) from (Real.log_exp 1).symm]
    apply Real.log_le_log (Real.exp_pos 1)
    have := Real.exp_one_lt_d9
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  have hLs : 0 < likelihoodScale N := by
    unfold likelihoodScale; exact Real.rpow_pos_of_pos hN0 _
  have hk0 : 0 ≤ k := by linarith
  haveI hprob : IsProbabilityMeasure (RepulsiveChaos.markLaw f t₀) :=
    (dns_markLaw_facts hf.toDensData t₀ (vc_t0_win hf.pad_pos ht)).1
  have hPne : ∀ n : ℕ, ((N : ℝ≥0∞) ^ (n + 1)) ≠ 0 := fun n =>
    pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))
  have hPtop : ∀ n : ℕ, ((N : ℝ≥0∞) ^ (n + 1)) ≠ ⊤ := fun n =>
    ENNReal.pow_ne_top (ENNReal.natCast_ne_top N)
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = sc ((2 * cStar - EStar - κ) * eP) N := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hSdef]; exact (hsc_pos _).le
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = C * (Λ₀ * logScale N ^ m) * C₁ * S := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by
    rw [hQdef]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC.le (mul_nonneg hΛ.le (pow_nonneg (by linarith) _)))
      (by linarith)) hS0
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (nl : ℝ) * Q := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; exact mul_nonneg (Nat.cast_nonneg _) hQ0
  have hXo : ENNReal.ofReal X = (nl : ℝ≥0∞) * ENNReal.ofReal Q := by
    rw [hX, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine ⟨fun n => ENNReal.ofReal X * ((N : ℝ≥0∞) ^ (n + 1))⁻¹, ?_, ?_⟩
  · intro n hn v
    dsimp only
    refine le_trans (fo2_section (RepulsiveChaos.markLaw f t₀) φ t₀ N (K + 1) σ nl n v) ?_
    have hterm : ∀ l ∈ range nl,
        Measure.pi (fun _ : Fin (n + 1) => RepulsiveChaos.markLaw f t₀)
          (fo_E φ t₀ N (K + 1) EStar (σ l) {v} n) ≤
        ENNReal.ofReal Q * ((N : ℝ≥0∞) ^ (n + 1))⁻¹ := by
      intro l hl
      have hlt : l < nl := Finset.mem_range.1 hl
      obtain ⟨hsub, hcard, hUm'⟩ := hσ l hlt
      by_cases hsl : σ l = ∅
      · have hE : fo_E φ t₀ N (K + 1) EStar (σ l) {v} n = ∅ := by
          ext y; simp [fo_E, hsl]
        rw [hE, measure_empty]; exact zero_le
      have hUm := hUm'.resolve_right hsl
      have hsc0 := hsc_pos (-(v2 EStar) * eP)
      have hU0 : 0 < (2 : ℝ) ^ l * (sc (-(v2 EStar) * eP) N / 2) := by positivity
      have hlow : sc (-(v2 EStar) * eP) N / 2 ≤ (2 : ℝ) ^ l * (sc (-(v2 EStar) * eP) N / 2) := by
        have h1 : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
        nlinarith
      have hFo : ∀ τ ∈ σ l, FoTest φ t₀ N (m + 2) EStar (K + 1)
          ((2 : ℝ) ^ l * (sc (-(v2 EStar) * eP) N / 2)) τ := fun τ hτ =>
        hisT N hNa EStar hgE _ hlow hUm φ t₀ τ (hsub hτ)
      have hΛ0 : 0 ≤ Λ₀ * logScale N ^ m := mul_nonneg hΛ.le (pow_nonneg (by linarith) _)
      have hbound := hmeanN f hf φ hφ N hNb hN2 t₀ ht β hβ EStar hgE _ k (Λ₀ * logScale N ^ m)
        hU0 hk0 hΛ0 (σ l) hFo hcard {v} n hn
      have hkq : k / likelihoodScale N ≤ C₁ := (div_le_iff₀ hLs).2 (by linarith)
      have hQle : C * (({v} : Finset Pos).card : ℝ) * (Λ₀ * logScale N ^ m) *
          (k / likelihoodScale N) * sc ((2 * cStar - EStar - κ) * eP) N ≤ Q := by
        rw [hQdef, hSdef, Finset.card_singleton, Nat.cast_one]
        have hA : 0 ≤ C * 1 * (Λ₀ * logScale N ^ m) := by
          exact mul_nonneg (by linarith) hΛ0
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkq hA) (hsc_pos ((2 * cStar - EStar - κ) * eP)).le
        calc _ ≤ C * 1 * (Λ₀ * logScale N ^ m) * C₁ * sc ((2 * cStar - EStar - κ) * eP) N := this
          _ = _ := by ring
      have hP : ((N : ℝ≥0∞) ^ (n + 1)) * Measure.pi (fun _ : Fin (n + 1) => RepulsiveChaos.markLaw f t₀)
          (fo_E φ t₀ N (K + 1) EStar (σ l) {v} n) ≤ ENNReal.ofReal Q :=
        hbound.trans (ENNReal.ofReal_le_ofReal hQle)
      calc Measure.pi (fun _ : Fin (n + 1) => RepulsiveChaos.markLaw f t₀)
            (fo_E φ t₀ N (K + 1) EStar (σ l) {v} n)
          = ((N : ℝ≥0∞) ^ (n + 1))⁻¹ * (((N : ℝ≥0∞) ^ (n + 1)) *
              Measure.pi (fun _ : Fin (n + 1) => RepulsiveChaos.markLaw f t₀)
                (fo_E φ t₀ N (K + 1) EStar (σ l) {v} n)) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel (hPne n) (hPtop n), one_mul]
        _ ≤ ((N : ℝ≥0∞) ^ (n + 1))⁻¹ * ENNReal.ofReal Q := by gcongr
        _ = ENNReal.ofReal Q * ((N : ℝ≥0∞) ^ (n + 1))⁻¹ := mul_comm _ _
    calc ∑ l ∈ range nl, Measure.pi (fun _ : Fin (n + 1) => RepulsiveChaos.markLaw f t₀)
            (fo_E φ t₀ N (K + 1) EStar (σ l) {v} n)
        ≤ ∑ _l ∈ range nl, ENNReal.ofReal Q * ((N : ℝ≥0∞) ^ (n + 1))⁻¹ :=
          Finset.sum_le_sum hterm
      _ = ENNReal.ofReal X * ((N : ℝ≥0∞) ^ (n + 1))⁻¹ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hXo, mul_assoc]
  · have hcancel : ∀ n ∈ range m₀, (N : ℝ≥0∞) ^ (n + 1) *
        (ENNReal.ofReal X * ((N : ℝ≥0∞) ^ (n + 1))⁻¹) = ENNReal.ofReal X := by
      intro n _
      rw [← mul_assoc, mul_comm _ (ENNReal.ofReal X), mul_assoc,
        ENNReal.mul_inv_cancel (hPne n) (hPtop n), mul_one]
    rw [Finset.sum_congr rfl hcancel, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    -- the real estimate: `m₀ · nl · Q ≤ sc(-κ₂ eP)`
    have hnl' : (nl : ℝ) ≤ (2 * (m : ℝ) + 5) * logScale N := by
      have h1 : (Nat.log 2 (N ^ (m + 2)) : ℝ) ≤ 2 * Real.log (((N ^ (m + 2) : ℕ)) : ℝ) :=
        fo1_log2_le _ (Nat.one_le_pow _ _ (by omega))
      have h2 : Real.log (((N ^ (m + 2) : ℕ)) : ℝ) = ((m : ℝ) + 2) * Real.log N := by
        push_cast; rw [Real.log_pow]; push_cast; ring
      have h3 : Real.log (N : ℝ) ≤ logScale N := by
        rw [fo_logScale]; exact Real.log_le_log hN0 (by linarith)
      have h4 : (nl : ℝ) ≤ Nat.log 2 (N ^ (m + 2)) + 1 := by exact_mod_cast hnl
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
    have hS' : S ≤ sc (-(2 * κ₂) * eP) N := by
      rw [hSdef]; unfold sc
      apply Real.rpow_le_rpow_of_exponent_le hN1
      have e1 : (2 * cStar - EStar - κ) * eP = (2 * cStar - EStar) * eP - κ * eP := by ring
      have e2 : -(2 * κ₂) * eP = (2 * cStar - EStar) * eP := by rw [hκ₂]; ring
      have : 0 < κ * eP := mul_pos hκ hEP
      rw [e1, e2]; linarith
    have hpoly' := hpoly N hNc hN2
    have hsplit : (m₀ : ℝ) * X ≤ ((m₀ : ℝ) * (2 * (m : ℝ) + 5) * C * Λ₀ * C₁) *
        logScale N ^ (m + 1) * S := by
      have hm0 : (0 : ℝ) ≤ (m₀ : ℝ) := Nat.cast_nonneg _
      have hnlQ : (nl : ℝ) * Q ≤ ((2 * (m : ℝ) + 5) * logScale N) * Q :=
        mul_le_mul_of_nonneg_right hnl' hQ0
      have h2 : (m₀ : ℝ) * ((nl : ℝ) * Q) ≤ (m₀ : ℝ) * (((2 * (m : ℝ) + 5) * logScale N) * Q) :=
        mul_le_mul_of_nonneg_left hnlQ hm0
      have h3 : (m₀ : ℝ) * (((2 * (m : ℝ) + 5) * logScale N) * Q) =
          ((m₀ : ℝ) * (2 * (m : ℝ) + 5) * C * Λ₀ * C₁) * logScale N ^ (m + 1) * S := by
        rw [hQdef]; ring
      rw [hX]; linarith
    have hfin : ((m₀ : ℝ) * (2 * (m : ℝ) + 5) * C * Λ₀ * C₁) * logScale N ^ (m + 1) * S ≤
        sc (-κ₂ * eP) N := by
      have hSpos : 0 ≤ S := hS0
      calc ((m₀ : ℝ) * (2 * (m : ℝ) + 5) * C * Λ₀ * C₁) * logScale N ^ (m + 1) * S
          ≤ (N : ℝ) ^ (κ₂ * eP) * S := mul_le_mul_of_nonneg_right hpoly' hSpos
        _ ≤ (N : ℝ) ^ (κ₂ * eP) * sc (-(2 * κ₂) * eP) N :=
            mul_le_mul_of_nonneg_left hS' (Real.rpow_nonneg hN0.le _)
        _ = sc (-κ₂ * eP) N := by
            unfold sc
            rw [← Real.rpow_add hN0]
            congr 1
            ring
    linarith
