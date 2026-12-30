module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section3.Proofs.SharpGroup
public import ChaosF.Section3.Proofs.GroupVisitFinal
public import ChaosF.Section3.Proofs.ListDom

/-! # Mean bound for the configurations of two lists (Job 3, `lm_`)

For finite lists `Λ₁, Λ₂` of tests and a separation `D₀ > 0`, `lcE n` is the set of marks `y : Fin (n+1) → Phase`
forming a configuration of the lists: for `n = 0` one mark with a double visit, and for `n = k+1` a tree of
`k+2` marks joined along the parent edges, with two designated members making a double visit (empty when
`D₀` is below the threshold `sc (2 eH) N N^{c₁}`). The expected number of such configurations, weighted by
`N^{n+1}`, is bounded by a constant times `N ∑∑ meanSharp`. -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3 VisitTest

/-- The configurations of `n+1` marks for the lists `Λ₁, Λ₂` at separation `D₀` (with `K+1` in the visits). -/
noncomputable def lcE (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N : ℕ) (K c₁ : ℝ) (Λ₁ Λ₂ : Finset VisitTest) (D₀ : ℝ) :
    (n : ℕ) → Set (Fin (n + 1) → Phase)
  | 0 => {y | ∃ τ ∈ Λ₁, ∃ τ' ∈ Λ₂, τ.Hit₂ φ t₀ (K + 1) D₀ τ' (y 0) (y 0)}
  | k + 1 => if D₀ < sc (2 * eH) N * (N : ℝ) ^ c₁ then ∅ else
      {y | ∃ p : Fin (k + 1) → Fin (k + 1 + 1), (∀ u, (p u).val < u.val + 1) ∧
        ∃ i₁ i₂ : Fin (k + 1 + 1), ∃ τ ∈ Λ₁, ∃ τ' ∈ Λ₂,
          (∀ u : Fin (k + 1), Linked φ N t₀ (y (p u)) (y u.succ)) ∧ τ.Hit₂ φ t₀ (K + 1) D₀ τ' (y i₁) (y i₂)}

/-- One term of the union: the tree with parent `p` and the double visit at `i₁, i₂` (empty for invalid parents). -/
noncomputable def lmT (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N : ℕ) (K : ℝ) (D₀ : ℝ) (n : ℕ)
    (p : Fin n → Fin (n + 1)) (i₁ i₂ : Fin (n + 1)) (τ τ' : VisitTest) : Set (Fin (n + 1) → Phase) :=
  if ∀ u, (p u).val < u.val + 1 then
    {y | (∀ u : Fin n, Linked φ N t₀ (y (p u)) (y u.succ)) ∧ τ.Hit₂ φ t₀ (K + 1) D₀ τ' (y i₁) (y i₂)}
  else ∅

lemma lm_sum_bound {α : Type*} [MeasurableSpace α] (μ : Measure α) {ι : Type*} [Fintype ι]
    (s : Set α) (T : ι → Set α) (hs : s ⊆ ⋃ i, T i) : μ s ≤ ∑ i, μ (T i) :=
  (measure_mono hs).trans (measure_iUnion_fintype_le μ T)

lemma lm_ms_nonneg {φ : ℝ → ℝ → Phase → Phase} {t₀ : ℝ} {N m : ℕ} (hN : 2 ≤ N) {D : ℝ} (hD : 0 < D)
    {τ τ' : VisitTest} (hτ : τ.Ok φ t₀ N m) (hτ' : τ'.Ok φ t₀ N m) : 0 ≤ τ.meanSharp D τ' :=
  ld_ms_nonneg hD (ld_ok_nonneg hN hτ).1 (ld_ok_nonneg hN hτ').1 (ld_ok_nonneg hN hτ).2.2
    (ld_ok_nonneg hN hτ').2.2

/-- The one-mark probability of a set depending on the mark. -/
lemma lm_eval0 (μ : Measure Phase) [IsProbabilityMeasure μ] (P : Phase → Prop) :
    Measure.pi (fun _ : Fin 1 => μ) {y | P (y 0)} ≤ μ {z | P z} := by
  have hm : Measurable (fun y : Fin 1 → Phase => y 0) := measurable_pi_apply 0
  have h := Measure.le_map_apply (μ := Measure.pi fun _ : Fin 1 => μ) hm.aemeasurable ({z | P z} : Set Phase)
  rw [(measurePreserving_eval (fun _ : Fin 1 => μ) 0).map_eq] at h
  exact h

/-- The index type of the union: a parent, two designated marks, and a test of each list. -/
abbrev LmIdx (n : ℕ) (Λ₁ Λ₂ : Finset VisitTest) := (Fin n → Fin (n + 1)) × Fin (n + 1) × Fin (n + 1) × Λ₁ × Λ₂

lemma lm_sum_coe (Λ₁ Λ₂ : Finset VisitTest) (g : VisitTest → VisitTest → ℝ) :
    ∑ x : Λ₁, ∑ y : Λ₂, g x y = ∑ τ ∈ Λ₁, ∑ τ' ∈ Λ₂, g τ τ' :=
  calc ∑ x : Λ₁, ∑ y : Λ₂, g x y = ∑ x : Λ₁, ∑ y ∈ Λ₂, g x y :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_coe_sort Λ₂ _
    _ = ∑ x ∈ Λ₁, ∑ y ∈ Λ₂, g x y := Finset.sum_coe_sort Λ₁ (fun τ => ∑ y ∈ Λ₂, g τ y)

/-- The sum over the index set, with the real weights. -/
lemma lm_index_sum (n N : ℕ) (C : ℝ) (Λ₁ Λ₂ : Finset VisitTest) (ms : VisitTest → VisitTest → ℝ) :
    ∑ i : LmIdx n Λ₁ Λ₂, C * (N : ℝ) * ms (i.2.2.2.1 : VisitTest) (i.2.2.2.2 : VisitTest) =
      ((n : ℝ) + 1) ^ n * ((n : ℝ) + 1) ^ 2 * ∑ τ ∈ Λ₁, ∑ τ' ∈ Λ₂, C * (N : ℝ) * ms τ τ' := by
  simp only [LmIdx, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fun, nsmul_eq_mul]
  rw [lm_sum_coe Λ₁ Λ₂ (fun a b => C * (N : ℝ) * ms a b)]
  push_cast
  ring

/-- Level bound: for any family of sets covering `s` by the index terms, each weighted by `N^{n+1}` at most
`C N ms`, the weighted measure of `s` is at most `Q_n C N ∑∑ ms`. -/
lemma lm_level (n N : ℕ) (C : ℝ) (hC : 0 ≤ C) {μ : Measure (Fin (n + 1) → Phase)} (Λ₁ Λ₂ : Finset VisitTest)
    (ms : VisitTest → VisitTest → ℝ) (hms : ∀ τ ∈ Λ₁, ∀ τ' ∈ Λ₂, 0 ≤ ms τ τ')
    (s : Set (Fin (n + 1) → Phase))
    (T : LmIdx n Λ₁ Λ₂ → Set (Fin (n + 1) → Phase))
    (hs : s ⊆ ⋃ i, T i)
    (hT : ∀ i : LmIdx n Λ₁ Λ₂, (N : ℝ≥0∞) ^ (n + 1) * μ (T i) ≤
      ENNReal.ofReal (C * (N : ℝ) * ms (i.2.2.2.1 : VisitTest) (i.2.2.2.2 : VisitTest))) :
    (N : ℝ≥0∞) ^ (n + 1) * μ s ≤
      ENNReal.ofReal (((n : ℝ) + 1) ^ n * ((n : ℝ) + 1) ^ 2 * ∑ τ ∈ Λ₁, ∑ τ' ∈ Λ₂, C * (N : ℝ) * ms τ τ') := by
  have hnn : ∀ i : LmIdx n Λ₁ Λ₂,
      0 ≤ C * (N : ℝ) * ms (i.2.2.2.1 : VisitTest) (i.2.2.2.2 : VisitTest) := fun i =>
    mul_nonneg (mul_nonneg hC (Nat.cast_nonneg _))
      (hms _ (i.2.2.2.1).2 _ (i.2.2.2.2).2)
  calc (N : ℝ≥0∞) ^ (n + 1) * μ s ≤ (N : ℝ≥0∞) ^ (n + 1) * ∑ i : LmIdx n Λ₁ Λ₂, μ (T i) :=
        mul_le_mul_of_nonneg_left (lm_sum_bound μ s T hs) (by positivity)
    _ = ∑ i : LmIdx n Λ₁ Λ₂, (N : ℝ≥0∞) ^ (n + 1) * μ (T i) := Finset.mul_sum _ _ _
    _ ≤ ∑ i : LmIdx n Λ₁ Λ₂, ENNReal.ofReal (C * (N : ℝ) * ms (i.2.2.2.1 : VisitTest) (i.2.2.2.2 : VisitTest)) :=
        Finset.sum_le_sum fun i _ => hT i
    _ = ENNReal.ofReal (∑ i : LmIdx n Λ₁ Λ₂, C * (N : ℝ) * ms (i.2.2.2.1 : VisitTest) (i.2.2.2.2 : VisitTest)) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ => hnn i).symm
    _ = _ := by rw [lm_index_sum]

/-- The term for `n = 0`: one mark, with the one-visit bound `sg_one`. -/
lemma lm_termA (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N : ℕ) (K D₀ C C1 : ℝ) (hN : 1 ≤ N)
    (hC1 : C1 ≤ C) (hC : 0 ≤ C)
    (ν : Measure Phase) [IsProbabilityMeasure ν] (Λ₁ Λ₂ : Finset VisitTest)
    (ms : VisitTest → VisitTest → ℝ) (hms : ∀ τ ∈ Λ₁, ∀ τ' ∈ Λ₂, 0 ≤ ms τ τ')
    (hone : ∀ τ ∈ Λ₁, ∀ τ' ∈ Λ₂, ν {z | τ.Hit₂ φ t₀ (K + 1) D₀ τ' z z} ≤ ENNReal.ofReal (C1 * ms τ τ'))
    (i : LmIdx 0 Λ₁ Λ₂) :
    (N : ℝ≥0∞) ^ (0 + 1) * (Measure.pi fun _ : Fin (0 + 1) => ν)
      (lmT φ t₀ N K D₀ 0 i.1 i.2.1 i.2.2.1 (i.2.2.2.1 : VisitTest) (i.2.2.2.2 : VisitTest)) ≤
      ENNReal.ofReal (C * (N : ℝ) * ms (i.2.2.2.1 : VisitTest) (i.2.2.2.2 : VisitTest)) := by
  obtain ⟨p, i₁, i₂, τ, τ'⟩ := i
  have h1 : i₁ = 0 := Fin.fin_one_eq_zero _
  have h2 : i₂ = 0 := Fin.fin_one_eq_zero _
  subst h1 h2
  have hsub : lmT φ t₀ N K D₀ 0 p 0 0 (τ : VisitTest) (τ' : VisitTest) ⊆
      {y : Fin (0 + 1) → Phase | (τ : VisitTest).Hit₂ φ t₀ (K + 1) D₀ (τ' : VisitTest) (y 0) (y 0)} := by
    intro y hy
    unfold lmT at hy
    split_ifs at hy with hp
    · exact hy.2
    · exact hy.elim
  have hν := lm_eval0 ν (fun z => (τ : VisitTest).Hit₂ φ t₀ (K + 1) D₀ (τ' : VisitTest) z z)
  have hone' := hone τ τ.2 τ' τ'.2
  have hNnn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hm := hms τ τ.2 τ' τ'.2
  have hmono : (N : ℝ) * (C1 * ms τ τ') ≤ C * (N : ℝ) * ms τ τ' := by
    have h := mul_le_mul_of_nonneg_right hC1 (mul_nonneg hNnn hm)
    linarith
  calc (N : ℝ≥0∞) ^ (0 + 1) * (Measure.pi fun _ : Fin (0 + 1) => ν)
          (lmT φ t₀ N K D₀ 0 p 0 0 (τ : VisitTest) (τ' : VisitTest))
      ≤ (N : ℝ≥0∞) ^ (0 + 1) * ν {z | (τ : VisitTest).Hit₂ φ t₀ (K + 1) D₀ (τ' : VisitTest) z z} :=
        mul_le_mul_of_nonneg_left ((measure_mono hsub).trans hν) (by positivity)
    _ ≤ (N : ℝ≥0∞) ^ (0 + 1) * ENNReal.ofReal (C1 * ms τ τ') :=
        mul_le_mul_of_nonneg_left hone' (by positivity)
    _ = ENNReal.ofReal ((N : ℝ) * (C1 * ms τ τ')) := by
        rw [ENNReal.ofReal_mul hNnn, ENNReal.ofReal_natCast, zero_add, pow_one]
    _ ≤ ENNReal.ofReal (C * (N : ℝ) * ms τ τ') := ENNReal.ofReal_le_ofReal hmono

/-- The term for `n ≥ 1`: the tree bound `sg_group` for a valid parent (empty otherwise). -/
lemma lm_termB (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N : ℕ) (K D₀ C Cg c : ℝ) (n : ℕ)
    (hc : 0 < c) (hN : 1 ≤ N) (hCg : 0 ≤ Cg) (hC : Cg ≤ C) (hC0 : 0 ≤ C)
    (ν : Measure (Fin (n + 1) → Phase)) (Λ₁ Λ₂ : Finset VisitTest)
    (ms : VisitTest → VisitTest → ℝ) (hms : ∀ τ ∈ Λ₁, ∀ τ' ∈ Λ₂, 0 ≤ ms τ τ')
    (hg : ∀ p : Fin n → Fin (n + 1), (∀ u, (p u).val < u.val + 1) → ∀ i₁ i₂ : Fin (n + 1),
      ∀ τ : VisitTest, τ ∈ Λ₁ → ∀ τ' : VisitTest, τ' ∈ Λ₂ →
        (N : ℝ≥0∞) ^ (n + 1) * ν ({y | ∀ u : Fin n, Linked φ N t₀ (y (p u)) (y u.succ)} ∩
          {y | τ.Hit₂ φ t₀ (K + 1) D₀ τ' (y i₁) (y i₂)}) ≤
          ENNReal.ofReal (Cg * (N : ℝ) * ms τ τ' * (N : ℝ) ^ (-c * n)))
    (p : Fin n → Fin (n + 1)) (i₁ i₂ : Fin (n + 1)) (τ τ' : VisitTest) (hτ : τ ∈ Λ₁) (hτ' : τ' ∈ Λ₂) :
    (N : ℝ≥0∞) ^ (n + 1) * ν (lmT φ t₀ N K D₀ n p i₁ i₂ τ τ') ≤
      ENNReal.ofReal (C * (N : ℝ) * ms τ τ') := by
  have hNnn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hm := hms τ hτ τ' hτ'
  unfold lmT
  split_ifs with hp
  · refine (hg p hp i₁ i₂ τ hτ τ' hτ').trans (ENNReal.ofReal_le_ofReal ?_)
    have hpow : (N : ℝ) ^ (-c * n) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN1 (by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith)
    have hX : 0 ≤ Cg * (N : ℝ) * ms τ τ' := mul_nonneg (mul_nonneg hCg hNnn) hm
    calc Cg * (N : ℝ) * ms τ τ' * (N : ℝ) ^ (-c * n) ≤ Cg * (N : ℝ) * ms τ τ' :=
          mul_le_of_le_one_right hX hpow
      _ ≤ C * (N : ℝ) * ms τ τ' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hNnn) hm
  · rw [measure_empty, mul_zero]
    exact zero_le

/-- The configurations for `n = 0` lie in the union of the index terms. -/
lemma lm_subset0 (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N : ℕ) (K c₁ : ℝ) (Λ₁ Λ₂ : Finset VisitTest)
    (D₀ : ℝ) :
    lcE φ t₀ N K c₁ Λ₁ Λ₂ D₀ 0 ⊆ ⋃ i : LmIdx 0 Λ₁ Λ₂,
      lmT φ t₀ N K D₀ 0 i.1 i.2.1 i.2.2.1 (i.2.2.2.1 : VisitTest) (i.2.2.2.2 : VisitTest) := by
  intro y hy
  obtain ⟨τ, hτ, τ', hτ', h⟩ := hy
  refine Set.mem_iUnion.2 ⟨(fun u => Fin.elim0 u, 0, 0, ⟨τ, hτ⟩, ⟨τ', hτ'⟩), ?_⟩
  unfold lmT
  rw [if_pos (fun u => Fin.elim0 u)]
  exact ⟨fun u => Fin.elim0 u, h⟩

/-- The configurations for `n = k+1` lie in the union of the index terms, when the threshold is met. -/
lemma lm_subsetS (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N : ℕ) (K c₁ : ℝ) (Λ₁ Λ₂ : Finset VisitTest)
    (D₀ : ℝ) (k : ℕ) (hthr : ¬ D₀ < sc (2 * eH) N * (N : ℝ) ^ c₁) :
    lcE φ t₀ N K c₁ Λ₁ Λ₂ D₀ (k + 1) ⊆ ⋃ i : LmIdx (k + 1) Λ₁ Λ₂,
      lmT φ t₀ N K D₀ (k + 1) i.1 i.2.1 i.2.2.1 (i.2.2.2.1 : VisitTest) (i.2.2.2.2 : VisitTest) := by
  intro y hy
  simp only [lcE, if_neg hthr, Set.mem_setOf_eq] at hy
  obtain ⟨p, hp, i₁, i₂, τ, hτ, τ', hτ', htree, hH⟩ := hy
  refine Set.mem_iUnion.2 ⟨(p, i₁, i₂, ⟨τ, hτ⟩, ⟨τ', hτ'⟩), ?_⟩
  unfold lmT
  rw [if_pos hp]
  exact ⟨htree, hH⟩

lemma lm_fac (C N : ℝ) (Λ₁ Λ₂ : Finset VisitTest) (ms : VisitTest → VisitTest → ℝ) :
    ∑ τ ∈ Λ₁, ∑ τ' ∈ Λ₂, C * N * ms τ τ' = C * N * ∑ τ ∈ Λ₁, ∑ τ' ∈ Λ₂, ms τ τ' := by
  simp only [Finset.mul_sum]

/-- **Mean bound for the configurations of two lists (`lm_mean`).** -/
theorem lm_mean (T pad Cf cf K c₁ : ℝ) (hK : 0 < K) (hc₁ : 0 < c₁) (m1 m₀ : ℕ) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∀ Λ₁ Λ₂ : Finset VisitTest, ∀ D₀ : ℝ, 0 < D₀ →
      (∀ τ ∈ Λ₁ ∪ Λ₂, τ.Ok φ t₀ N m1 ∧ τ.B / τ.U ≤ D₀ / 8) →
      ∑ n ∈ Finset.range m₀, (N : ℝ) ^ (n + 1) *
          ((Measure.pi fun _ : Fin (n + 1) => markLaw f t₀) (lcE φ t₀ N K c₁ Λ₁ Λ₂ D₀ n)).toReal ≤
        C₂ * ((N : ℝ) * ∑ τ ∈ Λ₁, ∑ τ' ∈ Λ₂, τ.meanSharp D₀ τ') := by
  obtain ⟨C1, hC1, N₁, hs1⟩ := sg_one T pad Cf cf (K + 1) (by linarith) m1
  obtain ⟨Cg, cg, hCg, hcg, N₂, hs2⟩ :=
    sg_group group_visit_mean_proof T pad Cf cf (K + 1) c₁ (by linarith) hc₁ m1 m₀
  refine ⟨(C1 + Cg) * (1 + ∑ n ∈ Finset.range m₀, ((n : ℝ) + 1) ^ n * ((n : ℝ) + 1) ^ 2),
    by positivity, max N₁ N₂, ?_⟩
  intro f hf φ hφ N hN hN2 t₀ ht Λ₁ Λ₂ D₀ hD₀ hL
  haveI hμ : IsProbabilityMeasure (RepulsiveChaos.markLaw f t₀) :=
    (dns_markLaw_facts hf.toDensData t₀ (vc_t0_win hf.pad_pos ht)).1
  have hNa : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hNb : N₂ ≤ N := le_trans (le_max_right _ _) hN
  have hone := hs1 f hf φ hφ N hNa hN2 t₀ ht
  have hgrp := hs2 f hf φ hφ N hNb hN2 t₀ ht
  have hN1 : 1 ≤ N := by omega
  have hNr0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hC0 : 0 ≤ C1 + Cg := by linarith
  have hC1C : C1 ≤ C1 + Cg := by linarith
  have hCgC : Cg ≤ C1 + Cg := by linarith
  have hms : ∀ τ ∈ Λ₁, ∀ τ' ∈ Λ₂, 0 ≤ τ.meanSharp D₀ τ' := fun τ hτ τ' hτ' =>
    lm_ms_nonneg hN2 hD₀ (hL τ (Finset.mem_union_left _ hτ)).1 (hL τ' (Finset.mem_union_right _ hτ')).1
  have hbound : ∀ n, n < m₀ → (N : ℝ≥0∞) ^ (n + 1) *
      (Measure.pi fun _ : Fin (n + 1) => markLaw f t₀) (lcE φ t₀ N K c₁ Λ₁ Λ₂ D₀ n) ≤
      ENNReal.ofReal (((n : ℝ) + 1) ^ n * ((n : ℝ) + 1) ^ 2 *
        ∑ τ ∈ Λ₁, ∑ τ' ∈ Λ₂, (C1 + Cg) * (N : ℝ) * τ.meanSharp D₀ τ') := by
    intro n hn
    rcases n with _ | k
    · have hone' : ∀ τ ∈ Λ₁, ∀ τ' ∈ Λ₂, markLaw f t₀ {z | τ.Hit₂ φ t₀ (K + 1) D₀ τ' z z} ≤
          ENNReal.ofReal (C1 * τ.meanSharp D₀ τ') := fun τ hτ τ' hτ' =>
        hone τ τ' (hL τ (Finset.mem_union_left _ hτ)).1 (hL τ' (Finset.mem_union_right _ hτ')).1 D₀ hD₀ (hL τ (Finset.mem_union_left _ hτ)).2 (hL τ' (Finset.mem_union_right _ hτ')).2
      have hsum := lm_level 0 N (C1 + Cg) hC0 (μ := Measure.pi fun _ : Fin (0 + 1) => markLaw f t₀) Λ₁ Λ₂
        (fun a b => a.meanSharp D₀ b) hms (lcE φ t₀ N K c₁ Λ₁ Λ₂ D₀ 0)
        (fun i => lmT φ t₀ N K D₀ 0 i.1 i.2.1 i.2.2.1 (i.2.2.2.1 : VisitTest) (i.2.2.2.2 : VisitTest))
        (lm_subset0 φ t₀ N K c₁ Λ₁ Λ₂ D₀)
        (fun i => lm_termA φ t₀ N K D₀ (C1 + Cg) C1 hN1 hC1C hC0 (markLaw f t₀) Λ₁ Λ₂
          (fun a b => a.meanSharp D₀ b) hms hone' i)
      exact hsum
    · by_cases hthr : D₀ < sc (2 * eH) N * (N : ℝ) ^ c₁
      · have hE : lcE φ t₀ N K c₁ Λ₁ Λ₂ D₀ (k + 1) = ∅ := by
          simp only [lcE, if_pos hthr]
        rw [hE, measure_empty, mul_zero]
        exact zero_le
      · have hsum := lm_level (k + 1) N (C1 + Cg) hC0 Λ₁ Λ₂ (fun a b => a.meanSharp D₀ b) hms
          (lcE φ t₀ N K c₁ Λ₁ Λ₂ D₀ (k + 1))
          (fun i => lmT φ t₀ N K D₀ (k + 1) i.1 i.2.1 i.2.2.1 (i.2.2.2.1 : VisitTest) (i.2.2.2.2 : VisitTest))
          (lm_subsetS φ t₀ N K c₁ Λ₁ Λ₂ D₀ k hthr)
          (fun i => lm_termB φ t₀ N K D₀ (C1 + Cg) Cg cg (k + 1) hcg hN1 hCg.le hCgC hC0
            (Measure.pi fun _ : Fin (k + 1 + 1) => markLaw f t₀) Λ₁ Λ₂ (fun a b => a.meanSharp D₀ b) hms
            (fun p hp i₁ i₂ τ hτ τ' hτ' => by
              have h := hgrp (k + 1) hn p hp i₁ i₂ τ τ' (hL τ (Finset.mem_union_left _ hτ)).1
                (hL τ' (Finset.mem_union_right _ hτ')).1 D₀ (not_lt.1 hthr)
                (hL τ (Finset.mem_union_left _ hτ)).2 (hL τ' (Finset.mem_union_right _ hτ')).2
              exact h)
            i.1 i.2.1 i.2.2.1 (i.2.2.2.1 : VisitTest) (i.2.2.2.2 : VisitTest) i.2.2.2.1.2 i.2.2.2.2.2)
        exact hsum
  -- the total bound
  have hX : 0 ≤ ∑ τ ∈ Λ₁, ∑ τ' ∈ Λ₂, τ.meanSharp D₀ τ' :=
    Finset.sum_nonneg fun τ hτ => Finset.sum_nonneg fun τ' hτ' => hms τ hτ τ' hτ'
  have hQ : 0 ≤ ∑ n ∈ Finset.range m₀, ((n : ℝ) + 1) ^ n * ((n : ℝ) + 1) ^ 2 :=
    Finset.sum_nonneg fun n _ => by positivity
  have hSS : 0 ≤ ∑ τ ∈ Λ₁, ∑ τ' ∈ Λ₂, (C1 + Cg) * (N : ℝ) * τ.meanSharp D₀ τ' := by
    apply Finset.sum_nonneg; intro τ hτ
    apply Finset.sum_nonneg; intro τ' hτ'
    exact mul_nonneg (mul_nonneg hC0 hNr0) (hms τ hτ τ' hτ')
  have hsumE : ∑ n ∈ Finset.range m₀, (N : ℝ≥0∞) ^ (n + 1) *
      (Measure.pi fun _ : Fin (n + 1) => markLaw f t₀) (lcE φ t₀ N K c₁ Λ₁ Λ₂ D₀ n) ≤
      ENNReal.ofReal ((C1 + Cg) * (1 + ∑ n ∈ Finset.range m₀, ((n : ℝ) + 1) ^ n * ((n : ℝ) + 1) ^ 2) *
        ((N : ℝ) * ∑ τ ∈ Λ₁, ∑ τ' ∈ Λ₂, τ.meanSharp D₀ τ')) := by
    calc ∑ n ∈ Finset.range m₀, (N : ℝ≥0∞) ^ (n + 1) *
            (Measure.pi fun _ : Fin (n + 1) => markLaw f t₀) (lcE φ t₀ N K c₁ Λ₁ Λ₂ D₀ n)
        ≤ ∑ n ∈ Finset.range m₀, ENNReal.ofReal (((n : ℝ) + 1) ^ n * ((n : ℝ) + 1) ^ 2 *
            ∑ τ ∈ Λ₁, ∑ τ' ∈ Λ₂, (C1 + Cg) * (N : ℝ) * τ.meanSharp D₀ τ') :=
          Finset.sum_le_sum fun n hn => hbound n (Finset.mem_range.1 hn)
      _ = ENNReal.ofReal (∑ n ∈ Finset.range m₀, ((n : ℝ) + 1) ^ n * ((n : ℝ) + 1) ^ 2 *
            ∑ τ ∈ Λ₁, ∑ τ' ∈ Λ₂, (C1 + Cg) * (N : ℝ) * τ.meanSharp D₀ τ') :=
          (ENNReal.ofReal_sum_of_nonneg fun n _ => mul_nonneg (by positivity) hSS).symm
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          rw [Finset.sum_congr rfl (fun n _ => by rw [lm_fac])]
          rw [← Finset.sum_mul]
          have hC : 0 ≤ (C1 + Cg) * (N : ℝ) * ∑ τ ∈ Λ₁, ∑ τ' ∈ Λ₂, τ.meanSharp D₀ τ' :=
            mul_nonneg (mul_nonneg hC0 hNr0) hX
          nlinarith
  have hfin : ∀ n, (N : ℝ≥0∞) ^ (n + 1) *
      (Measure.pi fun _ : Fin (n + 1) => markLaw f t₀) (lcE φ t₀ N K c₁ Λ₁ Λ₂ D₀ n) ≠ ⊤ :=
    fun n => ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top N)) (measure_ne_top _ _)
  have hreal : ∑ n ∈ Finset.range m₀, (N : ℝ) ^ (n + 1) *
      ((Measure.pi fun _ : Fin (n + 1) => markLaw f t₀) (lcE φ t₀ N K c₁ Λ₁ Λ₂ D₀ n)).toReal =
      (∑ n ∈ Finset.range m₀, (N : ℝ≥0∞) ^ (n + 1) *
        (Measure.pi fun _ : Fin (n + 1) => markLaw f t₀) (lcE φ t₀ N K c₁ Λ₁ Λ₂ D₀ n)).toReal := by
    rw [ENNReal.toReal_sum (fun n _ => hfin n)]
    apply Finset.sum_congr rfl
    intro n _
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast]
  rw [hreal]
  have hC2 : 0 ≤ (C1 + Cg) * (1 + ∑ n ∈ Finset.range m₀, ((n : ℝ) + 1) ^ n * ((n : ℝ) + 1) ^ 2) :=
    mul_nonneg hC0 (by linarith)
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC2 (mul_nonneg hNr0 hX)) hsumE

end ChaosF.Proofs
