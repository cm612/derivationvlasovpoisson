module

public import VPFPChaos.Tracking.X2.ForestCount

/-!
# X2 forest combinatorics: finite cardinal estimates and the `Z_*` sum bound

This file completes the combinatorial part of the `Z_*` moment estimate:
the number of `v`-element subsets of `Fin N` is at most `N^v`, the number of
ordered `k`-tuples of pairs with a fixed support size `v` is at most
`N^v * (v ^ 2) ^ k`, and after the leaf integration budget
`β = lam N^{-2}` each labelled forest contributes at most
`max 1 lam ^ ((2 k + 1)^2) * N^{-v}`.  Summing over all tuples gives the
N-independent constant `trkX2_tupleCountConst k`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- The finite constant counting the labelled summands in the tuple estimate. -/
noncomputable def trkX2_tupleCountConst (k : ℕ) : ℕ :=
  ∑ v ∈ Finset.range (2 * k + 1), (v ^ 2) ^ k

/-- Number of subsets of `Fin N` of cardinality `v` is at most `N ^ v`. -/
lemma trkX2_card_subsets_le_pow (N v : ℕ) :
    Fintype.card {J : Finset (Fin N) // J.card = v} ≤ N ^ v := by
  classical
  let f : {J : Finset (Fin N) // J.card = v} → (Fin v → Fin N) :=
    fun J i => (J.1.orderEmbOfFin J.2) i
  have hf : Function.Injective f := by
    intro J K h
    apply Subtype.ext
    have himg : Finset.univ.image (f J) = Finset.univ.image (f K) := by rw [h]
    simpa [f, Finset.image_orderEmbOfFin_univ] using himg
  have hle := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_fun] using hle

/-- Index of a member of a `v`-element subset along its increasing enumeration. -/
noncomputable def trkX2_subsetIdx {N v : ℕ} (J : Finset (Fin N)) (hJ : J.card = v)
    (a : Fin N) (ha : a ∈ J) : Fin v :=
  ((J.orderIsoOfFin hJ).symm ⟨a, ha⟩ : Fin v)

lemma trkX2_subsetIdx_spec {N v : ℕ} (J : Finset (Fin N)) (hJ : J.card = v)
    (a : Fin N) (ha : a ∈ J) :
    J.orderEmbOfFin hJ (trkX2_subsetIdx J hJ a ha) = a := by
  have happly := (J.orderIsoOfFin hJ).apply_symm_apply ⟨a, ha⟩
  have hval := congrArg Subtype.val happly
  rwa [Finset.coe_orderIsoOfFin_apply] at hval

lemma trkX2_orderEmbOfFin_congr {N v : ℕ} {J J' : Finset (Fin N)} (h : J = J')
    (hJ : J.card = v) (hJ' : J'.card = v) (i : Fin v) :
    J.orderEmbOfFin hJ i = J'.orderEmbOfFin hJ' i := by
  subst h
  have hproof : hJ = hJ' := Subsingleton.elim _ _
  subst hproof
  rfl

/-- Number of ordered `k`-tuples of pairs with support cardinality `v` is at most
`N ^ v * (v ^ 2) ^ k`. -/
lemma trkX2_card_tuples_support_le {N k v : ℕ} :
    Fintype.card {τ : Fin k → trkX2_Pairs N //
        (trkX2_tupleSupport τ).card = v}
      ≤ N ^ v * (v ^ 2) ^ k := by
  classical
  let α := {τ : Fin k → trkX2_Pairs N // (trkX2_tupleSupport τ).card = v}
  let β := {J : Finset (Fin N) // J.card = v} × (Fin k → Fin v × Fin v)
  let f : α → β := fun τ =>
    let J := trkX2_tupleSupport τ.1
    let hJ := τ.2
    (⟨J, hJ⟩, fun t =>
      let a := (τ.1 t).1.1
      let b := (τ.1 t).1.2
      have ha : a ∈ J := by
        rw [trkX2_mem_tupleSupport]
        exact ⟨t, Or.inl rfl⟩
      have hb : b ∈ J := by
        rw [trkX2_mem_tupleSupport]
        exact ⟨t, Or.inr rfl⟩
      (trkX2_subsetIdx J hJ a ha, trkX2_subsetIdx J hJ b hb))
  have hf : Function.Injective f := by
    intro τ τ' h
    have hpair : (⟨trkX2_tupleSupport τ.1, τ.2⟩ :
        {J : Finset (Fin N) // J.card = v}) =
        ⟨trkX2_tupleSupport τ'.1, τ'.2⟩ := congrArg Prod.fst h
    have hsupp : trkX2_tupleSupport τ.1 = trkX2_tupleSupport τ'.1 :=
      congrArg Subtype.val hpair
    have hidx : (f τ).2 = (f τ').2 := congrArg Prod.snd h
    apply Subtype.ext
    funext t
    have hidxt : (f τ).2 t = (f τ').2 t := congrFun hidx t
    have hidx1 : ((f τ).2 t).1 = ((f τ').2 t).1 := congrArg Prod.fst hidxt
    have hidx2 : ((f τ).2 t).2 = ((f τ').2 t).2 := congrArg Prod.snd hidxt
    apply Subtype.ext
    have hcoord1 : (τ.1 t).1.1 = (τ'.1 t).1.1 := by
      let J := trkX2_tupleSupport τ.1
      let J' := trkX2_tupleSupport τ'.1
      let hJ : J.card = v := τ.2
      let hJ' : J'.card = v := τ'.2
      let a := (τ.1 t).1.1
      let a' := (τ'.1 t).1.1
      have ha : a ∈ J := by
        rw [trkX2_mem_tupleSupport]
        exact ⟨t, Or.inl rfl⟩
      have ha' : a' ∈ J' := by
        rw [trkX2_mem_tupleSupport]
        exact ⟨t, Or.inl rfl⟩
      have hsub : trkX2_subsetIdx J hJ a ha = trkX2_subsetIdx J' hJ' a' ha' := hidx1
      calc a = J.orderEmbOfFin hJ (trkX2_subsetIdx J hJ a ha) :=
            (trkX2_subsetIdx_spec J hJ a ha).symm
        _ = J.orderEmbOfFin hJ (trkX2_subsetIdx J' hJ' a' ha') := by rw [hsub]
        _ = J'.orderEmbOfFin hJ' (trkX2_subsetIdx J' hJ' a' ha') :=
            trkX2_orderEmbOfFin_congr hsupp hJ hJ' _
        _ = a' := trkX2_subsetIdx_spec J' hJ' a' ha'
    have hcoord2 : (τ.1 t).1.2 = (τ'.1 t).1.2 := by
      let J := trkX2_tupleSupport τ.1
      let J' := trkX2_tupleSupport τ'.1
      let hJ : J.card = v := τ.2
      let hJ' : J'.card = v := τ'.2
      let b := (τ.1 t).1.2
      let b' := (τ'.1 t).1.2
      have hb : b ∈ J := by
        rw [trkX2_mem_tupleSupport]
        exact ⟨t, Or.inr rfl⟩
      have hb' : b' ∈ J' := by
        rw [trkX2_mem_tupleSupport]
        exact ⟨t, Or.inr rfl⟩
      have hsub : trkX2_subsetIdx J hJ b hb = trkX2_subsetIdx J' hJ' b' hb' := hidx2
      calc b = J.orderEmbOfFin hJ (trkX2_subsetIdx J hJ b hb) :=
            (trkX2_subsetIdx_spec J hJ b hb).symm
        _ = J.orderEmbOfFin hJ (trkX2_subsetIdx J' hJ' b' hb') := by rw [hsub]
        _ = J'.orderEmbOfFin hJ' (trkX2_subsetIdx J' hJ' b' hb') :=
            trkX2_orderEmbOfFin_congr hsupp hJ hJ' _
        _ = b' := trkX2_subsetIdx_spec J' hJ' b' hb'
    exact Prod.ext hcoord1 hcoord2
  have hle := Fintype.card_le_of_injective f hf
  have hcardβ : Fintype.card β =
      Fintype.card {J : Finset (Fin N) // J.card = v} * (v ^ 2) ^ k := by
    rw [Fintype.card_prod, Fintype.card_fun]
    simp [Fintype.card_prod, Fintype.card_fin, sq, mul_comm, mul_left_comm, mul_assoc]
  have hsub := trkX2_card_subsets_le_pow N v
  calc Fintype.card α ≤ Fintype.card β := hle
    _ = Fintype.card {J : Finset (Fin N) // J.card = v} * (v ^ 2) ^ k := hcardβ
    _ ≤ N ^ v * (v ^ 2) ^ k := Nat.mul_le_mul_right _ hsub

/-- `N^{-1}` as an `ℝ≥0∞` number. -/
noncomputable def trkX2_invN (N : ℕ) : ℝ≥0∞ :=
  (ENNReal.ofReal (N : ℝ))⁻¹

/-- Weighted count of tuples by support size. -/
lemma trkX2_sum_invN_pow_support_le {N k : ℕ} (hN : 2 ≤ N) :
    (∑ τ : Fin k → trkX2_Pairs N,
        trkX2_invN N ^ (trkX2_tupleSupport τ).card)
      ≤ (trkX2_tupleCountConst k : ℝ≥0∞) := by
  classical
  let s : Finset (Fin k → trkX2_Pairs N) := Finset.univ
  let t : Finset ℕ := Finset.range (2 * k + 1)
  let g : (Fin k → trkX2_Pairs N) → ℕ := fun τ => (trkX2_tupleSupport τ).card
  have hmaps : ∀ τ ∈ s, g τ ∈ t := by
    intro τ _
    have hle := trkX2_tupleSupport_card_le_two_mul τ
    simp only [t, g, Finset.mem_range]
    omega
  have hsum := Finset.sum_fiberwise_of_maps_to (s := s) (t := t) hmaps
    (fun τ : Fin k → trkX2_Pairs N => trkX2_invN N ^ g τ)
  rw [← hsum]
  have hfiber : ∀ v ∈ t,
      (∑ τ ∈ s.filter (fun τ : Fin k → trkX2_Pairs N => g τ = v),
        trkX2_invN N ^ g τ)
        ≤ (((v ^ 2) ^ k : ℕ) : ℝ≥0∞) := by
    intro v hv
    have hconst : (∑ τ ∈ s.filter (fun τ : Fin k → trkX2_Pairs N => g τ = v),
          trkX2_invN N ^ g τ)
        = ((s.filter (fun τ : Fin k → trkX2_Pairs N => g τ = v)).card : ℝ≥0∞) *
            trkX2_invN N ^ v := by
      calc (∑ τ ∈ s.filter (fun τ : Fin k → trkX2_Pairs N => g τ = v),
            trkX2_invN N ^ g τ)
          = ∑ _τ ∈ s.filter (fun τ : Fin k → trkX2_Pairs N => g τ = v),
              trkX2_invN N ^ v := by
              apply Finset.sum_congr rfl
              intro τ hτ
              rw [(Finset.mem_filter.mp hτ).2]
        _ = ((s.filter (fun τ : Fin k → trkX2_Pairs N => g τ = v)).card : ℝ≥0∞) *
              trkX2_invN N ^ v := by
              rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have hcardfiber :
        (s.filter (fun τ : Fin k → trkX2_Pairs N => g τ = v)).card =
          Fintype.card {τ : Fin k → trkX2_Pairs N // g τ = v} := by
      rw [← Fintype.card_subtype]
    rw [hcardfiber]
    have hcard_le : Fintype.card {τ : Fin k → trkX2_Pairs N // g τ = v} ≤
        N ^ v * (v ^ 2) ^ k := by
      simpa [g] using (trkX2_card_tuples_support_le (N := N) (k := k) (v := v))
    have hN0 : 0 < N := by omega
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
    have hNne : ENNReal.ofReal (N : ℝ) ≠ 0 :=
      (ENNReal.ofReal_ne_zero_iff).mpr hNpos
    have hNtop : ENNReal.ofReal (N : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hcancel : (ENNReal.ofReal (N : ℝ)) ^ v * trkX2_invN N ^ v = 1 := by
      rw [← mul_pow]
      simp only [trkX2_invN]
      rw [ENNReal.mul_inv_cancel hNne hNtop, one_pow]
    have hnat :
        (Fintype.card {τ : Fin k → trkX2_Pairs N // g τ = v} : ℝ≥0∞)
          ≤ ((N ^ v * (v ^ 2) ^ k : ℕ) : ℝ≥0∞) := by
      exact_mod_cast hcard_le
    have hterm :
        ((N ^ v * (v ^ 2) ^ k : ℕ) : ℝ≥0∞) * trkX2_invN N ^ v
          = (((v ^ 2) ^ k : ℕ) : ℝ≥0∞) := by
      have hNpow : ((N ^ v : ℕ) : ℝ≥0∞) = (ENNReal.ofReal (N : ℝ)) ^ v := by
        calc ((N ^ v : ℕ) : ℝ≥0∞)
            = ENNReal.ofReal ((N ^ v : ℕ) : ℝ) := (ENNReal.ofReal_natCast _).symm
          _ = ENNReal.ofReal ((N : ℝ) ^ v) := by rw [Nat.cast_pow]
          _ = (ENNReal.ofReal (N : ℝ)) ^ v := ENNReal.ofReal_pow hNpos.le v
      calc ((N ^ v * (v ^ 2) ^ k : ℕ) : ℝ≥0∞) * trkX2_invN N ^ v
          = ((N ^ v : ℕ) : ℝ≥0∞) * (((v ^ 2) ^ k : ℕ) : ℝ≥0∞) *
              trkX2_invN N ^ v := by push_cast; ring
        _ = (((v ^ 2) ^ k : ℕ) : ℝ≥0∞) *
              (((N ^ v : ℕ) : ℝ≥0∞) * trkX2_invN N ^ v) := by ring
        _ = (((v ^ 2) ^ k : ℕ) : ℝ≥0∞) := by
            rw [hNpow, hcancel, mul_one]
    calc (Fintype.card {τ : Fin k → trkX2_Pairs N // g τ = v} : ℝ≥0∞) *
          trkX2_invN N ^ v
        ≤ ((N ^ v * (v ^ 2) ^ k : ℕ) : ℝ≥0∞) * trkX2_invN N ^ v :=
          mul_le_mul_of_nonneg_right hnat zero_le
      _ = (((v ^ 2) ^ k : ℕ) : ℝ≥0∞) := hterm
  calc (∑ v ∈ t, ∑ τ ∈ s.filter (fun τ : Fin k → trkX2_Pairs N => g τ = v),
        trkX2_invN N ^ g τ)
      ≤ ∑ v ∈ t, (((v ^ 2) ^ k : ℕ) : ℝ≥0∞) :=
        Finset.sum_le_sum hfiber
    _ = (trkX2_tupleCountConst k : ℝ≥0∞) := by
        simp only [trkX2_tupleCountConst, t, Nat.cast_sum, Nat.cast_pow]

/-- Real scalar inequality behind the tuple budget: `lam N^{-2}` per edge and
`v ≤ 2 m` edges gives `max 1 lam ^ ((2 k + 1)^2) N^{-v}`. -/
lemma trkX2_tuple_budget_real_le {N k m v : ℕ} (hN : 2 ≤ N) {lam : ℝ} (hlam : 0 ≤ lam)
    (hmv : v ≤ 2 * m) (hmk : m ≤ (2 * k + 1) ^ 2) :
    lam ^ m * (((N : ℝ) ^ 2)⁻¹) ^ m
      ≤ (max 1 lam) ^ ((2 * k + 1) ^ 2) * ((N : ℝ)⁻¹) ^ v := by
  have hN0 : 0 < N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  have hmax1 : (1 : ℝ) ≤ max 1 lam := le_max_left _ _
  have hlamle : lam ≤ max 1 lam := le_max_right _ _
  have hlampow : lam ^ m ≤ (max 1 lam) ^ ((2 * k + 1) ^ 2) := by
    calc lam ^ m ≤ (max 1 lam) ^ m := pow_le_pow_left₀ hlam hlamle m
      _ ≤ (max 1 lam) ^ ((2 * k + 1) ^ 2) := pow_le_pow_right₀ hmax1 hmk
  have hbase : (((N : ℝ) ^ 2)⁻¹) = ((N : ℝ)⁻¹) ^ 2 := by
    rw [← inv_pow]
  have hpow2 : (((N : ℝ) ^ 2)⁻¹) ^ m = ((N : ℝ)⁻¹) ^ (2 * m) := by
    rw [hbase, ← pow_mul]
  have hinv_le : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N by omega))
  have hinv_nonneg : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hNpos.le
  have hinvpow : ((N : ℝ)⁻¹) ^ (2 * m) ≤ ((N : ℝ)⁻¹) ^ v :=
    pow_le_pow_of_le_one hinv_nonneg hinv_le hmv
  calc lam ^ m * (((N : ℝ) ^ 2)⁻¹) ^ m
      = lam ^ m * ((N : ℝ)⁻¹) ^ (2 * m) := by rw [hpow2]
    _ ≤ (max 1 lam) ^ ((2 * k + 1) ^ 2) * ((N : ℝ)⁻¹) ^ v :=
        mul_le_mul hlampow hinvpow (pow_nonneg hinv_nonneg _) (pow_nonneg (by positivity) _)

/-- Pointwise tuple budget in `ℝ≥0∞` for `β = lam N^{-2}`. -/
lemma trkX2_tuple_budget_le {N k : ℕ} (hN : 2 ≤ N) {lam : ℝ} (hlam : 0 ≤ lam)
    (τ : Fin k → trkX2_Pairs N) :
    (ENNReal.ofReal lam * ((N : ℝ≥0∞) ^ 2)⁻¹) ^ (trkX2_tupleForestEdges τ)
      ≤ ENNReal.ofReal ((max 1 lam) ^ ((2 * k + 1) ^ 2)) *
          trkX2_invN N ^ (trkX2_tupleSupport τ).card := by
  have hN0 : 0 < N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  have hbase_eq : ENNReal.ofReal lam * ((N : ℝ≥0∞) ^ 2)⁻¹
      = ENNReal.ofReal (lam * ((N : ℝ) ^ 2)⁻¹) := by
    rw [trkX2_ofReal_Npow_inv hN0, ← ENNReal.ofReal_mul hlam]
  have hnonneg : 0 ≤ lam * ((N : ℝ) ^ 2)⁻¹ :=
    mul_nonneg hlam (inv_nonneg.mpr (by positivity))
  have hleft : (ENNReal.ofReal lam * ((N : ℝ≥0∞) ^ 2)⁻¹) ^ (trkX2_tupleForestEdges τ)
      = ENNReal.ofReal ((lam * ((N : ℝ) ^ 2)⁻¹) ^ (trkX2_tupleForestEdges τ)) := by
    rw [hbase_eq, ENNReal.ofReal_pow hnonneg]
  have hright : ENNReal.ofReal ((max 1 lam) ^ ((2 * k + 1) ^ 2)) *
        trkX2_invN N ^ (trkX2_tupleSupport τ).card
      = ENNReal.ofReal ((max 1 lam) ^ ((2 * k + 1) ^ 2) *
          ((N : ℝ)⁻¹) ^ (trkX2_tupleSupport τ).card) := by
    have hinv_eq : trkX2_invN N = ENNReal.ofReal ((N : ℝ)⁻¹) := by
      simp only [trkX2_invN, ENNReal.ofReal_inv_of_pos hNpos]
    have hpow : trkX2_invN N ^ (trkX2_tupleSupport τ).card
        = ENNReal.ofReal (((N : ℝ)⁻¹) ^ (trkX2_tupleSupport τ).card) := by
      rw [hinv_eq, ENNReal.ofReal_pow (inv_nonneg.mpr hNpos.le)]
    rw [hpow, ← ENNReal.ofReal_mul (pow_nonneg (by positivity) _)]
  rw [hleft, hright]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_pow]
  exact trkX2_tuple_budget_real_le hN hlam
    (trkX2_tupleSupport_card_le_two_mul_forestEdges τ)
    (trkX2_tupleForestEdges_le τ)

/-- **Finite sum bound for `Z_*` forest budgets.** For the leaf budget
`β = lam N^{-2}` (`lam ≥ 0`, `N ≥ 2`), the sum over all `k`-tuples of
`β ^ #forest edges` is bounded by an `N`-independent constant depending only on
`k` and `lam`. -/
theorem trkX2_sum_tuple_budget_le {N k : ℕ} (hN : 2 ≤ N) {lam : ℝ} (hlam : 0 ≤ lam) :
    (∑ τ : Fin k → trkX2_Pairs N,
        (ENNReal.ofReal lam * ((N : ℝ≥0∞) ^ 2)⁻¹) ^ (trkX2_tupleForestEdges τ))
      ≤ ENNReal.ofReal ((max 1 lam) ^ ((2 * k + 1) ^ 2)) *
          (trkX2_tupleCountConst k : ℝ≥0∞) := by
  calc (∑ τ : Fin k → trkX2_Pairs N,
        (ENNReal.ofReal lam * ((N : ℝ≥0∞) ^ 2)⁻¹) ^ (trkX2_tupleForestEdges τ))
      ≤ ∑ τ : Fin k → trkX2_Pairs N,
          (ENNReal.ofReal ((max 1 lam) ^ ((2 * k + 1) ^ 2)) *
            trkX2_invN N ^ (trkX2_tupleSupport τ).card) :=
        Finset.sum_le_sum fun τ _ => trkX2_tuple_budget_le hN hlam τ
    _ = ENNReal.ofReal ((max 1 lam) ^ ((2 * k + 1) ^ 2)) *
          (∑ τ : Fin k → trkX2_Pairs N,
            trkX2_invN N ^ (trkX2_tupleSupport τ).card) := by
        rw [← Finset.mul_sum]
    _ ≤ ENNReal.ofReal ((max 1 lam) ^ ((2 * k + 1) ^ 2)) *
          (trkX2_tupleCountConst k : ℝ≥0∞) := by
        gcongr
        exact trkX2_sum_invN_pow_support_le hN

end VPFPChaos.Tracking.X2
