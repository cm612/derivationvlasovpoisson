module
public import RepulsiveChaos.Restart.Pure.Colour
public import RepulsiveChaos.Setting.Basic

@[expose] public section
namespace RepulsiveChaos
open Finset

/-- Half-sum counting on a finite set: at least half of the subsets `T ⊆ A` have
`‖Σ_A‖/2 ≤ ‖Σ_T‖`, and so `2^{#A} Mc(‖Σ_A‖) ≤ 2 Σ_{T ⊆ A} Mc(2‖Σ_T‖)` for monotone nonnegative `Mc`. -/
theorem colour_half_bound {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E]
    (A : Finset ι) (v : ι → E) (Mc : ℝ → ℝ) (hmono : Monotone Mc) (hnn : ∀ x, 0 ≤ Mc x) :
    (2:ℝ)^A.card * Mc ‖∑ k ∈ A, v k‖ ≤ 2 * ∑ T ∈ A.powerset, Mc (2*‖∑ k ∈ T, v k‖) := by
  classical
  set m := Mc ‖∑ k ∈ A, v k‖ with hm
  set G := A.powerset.filter (fun T => ‖∑ k ∈ A, v k‖/2 ≤ ‖∑ k ∈ T, v k‖) with hG
  have hcover : A.powerset ⊆ G ∪ G.image (fun U => A \ U) := by
    intro T hT
    rw [mem_powerset] at hT
    rw [mem_union]
    by_cases h : ‖∑ k ∈ A, v k‖/2 ≤ ‖∑ k ∈ T, v k‖
    · left
      exact mem_filter.2 ⟨mem_powerset.2 hT, h⟩
    · right
      have h' : ‖∑ k ∈ A, v k‖/2 ≤ ‖∑ k ∈ A \ T, v k‖ := by
        have hsplit : ∑ k ∈ A \ T, v k + ∑ k ∈ T, v k = ∑ k ∈ A, v k := Finset.sum_sdiff hT
        have : ‖∑ k ∈ A, v k‖ ≤ ‖∑ k ∈ A \ T, v k‖ + ‖∑ k ∈ T, v k‖ := by
          rw [← hsplit]; exact norm_add_le _ _
        push_neg at h
        linarith
      refine mem_image.2 ⟨A \ T, mem_filter.2 ⟨mem_powerset.2 sdiff_subset, h'⟩, ?_⟩
      exact Finset.sdiff_sdiff_eq_self hT
  have hcard : 2^A.card ≤ 2 * G.card := by
    have h1 : A.powerset.card ≤ (G ∪ G.image (fun U => A \ U)).card := card_le_card hcover
    have h2 := card_union_le G (G.image (fun U => A \ U))
    have h3 := card_image_le (s := G) (f := fun U => A \ U)
    rw [card_powerset] at h1
    omega
  have hG_le : ∀ T ∈ G, m ≤ Mc (2*‖∑ k ∈ T, v k‖) := by
    intro T hT
    have hT' := (mem_filter.1 hT).2
    rw [hm]
    exact hmono (by linarith)
  have hsumG : (G.card:ℝ) * m ≤ ∑ T ∈ G, Mc (2*‖∑ k ∈ T, v k‖) := by
    have := Finset.sum_le_sum hG_le
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have hsub : ∑ T ∈ G, Mc (2*‖∑ k ∈ T, v k‖) ≤ ∑ T ∈ A.powerset, Mc (2*‖∑ k ∈ T, v k‖) :=
    Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun T _ _ => hnn _)
  have hcardR : (2:ℝ)^A.card ≤ 2 * G.card := by exact_mod_cast hcard
  have hm0 : 0 ≤ m := hnn _
  calc (2:ℝ)^A.card * m ≤ (2 * G.card) * m := mul_le_mul_of_nonneg_right hcardR hm0
    _ = 2 * ((G.card:ℝ) * m) := by ring
    _ ≤ 2 * ∑ T ∈ G, Mc (2*‖∑ k ∈ T, v k‖) := by linarith
    _ ≤ 2 * ∑ T ∈ A.powerset, Mc (2*‖∑ k ∈ T, v k‖) := by linarith

/-- Colourings with `κ i = true`, `κ j = false` correspond bijectively to subsets of `A = {k ≠ i, j}`
through `κ ↦ {k ∈ A : κ k = true}`. -/
theorem colour_pair_sum {N : ℕ} {i j : Fin N} (hij : i ≠ j) (φ : Finset (Fin N) → ℝ) :
    ∑ κ : Fin N → Bool, (if κ i = true ∧ κ j = false then
        φ ((univ.filter (fun k : Fin N => k ≠ i ∧ k ≠ j)).filter (fun k => κ k = true)) else 0)
      = ∑ T ∈ (univ.filter (fun k : Fin N => k ≠ i ∧ k ≠ j)).powerset, φ T := by
  classical
  set A := univ.filter (fun k : Fin N => k ≠ i ∧ k ≠ j) with hA
  have hmemA : ∀ k, k ∈ A ↔ k ≠ i ∧ k ≠ j := by
    intro k; simp [hA]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun κ _ => A.filter (fun k => κ k = true))
    (fun T _ => fun k => decide (k = i ∨ k ∈ T)) ?_ ?_ ?_ ?_ ?_
  · intro κ _
    exact mem_powerset.2 (filter_subset _ _)
  · intro T hT
    have hTA : T ⊆ A := mem_powerset.1 hT
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨by simp, ?_⟩
    have hj : j ∉ T := fun h => ((hmemA j).1 (hTA h)).2 rfl
    simp [hj, Ne.symm hij]
  · intro κ hκ
    simp only [mem_filter, mem_univ, true_and] at hκ
    funext k
    by_cases hki : k = i
    · subst hki; simp [hκ.1]
    · by_cases hkj : k = j
      · subst hkj
        have hjA : k ∉ A := fun h => ((hmemA k).1 h).2 rfl
        simp [hκ.2, hki, hjA]
      · have hkA : k ∈ A := (hmemA k).2 ⟨hki, hkj⟩
        simp [hki, hkA]
  · intro T hT
    have hTA : T ⊆ A := mem_powerset.1 hT
    ext k
    simp only [mem_filter]
    constructor
    · rintro ⟨hkA, hk⟩
      by_cases hki : k = i
      · exact absurd hki (((hmemA k).1 hkA).1)
      · simpa [hki] using hk
    · intro hkT
      refine ⟨hTA hkT, ?_⟩
      simp [hkT]
  · intro κ _
    rfl

open scoped Classical in
/-- (VT8b) Positive average with the factor eight: for monotone nonnegative costs `Mc i j`, vectors `C i k` and `cI κ i = Σ_{k, κ k = true} C i k`, if all but `ε 2^N` colourings have
`Σ_{κ i = true, κ j = false} Mc i j (2 ‖cI κ i‖) ≤ b` and every colouring `≤ crude`, then `Σ_{i≠j} Mc i j ‖Σ_{k ≠ j} C i k‖ ≤ 8 (b + ε crude)` (VT4 with the complement of the other colours,
monotonicity of `Mc`, counting `2^{N-2}`). -/
theorem positive_colour_average {N : ℕ} (hN : 2 ≤ N) (C : Fin N → Fin N → Phase × ℝ)
    (Mc : Fin N → Fin N → ℝ → ℝ) (hmono : ∀ i j, Monotone (Mc i j)) (hnn : ∀ i j x, 0 ≤ Mc i j x)
    (good : (Fin N → Bool) → Prop) (b crude ε : ℝ) (hb : 0 ≤ b) (hcrude : 0 ≤ crude) (hε : 0 ≤ ε)
    (hgood : ∀ κ : (Fin N → Bool), good κ → ∑ i, ∑ j, (if κ i = true ∧ κ j = false ∧ i ≠ j then
        Mc i j (2*‖∑ k, (if κ k = true ∧ k ≠ i then C i k else 0)‖) else 0) ≤ b)
    (hall : ∀ κ : (Fin N → Bool), ∑ i, ∑ j, (if κ i = true ∧ κ j = false ∧ i ≠ j then
        Mc i j (2*‖∑ k, (if κ k = true ∧ k ≠ i then C i k else 0)‖) else 0) ≤ crude)
    (hbad : ((Finset.univ.filter (fun κ : Fin N → Bool => ¬ good κ)).card : ℝ) ≤ ε*2^N) :
    ∑ i, ∑ j, (if i ≠ j then Mc i j ‖∑ k, (if k ≠ i ∧ k ≠ j then C i k else 0)‖ else 0) ≤ 8*(b + ε*crude) := by
  classical
  -- size of the source set `{k ≠ i, j}`
  have hcardA : ∀ i j : Fin N, i ≠ j →
      (univ.filter (fun k : Fin N => k ≠ i ∧ k ≠ j)).card = N - 2 := by
    intro i j hij
    have : univ.filter (fun k : Fin N => k ≠ i ∧ k ≠ j) = ({i, j} : Finset (Fin N))ᶜ := by
      ext k; simp
    rw [this, Finset.card_compl, Fintype.card_fin, Finset.card_pair hij]
  -- the pair bound from the half-sum lemma
  have hpair_bound : ∀ i j : Fin N, i ≠ j →
      (2:ℝ)^(N-2) * (Mc i j ‖∑ k, (if k ≠ i ∧ k ≠ j then C i k else 0)‖) ≤
        2 * ∑ T ∈ (univ.filter (fun k : Fin N => k ≠ i ∧ k ≠ j)).powerset,
          Mc i j (2*‖∑ k ∈ T, C i k‖) := by
    intro i j hij
    have hsumA : ∑ k, (if k ≠ i ∧ k ≠ j then C i k else 0)
        = ∑ k ∈ univ.filter (fun k : Fin N => k ≠ i ∧ k ≠ j), C i k :=
      (Finset.sum_filter _ _).symm
    rw [hsumA, ← hcardA i j hij]
    exact colour_half_bound _ (C i) (Mc i j) (hmono i j) (hnn i j)
  -- the colour sum, rewritten over subsets
  have hS_eq : ∑ κ : Fin N → Bool, ∑ i, ∑ j, (if κ i = true ∧ κ j = false ∧ i ≠ j then
        Mc i j (2*‖∑ k, (if κ k = true ∧ k ≠ i then C i k else 0)‖) else 0)
      = ∑ i, ∑ j, (if i ≠ j then ∑ T ∈ (univ.filter (fun k : Fin N => k ≠ i ∧ k ≠ j)).powerset,
          Mc i j (2*‖∑ k ∈ T, C i k‖) else 0) := by
    have hswap : ∑ κ : Fin N → Bool, ∑ i, ∑ j, (if κ i = true ∧ κ j = false ∧ i ≠ j then
          Mc i j (2*‖∑ k, (if κ k = true ∧ k ≠ i then C i k else 0)‖) else 0)
        = ∑ i, ∑ j, ∑ κ : Fin N → Bool, (if κ i = true ∧ κ j = false ∧ i ≠ j then
          Mc i j (2*‖∑ k, (if κ k = true ∧ k ≠ i then C i k else 0)‖) else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]
    rw [hswap]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hij : i ≠ j
    · have hsumfilt : ∀ κ : Fin N → Bool, κ j = false →
          ∑ k, (if κ k = true ∧ k ≠ i then C i k else 0)
            = ∑ k ∈ (univ.filter (fun k : Fin N => k ≠ i ∧ k ≠ j)).filter (fun k => κ k = true),
                C i k := by
        intro κ hκj
        simp only [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        by_cases hki : k = i
        · subst hki; simp
        · by_cases hkj : k = j
          · subst hkj; simp [hκj]
          · simp [hki, hkj]
      have hfun : ∀ κ : Fin N → Bool,
          (if κ i = true ∧ κ j = false ∧ i ≠ j then
            Mc i j (2*‖∑ k, (if κ k = true ∧ k ≠ i then C i k else 0)‖) else 0)
          = (if κ i = true ∧ κ j = false then
            (fun T => Mc i j (2*‖∑ k ∈ T, C i k‖))
              ((univ.filter (fun k : Fin N => k ≠ i ∧ k ≠ j)).filter (fun k => κ k = true)) else 0) := by
        intro κ
        by_cases h : κ i = true ∧ κ j = false
        · rw [if_pos ⟨h.1, h.2, hij⟩, if_pos h]
          simp only
          rw [hsumfilt κ h.2]
        · rw [if_neg (fun hh => h ⟨hh.1, hh.2.1⟩), if_neg h]
      rw [Finset.sum_congr rfl (fun κ _ => hfun κ), if_pos hij]
      exact colour_pair_sum hij (fun T => Mc i j (2*‖∑ k ∈ T, C i k‖))
    · rw [if_neg hij]
      apply Finset.sum_eq_zero
      intro κ _
      rw [if_neg (fun h => hij h.2.2)]
  -- total: `2^{N-2} W ≤ 2 Σ_κ S κ`
  have hW : (2:ℝ)^(N-2) * ∑ i, ∑ j, (if i ≠ j then Mc i j ‖∑ k, (if k ≠ i ∧ k ≠ j then C i k else 0)‖ else 0)
      ≤ 2 * ∑ κ : Fin N → Bool, ∑ i, ∑ j, (if κ i = true ∧ κ j = false ∧ i ≠ j then
          Mc i j (2*‖∑ k, (if κ k = true ∧ k ≠ i then C i k else 0)‖) else 0) := by
    rw [hS_eq]
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    refine Finset.sum_le_sum (fun j _ => ?_)
    by_cases hij : i ≠ j
    · rw [if_pos hij, if_pos hij]
      exact hpair_bound i j hij
    · rw [if_neg hij, if_neg hij, mul_zero, mul_zero]
  -- bound on the colour sum
  have hSbound : ∑ κ : Fin N → Bool, ∑ i, ∑ j, (if κ i = true ∧ κ j = false ∧ i ≠ j then
        Mc i j (2*‖∑ k, (if κ k = true ∧ k ≠ i then C i k else 0)‖) else 0)
      ≤ (2:ℝ)^N * b + ((Finset.univ.filter (fun κ : Fin N → Bool => ¬ good κ)).card : ℝ) * crude := by
    have hpt : ∀ κ : Fin N → Bool, ∑ i, ∑ j, (if κ i = true ∧ κ j = false ∧ i ≠ j then
          Mc i j (2*‖∑ k, (if κ k = true ∧ k ≠ i then C i k else 0)‖) else 0)
        ≤ b + (if ¬ good κ then crude else 0) := by
      intro κ
      by_cases hg : good κ
      · rw [if_neg (not_not.mpr hg), add_zero]
        exact hgood κ hg
      · rw [if_pos hg]
        linarith [hall κ]
    calc ∑ κ : Fin N → Bool, ∑ i, ∑ j, (if κ i = true ∧ κ j = false ∧ i ≠ j then
          Mc i j (2*‖∑ k, (if κ k = true ∧ k ≠ i then C i k else 0)‖) else 0)
        ≤ ∑ κ : Fin N → Bool, (b + (if ¬ good κ then crude else 0)) :=
          Finset.sum_le_sum (fun κ _ => hpt κ)
      _ = (2:ℝ)^N * b + ((Finset.univ.filter (fun κ : Fin N → Bool => ¬ good κ)).card : ℝ) * crude := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
            Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            nsmul_eq_mul, nsmul_eq_mul]
          push_cast
          ring
  -- conclude
  have hpos : (0:ℝ) < 2^(N-2) := by positivity
  have h4 : (2:ℝ)^N = 4 * 2^(N-2) := by
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_add]
    congr 1
    omega
  refine le_of_mul_le_mul_left ?_ hpos
  have hbad' := mul_le_mul_of_nonneg_right hbad hcrude
  calc (2:ℝ)^(N-2) * ∑ i, ∑ j, (if i ≠ j then Mc i j ‖∑ k, (if k ≠ i ∧ k ≠ j then C i k else 0)‖ else 0)
      ≤ 2 * ∑ κ : Fin N → Bool, ∑ i, ∑ j, (if κ i = true ∧ κ j = false ∧ i ≠ j then
          Mc i j (2*‖∑ k, (if κ k = true ∧ k ≠ i then C i k else 0)‖) else 0) := hW
    _ ≤ 2 * ((2:ℝ)^N * b + ((Finset.univ.filter (fun κ : Fin N → Bool => ¬ good κ)).card : ℝ) * crude) := by
        linarith
    _ ≤ 2 * ((2:ℝ)^N * b + ε*2^N*crude) := by linarith
    _ = 2^(N-2) * (8*(b + ε*crude)) := by rw [h4]; ring

end RepulsiveChaos
