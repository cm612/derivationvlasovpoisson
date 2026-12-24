module

public import ChaosF.Section3.Proofs.ForestTwoMean
public import ChaosF.Section3.Proofs.ForestOneMean
public import ChaosF.Section3.Proofs.ForestOneLevel
public import ChaosF.Section3.Proofs.ForestGridOk

/-! # The deterministic reduction of the second forest estimate (`fo2_det`) -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3 VisitTest

/-- The second speed of the list with index `l`. -/
noncomputable def fo2_U (N l : ℕ) : ℝ := (2 : ℝ) ^ l * (sc (-(v2 EStar) * eP) N / 2)

/-- Extension of a family indexed by `Fin nl` to `ℕ` (empty beyond `nl`). -/
noncomputable def fo2_ext {nl : ℕ} (σ : Fin nl → Finset VisitTest) : ℕ → Finset VisitTest :=
  fun l => if h : l < nl then σ ⟨l, h⟩ else ∅

/-- The admissible grid lists at the `l`-th speed: subsets of the grid tests of bounded size. -/
noncomputable def fo2_fam (N m : ℕ) (K β k Λ : ℝ) (l : ℕ) : Finset (Finset VisitTest) :=
  if fo2_U N l ≤ (N : ℝ) ^ m then
    (fo_Gam N m EStar K (fo2_U N l)).powerset.filter
      (fun σ => (σ.card : ℝ) ≤ forestListSize β N k EStar (fo2_U N l) Λ)
  else {∅}

lemma fo2_ext_of_lt {nl : ℕ} (σ : Fin nl → Finset VisitTest) {l : ℕ} (h : l < nl) :
    fo2_ext σ l = σ ⟨l, h⟩ := by
  unfold fo2_ext; exact dif_pos h

/-- The bad event of one type: a built configuration with `r` ordinary roots, `n` additions,
and auxiliary velocities in `W`; it is the event of `fc_count`. -/
noncomputable def fo2_Ev (μ₁ : Measure Phase) (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N m₀ : ℕ) (K : ℝ) (nl : ℕ)
    (σ : Fin nl → Finset VisitTest) (W : Finset Pos) (r n : ℕ) (Z : Config N) : Prop :=
  ∃ R : Finset (Fin N), R.card = r ∧ ∃ T : Fin n → Finset (Fin N),
    (∀ i, Disjoint R (T i)) ∧ (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧
    ∀ i, ∃ s < m₀, ∃ t : Fin (s + 1) → Fin N, Function.Injective t ∧
      Set.range t = (T i : Set (Fin N)) ∧
      ∃ v : Pos, (v, fun a => Z (t a)) ∈ fo2_E μ₁ φ t₀ N (K + 1) (fo2_ext σ) nl s ∧
        (v ∈ W ∨ (∃ j ∈ R, v = (Z j).2) ∨ ∃ i' < i, ∃ j ∈ T i', v = (Z j).2)

/-- The nonexistence of lists beyond `nl`: for `nl ≤ l` the speed exceeds `N^m`. -/
lemma fo2_nl (N m nl : ℕ) (hN : 2 ≤ N) (hnl : Nat.log 2 (N ^ (m + 2)) + 1 ≤ nl) (l : ℕ) (hl : nl ≤ l) :
    (N : ℝ) ^ m < fo2_U N l := by
  have hM : N ^ (m + 2) < 2 ^ (Nat.log 2 (N ^ (m + 2)) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hle : 2 ^ (Nat.log 2 (N ^ (m + 2)) + 1) ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hMl : N ^ (m + 2) < 2 ^ l := lt_of_lt_of_le hM hle
  have hMr : (N : ℝ) ^ (m + 2) < (2 : ℝ) ^ l := by exact_mod_cast hMl
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hv := fo_v2_bd EStar ⟨by unfold EStar cStar; norm_num, le_refl _⟩
  have hep : eP ≤ 1 := fo1_eP1
  have hep0 : 0 < eP := fo1_eP
  have hx : -1 ≤ -(v2 EStar) * eP := by nlinarith [hv.1, hv.2]
  have hsc : (N : ℝ)⁻¹ ≤ sc (-(v2 EStar) * eP) N := by
    unfold sc
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN1 hx
  have hscN : 1 ≤ sc (-(v2 EStar) * eP) N * N := by
    have := mul_le_mul_of_nonneg_right hsc hN0.le
    rwa [inv_mul_cancel₀ hN0.ne'] at this
  unfold fo2_U
  have h2l : (0 : ℝ) ≤ (2 : ℝ) ^ l := by positivity
  have hU : (N : ℝ) ^ m * N < ((2 : ℝ) ^ l * (sc (-(v2 EStar) * eP) N / 2)) * N := by
    have h2N : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have h4 : (N : ℝ) ^ m * N * 2 ≤ (N : ℝ) ^ (m + 2) := by
      calc (N : ℝ) ^ m * N * 2 ≤ (N : ℝ) ^ m * N * N :=
            mul_le_mul_of_nonneg_left h2N (by positivity)
        _ = (N : ℝ) ^ (m + 2) := by ring
    have h6 : (2 : ℝ) ^ l / 2 ≤ (2 : ℝ) ^ l / 2 * (sc (-(v2 EStar) * eP) N * N) :=
      le_mul_of_one_le_right (by positivity) hscN
    have h5 : (2 : ℝ) ^ l / 2 * (sc (-(v2 EStar) * eP) N * N) =
        ((2 : ℝ) ^ l * (sc (-(v2 EStar) * eP) N / 2)) * N := by ring
    linarith
  exact lt_of_mul_lt_mul_right hU hN0.le

/-- The choice of the grid tests and the grid velocities, for `N` large. -/
lemma fo2_setup (K : ℝ) (hK : 0 < K) (m : ℕ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∃ γf : VisitTest → VisitTest, ∃ wf : Pos → Pos,
      (∀ τ : VisitTest, ForestTube N EStar K τ.U m τ → sc (-(v2 EStar) * eP) N / 2 ≤ τ.U →
        τ.U ≤ (N : ℝ) ^ m → γf τ ∈ fo_Gam N m EStar K τ.U ∧
          ∀ (φ' : ℝ → ℝ → Phase → Phase) (s₀ u : ℝ) (z : Phase),
            τ.Hit φ' s₀ K u z → (γf τ).Hit φ' s₀ (K + 1) u z) ∧
      (∀ v : Pos, ‖v‖ ≤ (N : ℝ) ^ m → wf v ∈ fo_Vg N m ∧
        ∀ g ∈ Icc cStar EStar, ‖v - wf v‖ ≤ sc (-(v1 g) * eP) N) := by
  obtain ⟨N₀a, ha⟩ := fo_dom m K hK
  obtain ⟨N₀b, hb⟩ := fo_vel m
  have hgE' : EStar ∈ Icc cStar EStar := ⟨by unfold cStar EStar; norm_num, le_refl _⟩
  refine ⟨max N₀a N₀b, fun N hN => ?_⟩
  have hγ : ∀ τ : VisitTest, ∃ σ : VisitTest,
      (ForestTube N EStar K τ.U m τ → sc (-(v2 EStar) * eP) N / 2 ≤ τ.U → τ.U ≤ (N : ℝ) ^ m →
        σ ∈ fo_Gam N m EStar K τ.U ∧ ∀ (φ' : ℝ → ℝ → Phase → Phase) (s₀ u : ℝ) (z : Phase),
          τ.Hit φ' s₀ K u z → σ.Hit φ' s₀ (K + 1) u z) := by
    intro τ
    by_cases h : ForestTube N EStar K τ.U m τ ∧ sc (-(v2 EStar) * eP) N / 2 ≤ τ.U ∧
        τ.U ≤ (N : ℝ) ^ m
    · obtain ⟨σ, hσ, hd⟩ := ha N (le_trans (le_max_left _ _) hN) EStar hgE' τ.U h.2.1 h.2.2 τ h.1
      exact ⟨σ, fun _ _ _ => ⟨hσ, hd⟩⟩
    · exact ⟨τ, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose γf hγf using hγ
  have hw : ∀ v : Pos, ∃ w : Pos, (‖v‖ ≤ (N : ℝ) ^ m → w ∈ fo_Vg N m ∧
      ∀ g ∈ Icc cStar EStar, ‖v - w‖ ≤ sc (-(v1 g) * eP) N) := by
    intro v
    by_cases h : ‖v‖ ≤ (N : ℝ) ^ m
    · obtain ⟨w, hw, hd⟩ := hb N (le_trans (le_max_right _ _) hN) v h
      exact ⟨w, fun _ => ⟨hw, hd⟩⟩
    · exact ⟨v, fun h' => absurd h' h⟩
  choose wf hwf using hw
  exact ⟨γf, wf, fun τ h1 h2 h3 => hγf τ h1 h2 h3, fun v hv => hwf v hv⟩

/-- Step A: a built configuration gives a type and its membership in the event of the type. -/
theorem fo2_det (μ₁ : Measure Phase) (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ)
    (N m m₀ nl : ℕ) (K β k Λ : ℝ)
    (γf : VisitTest → VisitTest)
    (hγf : ∀ τ : VisitTest, ForestTube N EStar K τ.U m τ → sc (-(v2 EStar) * eP) N / 2 ≤ τ.U →
        τ.U ≤ (N : ℝ) ^ m → γf τ ∈ fo_Gam N m EStar K τ.U ∧
          ∀ (φ' : ℝ → ℝ → Phase → Phase) (s₀ u : ℝ) (z : Phase),
            τ.Hit φ' s₀ K u z → (γf τ).Hit φ' s₀ (K + 1) u z)
    (wf : Pos → Pos)
    (hwf : ∀ v : Pos, ‖v‖ ≤ (N : ℝ) ^ m → wf v ∈ fo_Vg N m ∧
        ∀ g ∈ Icc cStar EStar, ‖v - wf v‖ ≤ sc (-(v1 g) * eP) N)
    (hnl : ∀ l, nl ≤ l → (N : ℝ) ^ m < fo2_U N l)
    (lists : ℕ → Finset VisitTest) (hL : ForestLists N β k m K Λ lists)
    (Z : Config N) (S R : Finset (Fin N)) (Aux : Finset Pos) (n : ℕ) (T : Fin n → Finset (Fin N))
    (hB : IsBuilt φ t₀ Z m₀ m K lists S R Aux T) :
    ∃ σ : Fin nl → Finset VisitTest, ∃ W : Finset Pos, W ⊆ fo_Vg N m ∧ W.card ≤ Aux.card ∧
      (∀ l : Fin nl, σ l ∈ fo2_fam N m K β k Λ l.1) ∧
      S.card ≤ R.card + n * m₀ ∧ n ≤ S.card ∧
      fo2_Ev μ₁ φ t₀ N m₀ K nl σ W R.card n Z := by
  classical
  have hgE : EStar ∈ Icc cStar EStar := ⟨by unfold cStar EStar; norm_num, le_refl _⟩
  have hsc0 : ∀ e : ℝ, 0 ≤ sc e N := fun e => by unfold sc; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hLl : ∀ l, (∀ τ ∈ lists l, ForestTube N EStar K (fo2_U N l) m τ) ∧
      ((N : ℝ) ^ m < fo2_U N l → lists l = ∅) ∧
      ((lists l).card : ℝ) ≤ forestListSize β N k EStar (fo2_U N l) Λ := fun l => hL l
  have hUle : ∀ l, ∀ τ ∈ lists l, fo2_U N l ≤ (N : ℝ) ^ m := by
    intro l τ hτ
    by_contra hcon
    push_neg at hcon
    have h := (hLl l).2.1 hcon
    rw [h] at hτ
    simp at hτ
  have hspeed : ∀ l, ∀ τ ∈ lists l, τ.U = fo2_U N l := fun l τ hτ => ((hLl l).1 τ hτ).speed
  have hlowU : ∀ l, sc (-(v2 EStar) * eP) N / 2 ≤ fo2_U N l := by
    intro l
    unfold fo2_U
    exact le_mul_of_one_le_left (by have := hsc0 (-(v2 EStar) * eP); linarith)
      (one_le_pow₀ (by norm_num))
  have hγτ : ∀ l, ∀ τ ∈ lists l, γf τ ∈ fo_Gam N m EStar K (fo2_U N l) ∧
      ∀ (φ' : ℝ → ℝ → Phase → Phase) (s₀ u : ℝ) (z : Phase),
        τ.Hit φ' s₀ K u z → (γf τ).Hit φ' s₀ (K + 1) u z := by
    intro l τ hτ
    have hsp := hspeed l τ hτ
    have hg := hγf τ (by rw [hsp]; exact (hLl l).1 τ hτ) (by rw [hsp]; exact hlowU l)
      (by rw [hsp]; exact hUle l τ hτ)
    rw [hsp] at hg
    exact hg
  refine ⟨fun l => (lists l.1).image γf, Aux.image wf, ?_, Finset.card_image_le, ?_, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    exact (hwf v (hB.aux v hv)).1
  · intro l
    by_cases hU : fo2_U N l.1 ≤ (N : ℝ) ^ m
    · rw [fo2_fam, if_pos hU]
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, ?_⟩
      · intro τ hτ
        obtain ⟨τ0, hτ0, rfl⟩ := Finset.mem_image.1 hτ
        exact (hγτ l.1 τ0 hτ0).1
      · have h1 : ((lists l.1).image γf).card ≤ (lists l.1).card := Finset.card_image_le
        have h2 : (((lists l.1).image γf).card : ℝ) ≤ (lists l.1).card := by exact_mod_cast h1
        linarith [(hLl l.1).2.2]
    · rw [fo2_fam, if_neg hU, Finset.mem_singleton]
      have hz : lists l.1 = ∅ := (hLl l.1).2.1 (not_le.1 hU)
      simp [hz]
  · calc S.card = (R ∪ Finset.univ.biUnion T).card := by rw [hB.union]
      _ ≤ R.card + (Finset.univ.biUnion T).card := Finset.card_union_le _ _
      _ ≤ R.card + ∑ i, (T i).card := by gcongr; exact Finset.card_biUnion_le
      _ ≤ R.card + n * m₀ := by
          gcongr
          calc ∑ i, (T i).card ≤ ∑ _i : Fin n, m₀ := Finset.sum_le_sum (fun i _ => (hB.tree i).2.1)
            _ = n * m₀ := by simp
  · have hb : (Finset.univ.biUnion T).card = ∑ i, (T i).card :=
      Finset.card_biUnion (fun i _ j _ hij => hB.disjoint.2 i j hij)
    have hpos : n ≤ ∑ i, (T i).card := by
      calc n = ∑ _i : Fin n, 1 := by simp
        _ ≤ ∑ i, (T i).card := Finset.sum_le_sum (fun i _ => Finset.card_pos.2 (hB.tree i).1)
    have hsub : Finset.univ.biUnion T ⊆ R ∪ Finset.univ.biUnion T := Finset.subset_union_right
    rw [hB.union]
    calc n ≤ (Finset.univ.biUnion T).card := by rw [hb]; exact hpos
      _ ≤ (R ∪ Finset.univ.biUnion T).card := Finset.card_le_card hsub
  · have hpar : ∀ i : Fin n, ∃ s < m₀, ∃ t : Fin (s + 1) → Fin N, Function.Injective t ∧
        Set.range t = (T i : Set (Fin N)) ∧
        ∃ v : Pos, (v, fun a => Z (t a)) ∈
          fo2_E μ₁ φ t₀ N (K + 1) (fo2_ext (fun l : Fin nl => (lists l.1).image γf)) nl s ∧
          (v ∈ Aux.image wf ∨ (∃ j ∈ R, v = (Z j).2) ∨ ∃ i' < i, ∃ j ∈ T i', v = (Z j).2) := by
      intro i
      obtain ⟨l, v, hq, hd⟩ := hB.parent i
      have hlt : l < nl := by
        by_contra hcon
        push_neg at hcon
        have hz : lists l = ∅ := (hLl l).2.1 (hnl l hcon)
        obtain ⟨j, hj, τ, hτ, -⟩ := hq.2
        rw [hz] at hτ
        simp at hτ
      obtain ⟨v', hv'd, hvw⟩ : ∃ v' : Pos, (v' ∈ Aux.image wf ∨ (∃ j ∈ R, v' = (Z j).2) ∨
          ∃ i' < i, ∃ j ∈ T i', v' = (Z j).2) ∧ ‖v - v'‖ ≤ sc (-(v1 EStar) * eP) N := by
        rcases hd with hA | ⟨j, hj, hvj⟩ | ⟨i', hi', j, hj, hvj⟩
        · exact ⟨wf v, Or.inl (Finset.mem_image_of_mem wf hA), (hwf v (hB.aux v hA)).2 EStar hgE⟩
        · exact ⟨v, Or.inr (Or.inl ⟨j, hj, hvj⟩), by rw [sub_self, norm_zero]; exact hsc0 _⟩
        · exact ⟨v, Or.inr (Or.inr ⟨i', hi', j, hj, hvj⟩), by rw [sub_self, norm_zero]; exact hsc0 _⟩
      have hdom : ∀ τ ∈ lists l, ∃ τ' ∈ (lists l).image γf, ∀ (u : ℝ) (z : Phase),
          τ.Hit φ t₀ K u z → τ'.Hit φ t₀ (K + 1) u z := fun τ hτ =>
        ⟨γf τ, Finset.mem_image_of_mem γf hτ, fun u z h => (hγτ l τ hτ).2 φ t₀ u z h⟩
      obtain ⟨s, hs, t, hti, hrange, hmem⟩ := fo_mem Z (T i) (lists l) ((lists l).image γf) {v'}
        (hB.tree i) hq hdom (Finset.mem_singleton_self v') hvw
      refine ⟨s, hs, t, hti, hrange, v', ?_, hv'd⟩
      obtain ⟨⟨p, hp, hlink⟩, ⟨i0, v'', hv'', hd0⟩, ⟨j, τ, hτ, u, hh⟩⟩ := hmem
      rw [Finset.mem_singleton] at hv''
      rw [hv''] at hd0
      refine ⟨subset_toMeasurable _ _ ⟨⟨p, hp, hlink⟩, l, hlt, j, τ, ?_, u, hh⟩, ⟨i0, hd0⟩⟩
      rw [fo2_ext_of_lt _ hlt]
      exact hτ
    exact ⟨R, rfl, T, hB.disjoint.1, hB.disjoint.2, hpar⟩
end ChaosF.Proofs
