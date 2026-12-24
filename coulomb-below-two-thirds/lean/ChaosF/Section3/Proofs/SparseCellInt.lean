module

public import ChaosF.Section3.Proofs.HistoryMarked
public import ChaosF.Section3.Proofs.HistoryCont

/-! # Part F, Section 3: integrability and continuity of the budget integrands (helper of `SparseCell`)

On `[t₁,t₂]`, for a system `IsSystem` and a label set `A`, the integrands of `budgetE`, `budgetD`, `budgetB` are integrable,
nonnegative, and the integrals are continuous and nondecreasing in the upper limit. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse MeasureTheory Set Classical Filter Topology

section Basic

variable {N : ℕ}

lemma sci_ite1 {a b : ℝ} (g : ℝ → ℝ) (Q : ℝ → Prop) [DecidablePred Q] (hg : ContinuousOn g (Icc a b))
    (hQ : MeasurableSet (Icc a b ∩ {t | Q t})) : IntegrableOn (fun t => if Q t then g t else 0) (Icc a b) := by
  have hI : IntegrableOn g (Icc a b) := ContinuousOn.integrableOn_Icc hg
  have h1 := hI.indicator hQ
  refine h1.congr_fun ?_ measurableSet_Icc
  intro t ht
  by_cases h : Q t <;> simp [Set.indicator, h, ht]

lemma sci_ite_sum {a b : ℝ} (A : Finset (Fin N)) (Y : ℝ → Fin N → ℝ) (Q : ℝ → Fin N → Prop)
    [∀ t i, Decidable (Q t i)]
    (hY : ∀ i ∈ A, ContinuousOn (fun t => Y t i) (Icc a b))
    (hQ : ∀ i ∈ A, MeasurableSet (Icc a b ∩ {t | Q t i})) :
    IntegrableOn (fun t => ∑ i ∈ A, if Q t i then Y t i else 0) (Icc a b) :=
  integrable_finsetSum _ fun i hi => sci_ite1 (fun t => Y t i) (fun t => Q t i) (hY i hi) (hQ i hi)

lemma sci_ite2 {a b : ℝ} (A : Finset (Fin N)) (Y : ℝ → Fin N → Fin N → ℝ)
    (Q : ℝ → Fin N → Fin N → Prop) [∀ t i j, Decidable (Q t i j)]
    (hY : ∀ i ∈ A, ∀ j ∈ A, ContinuousOn (fun t => Y t i j) (Icc a b))
    (hQ : ∀ i ∈ A, ∀ j ∈ A, MeasurableSet (Icc a b ∩ {t | Q t i j})) :
    IntegrableOn (fun t => ∑ i ∈ A, ∑ j ∈ A, if Q t i j then Y t i j else 0) (Icc a b) :=
  integrable_finsetSum _ fun i hi => sci_ite_sum A (fun t j => Y t i j) (fun t j => Q t i j)
    (fun j hj => hY i hi j hj) (fun j hj => hQ i hi j hj)

/-- The near set is a sum over `A` with an indicator. -/
lemma sci_near_sum (A : Finset (Fin N)) (H a t ρ : ℝ) (c : Phase) (Z : Config N) (F : Fin N → ℝ) :
    ∑ i ∈ near A H a t ρ c Z, F i = ∑ i ∈ A, if i ∈ near A H a t ρ c Z then F i else 0 := by
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (show near A H a t ρ c Z ⊆ A from Finset.filter_subset _ _)]

lemma sci_mem (A : Finset (Fin N)) (H a t ρ : ℝ) (c : Phase) (Z : Config N) (i : Fin N) :
    i ∈ near A H a t ρ c Z ↔ i ∈ A ∧ ‖mark H a t (Z i) - c‖ ≤ ρ := by
  unfold near
  rw [Finset.mem_filter]

/-- Continuity of the components of a physical path on `[t₁,t₂]`. -/
lemma sci_pos {ζ : ℝ → ℝ} {ε : ℝ} {A : Finset (Fin N)} {t₁ t₂ : ℝ} {γ : ℝ → Config N} {f : ℝ → Fin N → Pos}
    (hsys : IsSystem ζ ε A t₁ t₂ γ f) {i : Fin N} (hi : i ∈ A) :
    ContinuousOn (fun t => (γ t i).1) (Icc t₁ t₂) ∧ ContinuousOn (fun t => (γ t i).2) (Icc t₁ t₂) :=
  ⟨fun t ht => (hsys.position i hi t ht).continuousWithinAt,
    fun t ht => (hsys.velocity i hi t ht).continuousWithinAt⟩

lemma sci_gamma {ζ : ℝ → ℝ} {ε : ℝ} {A : Finset (Fin N)} {t₁ t₂ : ℝ} {γ : ℝ → Config N} {f : ℝ → Fin N → Pos}
    (hsys : IsSystem ζ ε A t₁ t₂ γ f) {i : Fin N} (hi : i ∈ A) :
    ContinuousOn (fun t => γ t i) (Icc t₁ t₂) := by
  have h := (sci_pos hsys hi).1.prodMk (sci_pos hsys hi).2
  exact h

/-- Closedness (relative to `[t₁,t₂]`) of the times at which a label is near the centre. -/
lemma sci_meas {ζ : ℝ → ℝ} {ε : ℝ} {A : Finset (Fin N)} {t₁ t₂ : ℝ} {γ : ℝ → Config N} {f : ℝ → Fin N → Pos}
    (hsys : IsSystem ζ ε A t₁ t₂ γ f) {i : Fin N} (hi : i ∈ A) (H a ρ : ℝ) (c : Phase) :
    MeasurableSet (Icc t₁ t₂ ∩ {t | i ∈ near A H a t ρ c (γ t)}) := by
  have hm : ContinuousOn (fun t => mark H a t (γ t i)) (Icc t₁ t₂) := cont_mark a (sci_gamma hsys hi)
  have hn : ContinuousOn (fun t => ‖mark H a t (γ t i) - c‖) (Icc t₁ t₂) :=
    (hm.sub continuousOn_const).norm
  have hset : Icc t₁ t₂ ∩ {t | i ∈ near A H a t ρ c (γ t)} =
      Icc t₁ t₂ ∩ (fun t => ‖mark H a t (γ t i) - c‖) ⁻¹' Iic ρ := by
    ext t
    simp only [mem_inter_iff, mem_setOf_eq, mem_preimage, mem_Iic, sci_mem]
    constructor
    · rintro ⟨ht, -, h⟩; exact ⟨ht, h⟩
    · rintro ⟨ht, h⟩; exact ⟨ht, hi, h⟩
  rw [hset]
  exact (hn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).measurableSet

lemma sci_pairF {ζ : ℝ → ℝ} {ε : ℝ} {A : Finset (Fin N)} {t₁ t₂ : ℝ} {γ : ℝ → Config N} {f : ℝ → Fin N → Pos}
    (hζ : ContinuousOn ζ (Ici 0)) (hε : 0 < ε) (hsys : IsSystem ζ ε A t₁ t₂ γ f) {i k : Fin N} (hi : i ∈ A)
    (hk : k ∈ A) : ContinuousOn (fun t => Sparse.pairF ζ ε (γ t) i k) (Icc t₁ t₂) := by
  by_cases hik : i = k
  · subst hik
    have h0 : (fun t => Sparse.pairF ζ ε (γ t) i i) = fun _ => 0 := by
      funext t
      simp [Sparse.pairF, coreForce]
    rw [h0]
    exact continuousOn_const
  · intro t ht
    have hx : ContinuousWithinAt (fun u => (γ u i).1 - (γ u k).1) (Icc t₁ t₂) t :=
      ((sci_pos hsys hi).1 t ht).sub ((sci_pos hsys hk).1 t ht)
    have hne : (γ t i).1 - (γ t k).1 ≠ 0 := sub_ne_zero.2 (hsys.distinct t ht i hi k hk hik)
    have hc0 := coreForce_contAt hζ hε hne
    have hcf := ContinuousAt.comp_continuousWithinAt (f := fun u => (γ u i).1 - (γ u k).1) hc0 hx
    exact continuousWithinAt_const.mul hcf.norm

/-- The union of two closed-in-`[a,b]` sets, conjoined with a fixed proposition. -/
lemma sci_meas_and_or {a b : ℝ} (p : Prop) {S T : Set ℝ} (hS : MeasurableSet (Icc a b ∩ S))
    (hT : MeasurableSet (Icc a b ∩ T)) : MeasurableSet (Icc a b ∩ {u | p ∧ (u ∈ S ∨ u ∈ T)}) := by
  by_cases hp : p
  · have e : Icc a b ∩ {u | p ∧ (u ∈ S ∨ u ∈ T)} = (Icc a b ∩ S) ∪ (Icc a b ∩ T) := by
      ext u; simp only [mem_inter_iff, mem_ofPred_eq, mem_union, hp, true_and]; tauto
    rw [e]; exact hS.union hT
  · have e : Icc a b ∩ {u | p ∧ (u ∈ S ∨ u ∈ T)} = ∅ := by
      ext u; simp [hp]
    rw [e]; exact MeasurableSet.empty

lemma sci_meas_and {a b : ℝ} (p : Prop) {S T : Set ℝ} (hS : MeasurableSet (Icc a b ∩ S))
    (hT : MeasurableSet (Icc a b ∩ T)) : MeasurableSet (Icc a b ∩ {u | p ∧ (u ∈ S ∧ u ∈ T)}) := by
  by_cases hp : p
  · have e : Icc a b ∩ {u | p ∧ (u ∈ S ∧ u ∈ T)} = (Icc a b ∩ S) ∩ (Icc a b ∩ T) := by
      ext u; simp only [mem_inter_iff, mem_ofPred_eq, hp, true_and]; tauto
    rw [e]; exact hS.inter hT
  · have e : Icc a b ∩ {u | p ∧ (u ∈ S ∧ u ∈ T)} = ∅ := by
      ext u; simp [hp]
    rw [e]; exact MeasurableSet.empty

lemma sci_erase_sum (S A : Finset (Fin N)) (hS : S ⊆ A) (Y : Fin N → Fin N → ℝ) :
    ∑ i ∈ S, ∑ j ∈ S.erase i, Y i j = ∑ i ∈ A, ∑ j ∈ A, if (j ≠ i ∧ (i ∈ S ∧ j ∈ S)) then Y i j else 0 := by
  have h1 : ∑ i ∈ S, (∑ j ∈ S.erase i, Y i j) = ∑ i ∈ A, if i ∈ S then ∑ j ∈ S.erase i, Y i j else 0 := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hS]
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · simp only [hi, if_true]
    have e : S.erase i = A.filter (fun j => j ≠ i ∧ (i ∈ S ∧ j ∈ S)) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_filter]
      constructor
      · rintro ⟨hji, hjS⟩; exact ⟨hS hjS, hji, hi, hjS⟩
      · rintro ⟨-, hji, -, hjS⟩; exact ⟨hji, hjS⟩
    rw [e, Finset.sum_filter]
    simp only [hi, true_and, and_true]
  · simp [hi]

/-- Relative speed of two labels is continuous on `[t₁,t₂]`. -/
lemma sci_rel {ζ : ℝ → ℝ} {ε : ℝ} {A : Finset (Fin N)} {t₁ t₂ : ℝ} {γ : ℝ → Config N} {f : ℝ → Fin N → Pos}
    (hsys : IsSystem ζ ε A t₁ t₂ γ f) (H : ℝ) {i j : Fin N} (hi : i ∈ A) (hj : j ∈ A) :
    ContinuousOn (fun t => relSize H (γ t i) (γ t j)) (Icc t₁ t₂) := by
  unfold relSize
  exact ((sci_pos hsys hi).2.sub (sci_pos hsys hj).2).norm.add
    (((sci_pos hsys hi).1.sub (sci_pos hsys hj).1).norm.div_const H)

/-- The exterior term of `budgetE`. -/
lemma sci_E_int {ζ : ℝ → ℝ} {ε : ℝ} {A : Finset (Fin N)} {t₁ t₂ : ℝ} {γ : ℝ → Config N} {f : ℝ → Fin N → Pos}
    (hsys : IsSystem ζ ε A t₁ t₂ γ f) (H a V ρ : ℝ) (c : Phase) :
    IntegrableOn (fun t => ∑ i ∈ near A H a t ρ c (γ t), ‖f t i‖ / V) (Icc t₁ t₂) := by
  have hf : ∀ i ∈ A, ContinuousOn (fun t => ‖f t i‖ / V) (Icc t₁ t₂) :=
    fun i hi => ((hsys.exterior i hi).norm).div_const V
  have e : (fun t => ∑ i ∈ near A H a t ρ c (γ t), ‖f t i‖ / V) =
      fun t => ∑ i ∈ A, if i ∈ near A H a t ρ c (γ t) then ‖f t i‖ / V else 0 := by
    funext t
    exact sci_near_sum A H a t ρ c (γ t) (fun i => ‖f t i‖ / V)
  rw [e]
  exact sci_ite_sum A (fun t i => ‖f t i‖ / V) (fun t i => i ∈ near A H a t ρ c (γ t)) hf
    (fun i hi => sci_meas hsys hi H a ρ c)

/-- The pair term of `budgetD`. -/
lemma sci_D_int {ζ : ℝ → ℝ} {ε : ℝ} {A : Finset (Fin N)} {t₁ t₂ : ℝ} {γ : ℝ → Config N} {f : ℝ → Fin N → Pos}
    (hζ : ContinuousOn ζ (Ici 0)) (hε : 0 < ε) (hsys : IsSystem ζ ε A t₁ t₂ γ f) (H a V ρ : ℝ) (c : Phase) :
    IntegrableOn (fun t => ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧
        (i ∈ near A H a t ρ c (γ t) ∨ j ∈ near A H a t ρ c (γ t))),
      Sparse.pairF ζ ε (γ t) i j * min (relSize H (γ t i) (γ t j)) V / V ^ 2) (Icc t₁ t₂) := by
  simp only [Finset.sum_filter]
  refine sci_ite2 A (fun t i j => Sparse.pairF ζ ε (γ t) i j * min (relSize H (γ t i) (γ t j)) V / V ^ 2)
    (fun t i j => i < j ∧ (i ∈ near A H a t ρ c (γ t) ∨ j ∈ near A H a t ρ c (γ t))) ?_ ?_
  · intro i hi j hj
    exact ((sci_pairF hζ hε hsys hi hj).mul
      ((continuous_id.min continuous_const).comp_continuousOn (sci_rel hsys H hi hj))).div_const _
  · intro i hi j hj
    exact sci_meas_and_or (i < j) (sci_meas hsys hi H a ρ c) (sci_meas hsys hj H a ρ c)

/-- The mixed term of `budgetB`. -/
lemma sci_B_int {ζ : ℝ → ℝ} {ε : ℝ} {A : Finset (Fin N)} {t₁ t₂ : ℝ} {γ : ℝ → Config N} {f : ℝ → Fin N → Pos}
    (hζ : ContinuousOn ζ (Ici 0)) (hε : 0 < ε) (hsys : IsSystem ζ ε A t₁ t₂ γ f) (H a V ρ : ℝ) (c : Phase) :
    IntegrableOn (fun t => ∑ i ∈ near A H a t ρ c (γ t), ∑ j ∈ (near A H a t ρ c (γ t)).erase i,
      mu (‖(γ t i).1 - (γ t j).1‖ / ε) * (‖f t i‖ + ∑ l ∈ A.erase i, Sparse.pairF ζ ε (γ t) i l)) (Icc t₁ t₂) := by
  have e : (fun t => ∑ i ∈ near A H a t ρ c (γ t), ∑ j ∈ (near A H a t ρ c (γ t)).erase i,
      mu (‖(γ t i).1 - (γ t j).1‖ / ε) * (‖f t i‖ + ∑ l ∈ A.erase i, Sparse.pairF ζ ε (γ t) i l)) =
      fun t => ∑ i ∈ A, ∑ j ∈ A, if (j ≠ i ∧ (i ∈ near A H a t ρ c (γ t) ∧ j ∈ near A H a t ρ c (γ t))) then
        mu (‖(γ t i).1 - (γ t j).1‖ / ε) * (‖f t i‖ + ∑ l ∈ A.erase i, Sparse.pairF ζ ε (γ t) i l) else 0 := by
    funext t
    exact sci_erase_sum _ A (Finset.filter_subset _ _) _
  rw [e]
  refine sci_ite2 A (fun t i j => mu (‖(γ t i).1 - (γ t j).1‖ / ε) *
      (‖f t i‖ + ∑ l ∈ A.erase i, Sparse.pairF ζ ε (γ t) i l))
    (fun t i j => j ≠ i ∧ (i ∈ near A H a t ρ c (γ t) ∧ j ∈ near A H a t ρ c (γ t))) ?_ ?_
  · intro i hi j hj
    have hmu : ContinuousOn (fun t => mu (‖(γ t i).1 - (γ t j).1‖ / ε)) (Icc t₁ t₂) := by
      unfold mu
      refine ContinuousOn.inv₀ (continuousOn_const.add
        (((sci_pos hsys hi).1.sub (sci_pos hsys hj).1).norm.div_const ε)) ?_
      intro t ht
      have : 0 ≤ ‖(γ t i).1 - (γ t j).1‖ / ε := div_nonneg (norm_nonneg _) hε.le
      linarith
    have hsum : ContinuousOn (fun t => ‖f t i‖ + ∑ l ∈ A.erase i, Sparse.pairF ζ ε (γ t) i l) (Icc t₁ t₂) :=
      ((hsys.exterior i hi).norm).add (continuousOn_finsetSum _ fun l hl =>
        sci_pairF hζ hε hsys hi (Finset.mem_of_mem_erase hl))
    exact hmu.mul hsum
  · intro i hi j hj
    exact sci_meas_and (j ≠ i) (sci_meas hsys hi H a ρ c) (sci_meas hsys hj H a ρ c)

/-! ### Nonnegativity and the primitives in the upper limit -/

lemma sci_prim_cont {g : ℝ → ℝ} {t₁ t₂ : ℝ} (hg : IntegrableOn g (Icc t₁ t₂)) (h12 : t₁ ≤ t₂) :
    ContinuousOn (fun t => ∫ s in t₁..t, g s) (Icc t₁ t₂) := by
  have hu : uIcc t₁ t₂ = Icc t₁ t₂ := uIcc_of_le h12
  have h := intervalIntegral.continuousOn_primitive_interval (a := t₁) (b := t₂) (f := g)
    (by rw [hu]; exact hg)
  rw [hu] at h
  exact h

lemma sci_ii {g : ℝ → ℝ} {t₁ t₂ : ℝ} (hg : IntegrableOn g (Icc t₁ t₂)) {t t' : ℝ} (ht : t ∈ Icc t₁ t₂)
    (ht' : t' ∈ Icc t₁ t₂) (h : t ≤ t') : IntervalIntegrable g volume t t' := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le h]
  exact hg.mono_set (Icc_subset_Icc ht.1 ht'.2)

lemma sci_prim_add {g : ℝ → ℝ} {t₁ t₂ : ℝ} (hg : IntegrableOn g (Icc t₁ t₂)) {t t' : ℝ} (ht : t ∈ Icc t₁ t₂)
    (ht' : t' ∈ Icc t₁ t₂) (h : t ≤ t') :
    ∫ s in t₁..t', g s = (∫ s in t₁..t, g s) + ∫ s in t..t', g s := by
  have hl : t₁ ∈ Icc t₁ t₂ := ⟨le_rfl, ht.1.trans ht.2⟩
  have h1 := sci_ii hg hl ht ht.1
  have h2 := sci_ii hg ht ht' h
  exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm

lemma sci_prim_nonneg {g : ℝ → ℝ} {t t' : ℝ} (h : t ≤ t') (hg : ∀ s, 0 ≤ g s) :
    0 ≤ ∫ s in t..t', g s :=
  intervalIntegral.integral_nonneg h fun s _ => hg s

lemma sci_pair_nn {ζ : ℝ → ℝ} {ε : ℝ} {γ : ℝ → Config N} (i j : Fin N) (s : ℝ) :
    0 ≤ Sparse.pairF ζ ε (γ s) i j := by
  unfold Sparse.pairF charge
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (norm_nonneg _)

lemma sci_gE_nn {ζ : ℝ → ℝ} {ε : ℝ} {A : Finset (Fin N)} {γ : ℝ → Config N} {f : ℝ → Fin N → Pos}
    (H a V ρ : ℝ) (c : Phase) (hV : 0 ≤ V) (s : ℝ) :
    0 ≤ ∑ i ∈ near A H a s ρ c (γ s), ‖f s i‖ / V :=
  Finset.sum_nonneg fun i _ => div_nonneg (norm_nonneg _) hV

lemma sci_gD_nn {ζ : ℝ → ℝ} {ε : ℝ} {A : Finset (Fin N)} {γ : ℝ → Config N} (H V : ℝ) (hH : 0 ≤ H) (hV : 0 ≤ V)
    (s : ℝ) (a ρ : ℝ) (c : Phase) (f : ℝ → Fin N → Pos) :
    0 ≤ ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧
        (i ∈ near A H a s ρ c (γ s) ∨ j ∈ near A H a s ρ c (γ s))),
      Sparse.pairF ζ ε (γ s) i j * min (relSize H (γ s i) (γ s j)) V / V ^ 2 := by
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  refine div_nonneg (mul_nonneg (sci_pair_nn (ζ := ζ) (ε := ε) (γ := γ) i j s) (le_min ?_ hV)) (sq_nonneg V)
  · unfold relSize
    exact add_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) hH)

lemma sci_gB_nn {ζ : ℝ → ℝ} {ε : ℝ} {A : Finset (Fin N)} {γ : ℝ → Config N} {f : ℝ → Fin N → Pos}
    (H a ρ : ℝ) (c : Phase) (hε : 0 < ε) (s : ℝ) :
    0 ≤ ∑ i ∈ near A H a s ρ c (γ s), ∑ j ∈ (near A H a s ρ c (γ s)).erase i,
      mu (‖(γ s i).1 - (γ s j).1‖ / ε) * (‖f s i‖ + ∑ l ∈ A.erase i, Sparse.pairF ζ ε (γ s) i l) := by
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  refine mul_nonneg ?_ (add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun l _ => sci_pair_nn (ζ := ζ) (ε := ε) (γ := γ) i l s))
  unfold mu
  have : 0 ≤ ‖(γ s i).1 - (γ s j).1‖ / ε := div_nonneg (norm_nonneg _) hε.le
  exact inv_nonneg.2 (by linarith)

/-- The three budget primitives and the function `G` of the splitting. -/
noncomputable def sciG (ζ : ℝ → ℝ) (ε : ℝ) (A : Finset (Fin N)) (H a V : ℝ) (c : Phase) (γ : ℝ → Config N)
    (f : ℝ → Fin N → Pos) (t₁ : ℝ) (t : ℝ) : ℝ :=
  budgetE A H a V c γ f t₁ t + budgetD ζ ε A H a V c γ t₁ t + budgetB ζ ε A H a V c γ f t₁ t

lemma sci_budgets_nn {ζ : ℝ → ℝ} {ε : ℝ} {A : Finset (Fin N)} {γ : ℝ → Config N} {f : ℝ → Fin N → Pos}
    (hε : 0 < ε) (H a V : ℝ) (c : Phase) (hH : 0 < H) (hV : 0 ≤ V) {τ τ' : ℝ} (h : τ ≤ τ') :
    0 ≤ budgetE A H a V c γ f τ τ' ∧ 0 ≤ budgetD ζ ε A H a V c γ τ τ' ∧ 0 ≤ budgetB ζ ε A H a V c γ f τ τ' := by
  refine ⟨?_, ?_, ?_⟩
  · unfold budgetE
    exact intervalIntegral.integral_nonneg h fun s _ => sci_gE_nn (ζ := ζ) (ε := ε) H a V (bigRadius N V) c hV s
  · unfold budgetD
    exact intervalIntegral.integral_nonneg h fun s _ => sci_gD_nn (ζ := ζ) (ε := ε) H V hH.le hV s a
      (bigRadius N V) c f
  · unfold budgetB
    refine mul_nonneg (div_nonneg (div_nonneg ?_ hε.le) (pow_nonneg hV 3)) ?_
    · unfold charge; exact inv_nonneg.2 (Nat.cast_nonneg _)
    · exact intervalIntegral.integral_nonneg h fun s _ => sci_gB_nn (ζ := ζ) (ε := ε) (f := f) H a
        (bigRadius N V) c hε s

/-- Continuity, monotonicity and additivity of `G(t) = E + D + B` on `[t₁,t₂]`. -/
lemma sci_G_props {ζ : ℝ → ℝ} {ε : ℝ} {A : Finset (Fin N)} {t₁ t₂ : ℝ} {γ : ℝ → Config N} {f : ℝ → Fin N → Pos}
    (hζ : ContinuousOn ζ (Ici 0)) (hε : 0 < ε) (hsys : IsSystem ζ ε A t₁ t₂ γ f) (H a V : ℝ) (c : Phase)
    (hH : 0 < H) (hV : 0 ≤ V) (h12 : t₁ ≤ t₂) :
    ContinuousOn (sciG ζ ε A H a V c γ f t₁) (Icc t₁ t₂) ∧ MonotoneOn (sciG ζ ε A H a V c γ f t₁) (Icc t₁ t₂) ∧
      sciG ζ ε A H a V c γ f t₁ t₁ = 0 ∧
      ∀ τ ∈ Icc t₁ t₂, ∀ τ' ∈ Icc t₁ t₂, τ ≤ τ' →
        sciG ζ ε A H a V c γ f t₁ τ' - sciG ζ ε A H a V c γ f t₁ τ =
          budgetE A H a V c γ f τ τ' + budgetD ζ ε A H a V c γ τ τ' + budgetB ζ ε A H a V c γ f τ τ' := by
  have hI_E := sci_E_int hsys H a V (bigRadius N V) c
  have hI_D := sci_D_int (ζ := ζ) (ε := ε) hζ hε hsys H a V (bigRadius N V) c
  have hI_B := sci_B_int (ζ := ζ) (ε := ε) hζ hε hsys H a V (bigRadius N V) c
  have cE := sci_prim_cont hI_E h12
  have cD := sci_prim_cont hI_D h12
  have cB := sci_prim_cont hI_B h12
  have incr : ∀ τ ∈ Icc t₁ t₂, ∀ τ' ∈ Icc t₁ t₂, τ ≤ τ' →
      sciG ζ ε A H a V c γ f t₁ τ' - sciG ζ ε A H a V c γ f t₁ τ =
        budgetE A H a V c γ f τ τ' + budgetD ζ ε A H a V c γ τ τ' + budgetB ζ ε A H a V c γ f τ τ' := by
    intro τ hτ τ' hτ' hle
    unfold sciG budgetE budgetD budgetB
    rw [sci_prim_add hI_E hτ hτ' hle, sci_prim_add hI_D hτ hτ' hle, sci_prim_add hI_B hτ hτ' hle]
    ring
  refine ⟨?_, ?_, ?_, incr⟩
  · unfold sciG budgetE budgetD budgetB
    exact (cE.add cD).add (continuousOn_const.mul cB)
  · intro τ hτ τ' hτ' hle
    have h1 := incr τ hτ τ' hτ' hle
    have h2 := sci_budgets_nn (ζ := ζ) (ε := ε) (A := A) (γ := γ) (f := f) hε H a V c hH hV hle
    show sciG ζ ε A H a V c γ f t₁ τ ≤ sciG ζ ε A H a V c γ f t₁ τ'
    linarith [h2.1, h2.2.1, h2.2.2]
  · unfold sciG budgetE budgetD budgetB
    simp

end Basic

end ChaosF.Proofs
