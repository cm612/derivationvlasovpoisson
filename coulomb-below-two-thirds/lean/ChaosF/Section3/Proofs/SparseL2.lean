module

public import ChaosF.Section3.Proofs.SparseL1

/-! # Part F, Section 3: the chain for `sk_L`, integrability of the triple sum and the pointwise algebra -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- Membership of a label in the near set, with a prop in front, is measurable in time. -/
lemma sk_meas_mem {ζ : ℝ → ℝ} {ε : ℝ} {A : Finset (Fin N)} {t₁ t₂ : ℝ} {γ : ℝ → Config N} {f : ℝ → Fin N → Pos}
    (hsys : IsSystem ζ ε A t₁ t₂ γ f) {i : Fin N} (hi : i ∈ A) (H ρ : ℝ) (c : Phase) (p : Prop) :
    MeasurableSet (Icc t₁ t₂ ∩ {t | p ∧ i ∈ near A H 0 t ρ c (γ t)}) := by
  by_cases hp : p
  · simp only [hp, true_and]
    exact sci_meas hsys hi H 0 ρ c
  · simp [hp]

/-- The indicator of an integrable function along a measurable condition is integrable. -/
lemma sk_ite_int {a b : ℝ} (g : ℝ → ℝ) (Q : ℝ → Prop) [DecidablePred Q] (hI : IntegrableOn g (Icc a b))
    (hQ : MeasurableSet (Icc a b ∩ {t | Q t})) : IntegrableOn (fun t => if Q t then g t else 0) (Icc a b) := by
  have h1 := hI.indicator hQ
  refine h1.congr_fun ?_ measurableSet_Icc
  intro t ht
  by_cases h : Q t <;> simp [Set.indicator, h, ht]

/-- The triple sum of the third conclusion of `st_line1` (over the near set of a cell) is integrable on `[t₁, t₂]`. -/
lemma sk_tri_int {ζ : ℝ → ℝ} {ε : ℝ} {A : Finset (Fin N)} {t₁ t₂ : ℝ} {γ : ℝ → Config N} {f : ℝ → Fin N → Pos}
    (hζ : ContinuousOn ζ (Ici 0)) (hε : 0 < ε) (hsys : IsSystem ζ ε A t₁ t₂ γ f) (H ρ : ℝ) (c : Phase) :
    IntegrableOn (fun t => ∑ i ∈ near A H 0 t ρ c (γ t), ∑ j ∈ (near A H 0 t ρ c (γ t)).erase i,
      ∑ l ∈ (near A H 0 t ρ c (γ t)).erase i,
        mu (‖(γ t i).1 - (γ t j).1‖ / ε) * Sparse.pairF ζ ε (γ t) i l) (Icc t₁ t₂) := by
  have e : ∀ t, (∑ i ∈ near A H 0 t ρ c (γ t), ∑ j ∈ (near A H 0 t ρ c (γ t)).erase i,
      ∑ l ∈ (near A H 0 t ρ c (γ t)).erase i, mu (‖(γ t i).1 - (γ t j).1‖ / ε) * Sparse.pairF ζ ε (γ t) i l) =
      ∑ i ∈ A, ∑ j ∈ A, if (j ≠ i ∧ (i ∈ near A H 0 t ρ c (γ t) ∧ j ∈ near A H 0 t ρ c (γ t))) then
        mu (‖(γ t i).1 - (γ t j).1‖ / ε) *
          ∑ l ∈ A, (if (l ≠ i ∧ l ∈ near A H 0 t ρ c (γ t)) then Sparse.pairF ζ ε (γ t) i l else 0)
      else 0 := by
    intro t
    simp only [← Finset.mul_sum]
    refine (sci_erase_sum (near A H 0 t ρ c (γ t)) A (Finset.filter_subset _ _)
      (fun i j => mu (‖(γ t i).1 - (γ t j).1‖ / ε) *
        ∑ l ∈ (near A H 0 t ρ c (γ t)).erase i, Sparse.pairF ζ ε (γ t) i l)).trans ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : (j ≠ i ∧ (i ∈ near A H 0 t ρ c (γ t) ∧ j ∈ near A H 0 t ρ c (γ t)))
    · rw [if_pos h, if_pos h, sk_erase_eq (near A H 0 t ρ c (γ t)) A (Finset.filter_subset _ _) i]
    · rw [if_neg h, if_neg h]
  -- the inner sums over `l` are integrable
  have hI : ∀ i ∈ A, IntegrableOn (fun t => ∑ l ∈ A, (if (l ≠ i ∧ l ∈ near A H 0 t ρ c (γ t)) then
      Sparse.pairF ζ ε (γ t) i l else 0)) (Icc t₁ t₂) := by
    intro i hi
    refine integrable_finsetSum _ fun l hl => ?_
    by_cases hli : l = i
    · subst hli
      simp
    · have hp : ContinuousOn (fun t => Sparse.pairF ζ ε (γ t) i l) (Icc t₁ t₂) :=
        sci_pairF hζ hε hsys hi hl
      exact sk_ite_int (fun t => Sparse.pairF ζ ε (γ t) i l) (fun t => l ≠ i ∧ l ∈ near A H 0 t ρ c (γ t))
        hp.integrableOn_Icc (sk_meas_mem hsys hl H ρ c (l ≠ i))
  have hmu : ∀ i ∈ A, ∀ j ∈ A, ContinuousOn (fun t => mu (‖(γ t i).1 - (γ t j).1‖ / ε)) (Icc t₁ t₂) := by
    intro i hi j hj
    unfold mu
    refine ContinuousOn.inv₀ (continuousOn_const.add
      (((sci_pos hsys hi).1.sub (sci_pos hsys hj).1).norm.div_const ε)) ?_
    intro t ht
    have : 0 ≤ ‖(γ t i).1 - (γ t j).1‖ / ε := div_nonneg (norm_nonneg _) hε.le
    exact ne_of_gt (by linarith)
  have hJ : ∀ i ∈ A, ∀ j ∈ A, IntegrableOn (fun t => mu (‖(γ t i).1 - (γ t j).1‖ / ε) *
      ∑ l ∈ A, (if (l ≠ i ∧ l ∈ near A H 0 t ρ c (γ t)) then Sparse.pairF ζ ε (γ t) i l else 0)) (Icc t₁ t₂) :=
    fun i hi j hj => (hI i hi).continuousOn_mul (hmu i hi j hj) isCompact_Icc
  have hK : IntegrableOn (fun t => ∑ i ∈ A, ∑ j ∈ A, if (j ≠ i ∧ (i ∈ near A H 0 t ρ c (γ t) ∧
      j ∈ near A H 0 t ρ c (γ t))) then mu (‖(γ t i).1 - (γ t j).1‖ / ε) *
        ∑ l ∈ A, (if (l ≠ i ∧ l ∈ near A H 0 t ρ c (γ t)) then Sparse.pairF ζ ε (γ t) i l else 0)
      else 0) (Icc t₁ t₂) := by
    refine integrable_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj => ?_
    have hm : MeasurableSet (Icc t₁ t₂ ∩ {t | j ≠ i ∧ (i ∈ near A H 0 t ρ c (γ t) ∧
        j ∈ near A H 0 t ρ c (γ t))}) := by
      have e2 : (Icc t₁ t₂ ∩ {t | j ≠ i ∧ (i ∈ near A H 0 t ρ c (γ t) ∧ j ∈ near A H 0 t ρ c (γ t))}) =
          (Icc t₁ t₂ ∩ {t | j ≠ i ∧ i ∈ near A H 0 t ρ c (γ t)}) ∩
            (Icc t₁ t₂ ∩ {t | j ≠ i ∧ j ∈ near A H 0 t ρ c (γ t)}) := by
        ext t
        simp only [mem_inter_iff, mem_setOf_eq]
        tauto
      rw [e2]
      exact (sk_meas_mem hsys hi H ρ c (j ≠ i)).inter (sk_meas_mem hsys hj H ρ c (j ≠ i))
    exact sk_ite_int _ (fun t => j ≠ i ∧ (i ∈ near A H 0 t ρ c (γ t) ∧ j ∈ near A H 0 t ρ c (γ t)))
      (hJ i hi j hj) hm
  refine hK.congr_fun (fun t _ => (e t).symm) measurableSet_Icc

/-- **Algebra of one cell's `B`-integrand.** Splitting the `l`-sum at `u_il = V`: the part `u_il > V` is controlled by the
pair sum of `F min(u,V)/V²` (twice, by symmetry), the part `u_il ≤ V` is kept. -/
lemma sk_alg (S A : Finset (Fin N)) (hS : S ⊆ A) (M F u : Fin N → Fin N → ℝ) (a : Fin N → ℝ)
    (V K : ℝ) (hV : 0 < V) (hK : (S.card : ℝ) ≤ K)
    (hM0 : ∀ i j, 0 ≤ M i j) (hM1 : ∀ i j, M i j ≤ 1) (hF : ∀ i j, 0 ≤ F i j) (hu0 : ∀ i j, 0 ≤ u i j)
    (hFs : ∀ i j, F i j = F j i) (hus : ∀ i j, u i j = u j i) (ha : ∀ i, 0 ≤ a i) :
    ∑ i ∈ S, ∑ j ∈ S.erase i, M i j * (a i + ∑ l ∈ A.erase i, F i l) ≤
      K * ∑ i ∈ S, a i + K * V * (2 * ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ (i ∈ S ∨ j ∈ S)),
        F i j * min (u i j) V / V ^ 2) +
      ∑ i ∈ S, ∑ j ∈ S.erase i, M i j * ∑ l ∈ (A.erase i).filter (fun l => u i l ≤ V), F i l := by
  have hK0 : 0 ≤ K := le_trans (Nat.cast_nonneg _) hK
  have hG0 : ∀ i j, 0 ≤ F i j * min (u i j) V / V ^ 2 := fun i j =>
    div_nonneg (mul_nonneg (hF i j) (le_min (hu0 i j) hV.le)) (sq_nonneg V)
  have hGs : ∀ i j, F i j * min (u i j) V / V ^ 2 = F j i * min (u j i) V / V ^ 2 := by
    intro i j
    rw [hFs i j, hus i j]
  have hsplit : ∀ i, ∑ l ∈ A.erase i, F i l =
      ∑ l ∈ (A.erase i).filter (fun l => V < u i l), F i l +
      ∑ l ∈ (A.erase i).filter (fun l => u i l ≤ V), F i l := by
    intro i
    rw [← Finset.sum_filter_add_sum_filter_not (A.erase i) (fun l => V < u i l) (F i)]
    simp only [not_lt]
  have hexp : ∀ i j, M i j * (a i + ∑ l ∈ A.erase i, F i l) =
      M i j * a i + M i j * ∑ l ∈ (A.erase i).filter (fun l => V < u i l), F i l +
      M i j * ∑ l ∈ (A.erase i).filter (fun l => u i l ≤ V), F i l := by
    intro i j
    rw [hsplit i]
    ring
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hexp i j]
  simp only [Finset.sum_add_distrib]
  -- the `a`-part
  have hA_ : ∑ i ∈ S, ∑ j ∈ S.erase i, M i j * a i ≤ K * ∑ i ∈ S, a i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc ∑ j ∈ S.erase i, M i j * a i ≤ ∑ j ∈ S.erase i, a i :=
          Finset.sum_le_sum fun j _ => mul_le_of_le_one_left (ha i) (hM1 i j)
      _ = ((S.erase i).card : ℝ) * a i := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ K * a i := mul_le_mul_of_nonneg_right ((Nat.cast_le.2 Finset.card_erase_le).trans hK) (ha i)
  -- the part `u > V`: there `F = V · (F min(u,V)/V²)`
  have hLi : ∀ i, ∑ l ∈ (A.erase i).filter (fun l => V < u i l), F i l ≤
      V * ∑ l ∈ A.erase i, F i l * min (u i l) V / V ^ 2 := by
    intro i
    rw [Finset.mul_sum]
    calc ∑ l ∈ (A.erase i).filter (fun l => V < u i l), F i l
        = ∑ l ∈ (A.erase i).filter (fun l => V < u i l), V * (F i l * min (u i l) V / V ^ 2) := by
          refine Finset.sum_congr rfl fun l hl => ?_
          have hl' : V < u i l := (Finset.mem_filter.1 hl).2
          rw [min_eq_right hl'.le]
          field_simp
      _ ≤ ∑ l ∈ A.erase i, V * (F i l * min (u i l) V / V ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun l _ _ => mul_nonneg hV.le (hG0 i l)
  have hL_ : ∑ i ∈ S, ∑ j ∈ S.erase i, M i j * ∑ l ∈ (A.erase i).filter (fun l => V < u i l), F i l ≤
      K * V * (2 * ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ (i ∈ S ∨ j ∈ S)),
        F i j * min (u i j) V / V ^ 2) := by
    have step1 : ∀ i, ∑ j ∈ S.erase i, M i j * ∑ l ∈ (A.erase i).filter (fun l => V < u i l), F i l ≤
        K * (V * ∑ l ∈ A.erase i, F i l * min (u i l) V / V ^ 2) := by
      intro i
      have hLs : 0 ≤ ∑ l ∈ (A.erase i).filter (fun l => V < u i l), F i l :=
        Finset.sum_nonneg fun l _ => hF i l
      have hQ : 0 ≤ ∑ l ∈ A.erase i, F i l * min (u i l) V / V ^ 2 :=
        Finset.sum_nonneg fun l _ => hG0 i l
      calc ∑ j ∈ S.erase i, M i j * ∑ l ∈ (A.erase i).filter (fun l => V < u i l), F i l
          ≤ ∑ j ∈ S.erase i, V * ∑ l ∈ A.erase i, F i l * min (u i l) V / V ^ 2 :=
            Finset.sum_le_sum fun j _ => (mul_le_of_le_one_left hLs (hM1 i j)).trans (hLi i)
        _ = ((S.erase i).card : ℝ) * (V * ∑ l ∈ A.erase i, F i l * min (u i l) V / V ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ K * (V * ∑ l ∈ A.erase i, F i l * min (u i l) V / V ^ 2) :=
            mul_le_mul_of_nonneg_right ((Nat.cast_le.2 Finset.card_erase_le).trans hK)
              (mul_nonneg hV.le hQ)
    have hsym := sk_sym_sum S A hS (fun i j => F i j * min (u i j) V / V ^ 2) hGs hG0
    calc ∑ i ∈ S, ∑ j ∈ S.erase i, M i j * ∑ l ∈ (A.erase i).filter (fun l => V < u i l), F i l
        ≤ ∑ i ∈ S, K * (V * ∑ l ∈ A.erase i, F i l * min (u i l) V / V ^ 2) :=
          Finset.sum_le_sum fun i _ => step1 i
      _ = K * V * ∑ i ∈ S, ∑ l ∈ A.erase i, F i l * min (u i l) V / V ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ ≤ K * V * (2 * ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ (i ∈ S ∨ j ∈ S)),
            F i j * min (u i j) V / V ^ 2) :=
          mul_le_mul_of_nonneg_left hsym (mul_nonneg hK0 hV.le)
  exact add_le_add (add_le_add hA_ hL_) le_rfl

end ChaosF.Proofs
