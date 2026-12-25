module

public import ChaosF.Section3.Proofs.SparseLevel
public import ChaosF.Section3.Proofs.SparseSum
public import ChaosF.Section3.Proofs.SparseDlow4
public import ChaosF.Section3.Proofs.SparseNum
public import ChaosF.Section2.Proofs.VirialSoftened
public import ChaosF.Section3.Proofs.SparsePolyAux

/-! # Part F, Section 3: crude polynomial bound of `calZ` (hypothesis `hpoly` of `si_assemble`)

`calZ R = sparseSum R + calL R`. Every quantity is bounded by a polynomial in `N`: the sparse
sum by the pointwise bound `F_ij min(u,K)/K² ≤ F_ij/W_r` and `|F_ij| ≤ q·8/ε²`; the budgets by
`mu ≤ 1` and the exterior integral; the number of sizes and of centres by `ss_card`, `sb_count`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

lemma sp9_pairF_le (ζ : ℝ → ℝ) (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (Z : Config N) (i j : Fin N) :
    pairF ζ ε Z i j ≤ charge N * (8 / ε ^ 2) := by
  unfold pairF
  refine mul_le_mul_of_nonneg_left ((coreForce_le_softened_proof ζ hζ hε _).trans ?_) (st_charge_nonneg N)
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_left₀ hε.le (le_add_of_nonneg_right (norm_nonneg _)) 2)

lemma sp9_term (p m K Q Wr : ℝ) (hp0 : 0 ≤ p) (hp : p ≤ Q) (hm0 : 0 ≤ m) (hmK : m ≤ K)
    (hW : 0 < Wr) (hWK : Wr ≤ K) : 0 ≤ p * m / K ^ 2 ∧ p * m / K ^ 2 ≤ Q / Wr := by
  have hK : 0 < K := lt_of_lt_of_le hW hWK
  have hQ : 0 ≤ Q := hp0.trans hp
  refine ⟨div_nonneg (mul_nonneg hp0 hm0) (sq_nonneg _), ?_⟩
  calc p * m / K ^ 2 ≤ Q * K / K ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        exact mul_le_mul hp hmK hm0 hQ
    _ = Q / K := by field_simp
    _ ≤ Q / Wr := div_le_div_of_nonneg_left hQ hW hWK

/-- The sparse sum is bounded by `tf N² q·8/(ε² W_r)` for every radius (`min(u,K) ≤ K`, `K ≥ W_r`). -/
lemma sp9_sum_le (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ)
    (γ : ℝ → Config N) (tf R : ℝ) (hWr : 0 < P.Wr) (hH : 0 < P.H) (hR : 0 < P.R1 N) (hε : 0 < P.ε)
    (h0 : 0 ≤ tf) :
    sparseSum ζ P A entry γ tf R ≤ tf * ((N : ℝ) ^ 2 * (charge N * (8 / P.ε ^ 2) / P.Wr)) := by
  have hQ : 0 ≤ charge N * (8 / P.ε ^ 2) := mul_nonneg (st_charge_nonneg N) (by positivity)
  have hcardA : ∀ B : Finset (Fin N), (B.card : ℝ) ≤ N := fun B => by
    exact_mod_cast (Finset.card_le_univ B).trans (by simp)
  have hpt : ∀ t ∈ Set.uIoc (0:ℝ) tf, ‖∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ pairLevel P A entry γ t i j ≤ R),
      pairF ζ P.ε (γ t) i j * min (relSize P.H (γ t i) (γ t j)) (pairLevel P A entry γ t i j) /
        pairLevel P A entry γ t i j ^ 2‖ ≤ (N : ℝ) ^ 2 * (charge N * (8 / P.ε ^ 2) / P.Wr) := by
    intro t ht
    rw [uIoc_of_le h0] at ht
    have hK : ∀ i j, P.Wr ≤ pairLevel P A entry γ t i j := fun i j =>
      le_min (sl_ge P A entry γ t _ hWr hH hR) (sl_ge P A entry γ t _ hWr hH hR)
    have hT : ∀ i j, 0 ≤ pairF ζ P.ε (γ t) i j * min (relSize P.H (γ t i) (γ t j))
        (pairLevel P A entry γ t i j) / pairLevel P A entry γ t i j ^ 2 ∧
        pairF ζ P.ε (γ t) i j * min (relSize P.H (γ t i) (γ t j))
        (pairLevel P A entry γ t i j) / pairLevel P A entry γ t i j ^ 2 ≤
          charge N * (8 / P.ε ^ 2) / P.Wr := by
      intro i j
      have hr : 0 ≤ relSize P.H (γ t i) (γ t j) := by unfold relSize; positivity
      have hK0 : 0 ≤ pairLevel P A entry γ t i j := le_trans hWr.le (hK i j)
      have hp0 : 0 ≤ pairF ζ P.ε (γ t) i j := by
        unfold pairF; exact mul_nonneg (st_charge_nonneg N) (norm_nonneg _)
      exact sp9_term _ _ _ _ _ hp0 (sp9_pairF_le ζ hζ hε (γ t) i j) (le_min hr hK0)
        (min_le_right _ _) hWr (hK i j)
    have hin : ∀ i ∈ A, 0 ≤ ∑ j ∈ A.filter (fun j => i < j ∧ pairLevel P A entry γ t i j ≤ R),
        pairF ζ P.ε (γ t) i j * min (relSize P.H (γ t i) (γ t j)) (pairLevel P A entry γ t i j) /
          pairLevel P A entry γ t i j ^ 2 ∧
        ∑ j ∈ A.filter (fun j => i < j ∧ pairLevel P A entry γ t i j ≤ R),
        pairF ζ P.ε (γ t) i j * min (relSize P.H (γ t i) (γ t j)) (pairLevel P A entry γ t i j) /
          pairLevel P A entry γ t i j ^ 2 ≤ (N : ℝ) * (charge N * (8 / P.ε ^ 2) / P.Wr) := by
      intro i _
      constructor
      · exact Finset.sum_nonneg fun j _ => (hT i j).1
      · calc _ ≤ ∑ j ∈ A, (charge N * (8 / P.ε ^ 2) / P.Wr) :=
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun j _ _ => (hT i j).1)).trans (Finset.sum_le_sum fun j _ => (hT i j).2)
          _ = (A.card : ℝ) * (charge N * (8 / P.ε ^ 2) / P.Wr) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (N : ℝ) * (charge N * (8 / P.ε ^ 2) / P.Wr) :=
              mul_le_mul_of_nonneg_right (hcardA A) (div_nonneg hQ hWr.le)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i hi => (hin i hi).1)]
    calc _ ≤ ∑ i ∈ A, (N : ℝ) * (charge N * (8 / P.ε ^ 2) / P.Wr) :=
          (Finset.sum_le_sum_of_subset_of_nonneg (le_refl A) (fun i _ _ => (hin i ‹_›).1)).trans
            (Finset.sum_le_sum fun i hi => (hin i hi).2)
      _ = (A.card : ℝ) * ((N : ℝ) * (charge N * (8 / P.ε ^ 2) / P.Wr)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * ((N : ℝ) * (charge N * (8 / P.ε ^ 2) / P.Wr)) :=
          mul_le_mul_of_nonneg_right (hcardA A) (mul_nonneg (Nat.cast_nonneg N) (div_nonneg hQ hWr.le))
      _ = (N : ℝ) ^ 2 * (charge N * (8 / P.ε ^ 2) / P.Wr) := by ring
  have hB : 0 ≤ (N : ℝ) ^ 2 * (charge N * (8 / P.ε ^ 2) / P.Wr) :=
    mul_nonneg (by positivity) (div_nonneg hQ hWr.le)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [sub_zero, abs_of_nonneg h0] at hint
  have hfin := (Real.le_norm_self _).trans hint
  unfold sparseSum
  linarith

lemma sp9_mu_le (r : ℝ) (hr : 0 ≤ r) : mu r ≤ 1 := by
  unfold mu
  exact inv_le_one_of_one_le₀ (by linarith)

/-- One local budget `B_c` on `[0,T]`, `T ≤ tf`, bounded by the exterior integral `E`. -/
lemma sp9_budgetB_le (ζ : ℝ → ℝ) (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (A : Finset (Fin N)) (H V : ℝ)
    (hV : 0 < V) (c : Phase) (γ : ℝ → Config N) (f : ℝ → Fin N → Pos) (tf T : ℝ) (h0 : 0 ≤ tf) (hT0 : 0 ≤ T)
    (hT : T ≤ tf) (hsys : IsSystem ζ ε A 0 tf γ f) (E : ℝ)
    (hE : ∫ t in (0:ℝ)..tf, ∑ i ∈ A, ‖f t i‖ ≤ E) :
    budgetB ζ ε A H 0 V c γ f 0 T ≤
      charge N / ε / V ^ 3 * ((N : ℝ) * E + (N : ℝ) ^ 3 * (charge N * (8 / ε ^ 2)) * tf) := by
  unfold budgetB
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hQ : 0 ≤ charge N * (8 / ε ^ 2) := mul_nonneg (st_charge_nonneg N) (by positivity)
  have hcardA : (A.card : ℝ) ≤ N := by exact_mod_cast (Finset.card_le_univ A).trans (by simp)
  have hgc : ContinuousOn (fun t => ∑ i ∈ A, ‖f t i‖) (Icc 0 tf) :=
    continuousOn_finsetSum _ fun i hi => (hsys.exterior i hi).norm
  have hgnn : ∀ t, 0 ≤ ∑ i ∈ A, ‖f t i‖ := fun t => Finset.sum_nonneg fun i _ => norm_nonneg _
  have hgT : IntervalIntegrable (fun t => ∑ i ∈ A, ‖f t i‖) volume 0 T :=
    (hgc.mono (Icc_subset_Icc le_rfl hT)).intervalIntegrable_of_Icc hT0
  have hgf : IntervalIntegrable (fun t => ∑ i ∈ A, ‖f t i‖) volume 0 tf :=
    hgc.intervalIntegrable_of_Icc h0
  have hgle : ∫ t in (0:ℝ)..T, ∑ i ∈ A, ‖f t i‖ ≤ E :=
    (intervalIntegral.integral_mono_interval le_rfl hT0 hT (Eventually.of_forall hgnn) hgf).trans hE
  have hpt : ∀ t : ℝ,
      (∑ i ∈ near A H 0 t (bigRadius N V) c (γ t), ∑ j ∈ (near A H 0 t (bigRadius N V) c (γ t)).erase i,
        mu (‖(γ t i).1 - (γ t j).1‖ / ε) * (‖f t i‖ + ∑ l ∈ A.erase i, pairF ζ ε (γ t) i l)) ≤
      (N : ℝ) * (∑ i ∈ A, ‖f t i‖) + (N : ℝ) ^ 3 * (charge N * (8 / ε ^ 2)) := by
    intro t
    set F : Fin N → Fin N → ℝ := fun i j =>
      mu (‖(γ t i).1 - (γ t j).1‖ / ε) * (‖f t i‖ + ∑ l ∈ A.erase i, pairF ζ ε (γ t) i l) with hF
    have hX : ∀ i j, 0 ≤ F i j := fun i j => by
      rw [hF]
      refine mul_nonneg ?_ (add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun l _ => ?_))
      · exact inv_nonneg.mpr (by linarith [div_nonneg (norm_nonneg ((γ t i).1 - (γ t j).1)) hε.le])
      · unfold pairF; exact mul_nonneg (st_charge_nonneg N) (norm_nonneg _)
    have hterm : ∀ i ∈ A, ∀ j ∈ A, F i j ≤ ‖f t i‖ + N * (charge N * (8 / ε ^ 2)) := by
      intro i _ j _
      have hs : ∑ l ∈ A.erase i, pairF ζ ε (γ t) i l ≤ N * (charge N * (8 / ε ^ 2)) := by
        calc ∑ l ∈ A.erase i, pairF ζ ε (γ t) i l ≤ ∑ l ∈ A.erase i, charge N * (8 / ε ^ 2) :=
              Finset.sum_le_sum fun l _ => sp9_pairF_le ζ hζ hε (γ t) i l
          _ = ((A.erase i).card : ℝ) * (charge N * (8 / ε ^ 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (N : ℝ) * (charge N * (8 / ε ^ 2)) :=
              mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast Finset.card_erase_le) hcardA) hQ
      have hmu := sp9_mu_le (‖(γ t i).1 - (γ t j).1‖ / ε) (div_nonneg (norm_nonneg _) hε.le)
      have hXle : ‖f t i‖ + ∑ l ∈ A.erase i, pairF ζ ε (γ t) i l ≤ ‖f t i‖ + N * (charge N * (8 / ε ^ 2)) :=
        add_le_add le_rfl hs
      have hX0 : 0 ≤ ‖f t i‖ + ∑ l ∈ A.erase i, pairF ζ ε (γ t) i l :=
        add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun l _ => by
          unfold pairF; exact mul_nonneg (st_charge_nonneg N) (norm_nonneg _))
      calc F i j = mu (‖(γ t i).1 - (γ t j).1‖ / ε) * (‖f t i‖ + ∑ l ∈ A.erase i, pairF ζ ε (γ t) i l) := rfl
        _ ≤ (‖f t i‖ + ∑ l ∈ A.erase i, pairF ζ ε (γ t) i l) := mul_le_of_le_one_left hX0 hmu
        _ ≤ _ := hXle
    have hnear : ∀ i ∈ near A H 0 t (bigRadius N V) c (γ t), ∑ j ∈ (near A H 0 t (bigRadius N V) c (γ t)).erase i, F i j ≤ ∑ j ∈ A, F i j :=
      fun i hi => Finset.sum_le_sum_of_subset_of_nonneg
        ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _)) (fun j _ _ => hX i j)
    have hsub : ∑ i ∈ near A H 0 t (bigRadius N V) c (γ t), ∑ j ∈ A, F i j ≤ ∑ i ∈ A, ∑ j ∈ A, F i j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ => Finset.sum_nonneg fun j _ => hX i j)
    have hall : ∑ i ∈ A, ∑ j ∈ A, F i j ≤ ∑ i ∈ A, ∑ j ∈ A, (‖f t i‖ + N * (charge N * (8 / ε ^ 2))) :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hterm i hi j hj
    have heq : ∑ i ∈ A, ∑ j ∈ A, (‖f t i‖ + N * (charge N * (8 / ε ^ 2))) =
        (A.card : ℝ) * (∑ i ∈ A, ‖f t i‖) + (A.card : ℝ) * (A.card : ℝ) * (N * (charge N * (8 / ε ^ 2))) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      ring
    have hgA : 0 ≤ ∑ i ∈ A, ‖f t i‖ := hgnn t
    have hc0 : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
    have h1 : (A.card : ℝ) * (∑ i ∈ A, ‖f t i‖) ≤ (N : ℝ) * (∑ i ∈ A, ‖f t i‖) :=
      mul_le_mul_of_nonneg_right hcardA hgA
    have h2 : (A.card : ℝ) * (A.card : ℝ) * (N * (charge N * (8 / ε ^ 2))) ≤
        (N : ℝ) ^ 3 * (charge N * (8 / ε ^ 2)) := by
      have hAA : (A.card : ℝ) * (A.card : ℝ) ≤ (N : ℝ) * (N : ℝ) := mul_le_mul hcardA hcardA hc0 hN0
      calc (A.card : ℝ) * (A.card : ℝ) * (N * (charge N * (8 / ε ^ 2)))
          ≤ (N : ℝ) * (N : ℝ) * (N * (charge N * (8 / ε ^ 2))) :=
            mul_le_mul_of_nonneg_right hAA (mul_nonneg hN0 hQ)
        _ = (N : ℝ) ^ 3 * (charge N * (8 / ε ^ 2)) := by ring
    calc _ ≤ ∑ i ∈ near A H 0 t (bigRadius N V) c (γ t), ∑ j ∈ A, F i j :=
          Finset.sum_le_sum hnear
      _ ≤ _ := hsub
      _ ≤ _ := hall
      _ = _ := heq
      _ ≤ _ := by linarith
  set U : ℝ → ℝ := fun t => (N : ℝ) * (∑ i ∈ A, ‖f t i‖) + (N : ℝ) ^ 3 * (charge N * (8 / ε ^ 2)) with hU
  have hUi : IntervalIntegrable U volume 0 T := (hgT.const_mul (N : ℝ)).add intervalIntegrable_const
  have hUint : ∫ t in (0:ℝ)..T, U t = (N : ℝ) * (∫ t in (0:ℝ)..T, ∑ i ∈ A, ‖f t i‖) +
      (N : ℝ) ^ 3 * (charge N * (8 / ε ^ 2)) * T := by
    rw [hU, intervalIntegral.integral_add (hgT.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp only [smul_eq_mul, sub_zero]
    ring
  have hmono : (∫ t in (0:ℝ)..T, ∑ i ∈ near A H 0 t (bigRadius N V) c (γ t), ∑ j ∈ (near A H 0 t (bigRadius N V) c (γ t)).erase i,
        mu (‖(γ t i).1 - (γ t j).1‖ / ε) * (‖f t i‖ + ∑ l ∈ A.erase i, pairF ζ ε (γ t) i l)) ≤
      ∫ t in (0:ℝ)..T, U t := by
    by_cases hint : IntervalIntegrable (fun t => ∑ i ∈ near A H 0 t (bigRadius N V) c (γ t),
        ∑ j ∈ (near A H 0 t (bigRadius N V) c (γ t)).erase i,
        mu (‖(γ t i).1 - (γ t j).1‖ / ε) * (‖f t i‖ + ∑ l ∈ A.erase i, pairF ζ ε (γ t) i l)) volume 0 T
    · exact intervalIntegral.integral_mono_on hT0 hint hUi (fun t _ => hpt t)
    · rw [intervalIntegral.integral_undef hint]
      refine intervalIntegral.integral_nonneg hT0 fun t _ => ?_
      rw [hU]
      have := hgnn t
      have hQ' : 0 ≤ (N : ℝ) ^ 3 * (charge N * (8 / ε ^ 2)) := mul_nonneg (pow_nonneg hN0 3) hQ
      simp only
      nlinarith [mul_nonneg hN0 this]
  have hfin : (∫ t in (0:ℝ)..T, ∑ i ∈ near A H 0 t (bigRadius N V) c (γ t), ∑ j ∈ (near A H 0 t (bigRadius N V) c (γ t)).erase i,
        mu (‖(γ t i).1 - (γ t j).1‖ / ε) * (‖f t i‖ + ∑ l ∈ A.erase i, pairF ζ ε (γ t) i l)) ≤
      (N : ℝ) * E + (N : ℝ) ^ 3 * (charge N * (8 / ε ^ 2)) * tf := by
    have h1 : (N : ℝ) * (∫ t in (0:ℝ)..T, ∑ i ∈ A, ‖f t i‖) ≤ (N : ℝ) * E :=
      mul_le_mul_of_nonneg_left hgle hN0
    have h2 : (N : ℝ) ^ 3 * (charge N * (8 / ε ^ 2)) * T ≤ (N : ℝ) ^ 3 * (charge N * (8 / ε ^ 2)) * tf :=
      mul_le_mul_of_nonneg_left hT (mul_nonneg (pow_nonneg hN0 3) hQ)
    linarith [hmono, hUint]
  exact mul_le_mul_of_nonneg_left hfin (div_nonneg (div_nonneg (st_charge_nonneg N) hε.le) (pow_nonneg hV.le 3))

lemma sp9_calL_le (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ)
    (γ : ℝ → Config N) (f : ℝ → Fin N → Pos) (tf : ℝ) (M₀ : ℕ) (R : ℝ) (hWr : 0 < P.Wr) (hε : 0 < P.ε)
    (h0 : 0 ≤ tf) (hsys : IsSystem ζ P.ε A 0 tf γ f) (E : ℝ) (hE0 : 0 ≤ E)
    (hE : ∫ t in (0:ℝ)..tf, ∑ i ∈ A, ‖f t i‖ ≤ E) (Cc : ℝ)
    (hCc : ∀ V : ℝ, P.Wr ≤ V → ((st_ctr V ((N : ℝ) ^ M₀)).card : ℝ) ≤ Cc) :
    calL ζ P A entry γ f tf M₀ R ≤ ((ss_sizes P N R).card : ℝ) *
      (Cc * (charge N / P.ε / P.Wr ^ 3 * ((N : ℝ) * E + (N : ℝ) ^ 3 * (charge N * (8 / P.ε ^ 2)) * tf))) := by
  have hQ : 0 ≤ charge N * (8 / P.ε ^ 2) := mul_nonneg (st_charge_nonneg N) (by positivity)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hX0 : 0 ≤ (N : ℝ) * E + (N : ℝ) ^ 3 * (charge N * (8 / P.ε ^ 2)) * tf :=
    add_nonneg (mul_nonneg hN0 hE0) (mul_nonneg (mul_nonneg (pow_nonneg hN0 3) hQ) h0)
  have hB0 : 0 ≤ charge N / P.ε / P.Wr ^ 3 * ((N : ℝ) * E + (N : ℝ) ^ 3 * (charge N * (8 / P.ε ^ 2)) * tf) :=
    mul_nonneg (div_nonneg (div_nonneg (st_charge_nonneg N) hε.le) (pow_nonneg hWr.le 3)) hX0
  have hVs : ∀ V ∈ ss_sizes P N R, P.Wr ≤ V := fun V hV => by
    obtain ⟨hI, _⟩ := (ss_mem P N R V hWr).1 hV
    obtain ⟨l, hl, _⟩ := hI
    rw [hl]
    have : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
    nlinarith
  have hbud : ∀ V, P.Wr ≤ V → ∀ c : Phase, budgetB ζ P.ε A P.H 0 V c γ f 0 (st_T1 P A entry γ tf V c) ≤
      charge N / P.ε / P.Wr ^ 3 * ((N : ℝ) * E + (N : ℝ) ^ 3 * (charge N * (8 / P.ε ^ 2)) * tf) := by
    intro V hV c
    have hVpos : 0 < V := lt_of_lt_of_le hWr hV
    refine (sp9_budgetB_le ζ hζ hε A P.H V hVpos c γ f tf _ h0 (st_T1_nonneg P A entry γ tf V c h0)
      (st_T1_le P A entry γ tf V c h0) hsys E hE).trans ?_
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (div_nonneg (st_charge_nonneg N) hε.le) (pow_pos hWr 3)
        (pow_le_pow_left₀ hWr.le hV 3)) hX0
  unfold calL
  calc ∑ V ∈ ss_sizes P N R, ∑ c ∈ st_ctr V ((N : ℝ) ^ M₀),
        budgetB ζ P.ε A P.H 0 V c γ f 0 (st_T1 P A entry γ tf V c)
      ≤ ∑ V ∈ ss_sizes P N R, (Cc * (charge N / P.ε / P.Wr ^ 3 *
          ((N : ℝ) * E + (N : ℝ) ^ 3 * (charge N * (8 / P.ε ^ 2)) * tf))) := by
        refine Finset.sum_le_sum fun V hV => ?_
        have hV' := hVs V hV
        calc ∑ c ∈ st_ctr V ((N : ℝ) ^ M₀), budgetB ζ P.ε A P.H 0 V c γ f 0 (st_T1 P A entry γ tf V c)
            ≤ ∑ c ∈ st_ctr V ((N : ℝ) ^ M₀), (charge N / P.ε / P.Wr ^ 3 *
                ((N : ℝ) * E + (N : ℝ) ^ 3 * (charge N * (8 / P.ε ^ 2)) * tf)) :=
              Finset.sum_le_sum fun c _ => hbud V hV' c
          _ = ((st_ctr V ((N : ℝ) ^ M₀)).card : ℝ) * (charge N / P.ε / P.Wr ^ 3 *
                ((N : ℝ) * E + (N : ℝ) ^ 3 * (charge N * (8 / P.ε ^ 2)) * tf)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ Cc * (charge N / P.ε / P.Wr ^ 3 *
                ((N : ℝ) * E + (N : ℝ) ^ 3 * (charge N * (8 / P.ε ^ 2)) * tf)) :=
              mul_le_mul_of_nonneg_right (hCc V hV') hB0
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The polynomial bound of `calZ` on `[Wr, R₁]`: `calZ R ≤ N^e` (hypothesis `hpoly` of `si_assemble`). -/
theorem sp9_poly (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (ν c C₀ C₁ : ℝ) (m : ℕ) (hc : 0 < c)
    (hC₀ : 0 ≤ C₀) (hC₁ : 1 ≤ C₁) (M₀ : ℕ) :
    ∃ e N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 4 ≤ N → ∀ P : Params, P.ν = ν → P.Admissible N c C₁ m →
      ∀ tf ∈ Icc (0 : ℝ) (2 * P.H), ∀ (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
      (f : ℝ → Fin N → Pos), Given ζ P A entry γ f tf C₀ m →
      ∀ R : ℝ, P.Wr ≤ R → R ≤ P.R1 N → calZ ζ P A entry γ f tf M₀ R ≤ (N : ℝ) ^ e := by
  obtain ⟨Cc, hCc0, hctr⟩ := sp9_ctr
  obtain ⟨Ks, hKs⟩ : ∃ Ks : ℝ, Ks = 2 * ((m + 1 : ℕ) : ℝ) / Real.log 2 + 3 := ⟨_, rfl⟩
  have hKs0 : 0 ≤ Ks := by rw [hKs]; positivity
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Ks * Cc * 64 * (C₀ + 16) := ⟨_, rfl⟩
  refine ⟨6 * M₀ + 12 * m + 6, ⌈D⌉₊ + ⌈3 * C₁⌉₊ + 20, fun N hN hN4 P hPν hA tf htf A entry γ f hG R hWR hRR => ?_⟩
  have hN20 : 20 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hN1' : 1 ≤ N := by omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1'
  have hN0 : (0 : ℝ) < N := by linarith
  have hbig : 3 * C₁ ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈3 * C₁⌉₊ ≤ N))
  have hDN : D ≤ (N : ℝ) := by
    have := (Nat.le_ceil D).trans (by exact_mod_cast (by omega : ⌈D⌉₊ ≤ N) : (⌈D⌉₊ : ℝ) ≤ N)
    exact this
  have h16 : (16 : ℝ) ≤ N := by exact_mod_cast (by omega : 16 ≤ N)
  obtain ⟨hp, hk1, hε, hH, hWr, hW⟩ := hA.pos
  have h0 : 0 ≤ tf := htf.1
  have hH1 : P.H ≤ 1 := hA.H_one
  have htf2 : tf ≤ 2 := by linarith [htf.2]
  have hR1 : 0 < P.R1 N := sn_R1_pos P N hN2 hW
  have hsys := hG.system
  have ha0 : (0 : ℝ) < (N : ℝ) ^ m := pow_pos hN0 m
  have ha1 : (1 : ℝ) ≤ (N : ℝ) ^ m := one_le_pow₀ hN1
  have hneg : (N : ℝ) ^ (-(m : ℝ)) = ((N : ℝ) ^ m)⁻¹ := by
    rw [Real.rpow_neg hN0.le, Real.rpow_natCast]
  have hpolyA : ∀ x ∈ ({P.p, P.k, P.ε, P.H, P.Wr, P.W} : Set ℝ),
      ((N : ℝ) ^ m)⁻¹ ≤ x ∧ x ≤ (N : ℝ) ^ m := by
    intro x hx
    have := hA.poly x hx
    rw [hneg, Real.rpow_natCast] at *
    exact this
  have hinvε : 1 / P.ε ≤ (N : ℝ) ^ m := sp9_inv_le ha0 hε (hpolyA P.ε (by simp)).1
  have hinvW : 1 / P.Wr ≤ (N : ℝ) ^ m := sp9_inv_le ha0 hWr (hpolyA P.Wr (by simp)).1
  have hk_a : P.k ≤ (N : ℝ) ^ m := (hpolyA P.k (by simp)).2
  have hk0 : 0 ≤ P.k := by linarith
  have hch : charge N ≤ 1 := by unfold charge; exact inv_le_one_of_one_le₀ hN1
  have hch0 : 0 ≤ charge N := st_charge_nonneg N
  -- the sum and the budgets
  have hQ : charge N * (8 / P.ε ^ 2) ≤ 8 * ((N : ℝ) ^ m) ^ 2 := by
    have h8 : 8 / P.ε ^ 2 = 8 * (1 / P.ε) ^ 2 := by field_simp
    rw [h8]
    have hsq : (1 / P.ε) ^ 2 ≤ ((N : ℝ) ^ m) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg zero_le_one hε.le) hinvε 2
    calc charge N * (8 * (1 / P.ε) ^ 2) ≤ 1 * (8 * ((N : ℝ) ^ m) ^ 2) :=
          mul_le_mul hch (by linarith) (by positivity) zero_le_one
      _ = 8 * ((N : ℝ) ^ m) ^ 2 := one_mul _
  have hQ0 : 0 ≤ charge N * (8 / P.ε ^ 2) := mul_nonneg hch0 (by positivity)
  have hQW : charge N * (8 / P.ε ^ 2) / P.Wr ≤ 8 * ((N : ℝ) ^ m) ^ 2 * (N : ℝ) ^ m := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul hQ (by linarith [hinvW]) (div_nonneg zero_le_one hWr.le) (by positivity)
  have hS := sp9_sum_le ζ hζ P A entry γ tf R hWr hH hR1 hε h0
  have hS2 : sparseSum ζ P A entry γ tf R ≤ 16 * (N : ℝ) ^ 2 * ((N : ℝ) ^ m) ^ 3 := by
    calc sparseSum ζ P A entry γ tf R ≤ tf * ((N : ℝ) ^ 2 * (charge N * (8 / P.ε ^ 2) / P.Wr)) := hS
      _ ≤ 2 * ((N : ℝ) ^ 2 * (8 * ((N : ℝ) ^ m) ^ 2 * (N : ℝ) ^ m)) :=
          mul_le_mul htf2 (mul_le_mul_of_nonneg_left hQW (sq_nonneg _))
            (mul_nonneg (sq_nonneg _) (div_nonneg hQ0 hWr.le)) (by norm_num)
      _ = 16 * (N : ℝ) ^ 2 * ((N : ℝ) ^ m) ^ 3 := by ring
  -- the first family
  have hE0 : 0 ≤ C₀ * (N : ℝ) ^ m := mul_nonneg hC₀ ha0.le
  have hkH : P.k * P.H ≤ (N : ℝ) ^ m := (mul_le_of_le_one_right hk0 hH1).trans hk_a
  have hE : ∫ t in (0:ℝ)..tf, ∑ i ∈ A, ‖f t i‖ ≤ C₀ * (N : ℝ) ^ m :=
    hG.exterior.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hkH hC₀)
  have hcl := sp9_calL_le ζ hζ P A entry γ f tf M₀ R hWr hε h0 hsys _ hE0 hE
    (Cc * (2 * (N : ℝ) ^ (M₀ + m)) ^ 6)
    (fun V hV => hctr N V M₀ m hN1' (lt_of_lt_of_le hWr hV)
      (by rw [hneg]; exact (hpolyA P.Wr (by simp)).1.trans hV))
  have hsz := sp9_sizes P c C₁ m hc hN2 hA hbig R
  rw [← hKs] at hsz
  -- the constant budget
  have hX : (N : ℝ) * (C₀ * (N : ℝ) ^ m) + (N : ℝ) ^ 3 * (charge N * (8 / P.ε ^ 2)) * tf ≤
      (C₀ + 16) * (N : ℝ) ^ 3 * ((N : ℝ) ^ m) ^ 2 := by
    have hN3 : (N : ℝ) ≤ (N : ℝ) ^ 3 := by nlinarith
    have ha2 : (N : ℝ) ^ m ≤ ((N : ℝ) ^ m) ^ 2 := by nlinarith
    have hT1 : (N : ℝ) * (C₀ * (N : ℝ) ^ m) ≤ C₀ * (N : ℝ) ^ 3 * ((N : ℝ) ^ m) ^ 2 := by
      have : (N : ℝ) * (N : ℝ) ^ m ≤ (N : ℝ) ^ 3 * ((N : ℝ) ^ m) ^ 2 := by
        calc (N : ℝ) * (N : ℝ) ^ m ≤ (N : ℝ) ^ 3 * (N : ℝ) ^ m := mul_le_mul_of_nonneg_right hN3 ha0.le
          _ ≤ (N : ℝ) ^ 3 * ((N : ℝ) ^ m) ^ 2 := mul_le_mul_of_nonneg_left ha2 (by positivity)
      calc (N : ℝ) * (C₀ * (N : ℝ) ^ m) = C₀ * ((N : ℝ) * (N : ℝ) ^ m) := by ring
        _ ≤ C₀ * ((N : ℝ) ^ 3 * ((N : ℝ) ^ m) ^ 2) := mul_le_mul_of_nonneg_left this hC₀
        _ = C₀ * (N : ℝ) ^ 3 * ((N : ℝ) ^ m) ^ 2 := by ring
    have hT2 : (N : ℝ) ^ 3 * (charge N * (8 / P.ε ^ 2)) * tf ≤ 16 * (N : ℝ) ^ 3 * ((N : ℝ) ^ m) ^ 2 := by
      calc (N : ℝ) ^ 3 * (charge N * (8 / P.ε ^ 2)) * tf ≤ (N : ℝ) ^ 3 * (8 * ((N : ℝ) ^ m) ^ 2) * 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hQ (by positivity)) htf2 h0 (by positivity)
        _ = 16 * (N : ℝ) ^ 3 * ((N : ℝ) ^ m) ^ 2 := by ring
    calc _ ≤ C₀ * (N : ℝ) ^ 3 * ((N : ℝ) ^ m) ^ 2 + 16 * (N : ℝ) ^ 3 * ((N : ℝ) ^ m) ^ 2 :=
          add_le_add hT1 hT2
      _ = _ := by ring
  have hpre : charge N / P.ε / P.Wr ^ 3 ≤ ((N : ℝ) ^ m) ^ 4 := by
    have e : charge N / P.ε / P.Wr ^ 3 = charge N * ((1 / P.ε) * (1 / P.Wr) ^ 3) := by ring
    rw [e]
    calc charge N * ((1 / P.ε) * (1 / P.Wr) ^ 3) ≤ 1 * ((N : ℝ) ^ m * ((N : ℝ) ^ m) ^ 3) :=
          mul_le_mul hch (mul_le_mul hinvε (pow_le_pow_left₀ (by positivity) hinvW 3) (by positivity) ha0.le)
            (by positivity) zero_le_one
      _ = ((N : ℝ) ^ m) ^ 4 := by ring
  have hX0 : 0 ≤ (N : ℝ) * (C₀ * (N : ℝ) ^ m) + (N : ℝ) ^ 3 * (charge N * (8 / P.ε ^ 2)) * tf :=
    add_nonneg (mul_nonneg hN0.le hE0) (mul_nonneg (mul_nonneg (pow_nonneg hN0.le 3) hQ0) h0)
  have hB0 : charge N / P.ε / P.Wr ^ 3 * ((N : ℝ) * (C₀ * (N : ℝ) ^ m) +
      (N : ℝ) ^ 3 * (charge N * (8 / P.ε ^ 2)) * tf) ≤
      ((N : ℝ) ^ m) ^ 4 * ((C₀ + 16) * (N : ℝ) ^ 3 * ((N : ℝ) ^ m) ^ 2) :=
    mul_le_mul hpre hX (hX0) (by positivity)
  have hCc' : Cc * (2 * (N : ℝ) ^ (M₀ + m)) ^ 6 = Cc * 64 * (N : ℝ) ^ (6 * M₀) * ((N : ℝ) ^ m) ^ 6 := by
    rw [pow_add]; ring
  have hcal : calL ζ P A entry γ f tf M₀ R ≤ D * (N : ℝ) ^ (6 * M₀ + 4) * ((N : ℝ) ^ m) ^ 12 := by
    have hinner : Cc * (2 * (N : ℝ) ^ (M₀ + m)) ^ 6 * (charge N / P.ε / P.Wr ^ 3 *
        ((N : ℝ) * (C₀ * (N : ℝ) ^ m) + (N : ℝ) ^ 3 * (charge N * (8 / P.ε ^ 2)) * tf)) ≤
        (Cc * 64 * (N : ℝ) ^ (6 * M₀) * ((N : ℝ) ^ m) ^ 6) *
          (((N : ℝ) ^ m) ^ 4 * ((C₀ + 16) * (N : ℝ) ^ 3 * ((N : ℝ) ^ m) ^ 2)) := by
      rw [← hCc']
      exact mul_le_mul_of_nonneg_left hB0 (mul_nonneg hCc0.le (by positivity))
    calc calL ζ P A entry γ f tf M₀ R
        ≤ ((ss_sizes P N R).card : ℝ) * (Cc * (2 * (N : ℝ) ^ (M₀ + m)) ^ 6 * (charge N / P.ε / P.Wr ^ 3 *
            ((N : ℝ) * (C₀ * (N : ℝ) ^ m) + (N : ℝ) ^ 3 * (charge N * (8 / P.ε ^ 2)) * tf))) := hcl
      _ ≤ (Ks * N) * ((Cc * 64 * (N : ℝ) ^ (6 * M₀) * ((N : ℝ) ^ m) ^ 6) *
          (((N : ℝ) ^ m) ^ 4 * ((C₀ + 16) * (N : ℝ) ^ 3 * ((N : ℝ) ^ m) ^ 2))) :=
          mul_le_mul hsz hinner
            (mul_nonneg (mul_nonneg hCc0.le (by positivity))
              (mul_nonneg (div_nonneg (div_nonneg hch0 hε.le) (pow_nonneg hWr.le 3)) hX0))
            (mul_nonneg hKs0 hN0.le)
      _ = D * (N : ℝ) ^ (6 * M₀ + 4) * ((N : ℝ) ^ m) ^ 12 := by rw [hD]; ring
  have k1 : 16 * (N : ℝ) ^ 2 * ((N : ℝ) ^ m) ^ 3 ≤ (N : ℝ) ^ (6 * M₀ + 12 * m + 5) := by
    calc 16 * (N : ℝ) ^ 2 * ((N : ℝ) ^ m) ^ 3 = 16 * ((N : ℝ) ^ 2 * ((N : ℝ) ^ m) ^ 3) := by ring
      _ ≤ (N : ℝ) * ((N : ℝ) ^ 2 * ((N : ℝ) ^ m) ^ 3) :=
          mul_le_mul_of_nonneg_right h16 (by positivity)
      _ = (N : ℝ) ^ (3 + 3 * m) := by ring
      _ ≤ (N : ℝ) ^ (6 * M₀ + 12 * m + 5) := pow_le_pow_right₀ hN1 (by omega)
  have k2 : D * (N : ℝ) ^ (6 * M₀ + 4) * ((N : ℝ) ^ m) ^ 12 ≤ (N : ℝ) ^ (6 * M₀ + 12 * m + 5) := by
    calc D * (N : ℝ) ^ (6 * M₀ + 4) * ((N : ℝ) ^ m) ^ 12
        = D * ((N : ℝ) ^ (6 * M₀ + 4) * ((N : ℝ) ^ m) ^ 12) := by ring
      _ ≤ (N : ℝ) * ((N : ℝ) ^ (6 * M₀ + 4) * ((N : ℝ) ^ m) ^ 12) :=
          mul_le_mul_of_nonneg_right hDN (by positivity)
      _ = (N : ℝ) ^ (6 * M₀ + 12 * m + 5) := by ring
  have k3 : (N : ℝ) ^ (6 * M₀ + 12 * m + 6) = (N : ℝ) * (N : ℝ) ^ (6 * M₀ + 12 * m + 5) := by ring
  have k4 : 2 * (N : ℝ) ^ (6 * M₀ + 12 * m + 5) ≤ (N : ℝ) * (N : ℝ) ^ (6 * M₀ + 12 * m + 5) :=
    mul_le_mul_of_nonneg_right (by linarith [h16]) (by positivity)
  unfold calZ
  linarith [hS2, hcal, k1, k2, k3, k4]

end ChaosF.Proofs
