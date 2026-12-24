module

public import ChaosF.Section3.Proofs.SparseL4

/-! # Part F, Section 3: the chain for `sk_L`, the integral bound of one first-family cell -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The triple cell integrand `W` of a centre `c'` of size `V'` (the integrand of `st_line1`, third part). -/
noncomputable def sk_Wf {N : ℕ} (ζ : ℝ → ℝ) (P : Params) (A : Finset (Fin N)) (γ : ℝ → Config N)
    (V' : ℝ) (c' : Phase) (t : ℝ) : ℝ :=
  ∑ i ∈ near A P.H 0 t (10 * V') c' (γ t), ∑ j ∈ (near A P.H 0 t (10 * V') c' (γ t)).erase i,
    ∑ l ∈ (near A P.H 0 t (10 * V') c' (γ t)).erase i,
      mu (‖(γ t i).1 - (γ t j).1‖ / P.ε) * Sparse.pairF ζ P.ε (γ t) i l

/-- The `D`-integrand of the cell of size `V` and centre `c` (the pair sum of `budgetD`). -/
noncomputable def sk_D1 {N : ℕ} (ζ : ℝ → ℝ) (P : Params) (A : Finset (Fin N)) (γ : ℝ → Config N)
    (V : ℝ) (c : Phase) (t : ℝ) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧
      (i ∈ near A P.H 0 t (bigRadius N V) c (γ t) ∨ j ∈ near A P.H 0 t (bigRadius N V) c (γ t))),
    Sparse.pairF ζ P.ε (γ t) i j * min (relSize P.H (γ t i) (γ t j)) V / V ^ 2

/-- **Cell bound.** The `B`-budget of the cell `(V, c)` on `[0, T₁(V,c)]` is at most `s²/V³` times the sum of
`K₀ V` times the `E`-budget, `2 K₀ V` times the `D`-budget and the integrals of the cells `c'` of size `V'`
near `c`. -/
lemma sk_cell_int (ζ : ℝ → ℝ) (hζ : ContinuousOn ζ (Ici 0)) (P : Params) (A : Finset (Fin N))
    (entry : Fin N → ℝ) (γ : ℝ → Config N) (f : ℝ → Fin N → Pos) (tf V V' M K0 c₁ C₁ : ℝ) (m : ℕ)
    (hA : P.Admissible N c₁ C₁ m) (hN : 2 ≤ N) (hL : 3 ≤ logScale N ^ 2) (h0 : 0 ≤ tf)
    (htf : tf ≤ 2 * P.H) (hsys : IsSystem ζ P.ε A 0 tf γ f) (hWr : 0 < P.Wr) (hH : 0 < P.H)
    (hR : 0 < P.R1 N) (hV : 0 < V) (hV' : 0 < V') (hK0 : 0 ≤ K0)
    (hVV' : 102 * logScale N ^ 2 * V ≤ 9 * V') (hVR : V' + 100 * logScale N ^ 2 * V ≤ 2 * P.R1 N)
    (hM : ∀ t ∈ Icc (0 : ℝ) tf, ∀ e ∈ A, ‖mark P.H 0 t (γ t e)‖ + 2 * P.R1 N ≤ M)
    (hcount : ∀ t ∈ Icc (0 : ℝ) tf, ∀ c0 : Phase, level P A entry γ t c0 ≤ logScale N ^ 2 * V →
      ((near A P.H 0 t (bigRadius N V) c0 (γ t)).card : ℝ) ≤ K0) (c : Phase) :
    budgetB ζ P.ε A P.H 0 V c γ f 0 (st_T1 P A entry γ tf V c) ≤
      charge N / P.ε / V ^ 3 * (K0 * V * budgetE A P.H 0 V c γ f 0 (st_T1 P A entry γ tf V c) +
        2 * K0 * V * budgetD ζ P.ε A P.H 0 V c γ 0 (st_T1 P A entry γ tf V c) +
        ∑ c' ∈ (st_ctr V' M).filter (fun c' => ‖c - c'‖ ≤ V'),
          ∫ t in (0 : ℝ)..st_T1 P A entry γ tf V' c', sk_Wf ζ P A γ V' c' t) := by
  have hε : 0 < P.ε := hA.pos.2.2.1
  have hV0 : V ≠ 0 := hV.ne'
  have hT0 : 0 ≤ st_T1 P A entry γ tf V c := st_T1_nonneg P A entry γ tf V c h0
  have hTf : st_T1 P A entry γ tf V c ≤ tf := st_T1_le P A entry γ tf V c h0
  have hpre : 0 ≤ charge N / P.ε / V ^ 3 := div_nonneg (div_nonneg (st_charge_nonneg N) hε.le) (pow_nonneg hV.le 3)
  -- integrability of the pieces on `[0, T]`
  have hgI : IntervalIntegrable (fun t => ∑ i ∈ near A P.H 0 t (bigRadius N V) c (γ t),
      ∑ j ∈ (near A P.H 0 t (bigRadius N V) c (γ t)).erase i,
        mu (‖(γ t i).1 - (γ t j).1‖ / P.ε) * (‖f t i‖ + ∑ l ∈ A.erase i, Sparse.pairF ζ P.ε (γ t) i l))
      volume 0 (st_T1 P A entry γ tf V c) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT0).2
      (IntegrableOn.mono_set (sci_B_int hζ hε hsys P.H 0 V (bigRadius N V) c) (Icc_subset_Icc le_rfl hTf))
  have hEI : IntervalIntegrable (fun t => K0 * V * ∑ i ∈ near A P.H 0 t (bigRadius N V) c (γ t),
      ‖f t i‖ / V) volume 0 (st_T1 P A entry γ tf V c) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT0).2
      (IntegrableOn.mono_set (Integrable.const_mul (sci_E_int hsys P.H 0 V (bigRadius N V) c) (K0 * V))
        (Icc_subset_Icc le_rfl hTf))
  have hDI : IntervalIntegrable (fun t => (2 * K0 * V) * sk_D1 ζ P A γ V c t) volume 0
      (st_T1 P A entry γ tf V c) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT0).2
      (IntegrableOn.mono_set (Integrable.const_mul (sci_D_int hζ hε hsys P.H 0 V (bigRadius N V) c) (2 * K0 * V))
        (Icc_subset_Icc le_rfl hTf))
  have hWf : ∀ c' : Phase, IntervalIntegrable (fun t => sk_Wf ζ P A γ V' c' t) volume 0 tf :=
    fun c' => (intervalIntegrable_iff_integrableOn_Icc_of_le h0).2
      (sk_tri_int hζ hε hsys P.H (10 * V') c')
  have hWI : ∀ c' ∈ (st_ctr V' M).filter (fun c' => ‖c - c'‖ ≤ V'), IntervalIntegrable
      (fun t => if t < st_T1 P A entry γ tf V' c' then sk_Wf ζ P A γ V' c' t else 0) volume 0
      (st_T1 P A entry γ tf V c) := fun c' _ =>
    (sd_ite_ii h0 (hWf c')).mono_set (by
      rw [Set.uIcc_of_le hT0, Set.uIcc_of_le h0]; exact Set.Icc_subset_Icc le_rfl hTf)
  have hWsum : IntervalIntegrable (fun t => ∑ c' ∈ (st_ctr V' M).filter (fun c' => ‖c - c'‖ ≤ V'),
      (if t < st_T1 P A entry γ tf V' c' then sk_Wf ζ P A γ V' c' t else 0)) volume 0
      (st_T1 P A entry γ tf V c) :=
    sd_ii_sum _ _ _ _ hWI
  -- pointwise bound on `[0, T)`
  have hpt : ∀ t ∈ Ico (0 : ℝ) (st_T1 P A entry γ tf V c),
      ∑ i ∈ near A P.H 0 t (bigRadius N V) c (γ t), ∑ j ∈ (near A P.H 0 t (bigRadius N V) c (γ t)).erase i,
        mu (‖(γ t i).1 - (γ t j).1‖ / P.ε) * (‖f t i‖ + ∑ l ∈ A.erase i, Sparse.pairF ζ P.ε (γ t) i l) ≤
      K0 * V * ∑ i ∈ near A P.H 0 t (bigRadius N V) c (γ t), ‖f t i‖ / V +
        (2 * K0 * V) * sk_D1 ζ P A γ V c t +
        ∑ c' ∈ (st_ctr V' M).filter (fun c' => ‖c - c'‖ ≤ V'),
          (if t < st_T1 P A entry γ tf V' c' then sk_Wf ζ P A γ V' c' t else 0) := by
    intro t ht
    have htI : t ∈ Icc (0 : ℝ) tf := ⟨ht.1, ht.2.le.trans hTf⟩
    have hlev : level P A entry γ t c ≤ logScale N ^ 2 * V :=
      st_T1_lt P A entry γ tf V c h0 hWr hH hR ht
    have hMnn : ∀ i j, 0 ≤ mu (‖(γ t i).1 - (γ t j).1‖ / P.ε) :=
      fun i j => sk_mu_nonneg (div_nonneg (norm_nonneg _) hε.le)
    have hM1 : ∀ i j, mu (‖(γ t i).1 - (γ t j).1‖ / P.ε) ≤ 1 :=
      fun i j => sk_mu_le_one (div_nonneg (norm_nonneg _) hε.le)
    have hFnn : ∀ i j, 0 ≤ Sparse.pairF ζ P.ε (γ t) i j :=
      fun i j => sci_pair_nn (ζ := ζ) (ε := P.ε) (γ := γ) i j t
    have hu0 : ∀ i j, 0 ≤ relSize P.H (γ t i) (γ t j) := fun i j => by
      unfold relSize
      exact add_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) hH.le)
    have hA' := sk_alg (near A P.H 0 t (bigRadius N V) c (γ t)) A (Finset.filter_subset _ _)
      (fun i j => mu (‖(γ t i).1 - (γ t j).1‖ / P.ε)) (fun i j => Sparse.pairF ζ P.ε (γ t) i j)
      (fun i j => relSize P.H (γ t i) (γ t j)) (fun i => ‖f t i‖) V K0 hV
      (hcount t htI c hlev) hMnn hM1 hFnn hu0 (fun i j => sk_pairF_symm ζ P.ε (γ t) i j)
      (fun i j => sk_relSize_symm P.H (γ t i) (γ t j)) (fun i => norm_nonneg _)
    have hW := sk_W_pt ζ P A entry γ tf V V' M c₁ C₁ m hA hN hL h0 htf hWr hH hR hV hV' hVV' hVR hM c
      ht.1 ht.2 htI
    have hEq : K0 * ∑ i ∈ near A P.H 0 t (bigRadius N V) c (γ t), ‖f t i‖ =
        K0 * V * ∑ i ∈ near A P.H 0 t (bigRadius N V) c (γ t), ‖f t i‖ / V := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    calc _ ≤ K0 * ∑ i ∈ near A P.H 0 t (bigRadius N V) c (γ t), ‖f t i‖ +
            K0 * V * (2 * ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧
              (i ∈ near A P.H 0 t (bigRadius N V) c (γ t) ∨ j ∈ near A P.H 0 t (bigRadius N V) c (γ t))),
                Sparse.pairF ζ P.ε (γ t) i j * min (relSize P.H (γ t i) (γ t j)) V / V ^ 2) +
          ∑ i ∈ near A P.H 0 t (bigRadius N V) c (γ t), ∑ j ∈ (near A P.H 0 t (bigRadius N V) c (γ t)).erase i,
            mu (‖(γ t i).1 - (γ t j).1‖ / P.ε) *
              ∑ l ∈ (A.erase i).filter (fun l => relSize P.H (γ t i) (γ t l) ≤ V), Sparse.pairF ζ P.ε (γ t) i l :=
          hA'
      _ ≤ K0 * ∑ i ∈ near A P.H 0 t (bigRadius N V) c (γ t), ‖f t i‖ +
            K0 * V * (2 * ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧
              (i ∈ near A P.H 0 t (bigRadius N V) c (γ t) ∨ j ∈ near A P.H 0 t (bigRadius N V) c (γ t))),
                Sparse.pairF ζ P.ε (γ t) i j * min (relSize P.H (γ t i) (γ t j)) V / V ^ 2) +
          ∑ c' ∈ (st_ctr V' M).filter (fun c' => ‖c - c'‖ ≤ V'),
            (if t < st_T1 P A entry γ tf V' c' then sk_Wf ζ P A γ V' c' t else 0) := by
        exact add_le_add le_rfl hW
      _ = K0 * V * ∑ i ∈ near A P.H 0 t (bigRadius N V) c (γ t), ‖f t i‖ / V +
            (2 * K0 * V) * sk_D1 ζ P A γ V c t +
          ∑ c' ∈ (st_ctr V' M).filter (fun c' => ‖c - c'‖ ≤ V'),
            (if t < st_T1 P A entry γ tf V' c' then sk_Wf ζ P A γ V' c' t else 0) := by
        rw [← hEq]
        unfold sk_D1
        ring
  -- integrate
  have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ ({st_T1 P A entry γ tf V c} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp ((Set.finite_singleton _).measure_zero volume)
  have hmono : ∫ t in (0 : ℝ)..st_T1 P A entry γ tf V c, (∑ i ∈ near A P.H 0 t (bigRadius N V) c (γ t),
      ∑ j ∈ (near A P.H 0 t (bigRadius N V) c (γ t)).erase i,
        mu (‖(γ t i).1 - (γ t j).1‖ / P.ε) * (‖f t i‖ + ∑ l ∈ A.erase i, Sparse.pairF ζ P.ε (γ t) i l))
      ≤ ∫ t in (0 : ℝ)..st_T1 P A entry γ tf V c,
        (K0 * V * ∑ i ∈ near A P.H 0 t (bigRadius N V) c (γ t), ‖f t i‖ / V +
          (2 * K0 * V) * sk_D1 ζ P A γ V c t +
          ∑ c' ∈ (st_ctr V' M).filter (fun c' => ‖c - c'‖ ≤ V'),
            (if t < st_T1 P A entry γ tf V' c' then sk_Wf ζ P A γ V' c' t else 0)) := by
    refine intervalIntegral.integral_mono_ae_restrict hT0 hgI ((hEI.add hDI).add hWsum) ?_
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Icc] with t htn ht
    exact hpt t ⟨ht.1, lt_of_le_of_ne ht.2 (fun h => htn (Set.mem_singleton_iff.2 h))⟩
  -- the integral of the right side
  have hWle : ∫ t in (0 : ℝ)..st_T1 P A entry γ tf V c, ∑ c' ∈ (st_ctr V' M).filter (fun c' => ‖c - c'‖ ≤ V'),
      (if t < st_T1 P A entry γ tf V' c' then sk_Wf ζ P A γ V' c' t else 0) ≤
      ∑ c' ∈ (st_ctr V' M).filter (fun c' => ‖c - c'‖ ≤ V'),
        ∫ t in (0 : ℝ)..st_T1 P A entry γ tf V' c', sk_Wf ζ P A γ V' c' t := by
    rw [intervalIntegral.integral_finsetSum hWI]
    refine Finset.sum_le_sum fun c' hc' => ?_
    have hT'0 : 0 ≤ st_T1 P A entry γ tf V' c' := st_T1_nonneg P A entry γ tf V' c' h0
    have hT'f : st_T1 P A entry γ tf V' c' ≤ tf := st_T1_le P A entry γ tf V' c' h0
    exact sk_ite_mono h0 hT0 hTf hT'0 hT'f (hWf c') (fun t => sk_Wf_nonneg ζ P.ε (γ t)
      (near A P.H 0 t (10 * V') c' (γ t)) (fun _ => (0 : ℝ)) t hε.le)
  have hsplit : ∫ t in (0 : ℝ)..st_T1 P A entry γ tf V c, (K0 * V * ∑ i ∈ near A P.H 0 t (bigRadius N V) c (γ t),
          ‖f t i‖ / V + (2 * K0 * V) * sk_D1 ζ P A γ V c t +
          ∑ c' ∈ (st_ctr V' M).filter (fun c' => ‖c - c'‖ ≤ V'),
            (if t < st_T1 P A entry γ tf V' c' then sk_Wf ζ P A γ V' c' t else 0)) =
      K0 * V * budgetE A P.H 0 V c γ f 0 (st_T1 P A entry γ tf V c) +
        (2 * K0 * V) * budgetD ζ P.ε A P.H 0 V c γ 0 (st_T1 P A entry γ tf V c) +
        ∫ t in (0 : ℝ)..st_T1 P A entry γ tf V c, ∑ c' ∈ (st_ctr V' M).filter (fun c' => ‖c - c'‖ ≤ V'),
          (if t < st_T1 P A entry γ tf V' c' then sk_Wf ζ P A γ V' c' t else 0) := by
    rw [intervalIntegral.integral_add ((hEI.add hDI)) hWsum, intervalIntegral.integral_add hEI hDI,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    try rfl
  have hfin : ∫ t in (0 : ℝ)..st_T1 P A entry γ tf V c, (∑ i ∈ near A P.H 0 t (bigRadius N V) c (γ t),
      ∑ j ∈ (near A P.H 0 t (bigRadius N V) c (γ t)).erase i,
        mu (‖(γ t i).1 - (γ t j).1‖ / P.ε) * (‖f t i‖ + ∑ l ∈ A.erase i, Sparse.pairF ζ P.ε (γ t) i l))
      ≤ K0 * V * budgetE A P.H 0 V c γ f 0 (st_T1 P A entry γ tf V c) +
        (2 * K0 * V) * budgetD ζ P.ε A P.H 0 V c γ 0 (st_T1 P A entry γ tf V c) +
        ∑ c' ∈ (st_ctr V' M).filter (fun c' => ‖c - c'‖ ≤ V'),
          ∫ t in (0 : ℝ)..st_T1 P A entry γ tf V' c', sk_Wf ζ P A γ V' c' t := by
    have h1 := hmono.trans_eq hsplit
    linarith [hWle, h1]
  unfold budgetB
  exact mul_le_mul_of_nonneg_left hfin hpre

end ChaosF.Proofs
