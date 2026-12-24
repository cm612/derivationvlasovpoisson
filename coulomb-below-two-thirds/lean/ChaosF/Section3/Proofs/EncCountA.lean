module

public import ChaosF.Section3.Proofs.EncGeom
public import ChaosF.Section3.Proofs.EncLevel
public import ChaosF.Section3.Proofs.HistoryCont
public import ChaosF.Section3.Proofs.RegBootVel

/-! # Part F, Section 3: the test function at the triggering centre, as an integral over the current set (prefix `ec_`)

For an encounter entry `α`, the sum over the labels `i` of the set `before α` of the test functions at the entry time `t_α`
is at least one (`ec_one`), and is the integral over `[0, t_α]` of the sum of the derivatives `ec_gi` over the labels already
entered (`ec_one_le_int`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

/-- The derivative of the test function of the label `i` along the flow, as a function of time. -/
noncomputable def ec_gi (D : Block N) (Hs Wr : ℝ) (c : Phase) (i : Fin N) (u : ℝ) : ℝ :=
  ec_G Hs Wr c (Sparse.mark Hs 0 u (D.γ u i)) u (charge N • ∑ l ∈ Finset.univ.erase i, coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u l).1))

/-- The derivative `ec_gi` is continuous on `[0, tf]`. -/
lemma ec_g_cont (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (i : Fin N) (Hs Wr : ℝ) (c : Phase) :
    ContinuousOn (ec_gi D Hs Wr c i) (Icc 0 D.tf) := by
  have hX : ∀ u ∈ Icc 0 D.tf, HasDerivWithinAt (fun u => (D.γ u i).1) ((D.γ u i).2) (Icc 0 D.tf) u :=
    fun u hu => hD.system.position i (Finset.mem_univ _) u hu
  have hV : ∀ u ∈ Icc 0 D.tf, HasDerivWithinAt (fun u => (D.γ u i).2) (charge N • ∑ l ∈ Finset.univ.erase i,
      coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u l).1)) (Icc 0 D.tf) u :=
    fun u hu => (hD.system.velocity i (Finset.mem_univ _) u hu).congr_deriv (by simp)
  have hY : ContinuousOn (fun u => Wr⁻¹ • (Sparse.mark Hs 0 u (D.γ u i) - c)) (Icc 0 D.tf) :=
    fun u hu => (((ec_mark_deriv (Hs := Hs) hX hV hu).sub_const c).const_smul Wr⁻¹).continuousWithinAt
  have hfd : ContinuousOn (fun u => fderiv ℝ ec_theta (Wr⁻¹ • (Sparse.mark Hs 0 u (D.γ u i) - c))) (Icc 0 D.tf) :=
    (ec_theta_contDiff.continuous_fderiv (by norm_num)).comp_continuousOn hY
  have hq : ContinuousOn (fun u : ℝ => -(u / Hs)) (Icc 0 D.tf) := (continuousOn_id.div_const Hs).neg
  have ha := rbv_force_cont hD hN i
  have hpair : ContinuousOn (fun u => ((-(u / Hs) • (charge N • ∑ l ∈ Finset.univ.erase i,
      coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u l).1)), charge N • ∑ l ∈ Finset.univ.erase i,
      coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u l).1)) : Phase)) (Icc 0 D.tf) :=
    (hq.smul ha).prodMk ha
  have hW : ContinuousOn (fun u => Wr⁻¹ • ((-(u / Hs) • (charge N • ∑ l ∈ Finset.univ.erase i,
      coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u l).1)), charge N • ∑ l ∈ Finset.univ.erase i,
      coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u l).1)) : Phase)) (Icc 0 D.tf) :=
    hpair.const_smul Wr⁻¹
  unfold ec_gi ec_G
  exact hfd.clm_apply hW

/-- An indicator-type piece is interval integrable when the underlying function is continuous. -/
lemma ec_ite_int {g : ℝ → ℝ} {e tα : ℝ} (htα : 0 ≤ tα) (hg : ContinuousOn g (Icc 0 tα)) :
    IntervalIntegrable (fun u => if e < u then g u else 0) volume 0 tα := by
  have heq : (fun u => if e < u then g u else 0) = Set.indicator (Ioi e) g := by
    funext u
    by_cases h : e < u
    · simp [Set.indicator, h]
    · simp [Set.indicator, h]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le htα, heq]
  exact ((hg.integrableOn_Icc).mono_set Ioc_subset_Icc_self).indicator measurableSet_Ioi

/-- A zero test function at distance more than `10 Wr` from the centre. -/
lemma ec_theta_zero_of_far {Wr : ℝ} (hWr : 0 < Wr) {c w : Phase} (h : 10 * Wr < ‖w - c‖) :
    ec_theta (Wr⁻¹ • (w - c)) = 0 := by
  apply ec_theta_zero
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hWr).le, inv_mul_eq_div, le_div_iff₀ hWr]
  linarith

/-- The value of the test function at the entry time of a label of `before α` is the integral over `[0, t_α]` of
the derivatives of the labels entered strictly before the time. -/
lemma ec_piece {D : Block N} {H : Entries N} (hH : H.IsHistory D) (hD : D.Physical T pad f) (hpad : D.tf < pad)
    {Cf cf C c : ℝ} {m : ℕ} (hC : ChaosData T pad Cf cf f) (hRB : H.RegularBounds D f C c m) (hN : 2 ≤ N)
    (hN0 : 16 * sc eds N + 8 * |Cf| * sc eH N ≤ sc eWr N / 100) {α : ℕ} (hα : α < H.len) {jα : Fin N}
    (hjα : jα ∈ D.grp (H.rep α)) {i : Fin N} (hi : i ∈ H.before D α) :
    ec_theta ((sc eWr N)⁻¹ • (Sparse.mark (sc eH N) 0 (H.time α) (D.γ (H.time α) i) - Sparse.mark (sc eH N) 0 0 (D.γ 0 jα)))
      = ∫ u in (0 : ℝ)..H.time α, (if H.entry D i < u then ec_gi D (sc eH N) (sc eWr N)
          (Sparse.mark (sc eH N) 0 0 (D.γ 0 jα)) i u else 0) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hWr : 0 < sc eWr N := Real.rpow_pos_of_pos hNpos _
  have htα : H.time α ∈ Icc 0 D.tf := hH.range α hα
  have hetα : H.entry D i ≤ H.time α := ec_entry_before_le hH hD hα hi
  have he0 : 0 ≤ H.entry D i := entry_nonneg D (htα.1.trans htα.2) H hH.range i
  have he : H.entry D i ∈ Icc 0 D.tf := ⟨he0, hetα.trans htα.2⟩
  have hint : ∫ u in H.entry D i..H.time α, ec_gi D (sc eH N) (sc eWr N)
      (Sparse.mark (sc eH N) 0 0 (D.γ 0 jα)) i u =
      ec_theta ((sc eWr N)⁻¹ • (Sparse.mark (sc eH N) 0 (H.time α) (D.γ (H.time α) i) - Sparse.mark (sc eH N) 0 0 (D.γ 0 jα)))
        - ec_theta ((sc eWr N)⁻¹ • (Sparse.mark (sc eH N) 0 (H.entry D i) (D.γ (H.entry D i) i) - Sparse.mark (sc eH N) 0 0 (D.γ 0 jα))) :=
    ec_phys_integral D hD hN i (sc eH N) (sc eWr N) _ he htα hetα
  have hz := ec_zero hH hD hpad hC hRB hN hN0 hα hjα hi
  have hθe := ec_theta_zero_of_far hWr hz
  have hI : IntervalIntegrable (fun u => if H.entry D i < u then ec_gi D (sc eH N) (sc eWr N)
      (Sparse.mark (sc eH N) 0 0 (D.γ 0 jα)) i u else 0) volume 0 (H.time α) :=
    ec_ite_int htα.1 ((ec_g_cont D hD hN i _ _ _).mono (Icc_subset_Icc le_rfl htα.2))
  have hI1 : IntervalIntegrable (fun u => if H.entry D i < u then ec_gi D (sc eH N) (sc eWr N)
      (Sparse.mark (sc eH N) 0 0 (D.γ 0 jα)) i u else 0) volume 0 (H.entry D i) :=
    hI.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc) (by rw [Set.uIcc_of_le htα.1]; exact ⟨he0, hetα⟩))
  have hI2 : IntervalIntegrable (fun u => if H.entry D i < u then ec_gi D (sc eH N) (sc eWr N)
      (Sparse.mark (sc eH N) 0 0 (D.γ 0 jα)) i u else 0) volume (H.entry D i) (H.time α) :=
    hI.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le htα.1]; exact ⟨he0, hetα⟩) (Set.right_mem_uIcc))
  have hz0 : ∫ u in (0 : ℝ)..H.entry D i, (if H.entry D i < u then ec_gi D (sc eH N) (sc eWr N)
      (Sparse.mark (sc eH N) 0 0 (D.γ 0 jα)) i u else 0) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_, intervalIntegral.integral_zero]
    intro u hu
    rw [Set.uIcc_of_le he0] at hu
    dsimp only
    rw [if_neg (not_lt.2 hu.2)]
  have hpiece : ∫ u in H.entry D i..H.time α, (if H.entry D i < u then ec_gi D (sc eH N) (sc eWr N)
      (Sparse.mark (sc eH N) 0 0 (D.γ 0 jα)) i u else 0) =
      ∫ u in H.entry D i..H.time α, ec_gi D (sc eH N) (sc eWr N) (Sparse.mark (sc eH N) 0 0 (D.γ 0 jα)) i u := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall fun u hu => ?_
    rw [Set.uIoc_of_le hetα] at hu
    rw [if_pos hu.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2, hz0, zero_add, hpiece, hint, hθe, sub_zero]

/-- Before the entry `α`, the labels entered by the time `u < t_α` are exactly the current set `cur u`. -/
lemma ec_cur_eq {D : Block N} {H : Entries N} (hH : H.IsHistory D) (hD : D.Physical T pad f) {α : ℕ} (hα : α < H.len)
    {u : ℝ} (hu0 : 0 ≤ u) (hu : u < H.time α) :
    (H.before D α).filter (fun i => H.entry D i ≤ u) = H.cur D u := by
  ext x
  constructor
  · intro hmem
    rw [Finset.mem_filter] at hmem
    obtain ⟨hx, hle⟩ := hmem
    simp only [Entries.before, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range] at hx
    simp only [Entries.cur, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
    rcases hx with hO | ⟨a, ha, hxa⟩
    · exact Or.inl hO
    · by_cases hOx : x ∈ D.O
      · exact Or.inl hOx
      · obtain ⟨k, hk, hxk, htk⟩ := ec_entry_witness hD hOx hle (hu.le.trans (hH.range α hα).2)
        exact Or.inr ⟨k, ⟨hk, htk⟩, hxk⟩
  · intro hx
    simp only [Entries.cur, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range] at hx
    rcases hx with hO | ⟨k, ⟨hkl, htk⟩, hxk⟩
    · rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · simp only [Entries.before, Finset.mem_union]
        exact Or.inl hO
      · unfold Entries.entry
        rw [if_pos hO]
        exact hu0
    · have hkα : k < α := by
        by_contra h
        push_neg at h
        have := hH.mono α k h hkl
        linarith
      rw [Finset.mem_filter]
      refine ⟨?_, (ec_entry_le hH hD hkl hxk).trans htk⟩
      simp only [Entries.before, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
      exact Or.inr ⟨k, lt_min hkα hkl, hxk⟩

/-- **The test functions at the entry time of the triggering centre.** For an encounter entry `α` with triggering label
`jα`, the sum over the labels of `before α` of the test functions at `t_α` is at least one, and it is the integral over
`[0, t_α]` of the sum of the derivatives over the labels entered by the time `u`. -/
lemma ec_one_le_int {D : Block N} {H : Entries N} (hH : H.IsHistory D) (hD : D.Physical T pad f) (hpad : D.tf < pad)
    {Cf cf C c : ℝ} {m : ℕ} (hC : ChaosData T pad Cf cf f) (hRB : H.RegularBounds D f C c m) (hN : 2 ≤ N)
    (hN0 : 16 * sc eds N + 8 * |Cf| * sc eH N ≤ sc eWr N / 100)
    (hN1 : 10 * sc ehe N ≤ sc eH N * sc eWr N / 100) {α : ℕ} (hα : α < H.len) {jα : Fin N}
    (hjα : jα ∈ D.grp (H.rep α)) (hEnc : Entries.EncRule D (H.before D α) (H.time α) jα) :
    1 ≤ ∫ u in (0 : ℝ)..H.time α, ∑ i ∈ (H.before D α).filter (fun i => H.entry D i ≤ u),
      ec_gi D (sc eH N) (sc eWr N) (Sparse.mark (sc eH N) 0 0 (D.γ 0 jα)) i u := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hWr : 0 < sc eWr N := Real.rpow_pos_of_pos hNpos _
  have htα : H.time α ∈ Icc 0 D.tf := hH.range α hα
  obtain ⟨i₀, hi₀, hr⟩ := ec_one hH hD hpad hC hRB hN hN0 hN1 hα hjα hEnc
  have hθ0 : ec_theta ((sc eWr N)⁻¹ • (Sparse.mark (sc eH N) 0 (H.time α) (D.γ (H.time α) i₀) -
      Sparse.mark (sc eH N) 0 0 (D.γ 0 jα))) = 1 := by
    apply ec_theta_one
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hWr).le, inv_mul_le_iff₀ hWr]
    linarith
  have hsum : (1 : ℝ) ≤ ∑ i ∈ H.before D α, ec_theta ((sc eWr N)⁻¹ • (Sparse.mark (sc eH N) 0 (H.time α) (D.γ (H.time α) i) -
      Sparse.mark (sc eH N) 0 0 (D.γ 0 jα))) := by
    calc (1 : ℝ) = _ := hθ0.symm
      _ ≤ _ := Finset.single_le_sum (f := fun i => ec_theta ((sc eWr N)⁻¹ • (Sparse.mark (sc eH N) 0 (H.time α)
          (D.γ (H.time α) i) - Sparse.mark (sc eH N) 0 0 (D.γ 0 jα)))) (fun i _ => (ec_theta_range _).1) hi₀
  have hF : ((fun i => H.entry D i) '' ((H.before D α : Finset (Fin N)) : Set (Fin N))).Finite :=
    (Finset.finite_toSet _).image _
  have hae : ∀ᵐ u ∂(volume : Measure ℝ), u ∉ (fun i => H.entry D i) '' ((H.before D α : Finset (Fin N)) : Set (Fin N)) :=
    (measure_eq_zero_iff_ae_notMem).1 (hF.measure_zero volume)
  calc (1 : ℝ) ≤ _ := hsum
    _ = ∑ i ∈ H.before D α, ∫ u in (0 : ℝ)..H.time α, (if H.entry D i < u then ec_gi D (sc eH N) (sc eWr N)
          (Sparse.mark (sc eH N) 0 0 (D.γ 0 jα)) i u else 0) :=
        Finset.sum_congr rfl fun i hi => ec_piece hH hD hpad hC hRB hN hN0 hα hjα hi
    _ = ∫ u in (0 : ℝ)..H.time α, ∑ i ∈ H.before D α, (if H.entry D i < u then ec_gi D (sc eH N) (sc eWr N)
          (Sparse.mark (sc eH N) 0 0 (D.γ 0 jα)) i u else 0) :=
        (intervalIntegral.integral_finsetSum fun i hi => ec_ite_int htα.1
          ((ec_g_cont D hD hN i _ _ _).mono (Icc_subset_Icc le_rfl htα.2))).symm
    _ = _ := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hae] with u hu _
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i hi
        have hne : H.entry D i ≠ u := fun h => hu ⟨i, Finset.mem_coe.2 hi, h⟩
        by_cases hlt : H.entry D i < u
        · rw [if_pos hlt, if_pos hlt.le]
        · rw [if_neg hlt, if_neg (fun h => hlt (lt_of_le_of_ne h hne))]

end ChaosF.Proofs
