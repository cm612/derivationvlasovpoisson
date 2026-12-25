module

public import ChaosF.Section3.Proofs.RfNuB

/-! # Part F, Section 3: `refine:nu` (FILE RfNu, prefix `rf_nu_`)

On a cell of length `h τ0/16` with `h_i ≥ h` the velocity varies by at most `W/(100 max(1,h))`; on each slab the transported
coordinates stay within `O(J0 min(1,1/h))` of each other, so only `O(L^{12}(1+J0 min(1,1/h)))` boxes matter, and for each of them
one component of the relative velocity is `≳ U`, hence `∫ U/(ε+|X_i-X_j|) ≲ L`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 S3.Entries MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- At most `δ/a + 2` slabs of length `a` meet an interval of length `δ`. -/
lemma rf_nu_count (n : ℕ) {α a c δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) :
    (((Finset.range n).filter (fun m : ℕ => α + m * a ≤ c + δ ∧ c ≤ α + (m + 1) * a)).card : ℝ) ≤ δ / a + 2 := by
  set S := (Finset.range n).filter (fun m : ℕ => α + m * a ≤ c + δ ∧ c ≤ α + (m + 1) * a) with hS
  set lo : ℝ := (c - α) / a - 1 with hlo
  set hi : ℝ := (c + δ - α) / a with hhi
  have hsub : S.image (fun m : ℕ => (m : ℤ)) ⊆ Finset.Icc ⌈lo⌉ ⌊hi⌋ := by
    intro z hz
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hm
    refine Finset.mem_Icc.2 ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩
    · have : (c - α) / a ≤ (m : ℝ) + 1 := by rw [div_le_iff₀ ha]; linarith
      rw [hlo]; push_cast; linarith
    · rw [hhi, le_div_iff₀ ha]; push_cast; linarith
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Nat.cast_injective, Int.card_Icc] at h1
  have h2 : (⌊hi⌋ : ℝ) ≤ hi := Int.floor_le _
  have h3 : lo ≤ (⌈lo⌉ : ℝ) := Int.le_ceil _
  have e : hi - lo = δ / a + 1 := by rw [hhi, hlo]; field_simp; ring
  have h4 : 0 ≤ δ / a := div_nonneg hδ ha.le
  set z : ℤ := ⌊hi⌋ + 1 - ⌈lo⌉ with hz
  have hz' : (z : ℝ) ≤ δ / a + 2 := by rw [hz]; push_cast; linarith
  refine le_trans (Nat.cast_le.2 h1) ?_
  rcases le_total 0 z with h0 | h0
  · have e2 : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0
    rw [e2]; exact hz'
  · rw [Int.toNat_of_nonpos h0, Nat.cast_zero]; linarith

theorem rf_nu_piece : rf_nuStmt := by
  obtain ⟨C, hC, hS⟩ := rf_nu_slab
  refine ⟨3 * C + 5, by positivity, ?_⟩
  intro N ζ P A γ T H B J0 k C1 Ea ev Xm Vb K hζ hn hsys hγ hbox hH i hi h h0 hJ q hq
  obtain ⟨t, htc, htcen, hht⟩ := hq
  have hP := hn.par
  have hε := hP.ε_pos
  have hW := hP.W_pos
  have hτ0 : 0 < P.τ0 := div_pos hε hW
  set L := logScale N with hL
  have hL100 : 100 ≤ L := hn.logN
  have hL1 : 1 ≤ L := le_trans (by norm_num) hL100
  have hJ0 : 1 ≤ J0 := hn.one_le_J0
  have hU := hbox.U_pos
  have ha := hbox.a_pos
  have hwp := hbox.w_pos
  set M := max 1 B.U with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  set m1 := min 1 (1 / h) with hm1
  have hm10 : 0 ≤ m1 := le_min zero_le_one (div_nonneg zero_le_one h0.le)
  have hm11 : m1 ≤ 1 := min_le_left _ _
  set δ : ℝ := h * P.τ0 / 16 with hδ
  have hδ0 : 0 < δ := div_pos (mul_pos h0 hτ0) (by norm_num)
  set c : ℝ := q * δ with hc
  have hc1 : (q + 1 : ℝ) * δ = c + δ := by rw [hc]; ring
  obtain ⟨hQt, hQ0, hQT⟩ := rf_cell_sub hP h0 hJ htc htcen
  rw [← hδ, ← hc, hc1] at hQt
  rw [← hδ, ← hc] at hQ0
  rw [← hδ, hc1] at hQT
  have hcellQ : rf_cell P.τ0 h q ⊆ Icc c (c + δ) := by
    intro u hu
    unfold rf_cell at hu
    rw [← hδ, ← hc, hc1] at hu
    exact Ico_subset_Icc_self hu
  -- the velocity along the closed cell
  set g : ℝ → ℝ := fun u => ‖rf_acc ζ P.ε γ i u‖ with hg
  set G : ℝ → ℝ := fun u => ∫ s in c..u, g s with hG
  have hgi : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ T → IntervalIntegrable g volume x y := fun x y hx hxy hy =>
    rf_acc_int hζ hε hsys i hx hxy hy
  have hGsub : ∀ x ∈ Icc c (c + δ), ∀ y ∈ Icc c (c + δ), x ≤ y → G y - G x = ∫ s in x..y, g s := by
    intro x hx y hy hxy
    have e := intervalIntegral.integral_add_adjacent_intervals
      (hgi c x hQ0 hx.1 (hx.2.trans hQT)) (hgi x y (hQ0.trans hx.1) hxy (hy.2.trans hQT))
    simp only [hG]; linarith
  have hGmono : MonotoneOn G (Icc c (c + δ)) := by
    intro x hx y hy hxy
    have := hGsub x hx y hy hxy
    have h' : 0 ≤ ∫ s in x..y, g s := intervalIntegral.integral_nonneg hxy (fun _ _ => norm_nonneg _)
    linarith
  have hHr := hH.range i hi t htcen
  set Hi := H i t with hHi
  have hHpos : 0 < Hi := lt_of_lt_of_le one_pos hHr.1
  have hGtop : G (c + δ) ≤ J0 * m1 * B.w / 100 := by
    have hδH : δ ≤ Hi * P.τ0 / 2 := by
      have h1 : h * P.τ0 ≤ Hi * P.τ0 := mul_le_mul_of_nonneg_right hht hτ0.le
      have h2 : 0 ≤ h * P.τ0 := (mul_pos h0 hτ0).le
      rw [hδ]; linarith
    have hHJ : Hi * P.τ0 ≤ P.J * P.τ0 := mul_le_mul_of_nonneg_right hHr.2 hτ0.le
    have hHτ : 0 ≤ Hi * P.τ0 := (mul_pos hHpos hτ0).le
    have t1 : 3 * P.J * P.τ0 ≤ t := htcen.1
    have t2 : t ≤ T - 3 * P.J * P.τ0 := htcen.2
    have e3 : 3 * P.J * P.τ0 = 3 * (P.J * P.τ0) := by ring
    have hend := (Icc_subset_Icc_iff (le_add_of_nonneg_right hδ0.le)).1 hQt
    have h1 : G (c + δ) ≤ ∫ s in (t - Hi * P.τ0 / 2)..(t + Hi * P.τ0 / 2), g s := by
      refine intervalIntegral.integral_mono_interval ?_ (le_add_of_nonneg_right hδ0.le) ?_
        (Eventually.of_forall fun _ => norm_nonneg _) (hgi _ _ (by linarith) (by linarith) (by linarith))
      · have := hend.1
        have e : t - h * P.τ0 / 16 = t - δ := by rw [hδ]
        linarith
      · have := hend.2
        have e : t + h * P.τ0 / 16 = t + δ := by rw [hδ]
        linarith
    refine h1.trans ((hH.osc i hi t htcen).trans ?_)
    have e : J0 * m1 * B.w = P.W * m1 := by
      rw [hn.w_eq]; field_simp
    rw [e, ← hHi]
    have h2 : 1 / Hi ≤ m1 := le_min ((div_le_one hHpos).2 hHr.1) (one_div_le_one_div_of_le h0 hht)
    have e2 : P.W / (100 * Hi) = P.W * (1 / Hi) / 100 := by field_simp
    rw [e2]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hW.le) (by norm_num)
  have hGb : ∀ u ∈ Icc c (c + δ), 0 ≤ G u ∧ G u ≤ J0 * m1 * B.w / 100 := by
    intro u hu
    refine ⟨intervalIntegral.integral_nonneg hu.1 (fun _ _ => norm_nonneg _), ?_⟩
    exact (hGmono hu (right_mem_Icc.2 (le_add_of_nonneg_right hδ0.le)) hu.2).trans hGtop
  have hvG : ∀ u ∈ Icc c (c + δ), ∀ u' ∈ Icc c (c + δ), ‖(γ u i).2 - (γ u' i).2‖ ≤ |G u - G u'| := by
    have key : ∀ x ∈ Icc c (c + δ), ∀ y ∈ Icc c (c + δ), x ≤ y → ‖(γ y i).2 - (γ x i).2‖ ≤ |G y - G x| := by
      intro x hx y hy hxy
      rw [abs_of_nonneg (sub_nonneg.2 (hGmono hx hy hxy)), hGsub x hx y hy hxy]
      exact rf_vel_sub hζ hε hsys i (hQ0.trans hx.1) hxy (hy.2.trans hQT)
    intro u hu u' hu'
    rcases le_total u' u with h1 | h1
    · exact key u' hu' u hu h1
    · rw [norm_sub_rev, abs_sub_comm]; exact key u hu u' hu' h1
  -- the slabs which meet the cell
  set M1 := (Finset.range B.n).filter (fun m : ℕ => B.α + m * B.a ≤ c + δ ∧ c ≤ B.α + (m + 1) * B.a) with hM1'
  have hδa : δ / B.a ≤ M / 16 := by
    rw [div_le_iff₀ ha]
    have h1 : h * P.τ0 ≤ P.J * P.τ0 := mul_le_mul_of_nonneg_right hJ hτ0.le
    have h2 := hn.slabs
    rw [← hM] at h2
    have e : M / 16 * B.a = B.a * M / 16 := by ring
    rw [e, hδ]; linarith
  have hM1card : (M1.card : ℝ) ≤ δ / B.a + 2 := rf_nu_count B.n ha hδ0.le
  have hσ' : ∀ m ∈ B.M, B.σ' m ≤ B.α + (m + 1) * B.a := fun m _ => min_le_right _ _
  have hmem : ∀ m ∈ B.M, ∀ u, u ∈ Icc c (c + δ) → u ∈ Icc (B.σ m) (B.σ' m) → m ∈ M1 := by
    intro m hm u hu hu'
    refine Finset.mem_filter.2 ⟨hm, ?_, ?_⟩
    · exact le_trans hu'.1 hu.2
    · exact le_trans hu.1 (hu'.2.trans (hσ' m hm))
  have hM1B : M1 ⊆ B.M := Finset.filter_subset _ _
  -- the endpoints
  have hEc : ((B.E.filter (fun τ => τ ∈ rf_cell P.τ0 h q)).card : ℝ) ≤ 2 * (δ / B.a + 2) := by
    have hsub : B.E.filter (fun τ => τ ∈ rf_cell P.τ0 h q) ⊆ M1.image B.σ ∪ M1.image B.σ' := by
      intro τ hτ
      obtain ⟨hτE, hτc⟩ := Finset.mem_filter.1 hτ
      have hτQ := hcellQ hτc
      have hle : ∀ m ∈ B.M, B.σ m ≤ B.σ' m := fun m hm =>
        le_min (hbox.n_le m (Finset.mem_range.1 hm))
          (by unfold rf_Box.σ; rw [add_one_mul]; linarith)
      unfold rf_Box.E at hτE
      rcases Finset.mem_union.1 hτE with h1 | h1
      · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h1
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _
          (hmem m hm _ hτQ ⟨le_rfl, hle m hm⟩))
      · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h1
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _
          (hmem m hm _ hτQ ⟨hle m hm, le_rfl⟩))
    have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
    have h2 : ((B.E.filter (fun τ => τ ∈ rf_cell P.τ0 h q)).card : ℝ) ≤ (M1.card : ℝ) + M1.card := by
      exact_mod_cast h1
    linarith
  -- the density
  set F : ℕ → ℝ → ℝ := fun m u => B.U * ∑ e ∈ B.𝒞 m,
    cp_be B.a B.w (B.σ m) u e (γ u i).1 (γ u i).2 / (P.ε + ‖(γ u i).1 - B.X m e u‖) with hF
  set one : ℝ → ℝ := fun u => ∑ _m ∈ B.M.filter (fun m => u ∈ Ico (B.σ m) (B.σ' m)), B.a⁻¹ with hone
  have hf : ∀ u, rf_f P B γ i u = (∑ m ∈ B.M, (Ico (B.σ m) (B.σ' m)).indicator (F m) u) + one u := by
    intro u
    unfold rf_f cp_Qp
    rw [hone]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hu : u ∈ Ico (B.σ m) (B.σ' m)
    · rw [ite_eq_left hu, Set.indicator_of_mem hu]
      simp only [hF]
      have := hbox.s_pos.ne'
      field_simp
    · rw [ite_eq_right hu, Set.indicator_of_notMem hu]
  have hFc : ∀ m ∈ B.M, ContinuousOn (F m) (Icc c (c + δ)) := by
    intro m hm
    have hx : ContinuousOn (fun u => (γ u i).1) (Icc c (c + δ)) :=
      (rf_pos_contOn hsys i).mono (Icc_subset_Icc hQ0 hQT)
    have hv : ContinuousOn (fun u => (γ u i).2) (Icc c (c + δ)) :=
      (rf_vel_contOn hsys i).mono (Icc_subset_Icc hQ0 hQT)
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun e he => ContinuousOn.div ?_ ?_ ?_)
    · unfold cp_be
      refine mx_be_contDiff.continuous.comp_continuousOn (ContinuousOn.sub ?_ continuousOn_const)
      refine ContinuousOn.prodMk ((continuous_const_smul _).comp_continuousOn (hx.sub ?_))
        ((continuous_const_smul _).comp_continuousOn hv)
      exact ContinuousOn.smul (f := fun u => u - B.σ m) (continuousOn_id.sub continuousOn_const) hv
    · exact continuousOn_const.add (hx.sub (hbox.cont m hm e he).1.continuousOn).norm
    · intro u _
      have := norm_nonneg ((γ u i).1 - B.X m e u)
      exact (by linarith : 0 < P.ε + ‖(γ u i).1 - B.X m e u‖).ne'
  have hF0 : ∀ m u, 0 ≤ F m u := by
    intro m u
    refine mul_nonneg hU.le (Finset.sum_nonneg fun e _ => div_nonneg ?_ (add_nonneg hε.le (norm_nonneg _)))
    unfold cp_be; exact (mx_be_pos _).le
  set S := rf_cell P.τ0 h q ∩ Icc B.α B.β with hSd
  have hSm : MeasurableSet S := measurableSet_Ico.inter measurableSet_Icc
  have hSQ : S ⊆ Icc c (c + δ) := inter_subset_left.trans hcellQ
  have hSfin : volume S < ⊤ := lt_of_le_of_lt (measure_mono hSQ) measure_Icc_lt_top
  have hFS : ∀ m ∈ B.M, IntegrableOn ((Ico (B.σ m) (B.σ' m)).indicator (F m)) S := fun m hm =>
    ((hFc m hm).integrableOn_Icc.mono_set hSQ).indicator measurableSet_Ico
  have hone_le : ∀ u, 0 ≤ one u ∧ one u ≤ B.a⁻¹ := by
    intro u
    have hc1 : (B.M.filter (fun m => u ∈ Ico (B.σ m) (B.σ' m))).card ≤ 1 := by
      refine Finset.card_le_one.2 fun m hm m' hm' => ?_
      have h1 := (Finset.mem_filter.1 hm).2
      have h2 := (Finset.mem_filter.1 hm').2
      have key : ∀ x y : ℕ, u ∈ Ico (B.σ x) (B.σ' x) → u ∈ Ico (B.σ y) (B.σ' y) → ¬ x < y := by
        intro x y hx hy hxy
        have hxy' : (x:ℝ) + 1 ≤ y := by exact_mod_cast hxy
        have h3 : B.α + (x + 1) * B.a ≤ B.σ y := by
          unfold rf_Box.σ
          exact (add_le_add_iff_left _).2 (mul_le_mul_of_nonneg_right hxy' ha.le)
        exact absurd (lt_of_lt_of_le hx.2 (min_le_right _ _)) (not_lt.2 (h3.trans hy.1))
      exact le_antisymm (not_lt.1 (key m' m h2 h1)) (not_lt.1 (key m m' h1 h2))
    simp only [hone, Finset.sum_const, nsmul_eq_mul]
    refine ⟨mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.2 ha.le), ?_⟩
    exact mul_le_of_le_one_left (inv_nonneg.2 ha.le) (by exact_mod_cast hc1)
  have honem : Measurable one := by
    have e : one = fun u => ∑ m ∈ B.M, (Ico (B.σ m) (B.σ' m)).indicator (fun _ => B.a⁻¹) u := by
      funext u
      simp only [hone]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hu : u ∈ Ico (B.σ m) (B.σ' m)
      · rw [ite_eq_left hu, Set.indicator_of_mem hu]
      · rw [ite_eq_right hu, Set.indicator_of_notMem hu]
    rw [e]
    exact Finset.measurable_sum _ fun m _ => measurable_const.indicator measurableSet_Ico
  have honeS : IntegrableOn one S := by
    refine IntegrableOn.of_bound hSfin honem.aestronglyMeasurable B.a⁻¹ (Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (hone_le u).1]; exact (hone_le u).2
  have hvol : volume.real S ≤ δ := by
    refine (measureReal_mono hSQ measure_Icc_lt_top.ne).trans (le_of_eq ?_)
    rw [Real.volume_real_Icc_of_le (le_add_of_nonneg_right hδ0.le)]; ring
  have hI1 : (∫ u in S, one u) ≤ M / 16 := by
    have h1 := setIntegral_mono_on honeS (integrableOn_const hSfin.ne) hSm (fun u _ => (hone_le u).2)
    rw [setIntegral_const, smul_eq_mul] at h1
    refine h1.trans (le_trans ?_ hδa)
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hvol (inv_nonneg.2 ha.le)
  have hlog : Real.log (1 + 2 * (Xm + (N : ℝ) ^ 6) / P.ε) ≤ 200 * L := by
    have h1 := hn.logR
    rw [← hL] at h1
    have h0' : 0 ≤ 2 * (Xm + (N : ℝ) ^ 6) / P.ε :=
      div_nonneg (mul_nonneg (by norm_num) (add_nonneg hn.Xm_nn (by positivity))) hε.le
    have e : 2 * ((N : ℝ) ^ 6 + Xm) / P.ε = 2 * (Xm + (N : ℝ) ^ 6) / P.ε := by rw [add_comm]
    rw [e] at h1
    have h2 := Real.log_le_log (by linarith : (0:ℝ) < 1 + 2 * (Xm + (N : ℝ) ^ 6) / P.ε)
      (by linarith : 1 + 2 * (Xm + (N : ℝ) ^ 6) / P.ε ≤ 2 + 2 * (Xm + (N : ℝ) ^ 6) / P.ε)
    linarith
  have htail : B.U * δ / P.ε * Real.exp (-L ^ 2 / 4) ≤ 1 := by
    have h1 := hn.tail
    rw [← hL] at h1
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) h1
    have h2 : δ ≤ P.J * P.τ0 := by
      have h3 : h * P.τ0 ≤ P.J * P.τ0 := mul_le_mul_of_nonneg_right hJ hτ0.le
      have h4 : 0 ≤ h * P.τ0 := (mul_pos h0 hτ0).le
      rw [hδ]; linarith
    have e : B.U * P.J / P.W = B.U * (P.J * P.τ0) / P.ε := by
      unfold rf_Par.τ0; field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hU.le) hε.le
  set Z : ℝ := C * L ^ 13 * (1 + J0 * m1) with hZ
  have hJm : 0 ≤ J0 * m1 := mul_nonneg (by linarith) hm10
  have hZ0 : 0 ≤ Z := mul_nonneg (mul_nonneg hC.le (pow_nonneg (by linarith) _)) (by linarith)
  have hslab : ∀ m ∈ B.M, (∫ u in S, (Ico (B.σ m) (B.σ' m)).indicator (F m) u) ≤ if m ∈ M1 then Z else 0 := by
    intro m hm
    rw [setIntegral_indicator measurableSet_Ico]
    split_ifs with h1
    swap
    · have e : S ∩ Ico (B.σ m) (B.σ' m) = ∅ := by
        refine eq_empty_of_forall_notMem fun u hu => h1 (hmem m hm u (hSQ hu.1) (Ico_subset_Icc_self hu.2))
      rw [e, Measure.restrict_empty, integral_zero_measure]
    set p₁ := max c (B.σ m) with hp₁
    set p₂ := min (c + δ) (B.σ' m) with hp₂
    have hsub : S ∩ Ico (B.σ m) (B.σ' m) ⊆ Icc p₁ p₂ := fun u hu =>
      ⟨max_le (hSQ hu.1).1 hu.2.1, le_min (hSQ hu.1).2 hu.2.2.le⟩
    by_cases hp : p₁ ≤ p₂
    swap
    · have e : S ∩ Ico (B.σ m) (B.σ' m) = ∅ :=
        eq_empty_of_forall_notMem fun u hu => hp ((hsub hu).1.trans (hsub hu).2)
      rw [e, Measure.restrict_empty, integral_zero_measure]; exact hZ0
    have hQp : Icc p₁ p₂ ⊆ Icc c (c + δ) := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
    have h01 : 0 ≤ p₁ := hQ0.trans (le_max_left _ _)
    have h2T : p₂ ≤ T := (min_le_left _ _).trans hQT
    have h2 : (∫ u in S ∩ Ico (B.σ m) (B.σ' m), F m u) ≤ ∫ u in Icc p₁ p₂, F m u :=
      setIntegral_mono_set ((hFc m hm).mono hQp).integrableOn_Icc (Eventually.of_forall fun u => hF0 m u)
        (Eventually.of_forall hsub)
    refine h2.trans ?_
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hp]
    have e : (∫ u in p₁..p₂, F m u) = B.U * ∫ u in p₁..p₂, ∑ e ∈ B.𝒞 m,
        cp_be B.a B.w (B.σ m) u e (γ u i).1 (γ u i).2 / (P.ε + ‖(γ u i).1 - B.X m e u‖) :=
      intervalIntegral.integral_const_mul _ _
    rw [e]
    have hsub0 : Icc p₁ p₂ ⊆ Icc 0 T := Icc_subset_Icc h01 h2T
    refine hS P.ε B.U B.w B.a (B.σ m) p₁ p₂ L δ (Xm + (N : ℝ) ^ 6) (J0 * m1) (B.𝒞 m) (fun u => (γ u i).1)
      (fun u => (γ u i).2) (B.X m) (B.V m) (B.Xd m) G B.J hε hU hwp ha hL1 hp (le_max_right _ _)
      ?_ ?_ ((rf_pos_contOn hsys i).mono hsub0) ((rf_vel_contOn hsys i).mono hsub0) ?_
      (hGmono.mono hQp) (fun u hu u' hu' => hvG u (hQp hu) u' (hQp hu')) (fun u hu => hGb u (hQp hu)) hJm
      ?_ ?_ (hbox.cont m hm) ?_ ?_ ?_ ?_ hlog htail
    · refine (min_le_right _ _).trans ((hσ' m hm).trans (le_of_eq ?_))
      unfold rf_Box.σ; ring
    · have h3 : p₂ ≤ c + δ := min_le_left _ _
      have h4 : c ≤ p₁ := le_max_left _ _
      linarith
    · intro u hu
      have hu' : u ∈ Ioo 0 T := ⟨lt_of_le_of_lt h01 hu.1, lt_of_lt_of_le hu.2 h2T⟩
      exact (hsys.position i (Finset.mem_univ _) u (Ioo_subset_Icc_self hu')).hasDerivAt
        (Icc_mem_nhds hu'.1 hu'.2)
    · have e2 : J0 * m1 * B.w = P.W * m1 := by rw [hn.w_eq]; field_simp
      rw [e2]
      exact (mul_le_of_le_one_right hW.le hm11).trans hn.W_le_U
    · have := hn.Lw
      rw [← hL, ← hn.w_eq] at this
      exact this
    · intro u hu huJ e he
      have hu' : u ∈ Ioo 0 T := ⟨lt_of_le_of_lt h01 hu.1, lt_of_lt_of_le hu.2 h2T⟩
      obtain ⟨d1, -, -, d4⟩ := hbox.deriv u hu' huJ m hm e he
      refine ⟨d1, ?_⟩
      have h5 : 16 * 1 * ‖B.Xd m e u - B.V m e u‖ ≤ 16 * (100 * L) * ‖B.Xd m e u - B.V m e u‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) (norm_nonneg _)
      linarith
    · intro u hu e he
      have := hbox.pos u (hsub0 hu) m hm e he
      exact ⟨this.1, this.2.1⟩
    · intro e he u hu u' hu'
      exact hbox.osc u (hsub0 hu) u' (hsub0 hu') m hm e he
    · intro u hu e he
      refine (norm_sub_le _ _).trans (add_le_add ?_ (hbox.pos u (hsub0 hu) m hm e he).2.2)
      exact (norm_fst_le _).trans (hγ i u (hsub0 hu))
  -- sum
  have hmain : (∫ u in S, rf_f P B γ i u) ≤ (δ / B.a + 2) * Z + M / 16 := by
    have hsumI : IntegrableOn (fun u => ∑ m ∈ B.M, (Ico (B.σ m) (B.σ' m)).indicator (F m) u) S :=
      integrable_finsetSum _ hFS
    rw [setIntegral_congr_fun hSm (fun u _ => hf u), integral_add hsumI honeS, integral_finsetSum _ hFS]
    refine add_le_add ?_ hI1
    refine (Finset.sum_le_sum hslab).trans ?_
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hM1B, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hM1card hZ0
  unfold rf_nu
  rw [← hSd]
  refine (add_le_add hmain hEc).trans ?_
  have hL13 : 1 ≤ L ^ 13 := one_le_pow₀ hL1
  have hY : 1 ≤ L ^ 13 * (1 + J0 * m1) := one_le_mul_of_one_le_of_one_le hL13 (by linarith)
  have h1 : (δ / B.a + 2) * Z ≤ (3 * M) * Z := mul_le_mul_of_nonneg_right (by linarith) hZ0
  have h2 : M / 16 + 2 * (δ / B.a + 2) ≤ 5 * M := by linarith
  have h3 : 5 * M * 1 ≤ 5 * M * (L ^ 13 * (1 + J0 * m1)) :=
    mul_le_mul_of_nonneg_left hY (by linarith)
  have e : (3 * C + 5) * L ^ 13 * M * (1 + J0 * m1) = (3 * M) * Z + 5 * M * (L ^ 13 * (1 + J0 * m1)) := by
    rw [hZ]; ring
  rw [e]
  linarith


end ChaosF.Proofs
