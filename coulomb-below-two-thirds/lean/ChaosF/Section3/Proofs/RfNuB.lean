module

public import ChaosF.Section3.Proofs.RfNuA

/-! # Part F, Section 3: `refine:nu`, the boxes of one slab (FILE RfNuB, prefix `rf_nu_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 S3.Entries MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The boxes of one slab along a piece `[p₁,p₂]` of a path `x, v`. -/
lemma rf_nu_slab : ∃ C : ℝ, 0 < C ∧ ∀ (ε U w a σ p₁ p₂ L δ R J0m : ℝ) (𝒞 : Finset cp_Lat)
    (x v : ℝ → Pos) (X V Xd : cp_Lat → ℝ → Pos) (G : ℝ → ℝ) (s : Finset ℝ),
    0 < ε → 0 < U → 0 < w → 0 < a → 1 ≤ L → p₁ ≤ p₂ → σ ≤ p₁ → p₂ ≤ σ + a → p₂ - p₁ ≤ δ →
    ContinuousOn x (Icc p₁ p₂) → ContinuousOn v (Icc p₁ p₂) →
    (∀ u ∈ Ioo p₁ p₂, HasDerivAt x (v u) u) →
    MonotoneOn G (Icc p₁ p₂) → (∀ u ∈ Icc p₁ p₂, ∀ u' ∈ Icc p₁ p₂, ‖v u - v u'‖ ≤ |G u - G u'|) →
    (∀ u ∈ Icc p₁ p₂, 0 ≤ G u ∧ G u ≤ J0m * w / 100) → 0 ≤ J0m → J0m * w ≤ U →
    L ^ 2 * w ≤ U / 16 →
    (∀ e ∈ 𝒞, Continuous (X e) ∧ Continuous (V e)) →
    (∀ u ∈ Ioo p₁ p₂, u ∉ s → ∀ e ∈ 𝒞, HasDerivAt (X e) (Xd e u) u ∧ ‖Xd e u - V e u‖ ≤ U / 128) →
    (∀ u ∈ Icc p₁ p₂, ∀ e ∈ 𝒞, U / 4 ≤ ‖w • (mx_pt e).2 - V e u‖ ∧ ‖w • (mx_pt e).2 - V e u‖ ≤ 8 * U) →
    (∀ e ∈ 𝒞, ∀ u ∈ Icc p₁ p₂, ∀ u' ∈ Icc p₁ p₂, ‖V e u - V e u'‖ ≤ U / 8) →
    (∀ u ∈ Icc p₁ p₂, ∀ e ∈ 𝒞, ‖x u - X e u‖ ≤ R) →
    Real.log (1 + 2 * R / ε) ≤ 200 * L → U * δ / ε * Real.exp (-L ^ 2 / 4) ≤ 1 →
    U * (∫ u in p₁..p₂, ∑ e ∈ 𝒞, cp_be a w σ u e (x u) (v u) / (ε + ‖x u - X e u‖)) ≤
      C * L ^ 13 * (1 + J0m) := by
  obtain ⟨Ct, hCt⟩ := mx_be_tail
  refine ⟨20000000000 + |Ct|, by positivity, ?_⟩
  intro ε U w a σ p₁ p₂ L δ R J0m 𝒞 x v X V Xd G s hε hU hw ha hL hp hσ hσ' hδ hx hv hxd hG hvG hGb hJ0 hJw hLw
    hXc hXd hpos hosc hR hlog htail
  set p : ℝ → Phase := fun u => ((a * w)⁻¹ • (x u - (u - σ) • v u), w⁻¹ • v u) with hp'
  have haw : 0 < a * w := mul_pos ha hw
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  -- the variation of the coordinates
  have hpvar : ∀ u ∈ Icc p₁ p₂, ∀ u' ∈ Icc p₁ p₂, ‖p u - p u'‖ ≤ 2 * |G u - G u'| / w := by
    have key : ∀ u ∈ Icc p₁ p₂, ∀ u' ∈ Icc p₁ p₂, u' ≤ u → ‖p u - p u'‖ ≤ 2 * |G u - G u'| / w := by
      intro u hu u' hu' huu
      have hsub : Icc u' u ⊆ Icc p₁ p₂ := Icc_subset_Icc hu'.1 hu.2
      have hGu : G u' ≤ G u := hG hu' hu huu
      set D : ℝ := |G u - G u'| with hD
      have hD0 : 0 ≤ D := abs_nonneg _
      have hDe : D = G u - G u' := abs_of_nonneg (sub_nonneg.2 hGu)
      have h1 : ‖v u - v u'‖ ≤ D := hvG u hu u' hu'
      have h2 : ‖x u - x u' - (u - u') • v u'‖ ≤ D * (u - u') := by
        have hvc : ContinuousOn v (uIcc u' u) := by rw [uIcc_of_le huu]; exact hv.mono hsub
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huu (hx.mono hsub)
          (fun y hy => hxd y ⟨lt_of_le_of_lt hu'.1 hy.1, lt_of_lt_of_le hy.2 hu.2⟩) hvc.intervalIntegrable
        have e : x u - x u' - (u - u') • v u' = ∫ y in u'..u, (v y - v u') := by
          rw [intervalIntegral.integral_sub hvc.intervalIntegrable intervalIntegrable_const, hftc,
            intervalIntegral.integral_const]
        rw [e]
        have hb : ∀ y ∈ uIoc u' u, ‖v y - v u'‖ ≤ D := by
          intro y hy
          rw [uIoc_of_le huu] at hy
          have hy' : y ∈ Icc p₁ p₂ := hsub ⟨hy.1.le, hy.2⟩
          refine (hvG y hy' u' hu').trans ?_
          rw [abs_of_nonneg (sub_nonneg.2 (hG hu' hy' hy.1.le)), hDe]
          exact sub_le_sub_right (hG hy' hu hy.2) _
        refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
        rw [abs_of_nonneg (sub_nonneg.2 huu)]
      have h3 : u - u' ≤ a := by linarith [hu.2, hu'.1]
      have h4 : 0 ≤ u - σ ∧ u - σ ≤ a := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have h5 : ‖(x u - (u - σ) • v u) - (x u' - (u' - σ) • v u')‖ ≤ 2 * a * D := by
        have e : (x u - (u - σ) • v u) - (x u' - (u' - σ) • v u') =
            (x u - x u' - (u - u') • v u') - (u - σ) • (v u - v u') := by module
        rw [e]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg h4.1]
        have A := h2.trans (mul_le_mul_of_nonneg_left h3 hD0)
        have B := mul_le_mul h4.2 h1 (norm_nonneg _) ha.le
        linarith
      simp only [hp', Prod.mk_sub_mk]
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · change ‖(a * w)⁻¹ • (x u - (u - σ) • v u) - (a * w)⁻¹ • (x u' - (u' - σ) • v u')‖ ≤ _
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 haw.le)]
        refine (mul_le_mul_of_nonneg_left h5 (inv_nonneg.2 haw.le)).trans (le_of_eq ?_)
        field_simp
      · change ‖w⁻¹ • v u - w⁻¹ • v u'‖ ≤ _
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hw.le), inv_mul_eq_div]
        exact div_le_div_of_nonneg_right (by linarith) hw.le
    intro u hu u' hu'
    rcases le_total u' u with h | h
    · exact key u hu u' hu' h
    · rw [norm_sub_rev, abs_sub_comm]; exact key u' hu' u hu h
  have hpc : ContinuousOn p (Icc p₁ p₂) := by
    refine ContinuousOn.prodMk ((continuous_const_smul _).comp_continuousOn (hx.sub ?_))
      ((continuous_const_smul _).comp_continuousOn hv)
    exact ContinuousOn.smul (f := fun u => u - σ) (continuousOn_id.sub continuousOn_const) hv
  have hbe : ∀ e u, cp_be a w σ u e (x u) (v u) = mx_be (p u - mx_pt e) := fun _ _ => rfl
  set F : cp_Lat → ℝ → ℝ := fun e u => cp_be a w σ u e (x u) (v u) / (ε + ‖x u - X e u‖) with hF
  have hden : ∀ e u, 0 < ε + ‖x u - X e u‖ := fun e u => by
    have := norm_nonneg (x u - X e u); linarith
  have hFc : ∀ e ∈ 𝒞, ContinuousOn (F e) (Icc p₁ p₂) := by
    intro e he
    refine ContinuousOn.div ?_ (continuousOn_const.add (hx.sub (hXc e he).1.continuousOn).norm)
      (fun u _ => (hden e u).ne')
    exact mx_be_contDiff.continuous.comp_continuousOn (hpc.sub continuousOn_const)
  have hFi : ∀ e ∈ 𝒞, IntervalIntegrable (F e) volume p₁ p₂ := fun e he => by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hp]; exact hFc e he
  -- the near boxes
  set Nr : Finset cp_Lat := 𝒞.filter (fun e => ∃ u ∈ Icc p₁ p₂, ‖p u - mx_pt e‖ ≤ L ^ 2) with hNr
  have hNsub : Nr ⊆ 𝒞 := Finset.filter_subset _ _
  have hcard : (Nr.card : ℝ) ≤ (1 + J0m) * (1000000 * L ^ 12) := by
    set K : ℕ := ⌊J0m / 50⌋₊ with hK
    set Fk : ℕ → Finset cp_Lat := fun k => 𝒞.filter (fun e => ∃ u ∈ Icc p₁ p₂,
      ⌊2 * G u / w⌋₊ = k ∧ ‖p u - mx_pt e‖ ≤ L ^ 2) with hFk
    have hsub : Nr ⊆ (Finset.range (K + 1)).biUnion Fk := by
      intro e he
      obtain ⟨he, u, hu, hn⟩ := Finset.mem_filter.1 he
      refine Finset.mem_biUnion.2 ⟨⌊2 * G u / w⌋₊, Finset.mem_range.2 (Nat.lt_succ_of_le ?_),
        Finset.mem_filter.2 ⟨he, u, hu, rfl, hn⟩⟩
      refine Nat.floor_mono ?_
      rw [div_le_iff₀ hw]
      have := (hGb u hu).2
      have e : J0m / 50 * w = 2 * (J0m * w / 100) := by ring
      rw [e]; linarith
    have hFkc : ∀ k, ((Fk k).card : ℝ) ≤ 1000000 * L ^ 12 := by
      intro k
      rcases (Fk k).eq_empty_or_nonempty with h0 | ⟨e0, he0⟩
      · rw [h0, Finset.card_empty, Nat.cast_zero]; positivity
      obtain ⟨-, u0, hu0, hk0, -⟩ := Finset.mem_filter.1 he0
      have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
      have h := rf_nu_lattice (p u0) (R := L ^ 2 + 1) (by linarith) (Fk k) (fun e he => by
        obtain ⟨-, u, hu, hk, hn⟩ := Finset.mem_filter.1 he
        have hfl : |G u0 - G u| ≤ w / 2 := by
          have a0 : 0 ≤ 2 * G u0 / w := div_nonneg (by linarith [(hGb u0 hu0).1]) hw.le
          have a1 : 0 ≤ 2 * G u / w := div_nonneg (by linarith [(hGb u hu).1]) hw.le
          have b1 := Nat.floor_le a0
          have b2 := Nat.lt_floor_add_one (2 * G u0 / w)
          have b3 := Nat.floor_le a1
          have b4 := Nat.lt_floor_add_one (2 * G u / w)
          rw [hk0] at b1 b2
          rw [hk] at b3 b4
          have c : |2 * G u0 / w - 2 * G u / w| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
          have e : 2 * G u0 / w - 2 * G u / w = (G u0 - G u) * (2 / w) := by ring
          have h2w : (0:ℝ) < 2 / w := by positivity
          rw [e, abs_mul, abs_of_pos h2w, ← le_div_iff₀ h2w] at c
          rwa [one_div_div] at c
        have h1 : ‖p u0 - p u‖ ≤ 1 := by
          refine (hpvar u0 hu0 u hu).trans ?_
          rw [div_le_one hw]; linarith
        have h2 := norm_sub_le_norm_sub_add_norm_sub (p u0) (p u) (mx_pt e)
        linarith)
      refine h.trans ?_
      have h10 : 5 * (L ^ 2 + 1) ≤ 10 * L ^ 2 := by linarith
      refine (pow_le_pow_left₀ (by positivity) h10 6).trans (le_of_eq ?_)
      ring
    have h1 : (Nr.card : ℝ) ≤ ∑ k ∈ Finset.range (K + 1), ((Fk k).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    refine h1.trans ((Finset.sum_le_sum fun k _ => hFkc k).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    push_cast
    have := Nat.floor_le (div_nonneg hJ0 (by norm_num : (0:ℝ) ≤ 50))
    rw [← hK] at this
    linarith
  -- one near box
  have hnear : ∀ e ∈ Nr, U * (∫ u in p₁..p₂, F e u) ≤ 12800 * L := by
    intro e he
    obtain ⟨he, u1, hu1, hn⟩ := Finset.mem_filter.1 he
    have hp1 : p₁ ∈ Icc p₁ p₂ := left_mem_Icc.2 hp
    set d : Pos := w • (mx_pt e).2 - V e p₁ with hd
    have hdlo : U / 4 ≤ ‖d‖ := (hpos p₁ hp1 e he).1
    have hdpos : 0 < ‖d‖ := lt_of_lt_of_le (by linarith) hdlo
    set e₀ : Pos := ‖d‖⁻¹ • d with he₀
    have he1 : ‖e₀‖ = 1 := by
      rw [he₀, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hdpos.ne']
    have hde : inner ℝ d e₀ = ‖d‖ := by
      rw [he₀, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    have hcs : ∀ y : Pos, -‖y‖ ≤ inner ℝ y e₀ := by
      intro y
      have h := abs_real_inner_le_norm y e₀
      rw [he1, mul_one] at h
      exact (abs_le.1 h).1
    have hve : ‖v u1 - w • (mx_pt e).2‖ ≤ w * L ^ 2 := by
      have h1 : ‖w⁻¹ • v u1 - (mx_pt e).2‖ ≤ L ^ 2 := by
        refine le_trans ?_ hn
        rw [Prod.norm_def]
        exact le_max_right _ _
      have e1 : v u1 - w • (mx_pt e).2 = w • (w⁻¹ • v u1 - (mx_pt e).2) := by
        rw [smul_sub, smul_inv_smul₀ hw.ne']
      rw [e1, norm_smul, Real.norm_of_nonneg hw.le]
      exact mul_le_mul_of_nonneg_left h1 hw.le
    obtain ⟨Cv, hCv⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
    obtain ⟨CV, hCV⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc p₁ p₂) (hXc e he).2.continuousOn
    have hline := rf_nu_line (ε := ε) (c := U / 32) (R := R) hp hε (by linarith) (fun u => x u - X e u)
      (fun u => v u - Xd e u) e₀ he1 s (hx.sub (hXc e he).1.continuousOn)
      (fun u hu hus => (hxd u hu).sub (hXd u hu hus e he).1)
      (fun u hu hus => by
        have hu' : u ∈ Icc p₁ p₂ := Ioo_subset_Icc_self hu
        have e1 : v u - Xd e u = (v u - w • (mx_pt e).2) + d + (V e p₁ - V e u) + (V e u - Xd e u) := by
          rw [hd]; abel
        have h1 : ‖v u - w • (mx_pt e).2‖ ≤ U / 100 + U / 16 := by
          have h2 := norm_sub_le_norm_sub_add_norm_sub (v u) (v u1) (w • (mx_pt e).2)
          have h3 : ‖v u - v u1‖ ≤ J0m * w / 100 := by
            refine (hvG u hu' u1 hu1).trans (abs_le.2 ⟨?_, ?_⟩)
            · linarith [(hGb u hu').1, (hGb u1 hu1).2]
            · linarith [(hGb u1 hu1).1, (hGb u hu').2]
          have h4 : w * L ^ 2 ≤ U / 16 := by rw [mul_comm]; exact hLw
          linarith
        have h2 : ‖V e p₁ - V e u‖ ≤ U / 8 := hosc e he p₁ hp1 u hu'
        have h3 : ‖V e u - Xd e u‖ ≤ U / 128 := by
          rw [norm_sub_rev]; exact (hXd u hu hus e he).2
        rw [e1, inner_add_left, inner_add_left, inner_add_left, hde]
        have a1 := hcs (v u - w • (mx_pt e).2)
        have a2 := hcs (V e p₁ - V e u)
        have a3 := hcs (V e u - Xd e u)
        linarith)
      (Cv + CV + U / 128)
      (fun u hu hus => by
        have hu' : u ∈ Icc p₁ p₂ := Ioo_subset_Icc_self hu
        have h1 := hCv u hu'
        have h2 := hCV u hu'
        have h3 := (hXd u hu hus e he).2
        have h4 := norm_le_insert' (Xd e u) (V e u)
        refine (norm_sub_le _ _).trans ?_
        linarith)
      (fun u hu => hR u hu e he)
    have h1 : (∫ u in p₁..p₂, F e u) ≤ ∫ u in p₁..p₂, (ε + ‖x u - X e u‖)⁻¹ := by
      refine intervalIntegral.integral_mono_on hp (hFi e he) ?_ (fun u _ => ?_)
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hp]
        exact (continuousOn_const.add (hx.sub (hXc e he).1.continuousOn).norm).inv₀
          (fun u _ => (hden e u).ne')
      · simp only [hF]
        rw [div_eq_mul_inv]
        refine mul_le_of_le_one_left (inv_nonneg.2 (hden e u).le) ?_
        rw [hbe]
        unfold mx_be
        rw [Real.exp_le_one_iff]
        exact neg_nonpos.2 (Real.sqrt_nonneg _)
    refine (mul_le_mul_of_nonneg_left (h1.trans hline) hU.le).trans ?_
    have e2 : U * (2 * Real.log (1 + 2 * R / ε) / (U / 32)) = 64 * Real.log (1 + 2 * R / ε) := by
      field_simp; ring
    rw [e2]
    linarith
  -- the far boxes
  have hfar : U * (∫ u in p₁..p₂, ∑ e ∈ 𝒞 \ Nr, F e u) ≤ |Ct| := by
    have hb : ∀ u ∈ Icc p₁ p₂, ∑ e ∈ 𝒞 \ Nr, F e u ≤ |Ct| * Real.exp (-L ^ 2 / 4) / ε := by
      intro u hu
      have h1 : ∑ e ∈ 𝒞 \ Nr, mx_be (p u - mx_pt e) ≤ |Ct| * Real.exp (-L ^ 2 / 4) := by
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => (mx_be_pos _).le))
          ((hCt (p u) 𝒞 (L ^ 2) (sq_nonneg _)).trans
            (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le))
        intro e he
        obtain ⟨he, hne⟩ := Finset.mem_sdiff.1 he
        refine Finset.mem_filter.2 ⟨he, le_of_not_ge fun h => hne (Finset.mem_filter.2 ⟨he, u, hu, h⟩)⟩
      refine le_trans ?_ (div_le_div_of_nonneg_right h1 hε.le)
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun e _ => ?_
      simp only [hF, hbe]
      exact div_le_div_of_nonneg_left (mx_be_pos _).le hε (le_add_of_nonneg_right (norm_nonneg _))
    have hsum : IntervalIntegrable (fun u => ∑ e ∈ 𝒞 \ Nr, F e u) volume p₁ p₂ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hp]
      exact continuousOn_finsetSum _ fun e he => hFc e (Finset.mem_sdiff.1 he).1
    have h1 := intervalIntegral.integral_mono_on hp hsum intervalIntegrable_const hb
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    refine (mul_le_mul_of_nonneg_left h1 hU.le).trans ?_
    have h2 : (p₂ - p₁) * (|Ct| * Real.exp (-L ^ 2 / 4) / ε) ≤ δ * (|Ct| * Real.exp (-L ^ 2 / 4) / ε) :=
      mul_le_mul_of_nonneg_right hδ (div_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hε.le)
    refine (mul_le_mul_of_nonneg_left h2 hU.le).trans ?_
    have e : U * (δ * (|Ct| * Real.exp (-L ^ 2 / 4) / ε)) = |Ct| * (U * δ / ε * Real.exp (-L ^ 2 / 4)) := by
      ring
    rw [e]
    exact mul_le_of_le_one_right (abs_nonneg _) htail
  -- sum
  have hsplit : (∫ u in p₁..p₂, ∑ e ∈ 𝒞, F e u) =
      (∫ u in p₁..p₂, ∑ e ∈ 𝒞 \ Nr, F e u) + ∑ e ∈ Nr, ∫ u in p₁..p₂, F e u := by
    rw [← intervalIntegral.integral_finsetSum (fun e he => hFi e (hNsub he)),
      ← intervalIntegral.integral_add]
    · refine intervalIntegral.integral_congr fun u _ => ?_
      exact (Finset.sum_sdiff hNsub).symm
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hp]
      exact continuousOn_finsetSum _ fun e he => hFc e (Finset.mem_sdiff.1 he).1
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hp]
      exact continuousOn_finsetSum _ fun e he => hFc e (hNsub he)
  change U * (∫ u in p₁..p₂, ∑ e ∈ 𝒞, F e u) ≤ _
  rw [hsplit, mul_add, Finset.mul_sum]
  have h1 : ∑ e ∈ Nr, U * (∫ u in p₁..p₂, F e u) ≤ (Nr.card : ℝ) * (12800 * L) := by
    refine (Finset.sum_le_sum hnear).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : (Nr.card : ℝ) * (12800 * L) ≤ 12800000000 * L ^ 13 * (1 + J0m) := by
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans (le_of_eq ?_)
    ring
  have h3 : |Ct| ≤ |Ct| * (L ^ 13 * (1 + J0m)) :=
    le_mul_of_one_le_right (abs_nonneg _) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL) (by linarith))
  have h4 : 0 ≤ L ^ 13 * (1 + J0m) := mul_nonneg (pow_nonneg hL0.le _) (by linarith)
  have e : (20000000000 + |Ct|) * L ^ 13 * (1 + J0m) =
      20000000000 * (L ^ 13 * (1 + J0m)) + |Ct| * (L ^ 13 * (1 + J0m)) := by ring
  rw [e]
  have e2 : 12800000000 * L ^ 13 * (1 + J0m) = 12800000000 * (L ^ 13 * (1 + J0m)) := by ring
  linarith [hfar]


end ChaosF.Proofs
