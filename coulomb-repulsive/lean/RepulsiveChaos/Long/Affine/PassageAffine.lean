module
public import RepulsiveChaos.Long.Affine.PassageAffineAux

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Classical

/-- (PB4) Passage affine budget: for a clean long retained passage the frame-weighted excursion
difference is bounded by the group costs of its centres (`groupChi` times the label costs) plus the angle
costs. Proof: chain of laws along the passage with slope-corrected directions (`slope_chain_w`), PB3 at the
two endpoints, PB2 at each link, `frameChi_passage_le` / `frameChi_le_groupChi` for the weights. -/
theorem passage_affine_bound (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ (P : CoordinateProj d) H s rho, (d = 1 ∨ d = 2) → LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ObservationLower p a H s c fam →
    ∀ (tests : FrameTests d), tests.Valid →
    (∀ b ∈ tests.frames, ‖frameVec b‖ ≤ (p.N:ℝ)^(p.D+2)) →
    ∀ (i j : Fin n) (e : ℝ × ℝ), i < j → retainedExcursion a H s rho i j e → longPassage p a H s i e →
      cleanLong p a H s i j e →
      excursionAffine a P H tests i j e ≤
        C * (logScale p.N) ^ A * ∑ q ∈ Finset.univ.filter (fun q => samePassage (fam.centre q) i j e),
          ∑ b ∈ tests.frames, groupChi p a H s fam (centreKey p a H s (fam.centre q)) b *
            (heightUnit (centreKey p a H s (fam.centre q)).scale *
              (groupLabelCost p a P H s fam (centreKey p a H s (fam.centre q)) b (tests.test b) (fam.centre q).anchor +
               groupLabelCost p a P H s fam (centreKey p a H s (fam.centre q)) b (tests.test b) (fam.centre q).companion)) +
        C * ∑ q ∈ Finset.univ.filter (fun q => samePassage (fam.centre q) i j e), angleCost p a H s c (fam.centre q) := by
  obtain ⟨C2, A2, hC2, hA2, N2, hPB2⟩ := slope_switch_cost D Delta sigma B c hD hDelta hσ hσ' hB hc
  obtain ⟨C7, A7, hC7, hA7, N7, hGS⟩ := gap_group_slopes D Delta sigma B c hD hDelta hσ hσ' hB hc
  obtain ⟨CF, hCF, NF, hFS⟩ := group_chi_frame_sum D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨NC, hFC⟩ := frameChi_le_groupChi D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨NT, hTI⟩ := tentpoint_time_interior D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨NB, hBall⟩ := groupBary_ball D Delta sigma B c hD hDelta hσ hσ' hB hc
  obtain ⟨Nl, hLaw⟩ := centre_laws_w D Delta sigma B c hD hDelta hσ hσ' hB hc
  have hE := Real.exp_pos 1
  refine ⟨4 * Real.exp 1 * C7 + 3 * Real.exp 1 * C2 + Real.exp 1 * CF, max A2 A7,
    ?_, le_max_of_le_left hA2, N2 + N7 + NF + NC + NT + NB + Nl + 2, ?_⟩
  · have h1 := mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) hE) hC7
    have h2 := mul_pos (mul_pos (by norm_num : (0:ℝ) < 3) hE) hC2
    have h3 := mul_pos hE hCF
    linarith
  intro n d p a hfix hN full P H s rho hd hLD fam hfam hobs tests htv hframes i j e hij hret hlp hcl
  have hN2 : N2 ≤ p.N := le_trans (by omega) hN
  have hN7 : N7 ≤ p.N := le_trans (by omega) hN
  have hNF : NF ≤ p.N := le_trans (by omega) hN
  have hNC : NC ≤ p.N := le_trans (by omega) hN
  have hNT : NT ≤ p.N := le_trans (by omega) hN
  have hNB : NB ≤ p.N := le_trans (by omega) hN
  have hNl : Nl ≤ p.N := le_trans (by omega) hN
  have h2N : 2 ≤ p.N := le_trans (by omega) hN
  have hL1 : 1 ≤ logScale p.N := one_le_logScale_of h2N
  set L := logScale p.N with hLdef
  set A := max A2 A7 with hAdef
  have hLA2 : L ^ A2 ≤ L ^ A := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  have hLA7 : L ^ A7 ≤ L ^ A := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_right _ _)
  have hLA0 : 0 ≤ L ^ A := Real.rpow_nonneg (by linarith) _
  have hLDp : StressData p a ∧ full.Valid p a ∧ speedScale p H ∧ s ∈ Icc 0 p.T ∧
      rho ∈ Icc (1/2:ℝ) 1 ∧ negativeTentBudget p a full H s rho := hLD
  have hsd := hLDp.1
  have hH0 : 0 < H := speedScale_pos hLDp.2.2.1
  have hρ : (1/2:ℝ) ≤ rho := hLDp.2.2.2.2.1.1
  -- the retained excursion endpoints
  have hdeep := hret.1
  obtain ⟨h0e, h12, hT, hr1, hr2, -, -⟩ := hdeep
  have he1 : e.1 ∈ Icc 0 (H * s) := ⟨h0e, by linarith⟩
  have he2 : e.2 ∈ Icc 0 (H * s) := ⟨by linarith, hT⟩
  have hij1 : scaledR a H e.1 i j = rho := hr1
  have hij2 : scaledR a H e.2 i j = rho := hr2
  have hne : i ≠ j := ne_of_lt hij
  have hn1 : ‖scaledN a H e.1 i j‖ = 1 := scaledN_unit_of_mem p a hsd hH0 hLDp.2.2.2.1 e.1 he1 i j hne
  have hn2 : ‖scaledN a H e.2 i j‖ = 1 := scaledN_unit_of_mem p a hsd hH0 hLDp.2.2.2.1 e.2 he2 i j hne
  obtain ⟨m, hm2, seq, hinj, hcover, hfirst, hlast, hchain⟩ := hfam.2.2 i j e hij hret hlp hcl
  have hsp : ∀ r : Fin m, (fam.centre (seq r)).anchor = i ∧ (fam.centre (seq r)).companion = j ∧
      (fam.centre (seq r)).passage = e := fun r => (hcover (seq r)).2 ⟨r, rfl⟩
  have hsp' : ∀ r : Fin m, samePassage (fam.centre (seq r)) i j e := fun r => (hcover (seq r)).2 ⟨r, rfl⟩
  have hlaw := hLaw p a hfix hNl full H s rho hLD fam hfam hobs
  obtain ⟨μ, hprob, hunit, h0, hmu, hlinks, hangles⟩ :=
    passage_mu p a H s c fam i j e m hm2 seq hsp hfirst hlast hchain hlaw
  haveI : ∀ t, IsProbabilityMeasure (μ t) := hprob
  -- keys, times, tent points, labels
  have hKmem : ∀ r : Fin m, centreKey p a H s (fam.centre (seq r)) ∈ groupKeys p a H s fam :=
    fun r => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have htime : ∀ r : Fin m, (fam.centre (seq r)).time ∈ Icc e.1 e.2 := by
    intro r
    have h := (hfam.2.1 (seq r)).2.2.2.2
    rw [(hsp r).2.2] at h
    exact h
  have htentS : ∀ r : Fin m, (i, (fam.centre (seq r)).time) ∈
      groupTentPoints p a H s fam (centreKey p a H s (fam.centre (seq r))) :=
    fun r => mem_tent_of p a H s fam (seq r) i _ (hsp r).1 (time_mem_centreTimes _)
  have htentP : ∀ r r' : Fin m, r'.val = r.val + 1 → (i, (fam.centre (seq r)).time) ∈
      groupTentPoints p a H s fam (centreKey p a H s (fam.centre (seq r'))) :=
    fun r r' hrr => mem_tent_of p a H s fam (seq r') i _ (hsp r').1
      (prev_mem_centreTimes _ _ (hchain r r' hrr).2.2)
  have hint : ∀ r : Fin m, (fam.centre (seq r)).time ∈
      groupInterior p a H s fam (centreKey p a H s (fam.centre (seq r))) :=
    fun r => hTI p a hfix hNT full H s rho hLDp fam hfam _ (hKmem r) _ (htentS r)
  have hlabI : ∀ r : Fin m, i ∈ groupLabels p a H s fam (centreKey p a H s (fam.centre (seq r))) :=
    fun r => label_mem_group p a H s fam (seq r) i (Or.inl (hsp r).1.symm)
  have hlabJ : ∀ r : Fin m, j ∈ groupLabels p a H s fam (centreKey p a H s (fam.centre (seq r))) :=
    fun r => label_mem_group p a H s fam (seq r) j (Or.inr (hsp r).2.1.symm)
  have hIm : ∀ r : Fin m, MeasurableSet (groupInterior p a H s fam (centreKey p a H s (fam.centre (seq r)))) :=
    fun r => by unfold groupInterior; exact measurableSet_Icc
  have hκ : 0 ≤ metricKappa p := by unfold metricKappa; positivity
  have hm0 : 0 < m := by omega
  obtain ⟨r0, hr0⟩ : ∃ r0 : Fin m, r0.val = 0 := ⟨⟨0, hm0⟩, rfl⟩
  obtain ⟨rl, hrl⟩ : ∃ rl : Fin m, rl.val = m - 1 := ⟨⟨m - 1, by omega⟩, rfl⟩
  have hr0rl : r0 ≠ rl := by
    intro h; rw [h] at hr0; omega
  have hE0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hUpos : ∀ r : Fin m, 0 < heightUnit (centreKey p a H s (fam.centre (seq r))).scale :=
    fun r => by unfold heightUnit; positivity
  have hmn0 : ∀ b : Frame, 0 ≤ min (frameChi a H e.1 b i) (frameChi a H e.2 b i) :=
    fun b => le_min (velocityWeight_nonneg _) (velocityWeight_nonneg _)
  have hmn : ∀ b : Frame, ∀ r : Fin m,
      min (frameChi a H e.1 b i) (frameChi a H e.2 b i) ≤
        Real.exp 1 * groupChi p a H s fam (centreKey p a H s (fam.centre (seq r))) b := by
    intro b r
    have h1 := frameChi_passage_le p a hsd H s hLDp.2.2.1 hLDp.2.2.2.1 i j e hcl he1 he2
      (fam.centre (seq r)).time (htime r) b
    have h2 := hFC p a hfix hNC full H s rho hLD fam hfam _ (hKmem r) b i (hlabI r) _ (hint r)
    exact le_trans (min_le_left _ _) (le_trans h1 (mul_le_mul_of_nonneg_left h2 hE0.le))
  have hGnn : ∀ b : Frame, ∀ r : Fin m,
      0 ≤ groupChi p a H s fam (centreKey p a H s (fam.centre (seq r))) b := by
    intro b r
    have h := le_trans (hmn0 b) (hmn b r)
    exact (mul_nonneg_iff_of_pos_left hE0).1 h
  have hgl : ∀ (b : Frame) (φ : Space (d+1) → ℝ), ConvexLip φ → ∀ (r : Fin m) (x : Fin n),
      0 ≤ groupLabelCost p a P H s fam (centreKey p a H s (fam.centre (seq r))) b φ x :=
    fun b φ hφ r x => groupLabelCost_nonneg p a P H s fam _ b φ hφ x hsd hH0 (hIm r) hκ (hUpos r)
  obtain ⟨Ang, hAng⟩ : ∃ Ang : ℝ, Ang = ∑ r : Fin m, angleCost p a H s c (fam.centre (seq r)) :=
    ⟨_, rfl⟩
  have hAng0 : 0 ≤ Ang := by
    rw [hAng]; exact Finset.sum_nonneg (fun r _ => angleCost_nonneg p a H s c (fam.centre (seq r)))
  have hAngF := hangles.trans hAng.symm
  -- slopes chosen in each group, for each frame
  have hkey : ∀ b ∈ tests.frames, ∃ ξ : Fin m → Space (d+1),
      (∀ r, ξ r ∈ groupSlopes p a P H s c fam (centreKey p a H s (fam.centre (seq r))) b (tests.test b)) ∧
      (∀ r, ‖ξ r‖ ≤ 1) := by
    intro b hb
    have hφ := (htv b hb).1
    have hne : ∀ r : Fin m, ∃ x, x ∈ groupSlopes p a P H s c fam (centreKey p a H s (fam.centre (seq r)))
        b (tests.test b) := fun r => (supportSlopes_compact hφ _).1
    choose ξ hξ using hne
    refine ⟨ξ, hξ, fun r => ?_⟩
    have h1 := (supportSlopes_compact hφ (groupBary p a P H s c fam
      (centreKey p a H s (fam.centre (seq r))) b)).2.2 (hξ r)
    simpa using h1
  -- the weights of the frame sum
  have hPWnn' : ∀ b ∈ tests.frames, ∀ r : Fin m,
      0 ≤ passageWeight p a P H s fam (centreKey p a H s (fam.centre (seq r))) b (tests.test b) i j := by
    intro b hb r
    unfold passageWeight
    have hφ : ConvexLip (tests.test b) := (htv b hb).1
    exact mul_nonneg (hGnn b r) (mul_nonneg (hUpos r).le
      (add_nonneg (hgl b _ hφ r i) (hgl b _ hφ r j)))
  have hframe : ∀ b ∈ tests.frames,
      min (frameChi a H e.1 b i) (frameChi a H e.2 b i) *
        (∫ u in Icc (0:ℝ) 1, ‖excursionVector a P H e.2 b (tests.test b) i j u -
          excursionVector a P H e.1 b (tests.test b) i j u‖) ≤
      (4 * Real.exp 1 * C7 + 3 * Real.exp 1 * C2) * L ^ A * ∑ r : Fin m,
        passageWeight p a P H s fam (centreKey p a H s (fam.centre (seq r))) b (tests.test b) i j +
      min (frameChi a H e.1 b i) (frameChi a H e.2 b i) * Ang := by
    intro b hb
    obtain ⟨ξ, hξS, hξN⟩ := hkey b hb
    have hφ : ConvexLip (tests.test b) := (htv b hb).1
    have hbnd := hframes b hb
    have hm0b := hmn0 b
    obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℝ, ∀ k, Y k =
        heightUnit (centreKey p a H s (fam.centre (seq (chainIdx m hm0 k)))).scale *
          groupLabelCost p a P H s fam (centreKey p a H s (fam.centre (seq (chainIdx m hm0 k))))
            b (tests.test b) i := ⟨_, fun k => rfl⟩
    have hYnn : ∀ k, 0 ≤ Y k := fun k => by
      rw [hY k]; exact mul_nonneg (hUpos _).le (hgl b (tests.test b) hφ _ i)
    obtain ⟨y, hy⟩ : ∃ y : ℕ → ℝ, ∀ k, y k =
        groupChi p a H s fam (centreKey p a H s (fam.centre (seq (chainIdx m hm0 k)))) b * Y k :=
      ⟨_, fun k => rfl⟩
    have hynn : ∀ k, 0 ≤ y k := fun k => by rw [hy k]; exact mul_nonneg (hGnn b _) (hYnn k)
    obtain ⟨sl, hsl⟩ : ∃ sl : ℕ → Space (d+1), ∀ t, sl t = ξ (chainIdx m hm0 (t-1)) :=
      ⟨_, fun t => rfl⟩
    have hsl1 : ∀ t, ‖sl t‖ ≤ 1 := fun t => by rw [hsl t]; exact hξN _
    have hsl0 : sl 0 = ξ r0 := by
      rw [hsl 0]; congr 1; apply Fin.ext; show min (0 - 1) (m - 1) = r0.val; omega
    have hslm : sl m = ξ rl := by
      rw [hsl m]; congr 1; apply Fin.ext; show min (m - 1) (m - 1) = rl.val; omega
    have hdiff : ∀ t, sl (t+1) - sl t = ξ (chainIdx m hm0 t) - ξ (chainIdx m hm0 (t-1)) :=
      fun t => by rw [hsl (t+1), hsl t, Nat.add_sub_cancel]
    have hT0 : (fam.centre (seq r0)).time = e.1 := (hfirst r0 hr0).1
    have hTm : (fam.centre (seq rl)).time = e.2 := hlast rl (by omega)
    have g0i := hGS p a hfix hN7 full P H s rho hd hLD fam hfam hobs _ (hKmem r0) b hbnd
      (tests.test b) hφ i (hlabI r0) _ (hint r0) (ξ r0) (hξS r0)
    have g0j := hGS p a hfix hN7 full P H s rho hd hLD fam hfam hobs _ (hKmem r0) b hbnd
      (tests.test b) hφ j (hlabJ r0) _ (hint r0) (ξ r0) (hξS r0)
    have gmi := hGS p a hfix hN7 full P H s rho hd hLD fam hfam hobs _ (hKmem rl) b hbnd
      (tests.test b) hφ i (hlabI rl) _ (hint rl) (ξ rl) (hξS rl)
    have gmj := hGS p a hfix hN7 full P H s rho hd hLD fam hfam hobs _ (hKmem rl) b hbnd
      (tests.test b) hφ j (hlabJ rl) _ (hint rl) (ξ rl) (hξS rl)
    rw [hT0] at g0i g0j
    rw [hTm] at gmi gmj
    have hB0 := hBall p a hfix hNB full P H s rho hLD fam hfam hobs _ (hKmem r0) b hbnd
    have hBl := hBall p a hfix hNB full P H s rho hLD fam hfam hobs _ (hKmem rl) b hbnd
    -- one link of the chain
    have hlink : ∀ t, t < m → ∫ v, |inner ℝ (spaceTimeVector 0 (projection P v)) (sl (t+1) - sl t)| ∂(μ t)
        ≤ C2 * L ^ A2 * (Y t + Y (t-1)) := by
      intro t ht
      rw [hdiff t]
      rcases Nat.eq_zero_or_pos t with h0t | htpos
      · subst h0t
        have e0 : chainIdx m hm0 (0 - 1) = chainIdx m hm0 0 := rfl
        rw [e0, sub_self]
        simp only [inner_zero_right, abs_zero, integral_zero]
        exact mul_nonneg (mul_nonneg hC2.le (Real.rpow_nonneg (by linarith) _))
          (add_nonneg (hYnn 0) (hYnn (0 - 1)))
      · have hμt := hlinks (chainIdx m hm0 (t-1)) t
          (by rw [chainIdx_val_of_lt hm0 (show t - 1 < m by omega)]; omega) ht
        have hz1 := htentP (chainIdx m hm0 (t-1)) (chainIdx m hm0 t)
          (by rw [chainIdx_val_of_lt hm0 (show t - 1 < m by omega), chainIdx_val_of_lt hm0 ht]; omega)
        have hz2 := htentS (chainIdx m hm0 (t-1))
        rw [hμt, hY t, hY (t-1)]
        exact hPB2 p a hfix hN2 full P H s rho hd hLD fam hfam hobs b hbnd (tests.test b) hφ _
          (hKmem (chainIdx m hm0 t)) _ (hKmem (chainIdx m hm0 (t-1))) _ hz1 hz2 _
          (hξS (chainIdx m hm0 t)) _ (hξS (chainIdx m hm0 (t-1)))
    have hPWnn : ∀ r : Fin m, 0 ≤ passageWeight p a P H s fam (centreKey p a H s (fam.centre (seq r)))
        b (tests.test b) i j := by
      intro r; unfold passageWeight
      exact mul_nonneg (hGnn b r) (mul_nonneg (hUpos r).le
        (add_nonneg (hgl b _ hφ r i) (hgl b _ hφ r j)))
    have hSy : ∑ t ∈ Finset.range m, y t ≤ ∑ r : Fin m,
        passageWeight p a P H s fam (centreKey p a H s (fam.centre (seq r))) b (tests.test b) i j := by
      rw [← Fin.sum_univ_eq_sum_range (fun t => y t) m]
      apply Finset.sum_le_sum
      intro r _
      show y r.val ≤ _
      rw [hy, hY, chainIdx_of_val hm0 r]
      unfold passageWeight
      apply mul_le_mul_of_nonneg_left _ (hGnn b r)
      apply mul_le_mul_of_nonneg_left _ (hUpos r).le
      linarith [hgl b (tests.test b) hφ r j]
    have hLinkS : min (frameChi a H e.1 b i) (frameChi a H e.2 b i) *
        (∑ t ∈ Finset.range m, ∫ v, |inner ℝ (spaceTimeVector 0 (projection P v)) (sl (t+1) - sl t)| ∂(μ t))
        ≤ 3 * Real.exp 1 * C2 * L ^ A * ∑ r : Fin m,
          passageWeight p a P H s fam (centreKey p a H s (fam.centre (seq r))) b (tests.test b) i j := by
      rw [Finset.mul_sum]
      have hX : 0 ≤ C2 * L ^ A2 := mul_nonneg hC2.le (Real.rpow_nonneg (by linarith) _)
      have hs1 : ∑ t ∈ Finset.range m, min (frameChi a H e.1 b i) (frameChi a H e.2 b i) *
          ∫ v, |inner ℝ (spaceTimeVector 0 (projection P v)) (sl (t+1) - sl t)| ∂(μ t)
          ≤ ∑ t ∈ Finset.range m, C2 * L ^ A2 * (Real.exp 1 * y t + Real.exp 1 * y (t-1)) := by
        apply Finset.sum_le_sum
        intro t ht
        have ht' : t < m := Finset.mem_range.1 ht
        calc min (frameChi a H e.1 b i) (frameChi a H e.2 b i) *
              ∫ v, |inner ℝ (spaceTimeVector 0 (projection P v)) (sl (t+1) - sl t)| ∂(μ t)
            ≤ min (frameChi a H e.1 b i) (frameChi a H e.2 b i) * (C2 * L ^ A2 * (Y t + Y (t-1))) :=
              mul_le_mul_of_nonneg_left (hlink t ht') hm0b
          _ ≤ C2 * L ^ A2 * (Real.exp 1 * y t + Real.exp 1 * y (t-1)) := by
              rw [hy t, hy (t-1)]
              exact link_term_le (hmn b (chainIdx m hm0 t)) (hmn b (chainIdx m hm0 (t-1)))
                (hYnn t) (hYnn (t-1)) hX
      have hs2 : ∑ t ∈ Finset.range m, C2 * L ^ A2 * (Real.exp 1 * y t + Real.exp 1 * y (t-1))
          = C2 * L ^ A2 * Real.exp 1 * ∑ t ∈ Finset.range m, (y t + y (t-1)) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring
      have hs3 := mul_le_mul_of_nonneg_left (sum_shift_pos y hynn m (by omega))
        (mul_nonneg hX hE0.le)
      have hsy0 : 0 ≤ ∑ t ∈ Finset.range m, y t := Finset.sum_nonneg (fun t _ => hynn t)
      calc ∑ t ∈ Finset.range m, min (frameChi a H e.1 b i) (frameChi a H e.2 b i) *
            ∫ v, |inner ℝ (spaceTimeVector 0 (projection P v)) (sl (t+1) - sl t)| ∂(μ t)
          ≤ ∑ t ∈ Finset.range m, C2 * L ^ A2 * (Real.exp 1 * y t + Real.exp 1 * y (t-1)) := hs1
        _ = C2 * L ^ A2 * Real.exp 1 * ∑ t ∈ Finset.range m, (y t + y (t-1)) := hs2
        _ ≤ C2 * L ^ A2 * Real.exp 1 * (3 * ∑ t ∈ Finset.range m, y t) := hs3
        _ ≤ C2 * L ^ A * Real.exp 1 * (3 * ∑ t ∈ Finset.range m, y t) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hLA2 hC2.le) hE0.le) (by linarith)
        _ ≤ C2 * L ^ A * Real.exp 1 * (3 * ∑ r : Fin m,
              passageWeight p a P H s fam (centreKey p a H s (fam.centre (seq r))) b (tests.test b) i j) :=
              mul_le_mul_of_nonneg_left (by linarith [hSy]) (mul_nonneg (mul_nonneg hC2.le
                (Real.rpow_nonneg (by linarith) _)) hE0.le)
        _ = 3 * Real.exp 1 * C2 * L ^ A * ∑ r : Fin m,
              passageWeight p a P H s fam (centreKey p a H s (fam.centre (seq r))) b (tests.test b) i j := by
              ring
    -- endpoint estimates
    have hE0' := endpoint_weight_le (hmn b r0) (hm0b) hE0.le (hGnn b r0) hC7.le
      (Real.rpow_nonneg (by linarith) _) hLA7 (hUpos r0).le (hgl b (tests.test b) hφ r0 i)
      (hgl b (tests.test b) hφ r0 j)
    have hE1' := endpoint_weight_le (hmn b rl) (hm0b) hE0.le (hGnn b rl) hC7.le
      (Real.rpow_nonneg (by linarith) _) hLA7 (hUpos rl).le (hgl b (tests.test b) hφ rl i)
      (hgl b (tests.test b) hφ rl j)
    have hfr := frame_passage_bound a P H s rho b (tests.test b) (htv b hb) i j e m μ hunit h0 hmu
      Ang (hangles.trans hAng.symm) sl hsl1 (frameCenter a P H b)
      (groupBary p a P H s c fam (centreKey p a H s (fam.centre (seq r0))) b)
      (groupBary p a P H s c fam (centreKey p a H s (fam.centre (seq rl))) b) (metricRadius p) hB0 hBl
      (by rw [hsl0]; exact hξS r0) (by rw [hslm]; exact hξS rl) _ _ _ _
      (hsl0 ▸ g0i) (hsl0 ▸ g0j) (hslm ▸ gmi)
      (hslm ▸ gmj) hρ hij1 hij2 hn1 hn2
    have hsum := two_endpoints_le_sum hm0 hm2 _ hPWnn r0 rl hr0rl
    exact frame_combine hm0b hfr hE0' hE1' hLinkS hsum hLA0 (le_of_lt hE0) hC7.le
  -- assembly over the frames
  have hsumb : ∑ b ∈ tests.frames, min (frameChi a H e.1 b i) (frameChi a H e.2 b i) ≤
      Real.exp 1 * CF := by
    calc ∑ b ∈ tests.frames, min (frameChi a H e.1 b i) (frameChi a H e.2 b i)
        ≤ ∑ b ∈ tests.frames, Real.exp 1 * groupChi p a H s fam (centreKey p a H s (fam.centre (seq r0))) b :=
          Finset.sum_le_sum (fun b _ => hmn b r0)
      _ = Real.exp 1 * ∑ b ∈ tests.frames, groupChi p a H s fam (centreKey p a H s (fam.centre (seq r0))) b := by
          rw [Finset.mul_sum]
      _ ≤ Real.exp 1 * CF := mul_le_mul_of_nonneg_left
          (hFS p a hfix hNF full H s rho hLD fam hfam _ (hKmem r0) tests.frames) hE0.le
  have hAngS : 0 ≤ Ang := hAng0
  have hcomb : ∑ b ∈ tests.frames, min (frameChi a H e.1 b i) (frameChi a H e.2 b i) *
        (∫ u in Icc (0:ℝ) 1, ‖excursionVector a P H e.2 b (tests.test b) i j u -
          excursionVector a P H e.1 b (tests.test b) i j u‖) ≤
      (4 * Real.exp 1 * C7 + 3 * Real.exp 1 * C2) * L ^ A * ∑ r : Fin m,
        ∑ b ∈ tests.frames, passageWeight p a P H s fam (centreKey p a H s (fam.centre (seq r))) b (tests.test b) i j
        + Real.exp 1 * CF * Ang := by
    have hswap : ∑ b ∈ tests.frames, ∑ r : Fin m,
        passageWeight p a P H s fam (centreKey p a H s (fam.centre (seq r))) b (tests.test b) i j =
        ∑ r : Fin m, ∑ b ∈ tests.frames,
        passageWeight p a P H s fam (centreKey p a H s (fam.centre (seq r))) b (tests.test b) i j :=
      Finset.sum_comm
    calc ∑ b ∈ tests.frames, min (frameChi a H e.1 b i) (frameChi a H e.2 b i) *
          (∫ u in Icc (0:ℝ) 1, ‖excursionVector a P H e.2 b (tests.test b) i j u -
            excursionVector a P H e.1 b (tests.test b) i j u‖)
        ≤ ∑ b ∈ tests.frames, ((4 * Real.exp 1 * C7 + 3 * Real.exp 1 * C2) * L ^ A * ∑ r : Fin m,
            passageWeight p a P H s fam (centreKey p a H s (fam.centre (seq r))) b (tests.test b) i j +
            min (frameChi a H e.1 b i) (frameChi a H e.2 b i) * Ang) := Finset.sum_le_sum hframe
      _ = (4 * Real.exp 1 * C7 + 3 * Real.exp 1 * C2) * L ^ A * ∑ b ∈ tests.frames, ∑ r : Fin m,
            passageWeight p a P H s fam (centreKey p a H s (fam.centre (seq r))) b (tests.test b) i j +
          (∑ b ∈ tests.frames, min (frameChi a H e.1 b i) (frameChi a H e.2 b i)) * Ang := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_mul]
      _ ≤ (4 * Real.exp 1 * C7 + 3 * Real.exp 1 * C2) * L ^ A * ∑ b ∈ tests.frames, ∑ r : Fin m,
            passageWeight p a P H s fam (centreKey p a H s (fam.centre (seq r))) b (tests.test b) i j +
          Real.exp 1 * CF * Ang := by
            have := mul_le_mul_of_nonneg_right hsumb hAngS
            linarith
      _ = _ := by rw [hswap]
  have hGA : ∑ q ∈ Finset.univ.filter (fun q => samePassage (fam.centre q) i j e),
        ∑ b ∈ tests.frames, groupChi p a H s fam (centreKey p a H s (fam.centre q)) b *
          (heightUnit (centreKey p a H s (fam.centre q)).scale *
            (groupLabelCost p a P H s fam (centreKey p a H s (fam.centre q)) b (tests.test b) (fam.centre q).anchor +
             groupLabelCost p a P H s fam (centreKey p a H s (fam.centre q)) b (tests.test b) (fam.centre q).companion))
      = ∑ r : Fin m, ∑ b ∈ tests.frames,
        passageWeight p a P H s fam (centreKey p a H s (fam.centre (seq r))) b (tests.test b) i j := by
    refine (sum_filter_passage fam i j e m seq hinj hcover hsp' _).trans ?_
    apply Finset.sum_congr rfl; intro r _
    apply Finset.sum_congr rfl; intro b _
    simp only [(hsp r).1, (hsp r).2.1]
    rfl
  have hGB : ∑ q ∈ Finset.univ.filter (fun q => samePassage (fam.centre q) i j e), angleCost p a H s c (fam.centre q)
      = Ang := by
    rw [hAng]; exact sum_filter_passage fam i j e m seq hinj hcover hsp' (fun q => angleCost p a H s c (fam.centre q))
  unfold excursionAffine
  rw [hGA, hGB]
  have e1 : (4 * Real.exp 1 * C7 + 3 * Real.exp 1 * C2 + Real.exp 1 * CF) * L ^ A *
      ∑ r : Fin m, ∑ b ∈ tests.frames, passageWeight p a P H s fam (centreKey p a H s (fam.centre (seq r))) b (tests.test b) i j
      = (4 * Real.exp 1 * C7 + 3 * Real.exp 1 * C2) * L ^ A * ∑ r : Fin m, ∑ b ∈ tests.frames,
          passageWeight p a P H s fam (centreKey p a H s (fam.centre (seq r))) b (tests.test b) i j
        + Real.exp 1 * CF * L ^ A * ∑ r : Fin m, ∑ b ∈ tests.frames,
          passageWeight p a P H s fam (centreKey p a H s (fam.centre (seq r))) b (tests.test b) i j := by ring
  have e2 : (4 * Real.exp 1 * C7 + 3 * Real.exp 1 * C2 + Real.exp 1 * CF) * Ang
      = (4 * Real.exp 1 * C7 + 3 * Real.exp 1 * C2) * Ang + Real.exp 1 * CF * Ang := by ring
  have hX0 : 0 ≤ Real.exp 1 * CF * L ^ A * ∑ r : Fin m, ∑ b ∈ tests.frames,
      passageWeight p a P H s fam (centreKey p a H s (fam.centre (seq r))) b (tests.test b) i j := by
    apply mul_nonneg (mul_nonneg (mul_nonneg hE0.le hCF.le) hLA0)
    exact Finset.sum_nonneg (fun r _ => Finset.sum_nonneg (fun b hb => hPWnn' b hb r))
  have hA0 : 0 ≤ (4 * Real.exp 1 * C7 + 3 * Real.exp 1 * C2) * Ang :=
    mul_nonneg (by have := mul_pos hE0 hC7; have := mul_pos hE0 hC2; linarith) hAngS
  linarith [hcomb, e1, e2, hX0, hA0]

end RepulsiveChaos
