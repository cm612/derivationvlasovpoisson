module

public import RieszChaos.ProofsB.SoftVisitBounds
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology

lemma crs_vlasovField_eq (α : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (w : Phase) :
    vlasovField α f t w = (w.2, rieszField α f t w.1) := rfl

lemma crs_snd_sub_le (a b : Phase) : ‖a.2 - b.2‖ ≤ ‖a - b‖ := by
  rw [← Prod.snd_sub]
  exact norm_snd_le _

lemma crs_fst_sub_le (a b : Phase) : ‖a.1 - b.1‖ ≤ ‖a - b‖ := by
  rw [← Prod.fst_sub]
  exact norm_fst_le _

lemma crs_field_bound {T0 : ℝ} {f : ℝ → Phase → ℝ} (hb : SoftProfileCoulomb T0 f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ softTimeInterval T0, ∀ x : Pos, ‖rieszField 2 f t x‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := hb.field_boundedLipschitz.bounded
  refine ⟨M, hM0, fun t ht x => ?_⟩
  have h := hM t ht ((x, (0 : Pos)) : Phase)
  simpa [kernelRieszField, rieszField, position] using h

lemma crs_vlasov_norm_le {T0 : ℝ} {f : ℝ → Phase → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t ∈ softTimeInterval T0, ∀ x : Pos, ‖rieszField 2 f t x‖ ≤ M)
    {t : ℝ} (ht : t ∈ softTimeInterval T0) (w : Phase) :
    ‖vlasovField 2 f t w‖ ≤ ‖w‖ + M := by
  rw [crs_vlasovField_eq, Prod.norm_def]
  apply max_le
  · have h1 : ‖w.2‖ ≤ ‖w‖ := norm_snd_le w
    show ‖w.2‖ ≤ ‖w‖ + M
    linarith
  · have h1 := hM t ht w.1
    show ‖rieszField 2 f t w.1‖ ≤ ‖w‖ + M
    linarith [norm_nonneg w]

lemma crs_vlasov_lip {T0 : ℝ} {f : ℝ → Phase → ℝ} {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ t ∈ softTimeInterval T0, ∀ x₁ x₂ : Pos,
      ‖rieszField 2 f t x₁ - rieszField 2 f t x₂‖ ≤ L * ‖x₁ - x₂‖)
    {t : ℝ} (ht : t ∈ softTimeInterval T0) (w w' : Phase) :
    ‖vlasovField 2 f t w - vlasovField 2 f t w'‖ ≤ (1 + L) * ‖w - w'‖ := by
  have hn := norm_nonneg (w - w')
  have hfst := crs_fst_sub_le w w'
  have hsnd := crs_snd_sub_le w w'
  have hE := hL t ht w.1 w'.1
  have heq : vlasovField 2 f t w - vlasovField 2 f t w' =
      (w.2 - w'.2, rieszField 2 f t w.1 - rieszField 2 f t w'.1) := by
    rw [crs_vlasovField_eq, crs_vlasovField_eq]
    rfl
  rw [heq, Prod.norm_def]
  apply max_le
  · show ‖w.2 - w'.2‖ ≤ (1 + L) * ‖w - w'‖
    nlinarith
  · show ‖rieszField 2 f t w.1 - rieszField 2 f t w'.1‖ ≤ (1 + L) * ‖w - w'‖
    nlinarith

lemma crs_flow_hasDeriv {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : SoftVlasovFrameFields T0 f Φ) {r : ℝ} (hr : r ∈ softTimeInterval T0) (z : Phase)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : r + t < T0) :
    HasDerivWithinAt (fun t' : ℝ => Φ (r + t') r z)
      (vlasovField 2 f (r + t) (Φ (r + t) r z)) (Ici t) t := by
  have hτ : r + t ∈ softTimeInterval T0 := ⟨by linarith [hr.1], htT.le⟩
  have hbase := svb_hasDerivWithinAt_Ici_of_profile (T0 := T0) (by linarith [hr.1, ht0]) htT
    (hΦ.deriv (r + t) hτ r hr z)
  have hlin : HasDerivWithinAt (fun t' : ℝ => r + t') 1 (Ici t) t := by
    simpa using ((hasDerivAt_id t).const_add r).hasDerivWithinAt
  have hmaps : MapsTo (fun t' : ℝ => r + t') (Ici t) (Ici (r + t)) := by
    intro t' ht'
    have h' : t ≤ t' := ht'
    show r + t ≤ r + t'
    linarith
  have hcomp := hbase.scomp t hlin hmaps
  convert hcomp using 1
  · funext t'
    rfl
  · simp

lemma crs_flow_diff_gronwall {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : SoftVlasovFrameFields T0 f Φ) {r s : ℝ} (hr : r ∈ softTimeInterval T0)
    (hs : s ∈ softTimeInterval T0) (hrs : r ≤ s) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ t ∈ softTimeInterval T0, ∀ x₁ x₂ : Pos,
      ‖rieszField 2 f t x₁ - rieszField 2 f t x₂‖ ≤ L * ‖x₁ - x₂‖)
    (z z' : Phase) :
    ∀ t ∈ Icc 0 (s - r), ‖Φ (r + t) r z - Φ (r + t) r z'‖ ≤ ‖z - z'‖ * Real.exp ((1 + L) * t) := by
  have hcont : ContinuousOn (fun t : ℝ => Φ (r + t) r z - Φ (r + t) r z') (Icc 0 (s - r)) :=
    (svb_trajectory_continuousOn hΦ hr hs hrs z).sub
      (svb_trajectory_continuousOn hΦ hr hs hrs z')
  have hderiv : ∀ x ∈ Ico (0 : ℝ) (s - r), HasDerivWithinAt
      (fun t : ℝ => Φ (r + t) r z - Φ (r + t) r z')
      (vlasovField 2 f (r + x) (Φ (r + x) r z) - vlasovField 2 f (r + x) (Φ (r + x) r z')) (Ici x) x := by
    intro x hx
    have hxT : r + x < T0 := by linarith [hs.2, hx.2]
    exact (crs_flow_hasDeriv hΦ hr z hx.1 hxT).sub (crs_flow_hasDeriv hΦ hr z' hx.1 hxT)
  have hbound : ∀ x ∈ Ico (0 : ℝ) (s - r),
      ‖vlasovField 2 f (r + x) (Φ (r + x) r z) - vlasovField 2 f (r + x) (Φ (r + x) r z')‖ ≤
        (1 + L) * ‖(Φ (r + x) r z - Φ (r + x) r z') - 0‖ + 0 := by
    intro x hx
    have hmem : r + x ∈ softTimeInterval T0 := by
      refine ⟨by linarith [hr.1, hx.1], ?_⟩
      linarith [hs.2, hx.2]
    have := crs_vlasov_lip hL0 hL hmem (Φ (r + x) r z) (Φ (r + x) r z')
    rw [sub_zero, add_zero]
    exact this
  have hstart : ‖(fun t : ℝ => Φ (r + t) r z - Φ (r + t) r z') 0‖ ≤ ‖z - z'‖ := by
    have h0 : Φ (r + 0) r z - Φ (r + 0) r z' = z - z' := by
      rw [add_zero, hΦ.identity r hr z, hΦ.identity r hr z']
    simp only [h0, le_refl]
  have hG := norm_le_gronwallBound_of_norm_deriv_right_le hcont hderiv hstart
    (K := 1 + L) (ε := 0) (by
      intro x hx
      have := hbound x hx
      simpa using this)
  intro t ht
  have := hG t ⟨ht.1, ht.2⟩
  rw [sub_zero, gronwallBound_ε0] at this
  exact this


lemma crs_norm_le_bracket (y : Phase) : ‖y‖ ≤ japaneseBracket y := by
  have hm : ‖y‖ ^ 2 ≤ ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2 := by
    rw [Prod.norm_def]
    rcases max_choice ‖y.1‖ ‖y.2‖ with h | h <;> rw [h] <;> nlinarith [sq_nonneg ‖y.1‖, sq_nonneg ‖y.2‖]
  have h1 : ‖y‖ ^ 2 ≤ 1 + phaseNormSq y := by
    rw [phaseNormSq_def]
    linarith
  unfold japaneseBracket
  calc ‖y‖ = Real.sqrt (‖y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (1 + phaseNormSq y) := Real.sqrt_le_sqrt h1

lemma crs_bracket_le_norm (z : Phase) : japaneseBracket z ≤ 1 + 2 * ‖z‖ := by
  unfold japaneseBracket
  rw [Real.sqrt_le_iff]
  refine ⟨by linarith [norm_nonneg z], ?_⟩
  have h1 : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
  have h2 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
  have h1' : ‖z.1‖ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h2' : ‖z.2‖ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [phaseNormSq_def]
  nlinarith [norm_nonneg z]

lemma crs_gronwall_one_le {δ M x T : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M) (hxT : x ≤ T) :
    gronwallBound δ 1 M x ≤ (δ + M) * Real.exp T := by
  unfold gronwallBound
  rw [ite_eq_right_iff.mpr (fun h => absurd h one_ne_zero)]
  simp only [one_mul, div_one]
  have h1 : Real.exp x ≤ Real.exp T := Real.exp_le_exp.mpr hxT
  have h0 := Real.exp_pos x
  nlinarith [mul_le_mul_of_nonneg_left h1 hδ, mul_le_mul_of_nonneg_left h1 hM]

lemma crs_time_continuousOn {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : SoftVlasovFrameFields T0 f Φ) {r : ℝ} (hr : r ∈ softTimeInterval T0) (z : Phase) :
    ContinuousOn (fun τ : ℝ => Φ τ r z) (softTimeInterval T0) := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, by linarith [hr.1, hr.2]⟩
  have hc : ContinuousOn (fun τ : ℝ => Φ τ 0 (Φ 0 r z)) (softTimeInterval T0) := by
    have h1 : ContinuousOn (fun p : ℝ × Phase => Φ p.1 0 p.2)
        (softTimeInterval T0 ×ˢ (univ : Set Phase)) :=
      hΦ.contDiffOn.continuousOn
    have h2 : ContinuousOn (fun τ : ℝ => ((τ, Φ 0 r z) : ℝ × Phase)) (softTimeInterval T0) :=
      continuousOn_id.prodMk continuousOn_const
    exact h1.comp h2 (fun τ hτ => ⟨hτ, mem_univ _⟩)
  refine hc.congr (fun τ hτ => ?_)
  exact (hΦ.composition τ hτ 0 h0 r hr z).symm

/-- Density transport along the characteristics (`f_s(Φ_{s,r} z) = f_r(z)`). -/
theorem crs_density_transport {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hb : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0) :
    ∀ r ∈ softTimeInterval T0, ∀ s ∈ softTimeInterval T0, r ≤ s → ∀ z : Phase,
      f s (Φ s r z) = f r z := by
  intro r hr s hs hrs z
  have hsub : Icc r s ⊆ softTimeInterval T0 := fun x hx => ⟨by linarith [hr.1, hx.1], by linarith [hs.2, hx.2]⟩
  have hcont : ContinuousOn (fun τ : ℝ => f τ (Φ τ r z)) (Icc r s) := by
    have h2 : ContinuousOn (fun τ : ℝ => ((τ, Φ τ r z) : ℝ × Phase)) (softTimeInterval T0) :=
      continuousOn_id.prodMk (crs_time_continuousOn hΦ hr z)
    have hmapsP : MapsTo (fun τ : ℝ => ((τ, Φ τ r z) : ℝ × Phase)) (softTimeInterval T0)
        (softTimeInterval T0 ×ˢ (univ : Set Phase)) := fun τ hτ => ⟨hτ, mem_univ _⟩
    have h3 := hb.classical.contDiffOn.continuousOn.comp h2 hmapsP
    exact h3.mono hsub
  have hderiv : ∀ x ∈ Ico r s, HasDerivWithinAt (fun τ : ℝ => f τ (Φ τ r z)) 0 (Ici x) x := by
    intro x hx
    have hxI : x ∈ softTimeInterval T0 := hsub ⟨hx.1, hx.2.le⟩
    have hc : HasDerivWithinAt (fun τ : ℝ => ((τ, Φ τ r z) : ℝ × Phase))
        ((1 : ℝ), vlasovField 2 f x (Φ x r z)) (softTimeInterval T0) x :=
      (hasDerivWithinAt_id x _).prodMk (hΦ.deriv x hxI r hr z)
    have hFD := (hb.classical.contDiffOn.differentiableOn (by norm_num) (x, Φ x r z)
      ⟨hxI, mem_univ _⟩).hasFDerivWithinAt
    have hmapsP : MapsTo (fun τ : ℝ => ((τ, Φ τ r z) : ℝ × Phase)) (softTimeInterval T0)
        (softTimeInterval T0 ×ˢ (univ : Set Phase)) := fun τ hτ => ⟨hτ, mem_univ _⟩
    have hcomp := hFD.comp_hasDerivWithinAt x hc hmapsP
    have heq : fderivWithin ℝ (fun p : ℝ × Phase => f p.1 p.2)
        ((softTimeInterval T0) ×ˢ (Set.univ : Set Phase)) (x, Φ x r z)
        ((1 : ℝ), vlasovField 2 f x (Φ x r z)) = 0 := by
      simpa [kernelRieszField, rieszField, vlasovField, velocity, position] using
        hb.classical.equation x hxI (Φ x r z)
    rw [heq] at hcomp
    exact svb_hasDerivWithinAt_Ici_of_profile (T0 := T0) (by linarith [hr.1, hx.1])
      (by linarith [hs.2, hx.2]) hcomp
  have hconst := constant_of_has_deriv_right_zero hcont hderiv s ⟨hrs, le_rfl⟩
  have hid := hΦ.identity r hr z
  simp only [hid] at hconst
  exact hconst


/-- Lipschitz bound for the displacement `Φ_{s,r} - id` (Gronwall). -/
theorem crs_flow_sub_id_lip {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hb : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r s : ℝ, r ∈ softTimeInterval T0 → s ∈ softTimeInterval T0 → r ≤ s →
      ∀ z z' : Phase, ‖(Φ s r z - z) - (Φ s r z' - z')‖ ≤ C * (s - r) * ‖z - z'‖ := by
  obtain ⟨L, hL0, hL⟩ := svb_field_lipschitz_bound hb
  refine ⟨(1 + L) * Real.exp ((1 + L) * T0), mul_nonneg (by linarith) (Real.exp_pos _).le,
    fun r s hr hs hrs z z' => ?_⟩
  have hG := crs_flow_diff_gronwall hΦ hr hs hrs hL0 hL z z'
  have hcont : ContinuousOn (fun t : ℝ => Φ (r + t) r z - Φ (r + t) r z') (Icc 0 (s - r)) :=
    (svb_trajectory_continuousOn hΦ hr hs hrs z).sub
      (svb_trajectory_continuousOn hΦ hr hs hrs z')
  have hderiv : ∀ x ∈ Ico (0 : ℝ) (s - r), HasDerivWithinAt
      (fun t : ℝ => Φ (r + t) r z - Φ (r + t) r z')
      (vlasovField 2 f (r + x) (Φ (r + x) r z) - vlasovField 2 f (r + x) (Φ (r + x) r z')) (Ici x) x := by
    intro x hx
    have hxT : r + x < T0 := by linarith [hs.2, hx.2]
    exact (crs_flow_hasDeriv hΦ hr z hx.1 hxT).sub (crs_flow_hasDeriv hΦ hr z' hx.1 hxT)
  have hexp : ∀ x ∈ Ico (0 : ℝ) (s - r), Real.exp ((1 + L) * x) ≤ Real.exp ((1 + L) * T0) := by
    intro x hx
    apply Real.exp_le_exp.mpr
    have : x ≤ T0 := by linarith [hr.1, hs.2, hx.2]
    nlinarith
  have hbd : ∀ x ∈ Ico (0 : ℝ) (s - r),
      ‖vlasovField 2 f (r + x) (Φ (r + x) r z) - vlasovField 2 f (r + x) (Φ (r + x) r z')‖ ≤
        (1 + L) * (‖z - z'‖ * Real.exp ((1 + L) * T0)) := by
    intro x hx
    have hmem : r + x ∈ softTimeInterval T0 := by
      refine ⟨by linarith [hr.1, hx.1], ?_⟩
      linarith [hs.2, hx.2]
    have h1 := crs_vlasov_lip hL0 hL hmem (Φ (r + x) r z) (Φ (r + x) r z')
    have h2 := hG x ⟨hx.1, hx.2.le⟩
    have h3 : ‖Φ (r + x) r z - Φ (r + x) r z'‖ ≤ ‖z - z'‖ * Real.exp ((1 + L) * T0) :=
      h2.trans (mul_le_mul_of_nonneg_left (hexp x hx) (norm_nonneg _))
    calc _ ≤ (1 + L) * ‖Φ (r + x) r z - Φ (r + x) r z'‖ := h1
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by linarith)
  have key := norm_image_sub_le_of_norm_deriv_right_le_segment hcont hderiv hbd (s - r)
    ⟨by linarith, le_rfl⟩
  have hstart : Φ (r + 0) r z - Φ (r + 0) r z' = z - z' := by
    rw [add_zero, hΦ.identity r hr z, hΦ.identity r hr z']
  have hend : r + (s - r) = s := by ring
  simp only [hend, hstart, sub_zero] at key
  have e : (Φ s r z - z) - (Φ s r z' - z') = (Φ s r z - Φ s r z') - (z - z') := by abel
  rw [e]
  calc _ ≤ _ := key
    _ = (1 + L) * Real.exp ((1 + L) * T0) * (s - r) * ‖z - z'‖ := by ring

/-- Second-order Taylor bound for the positions of two characteristics. -/
theorem crs_disp {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hb : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r s : ℝ, r ∈ softTimeInterval T0 → s ∈ softTimeInterval T0 → r ≤ s →
      ∀ z z' : Phase,
        ‖((Φ s r z).1 - (Φ s r z').1) - ((z.1 - z'.1) + (s - r) • (z.2 - z'.2))‖ ≤
          C * (s - r) ^ 2 := by
  obtain ⟨M, hM0, hM⟩ := crs_field_bound hb
  refine ⟨2 * M, by linarith, fun r s hr hs hrs z z' => ?_⟩
  have hcontZ : ContinuousOn (fun t : ℝ => Φ (r + t) r z) (Icc 0 (s - r)) :=
    svb_trajectory_continuousOn hΦ hr hs hrs z
  have hcontZ' : ContinuousOn (fun t : ℝ => Φ (r + t) r z') (Icc 0 (s - r)) :=
    svb_trajectory_continuousOn hΦ hr hs hrs z'
  have hcA : ContinuousOn (fun t : ℝ => (Φ (r + t) r z).1 - (Φ (r + t) r z').1) (Icc 0 (s - r)) :=
    (continuous_fst.comp_continuousOn hcontZ).sub (continuous_fst.comp_continuousOn hcontZ')
  have hcB : ContinuousOn (fun t : ℝ => (Φ (r + t) r z).2 - (Φ (r + t) r z').2) (Icc 0 (s - r)) :=
    (continuous_snd.comp_continuousOn hcontZ).sub (continuous_snd.comp_continuousOn hcontZ')
  have hdA : ∀ x ∈ Ico (0 : ℝ) (s - r), HasDerivWithinAt
      (fun t : ℝ => (Φ (r + t) r z).1 - (Φ (r + t) r z').1)
      ((Φ (r + x) r z).2 - (Φ (r + x) r z').2) (Ici x) x := by
    intro x hx
    have hxT : r + x < T0 := by linarith [hs.2, hx.2]
    have h1 := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt x
      (crs_flow_hasDeriv hΦ hr z hx.1 hxT)
    have h2 := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt x
      (crs_flow_hasDeriv hΦ hr z' hx.1 hxT)
    have h := h1.sub h2
    convert h using 1
    · funext t
      rfl
    · first | rfl | simp [crs_vlasovField_eq]
  have hdB : ∀ x ∈ Ico (0 : ℝ) (s - r), HasDerivWithinAt
      (fun t : ℝ => (Φ (r + t) r z).2 - (Φ (r + t) r z').2)
      (rieszField 2 f (r + x) (Φ (r + x) r z).1 - rieszField 2 f (r + x) (Φ (r + x) r z').1)
      (Ici x) x := by
    intro x hx
    have hxT : r + x < T0 := by linarith [hs.2, hx.2]
    have h1 := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt x
      (crs_flow_hasDeriv hΦ hr z hx.1 hxT)
    have h2 := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt x
      (crs_flow_hasDeriv hΦ hr z' hx.1 hxT)
    have h := h1.sub h2
    convert h using 1
    · funext t
      rfl
    · first | rfl | simp [crs_vlasovField_eq]
  have hbdB : ∀ x ∈ Ico (0 : ℝ) (s - r),
      ‖rieszField 2 f (r + x) (Φ (r + x) r z).1 - rieszField 2 f (r + x) (Φ (r + x) r z').1‖ ≤ 2 * M := by
    intro x hx
    have hmem : r + x ∈ softTimeInterval T0 := by
      refine ⟨by linarith [hr.1, hx.1], ?_⟩
      linarith [hs.2, hx.2]
    have h1 := hM (r + x) hmem (Φ (r + x) r z).1
    have h2 := hM (r + x) hmem (Φ (r + x) r z').1
    have h3 := norm_sub_le (rieszField 2 f (r + x) (Φ (r + x) r z).1)
      (rieszField 2 f (r + x) (Φ (r + x) r z').1)
    linarith
  have hstep1 : ∀ t ∈ Icc (0 : ℝ) (s - r),
      ‖((Φ (r + t) r z).2 - (Φ (r + t) r z').2) - ((Φ (r + 0) r z).2 - (Φ (r + 0) r z').2)‖ ≤
        2 * M * (t - 0) :=
    norm_image_sub_le_of_norm_deriv_right_le_segment hcB hdB hbdB
  obtain ⟨b0, hb0⟩ : ∃ b0 : Pos, b0 = z.2 - z'.2 := ⟨_, rfl⟩
  have hb0eq : (Φ (r + 0) r z).2 - (Φ (r + 0) r z').2 = b0 := by
    rw [add_zero, hΦ.identity r hr z, hΦ.identity r hr z', hb0]
  have hstep1' : ∀ t ∈ Icc (0 : ℝ) (s - r),
      ‖((Φ (r + t) r z).2 - (Φ (r + t) r z').2) - b0‖ ≤ 2 * M * (t - 0) := by
    intro t ht
    have := hstep1 t ht
    rwa [hb0eq] at this
  have hgd : ∀ x ∈ Ico (0 : ℝ) (s - r), HasDerivWithinAt
      (fun t : ℝ => ((Φ (r + t) r z).1 - (Φ (r + t) r z').1) - t • b0)
      (((Φ (r + x) r z).2 - (Φ (r + x) r z').2) - b0) (Ici x) x := by
    intro x hx
    have hl : HasDerivAt (fun t : ℝ => t • b0) b0 x := by
      simpa using (hasDerivAt_id x).smul_const b0
    have h := (hdA x hx).sub hl.hasDerivWithinAt
    exact h
  have hcg : ContinuousOn (fun t : ℝ => ((Φ (r + t) r z).1 - (Φ (r + t) r z').1) - t • b0)
      (Icc 0 (s - r)) :=
    hcA.sub (continuousOn_id.smul continuousOn_const)
  have hbdg : ∀ x ∈ Ico (0 : ℝ) (s - r),
      ‖((Φ (r + x) r z).2 - (Φ (r + x) r z').2) - b0‖ ≤ 2 * M * (s - r) := by
    intro x hx
    have h := hstep1' x ⟨hx.1, hx.2.le⟩
    have h2 : 2 * M * (x - 0) ≤ 2 * M * (s - r) :=
      mul_le_mul_of_nonneg_left (by linarith [hx.2]) (by linarith)
    linarith
  have key := norm_image_sub_le_of_norm_deriv_right_le_segment hcg hgd hbdg (s - r)
    ⟨by linarith, le_rfl⟩
  have hg0 : ((Φ (r + 0) r z).1 - (Φ (r + 0) r z').1) - (0 : ℝ) • b0 = z.1 - z'.1 := by
    rw [add_zero, hΦ.identity r hr z, hΦ.identity r hr z']
    simp
  have hend : r + (s - r) = s := by ring
  simp only [hend, hg0] at key
  have e : ((Φ s r z).1 - (Φ s r z').1) - ((z.1 - z'.1) + (s - r) • (z.2 - z'.2)) =
      ((Φ s r z).1 - (Φ s r z').1) - (s - r) • b0 - (z.1 - z'.1) := by
    rw [hb0]
    abel
  rw [e]
  calc _ ≤ _ := key
    _ = 2 * M * (s - r) ^ 2 := by ring

/-- Comparison of the Japanese brackets of a characteristic and its base point. -/
theorem crs_bracket {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hb : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r s : ℝ, r ∈ softTimeInterval T0 → s ∈ softTimeInterval T0 → r ≤ s →
      ∀ z : Phase, japaneseBracket z ≤ C * japaneseBracket (Φ s r z) := by
  obtain ⟨M, hM0, hM⟩ := crs_field_bound hb
  have he := Real.exp_pos T0
  refine ⟨1 + 2 * Real.exp T0 * (1 + M), by nlinarith [mul_nonneg he.le hM0], ?_⟩
  intro r s hr hs hrs z
  set y := Φ s r z with hy
  have hmapsU : MapsTo (fun t : ℝ => s - t) (Icc 0 (s - r)) (softTimeInterval T0) := by
    intro t ht
    exact ⟨by linarith [hr.1, ht.2], by linarith [hs.2, ht.1]⟩
  have hu_cont : ContinuousOn (fun t : ℝ => Φ (s - t) s y) (Icc 0 (s - r)) :=
    (crs_time_continuousOn hΦ hs y).comp (continuousOn_const.sub continuousOn_id) hmapsU
  have hu_deriv : ∀ x ∈ Ico (0 : ℝ) (s - r), HasDerivWithinAt (fun t : ℝ => Φ (s - t) s y)
      (-(vlasovField 2 f (s - x) (Φ (s - x) s y))) (Ici x) x := by
    intro x hx
    have hσI : s - x ∈ softTimeInterval T0 := ⟨by linarith [hr.1, hx.2], by linarith [hs.2, hx.1]⟩
    have h1 : HasDerivWithinAt (fun σ : ℝ => Φ σ s y) (vlasovField 2 f (s - x) (Φ (s - x) s y))
        (softTimeInterval T0) (s - x) := hΦ.deriv (s - x) hσI s hs y
    have h2 := svb_hasDerivWithinAt_Iic_of_profile (T0 := T0) (by linarith [hr.1, hx.2])
      (by linarith [hs.2, hx.1]) h1
    have hlin : HasDerivWithinAt (fun t : ℝ => s - t) (-1) (Ici x) x :=
      ((hasDerivAt_id x).const_sub s).hasDerivWithinAt
    have hmapsI : MapsTo (fun t : ℝ => s - t) (Ici x) (Iic (s - x)) := by
      intro t ht
      have ht' : x ≤ t := ht
      show s - t ≤ s - x
      linarith
    have hc := h2.scomp x hlin hmapsI
    convert hc using 1 <;> first | rfl | rw [neg_one_smul]
  have hu_bound : ∀ x ∈ Ico (0 : ℝ) (s - r),
      ‖-(vlasovField 2 f (s - x) (Φ (s - x) s y))‖ ≤ 1 * ‖Φ (s - x) s y‖ + M := by
    intro x hx
    have hσI : s - x ∈ softTimeInterval T0 := ⟨by linarith [hr.1, hx.2], by linarith [hs.2, hx.1]⟩
    rw [norm_neg, one_mul]
    exact crs_vlasov_norm_le hM0 hM hσI _
  have hu0 : ‖Φ (s - 0) s y‖ ≤ ‖y‖ := by
    rw [sub_zero, hΦ.identity s hs y]
  have hG := norm_le_gronwallBound_of_norm_deriv_right_le hu_cont hu_deriv hu0 hu_bound
  have hend : s - (s - r) = r := by ring
  have hzu : Φ (s - (s - r)) s y = z := by
    rw [hend, hy, hΦ.composition r hr s hs r hr z, hΦ.identity r hr z]
  have hz : ‖z‖ ≤ (‖y‖ + M) * Real.exp T0 := by
    have h := hG (s - r) ⟨by linarith, le_rfl⟩
    rw [hzu, sub_zero] at h
    exact h.trans (crs_gronwall_one_le (norm_nonneg _) hM0 (by linarith [hr.1, hs.2]))
  have hyb : ‖y‖ ≤ japaneseBracket y := crs_norm_le_bracket y
  have hzb : japaneseBracket z ≤ 1 + 2 * ‖z‖ := crs_bracket_le_norm z
  have hB : 1 ≤ japaneseBracket y := one_le_japaneseBracket y
  have h1 : (‖y‖ + M) * Real.exp T0 ≤ (japaneseBracket y + M) * Real.exp T0 :=
    mul_le_mul_of_nonneg_right (by linarith) he.le
  have h2 : 0 ≤ Real.exp T0 * M * (japaneseBracket y - 1) :=
    mul_nonneg (mul_nonneg he.le hM0) (sub_nonneg.2 hB)
  nlinarith

end RieszChaos.ProofsB
