module

public import ChaosF.Section7.Proofs.MarkerMatching
public import ChaosF.Section7.Proofs.MkrSecond
public import ChaosF.Section6.Proofs.OffsetDensity
public import ChaosF.Section6.Proofs.XvalMeas
public import ChaosF.Section6.Proofs.InitialConditional

@[expose] public section

namespace ChaosF.S7

open MeasureTheory Set S6 Finset
open scoped ENNReal

/-- The offsets of the two vertices of each pair of a matching, read off an offset vector. -/
def mkrOm {N n : ℕ} (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) : Fin n → Pos × Pos :=
  fun d => (ξ (M d).1, ξ (M d).2)

theorem mkr_clip_clip (x : Pos) : clip (clip x) = clip x := by
  unfold clip
  split_ifs <;> simp_all

/-- Every value of `glue` is clipped. -/
theorem mkr_glue_clip {N n : ℕ} (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) (ω : Fin n → Pos × Pos) (l : Fin N) :
    clip (glue M ξ ω l) = glue M ξ ω l := by
  unfold glue
  split_ifs <;> exact mkr_clip_clip _

theorem mkr_glue_fst {N n : ℕ} (M : Fin n → Fin N × Fin N) (ζ : Fin N → Pos) (ω : Fin n → Pos × Pos) (l : Fin N)
    (h : ∃ e, l = (M e).1) : glue M ζ ω l = clip (ω h.choose).1 := by
  unfold glue; rw [dif_pos h]

theorem mkr_glue_snd {N n : ℕ} (M : Fin n → Fin N × Fin N) (ζ : Fin N → Pos) (ω : Fin n → Pos × Pos) (l : Fin N)
    (h1 : ¬ ∃ e, l = (M e).1) (h : ∃ e, l = (M e).2) : glue M ζ ω l = clip (ω h.choose).2 := by
  unfold glue; rw [dif_neg h1, dif_pos h]

theorem mkr_glue_free {N n : ℕ} (M : Fin n → Fin N × Fin N) (ζ : Fin N → Pos) (ω : Fin n → Pos × Pos) (l : Fin N)
    (h1 : ¬ ∃ e, l = (M e).1) (h2 : ¬ ∃ e, l = (M e).2) : glue M ζ ω l = clip (ζ l) := by
  unfold glue; rw [dif_neg h1, dif_neg h2]

/-- Gluing again with the offsets read off the glued vector changes nothing. -/
theorem mkr_glue_idem {N n : ℕ} (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) (ω : Fin n → Pos × Pos) :
    glue M (glue M ξ ω) (mkrOm M (glue M ξ ω)) = glue M ξ ω := by
  funext l
  by_cases h1 : ∃ e, l = (M e).1
  · rw [mkr_glue_fst M _ _ l h1]
    simp only [mkrOm]
    rw [← h1.choose_spec, mkr_glue_clip]
  by_cases h2 : ∃ e, l = (M e).2
  · rw [mkr_glue_snd M _ _ l h1 h2]
    simp only [mkrOm]
    rw [← h2.choose_spec, mkr_glue_clip]
  rw [mkr_glue_free M _ _ l h1 h2, mkr_glue_free M _ _ l h1 h2, mkr_clip_clip]

/-- `Xmk` depends on its offsets only through `glue`. -/
theorem mkr_xmk_glue {N n : ℕ} (F : Pred) (s : ℝ) (E₁ E₂ : ℝ → ℝ) (Zh : Config N) (J : Set ℝ)
    (M : Fin n → Fin N × Fin N) (ξ ξ' : Fin N → Pos) (C : Finset (Fin n)) (ω ω' : Fin n → Pos × Pos) (e : Fin n)
    (h : glue M ξ ω = glue M ξ' ω') :
    Xmk F s E₁ E₂ Zh J M ξ C ω e = Xmk F s E₁ E₂ Zh J M ξ' C ω' e := by
  simp only [Xmk, Pred.Xval, h]

/-- The offsets of a glued vector are the glued vector itself, read from the matched labels. -/
theorem mkr_xmk_glued_self {N n : ℕ} (F : Pred) (s : ℝ) (E₁ E₂ : ℝ → ℝ) (Zh : Config N) (J : Set ℝ)
    (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) (ω : Fin n → Pos × Pos) (C : Finset (Fin n)) (e : Fin n) :
    Xmk F s E₁ E₂ Zh J M (glue M ξ ω) C (mkrOm M (glue M ξ ω)) e = Xmk F s E₁ E₂ Zh J M ξ C ω e :=
  mkr_xmk_glue F s E₁ E₂ Zh J M _ _ C _ _ e (mkr_glue_idem M ξ ω)


theorem mkr_glue_diag {N n : ℕ} (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) :
    glue M ξ (mkrOm M ξ) = fun l => clip (ξ l) := by
  funext l
  by_cases h1 : ∃ e, l = (M e).1
  · rw [mkr_glue_fst M ξ (mkrOm M ξ) l h1]
    simp only [mkrOm]
    rw [← h1.choose_spec]
  by_cases h2 : ∃ e, l = (M e).2
  · rw [mkr_glue_snd M ξ (mkrOm M ξ) l h1 h2]
    simp only [mkrOm]
    rw [← h2.choose_spec]
  exact mkr_glue_free M ξ (mkrOm M ξ) l h1 h2

/-- The time order and the bounds of the profiles in the cases of `MarkCase` (copy of the private lemma of `MarkerMatching`). -/
theorem mkr_case_bounds (P : Prof) (hP : P.Ok) {N : ℕ} {a₀ θ s : ℝ}
    {E₁ E₂ : ℝ → ℝ} {t₁ t₂ a' h' α h₀ : ℝ} (hs : s ≤ θ)
    (hcase : MarkCase P N a₀ θ s E₁ E₂ t₁ t₂ a' h' α h₀) :
    (s ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ θ) ∧ (∀ t, 0 ≤ E₁ t ∧ E₁ t ≤ 1) ∧ (∀ t, 0 ≤ E₂ t ∧ E₂ t ≤ 1) := by
  have hout (u t : ℝ) : 0 ≤ outMark P N u t ∧ outMark P N u t ≤ 1 :=
    hP.φm.2.1 _
  have hin (u v t : ℝ) : 0 ≤ inMark u v t ∧ inMark u v t ≤ 1 := by
    unfold inMark
    split_ifs <;> norm_num
  have hz (_t : ℝ) : 0 ≤ (0:ℝ) ∧ (0:ℝ) ≤ 1 := by norm_num
  cases hcase with
  | outerSuffix b hsb hbθ _ => exact ⟨⟨hsb,hbθ,le_rfl⟩, fun t => hout _ t, fun t => hout _ t⟩
  | outerStep b hsb hbθ _ => exact ⟨⟨le_rfl,hsb,hbθ⟩, fun t => hout _ t, hz⟩
  | outerStart => exact ⟨⟨le_rfl,hs,le_rfl⟩, fun t => hout _ t, hz⟩
  | innerSuffix a b T Ea _ _ hsb _ hbT hTθ _ hEa =>
    rcases hEa with hEa|hEa <;> rw [hEa]
    · exact ⟨⟨hsb,hbT,hTθ⟩, fun t => hin _ _ t, fun t => hin _ _ t⟩
    · exact ⟨⟨hsb,hbT,hTθ⟩, hz, fun t => hin _ _ t⟩
  | innerStep a b Ea _ _ hsb hbθ _ hEa =>
    rcases hEa with hEa|hEa <;> rw [hEa]
    · exact ⟨⟨le_rfl,hsb,hbθ⟩, fun t => hin _ _ t, hz⟩
    · exact ⟨⟨le_rfl,hsb,hbθ⟩, hz, hz⟩

/-- Measurability of the one-pair variable in the offsets `ξ` (with `ω` read off `ξ`). -/
theorem mkr_xmk_meas (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) {N n : ℕ} (s : ℝ)
    (F : Pred) (h : F.Setup s P Bs T pad Cf cf N) (E₁ E₂ : ℝ → ℝ)
    (hE₁ : ∀ t, 0 ≤ E₁ t ∧ E₁ t ≤ 1) (hE₂ : ∀ t, 0 ≤ E₂ t ∧ E₂ t ≤ 1)
    (t₁ t₂ : ℝ) (h₁ : s ≤ t₁) (h₂ : t₁ ≤ t₂) (h₃ : t₂ ≤ F.θ)
    (Zh : Config N) (M : Fin n → Fin N × Fin N) (C : Finset (Fin n)) (e : Fin n) :
    Measurable (fun ξ : Fin N → Pos => Xmk F s E₁ E₂ Zh (Icc t₁ t₂) M ξ C (mkrOm M ξ) e) := by
  have hFP : F.P.Ok := h.prof.symm ▸ hP
  have hpad := h.env.data.pad_pos
  have hwin : Icc F.α F.θ ⊆ paddedWindow F.E.T pad := by
    intro t ht
    exact ⟨by linarith [ht.1,h.ok.start], by linarith [ht.2,h.ok.stop]⟩
  have hm1 := marker_measurable F h.env hFP (hwin h.mem) hwin E₁ hE₁ (M e).1 (M e).2
  have hm2 := marker_measurable F h.env hFP (hwin h.mem) hwin E₂ hE₂ (M e).1 (M e).2
  have hmw := ((ChaosF.Proofs.xval_measurable_proof P hP Bs T pad Cf cf F N s h t₁ t₂ h₁ h₂ h₃).1 (M e).1 (M e).2)
  have hclip : Measurable (fun x : Pos => clip x) :=
    Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id measurable_const
  have hfr : ∀ i : Fin N, Measurable (fun ξ : Fin N → Pos => freeze M C e (fun l => clip (ξ l)) i) := by
    intro i
    simp only [freeze]
    split_ifs
    · exact measurable_const
    · exact hclip.comp (measurable_pi_apply i)
  have hg : Measurable (fun ξ : Fin N → Pos => shift Zh (freeze M C e (fun l => clip (ξ l)))) := by
    unfold shift
    apply measurable_pi_lambda
    intro i
    exact (measurable_const.sub ((measurable_const (a := scRf N)).smul (hfr i))).prodMk measurable_const
  have hfun : (fun ξ : Fin N → Pos => Xmk F s E₁ E₂ Zh (Icc t₁ t₂) M ξ C (mkrOm M ξ) e) =
      fun ξ : Fin N → Pos => (F.mark s (shift Zh (freeze M C e (fun l => clip (ξ l)))) E₁ (M e).1 (M e).2 -
        F.mark s (shift Zh (freeze M C e (fun l => clip (ξ l)))) E₂ (M e).1 (M e).2) *
        (F.mult s (shift Zh (freeze M C e (fun l => clip (ξ l)))) (M e).1 (M e).2 *
          F.work s (shift Zh (freeze M C e (fun l => clip (ξ l)))) (Icc t₁ t₂) (M e).1 (M e).2) := by
    funext ξ
    simp only [Xmk, Pred.Xval, mkr_glue_diag]
  rw [hfun]
  exact (((hm1.comp hg).sub (hm2.comp hg)).mul (hmw.comp hg))


/-- The one-matching tail in the offsets: for a fixed array, outside probability `e^{-a L}` the
matching sum of the pairs is at most `N^{-c} (likelihoodScale · h₀)` (from `marker_matching`). -/
theorem mkr_match_tail (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A)
    (C : ℝ) (m : ℕ) (a : ℝ) (ha : 0 < a)
    (hMean : MarkerMeanInput P Bs T pad Cf cf hP A hA C m)
    (hRestore : MarkerRestoreInput P Bs T pad Cf cf hP A hA C m) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
      ∀ (E₁ E₂ : ℝ → ℝ) (t₁ t₂ a' h' α h₀ : ℝ), MarkCase P N F.α F.θ s E₁ E₂ t₁ t₂ a' h' α h₀ →
      ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse s Zh A (C * logScale N ^ m) S →
      ∀ (n : ℕ) (M : Fin n → Fin N × Fin N) (w : Fin n → Fin N), MarkMatch F s A (C * logScale N ^ m) Zh S t₁ t₂ a' h' M w →
        Measure.pi (fun l => F.offLaw N s (Zh l))
          {ξ | (N:ℝ)^(-c) * (likelihoodScale N * h₀) < |∑ e, Xmk F s E₁ E₂ Zh (Icc t₁ t₂) M ξ {e} (mkrOm M ξ) e|}
          ≤ ENNReal.ofReal (Real.exp (-a * likelihoodScale N)) := by
  have hoff : MatchingOffsetInput P hP Bs T pad Cf cf := ChaosF.Proofs.offset_density_proof P hP Bs T pad Cf cf
  have hmeas : MatchingMeasurableInput P hP Bs T pad Cf cf := fun F N s h t₁ t₂ h₁ h₂ h₃ =>
    ChaosF.Proofs.xval_measurable_proof P hP Bs T pad Cf cf F N s h t₁ t₂ h₁ h₂ h₃
  obtain ⟨c, hc, N₀, hm⟩ := marker_matching_proof P hP Bs T pad Cf cf A hA C m a ha hoff hmeas hMean
    (marker_second_proof P Bs T pad Cf cf hP A hA C m) hRestore
  obtain ⟨Co, hCo, No, ho⟩ := hoff
  refine ⟨c, hc, max N₀ No, fun F N s hN' hF E₁ E₂ t₁ t₂ a' h' α h₀ hcase Zh S hS n M w hM => ?_⟩
  have hN : N₀ ≤ N := le_trans (le_max_left _ _) hN'
  have hho := ho F N s (le_trans (le_max_right _ _) hN') hF
  have : ∀ l, IsProbabilityMeasure (F.offLaw N s (Zh l)) := fun l => hho.2.1 (Zh l)
  have hunit : ∀ l, F.offLaw N s (Zh l) {x | 1 < ‖x‖} = 0 := fun l => hho.2.2.1 (Zh l)
  have hN1 : 0 < N := by have := hF.two; omega
  obtain ⟨⟨h₁, h₂, h₃⟩, hE₁, hE₂⟩ := mkr_case_bounds P hP hF.mem.2 hcase
  have hgm : Measurable (fun ξ : Fin N → Pos => ∑ e, Xmk F s E₁ E₂ Zh (Icc t₁ t₂) M ξ {e} (mkrOm M ξ) e) :=
    Finset.measurable_sum _ fun e _ => mkr_xmk_meas P hP Bs T pad Cf cf s F hF E₁ E₂ hE₁ hE₂ t₁ t₂ h₁ h₂ h₃ Zh M {e} e
  have hB : MeasurableSet {ξ : Fin N → Pos | (N:ℝ)^(-c) * (likelihoodScale N * h₀) <
      |∑ e, Xmk F s E₁ E₂ Zh (Icc t₁ t₂) M ξ {e} (mkrOm M ξ) e|} :=
    measurableSet_lt measurable_const ((continuous_abs.measurable).comp hgm)
  refine ChaosF.Proofs.initial_conditional_tail M hM.matching (fun l => F.offLaw N s (Zh l)) hunit _ hB _ ?_
  intro ξ'
  have hset : {ω : Fin n → Pos × Pos | glue M ξ' ω ∈ {ξ : Fin N → Pos | (N:ℝ)^(-c) * (likelihoodScale N * h₀) <
      |∑ e, Xmk F s E₁ E₂ Zh (Icc t₁ t₂) M ξ {e} (mkrOm M ξ) e|}} =
      {ω | (N:ℝ)^(-c) * (likelihoodScale N * h₀) < |∑ e, Xmk F s E₁ E₂ Zh (Icc t₁ t₂) M ξ' {e} ω e|} := by
    ext ω
    simp only [mem_setOf_eq, mkr_xmk_glued_self]
  rw [hset]
  exact hm F N s hN hF E₁ E₂ t₁ t₂ a' h' α h₀ hcase Zh S hS n M w hM ξ'

end ChaosF.S7
