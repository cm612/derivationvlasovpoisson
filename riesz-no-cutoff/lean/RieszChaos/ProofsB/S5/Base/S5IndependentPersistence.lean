module

public import RieszChaos.ProofsB.S5.S5DerivAux
public import RieszChaos.Proofs.RegKernelFlow
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import RieszChaos.ProofsB.S5.Base.S5PersistenceInputs

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

/-! ## Joint `C¹` regularity of the shifted characteristic in `(r, z)` -/

lemma characteristic_shifted_joint_contDiff
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s h : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (_hh0 : 0 ≤ h) (hhle : h ≤ 1) :
    ContDiffOn ℝ 1 (fun p : ℝ × Phase => Φ (s + p.1) s p.2)
      (Set.Icc (0 : ℝ) h ×ˢ (univ : Set Phase)) := by
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have h0P : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hs.1, hs.2]⟩
  -- forward factor `(t, y) ↦ Φ t 0 y`
  have hF1 : ContDiffOn ℝ 1 (fun q : ℝ × Phase => Φ q.1 0 q.2)
      (profileTimeInterval T ×ˢ (univ : Set Phase)) := hΦ.contDiffOn
  -- substitution `(r, z) ↦ (s + r, Φ 0 s z)`
  have hfirst : ContDiff ℝ (1 : WithTop ℕ∞) (fun p : ℝ × Phase => s + p.1) := by
    have hc : ContDiff ℝ (1 : WithTop ℕ∞) (fun _ : ℝ × Phase => s) :=
      contDiff_const (c := s)
    have hf : ContDiff ℝ (1 : WithTop ℕ∞) (fun p : ℝ × Phase => p.1) := contDiff_fst
    simpa using hc.add hf
  have hsecond : ContDiff ℝ 1 (fun p : ℝ × Phase => Φ 0 s p.2) := by
    have hb : ContDiff ℝ 1 (fun z : Phase => Φ 0 s z) :=
      characteristic_backward_contDiff hΦ hsP
    exact hb.comp contDiff_snd
  have hF2 : ContDiffOn ℝ 1 (fun p : ℝ × Phase => (s + p.1, Φ 0 s p.2))
      (Set.Icc (0 : ℝ) h ×ˢ (univ : Set Phase)) :=
    (hfirst.contDiffOn).prodMk hsecond.contDiffOn
  have hmap : Set.MapsTo (fun p : ℝ × Phase => (s + p.1, Φ 0 s p.2))
      (Set.Icc (0 : ℝ) h ×ˢ (univ : Set Phase))
      (profileTimeInterval T ×ˢ (univ : Set Phase)) := by
    rintro ⟨r, z⟩ ⟨hr, _⟩
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · linarith [hs.1, hr.1]
    · linarith [hs.2, hr.2, hhle]
  have hcomp := hF1.comp hF2 hmap
  refine hcomp.congr ?_
  rintro ⟨r, z⟩ ⟨hr, _⟩
  have hsr : s + r ∈ profileTimeInterval T := by
    constructor
    · linarith [hs.1, hr.1]
    · linarith [hs.2, hr.2, hhle]
  exact (hΦ.composition (s + r) hsr 0 h0P s hsP z).symm

/-- Joint continuity of the phase derivative of the shifted characteristic. -/
lemma continuousOn_fderiv_characteristic_shifted
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s h : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hhpos : 0 < h) (hhle : h ≤ 1) :
    ContinuousOn (fun p : ℝ × Phase =>
      fderiv ℝ (fun z : Phase => Φ (s + p.1) s z) p.2)
      (Set.Icc (0 : ℝ) h ×ˢ (univ : Set Phase)) := by
  have hcd := characteristic_shifted_joint_contDiff hΦ hs hT hhpos.le hhle
  exact Proofs.rk_slice_fderiv_gen_continuousOn (uniqueDiffOn_Icc hhpos) hcd

/-- Chain rule for `fderiv` of a scaled path at a differentiable point. -/
lemma fderiv_scaledPath_eq {b h : ℝ} {γ : ℝ → Phase → Phase} {r : ℝ} {z : Phase}
    (hγ : DifferentiableAt ℝ (γ r) (unscalePhaseCLM b h z)) :
    fderiv ℝ (scaledPath b h γ r) z =
      (scalePhaseCLM b h).comp
        ((fderiv ℝ (γ r) (unscalePhaseCLM b h z)).comp (unscalePhaseCLM b h)) := by
  have hU : DifferentiableAt ℝ (⇑(unscalePhaseCLM b h)) z :=
    (unscalePhaseCLM b h).differentiableAt
  have hfun : scaledPath b h γ r =
      (⇑(scalePhaseCLM b h)) ∘ (γ r ∘ ⇑(unscalePhaseCLM b h)) := by
    funext w
    rw [scaledPath_eq_clm]
    rfl
  rw [hfun]
  have hFU : DifferentiableAt ℝ (γ r ∘ ⇑(unscalePhaseCLM b h)) z := hγ.comp z hU
  have hS : DifferentiableAt ℝ (⇑(scalePhaseCLM b h))
      ((γ r ∘ ⇑(unscalePhaseCLM b h)) z) :=
    (scalePhaseCLM b h).differentiableAt
  rw [fderiv_comp z hS hFU]
  rw [fderiv_comp z hγ hU]
  simp only [ContinuousLinearMap.fderiv]

lemma continuous_scalePhase_fun (b h : ℝ) : Continuous (scalePhase b h) := by
  have hfun : scalePhase b h = ⇑(scalePhaseCLM b h) := by
    funext z; exact (scalePhaseCLM_apply b h z).symm
  rw [hfun]
  exact (scalePhaseCLM b h).continuous

/-- Joint continuity in `(r, z)` of the phase derivative of the scaled
independent path. -/
lemma continuousOn_fderiv_scaledPath_independent
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s h : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hhpos : 0 < h) (hhle : h ≤ 1) (b : ℝ) :
    ContinuousOn (fun p : ℝ × Phase =>
      fderiv ℝ (scaledPath b h (fun r z => independentPath Φ s r z) p.1) p.2)
      (Set.Icc (0 : ℝ) h ×ˢ (univ : Set Phase)) := by
  have hshift := continuousOn_fderiv_characteristic_shifted hΦ hs hT hhpos hhle
  have hmap : Continuous (fun p : ℝ × Phase => (p.1, unscalePhaseCLM b h p.2)) :=
    continuous_fst.prodMk ((unscalePhaseCLM b h).continuous.comp continuous_snd)
  have hmapsTo : Set.MapsTo (fun p : ℝ × Phase => (p.1, unscalePhaseCLM b h p.2))
      (Set.Icc (0 : ℝ) h ×ˢ (univ : Set Phase))
      (Set.Icc (0 : ℝ) h ×ˢ (univ : Set Phase)) := by
    intro p hp; exact ⟨hp.1, mem_univ _⟩
  have hL : ContinuousOn (fun p : ℝ × Phase =>
      fderiv ℝ (fun z : Phase => Φ (s + p.1) s z) (unscalePhaseCLM b h p.2))
      (Set.Icc (0 : ℝ) h ×ˢ (univ : Set Phase)) :=
    hshift.comp hmap.continuousOn hmapsTo
  have hLcomp : ContinuousOn (fun p : ℝ × Phase =>
      (fderiv ℝ (fun z : Phase => Φ (s + p.1) s z) (unscalePhaseCLM b h p.2)).comp
        (unscalePhaseCLM b h))
      (Set.Icc (0 : ℝ) h ×ˢ (univ : Set Phase)) :=
    hL.clm_comp continuousOn_const
  have hFinal : ContinuousOn (fun p : ℝ × Phase =>
      (scalePhaseCLM b h).comp
        ((fderiv ℝ (fun z : Phase => Φ (s + p.1) s z) (unscalePhaseCLM b h p.2)).comp
          (unscalePhaseCLM b h)))
      (Set.Icc (0 : ℝ) h ×ˢ (univ : Set Phase)) :=
    continuousOn_const.clm_comp hLcomp
  refine hFinal.congr ?_
  rintro ⟨r, z⟩ ⟨hr, _⟩
  have hrP : s + r ∈ profileTimeInterval T := by
    constructor
    · linarith [hs.1, hr.1]
    · linarith [hs.2, hr.2, hhle]
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hcd : ContDiff ℝ 1 (fun y : Phase => Φ (s + r) s y) :=
    characteristic_shifted_contDiff hΦ hrP hsP
  have hdiff : DifferentiableAt ℝ
      (fun z : Phase => independentPath Φ s r z) (unscalePhaseCLM b h z) := by
    simpa [independentPath] using (hcd.differentiable (by norm_num) (unscalePhaseCLM b h z))
  exact fderiv_scaledPath_eq hdiff


/-! ## Continuity of the iterated derivatives along the base independent path -/

lemma continuousOn_iteratedFDeriv_zero_of_continuous
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : ℝ → E → G} {w : E} {s : Set ℝ}
    (hf : ContinuousOn (fun r : ℝ => F r w) s) :
    ContinuousOn (fun r : ℝ => iteratedFDeriv ℝ 0 (fun w' : E => F r w') w) s := by
  have heq : (fun r : ℝ => iteratedFDeriv ℝ 0 (fun w' : E => F r w') w) =
      fun r => (continuousMultilinearCurryFin0 ℝ E G).symm (F r w) := by
    funext r
    ext m
    simp [iteratedFDeriv_zero_apply]
  rw [heq]
  exact (continuousMultilinearCurryFin0 ℝ E G).symm.continuous.comp_continuousOn hf

lemma continuousOn_iteratedFDeriv_one_of_fderiv
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : ℝ → E → G} {w : E} {s : Set ℝ}
    (hf : ContinuousOn (fun r : ℝ => fderiv ℝ (fun w' : E => F r w') w) s) :
    ContinuousOn (fun r : ℝ => iteratedFDeriv ℝ 1 (fun w' : E => F r w') w) s := by
  have heq : (fun r : ℝ => iteratedFDeriv ℝ 1 (fun w' : E => F r w') w) =
      fun r => (continuousMultilinearCurryFin1 ℝ E G).symm
        (fderiv ℝ (fun w' : E => F r w') w) := by
    funext r
    ext m
    simp [iteratedFDeriv_one_apply]
  rw [heq]
  exact (continuousMultilinearCurryFin1 ℝ E G).symm.continuous.comp_continuousOn hf

lemma contDiff_scaledPath_independent
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s h b : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hhle : h ≤ 1)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) h) :
    ContDiff ℝ 1 (scaledPath b h (fun r z => independentPath Φ s r z) r) := by
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hrP : s + r ∈ profileTimeInterval T := by
    constructor
    · linarith [hs.1, hr.1]
    · linarith [hs.2, hr.2, hhle]
  have hshift : ContDiff ℝ 1 (fun z : Phase => independentPath Φ s r z) := by
    simpa [independentPath] using characteristic_shifted_contDiff hΦ hrP hsP
  have hfun : scaledPath b h (fun r z => independentPath Φ s r z) r =
      (⇑(scalePhaseCLM b h)) ∘ ((fun z : Phase => independentPath Φ s r z) ∘
        ⇑(unscalePhaseCLM b h)) := by
    funext z
    rw [scaledPath_eq_clm]
    rfl
  rw [hfun]
  exact (scalePhaseCLM b h).contDiff.comp hshift.comp_continuousLinearMap

/-- Continuity in `r` of the `w`-derivative of `Q̃` composed with the
independent relative path against a time-continuous background `B`. -/
lemma continuousOn_fderiv_scaledPredictionQ_rel_independent
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ}
    {lval : ℝ} {Φ : ℝ → ℝ → Phase → Phase} {s h b : ℝ}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hhpos : 0 < h) (hhle : h ≤ 1)
    (hχ : SmoothCutoff χ) (hN : 1 ≤ N) (hl : 0 < lval)
    {B : ℝ → Phase} (hB : ContinuousOn B (Set.Icc (0 : ℝ) h))
    (w : Phase × Phase) :
    ContinuousOn (fun r : ℝ => fderiv ℝ (fun w' : Phase × Phase =>
      scaledPredictionQ α χ row N lval b h
        (scaledRelativePath b h
          (fun r z => independentPath Φ s r z)
          (fun r _ => B r) r w')) w)
      (Set.Icc (0 : ℝ) h) := by
  let γ : ℝ → Phase → Phase := fun r z => independentPath Φ s r z
  let Q : Phase → Pos := fun q => scaledPredictionQ α χ row N lval b h q
  have hQcd : ContDiff ℝ (⊤ : ℕ∞) Q := contDiff_scaledPredictionQ hχ row hN hl b h
  have hQfcont : Continuous (fun q : Phase => fderiv ℝ Q q) := by
    exact hQcd.continuous_fderiv (by simp)
  have hscale_cont : Continuous (scalePhase b h) := continuous_scalePhase_fun b h
  have hCcont : ContinuousOn (fun r : ℝ => scalePhase b h (B r)) (Set.Icc (0 : ℝ) h) :=
    hscale_cont.comp_continuousOn hB
  have hrel_eq : ∀ (r : ℝ) (w' : Phase × Phase),
      scaledRelativePath b h γ (fun r _ => B r) r w' =
        scaledPath b h γ r w'.1 - scalePhase b h (B r) := by
    intro r w'
    unfold scaledRelativePath
    simp [scaledPath]
  have hPdiff : ∀ r ∈ Set.Icc (0 : ℝ) h, ∀ z : Phase,
      DifferentiableAt ℝ (scaledPath b h γ r) z := by
    intro r hr z
    exact (contDiff_scaledPath_independent hΦ hs hhle hr).differentiable (by norm_num) z
  have hrel_cont : ContinuousOn (fun r : ℝ =>
      scaledRelativePath b h γ (fun r _ => B r) r w) (Set.Icc (0 : ℝ) h) := by
    have hPcont : ContinuousOn (fun r : ℝ => scaledPath b h γ r w.1) (Set.Icc (0 : ℝ) h) := by
      have hind := continuousOn_independentPath hΦ hs hT hhle (unscalePhase b h w.1)
      have hcomp := hscale_cont.comp_continuousOn hind
      simpa [γ, scaledPath, Function.comp_def] using hcomp
    have hsub := hPcont.sub hCcont
    refine hsub.congr ?_
    intro r hr
    exact (hrel_eq r w).symm
  have hPfder_cont : ContinuousOn (fun r : ℝ =>
      fderiv ℝ (scaledPath b h γ r) w.1) (Set.Icc (0 : ℝ) h) := by
    have hbase := continuousOn_fderiv_scaledPath_independent hΦ hs hT hhpos hhle b
    have hmapr : ContinuousOn (fun r : ℝ => (r, w.1)) (Set.Icc (0 : ℝ) h) :=
      continuousOn_id.prodMk continuousOn_const
    have hmaps : Set.MapsTo (fun r : ℝ => (r, w.1)) (Set.Icc (0 : ℝ) h)
        (Set.Icc (0 : ℝ) h ×ˢ (univ : Set Phase)) :=
      fun r hr => ⟨hr, mem_univ _⟩
    exact hbase.comp hmapr hmaps
  have hfder_rel : ∀ r ∈ Set.Icc (0 : ℝ) h, ∀ w : Phase × Phase,
      fderiv ℝ (fun w' : Phase × Phase =>
        scaledRelativePath b h γ (fun r _ => B r) r w') w =
        (fderiv ℝ (scaledPath b h γ r) w.1).comp
          (ContinuousLinearMap.fst ℝ Phase Phase) := by
    intro r hr w'
    have hfun : (fun w'' : Phase × Phase =>
        scaledRelativePath b h γ (fun r _ => B r) r w'') =
        fun w'' => scaledPath b h γ r w''.1 - scalePhase b h (B r) := by
      funext w''
      exact hrel_eq r w''
    rw [hfun]
    have hPcomp : DifferentiableAt ℝ
        (fun w'' : Phase × Phase => scaledPath b h γ r w''.1) w' :=
      (hPdiff r hr w'.1).comp w' differentiableAt_fst
    have hconst : DifferentiableAt ℝ
        (fun _ : Phase × Phase => scalePhase b h (B r)) w' :=
      differentiableAt_const _
    have hfun2 : (fun w'' : Phase × Phase =>
        scaledPath b h γ r w''.1 - scalePhase b h (B r)) =
        (fun w'' : Phase × Phase => scaledPath b h γ r w''.1) -
          (fun _ : Phase × Phase => scalePhase b h (B r)) := rfl
    rw [hfun2, fderiv_sub hPcomp hconst]
    have hzero : fderiv ℝ (fun _ : Phase × Phase => scalePhase b h (B r)) w' = 0 := by
      simp
    rw [hzero, sub_zero]
    have hPcomp_fderiv : fderiv ℝ
        (fun w'' : Phase × Phase => scaledPath b h γ r w''.1) w' =
        (fderiv ℝ (scaledPath b h γ r) w'.1).comp
          (ContinuousLinearMap.fst ℝ Phase Phase) := by
      change fderiv ℝ (scaledPath b h γ r ∘ Prod.fst) w' =
        (fderiv ℝ (scaledPath b h γ r) w'.1).comp
          (ContinuousLinearMap.fst ℝ Phase Phase)
      rw [fderiv_comp w' (hPdiff r hr w'.1) differentiableAt_fst, fderiv_fst]
    rw [hPcomp_fderiv]
  have hQrel_cont : ContinuousOn (fun r : ℝ =>
      fderiv ℝ Q (scaledRelativePath b h γ (fun r _ => B r) r w))
      (Set.Icc (0 : ℝ) h) :=
    hQfcont.comp_continuousOn hrel_cont
  have hInner : ContinuousOn (fun r : ℝ =>
      (fderiv ℝ (scaledPath b h γ r) w.1).comp
        (ContinuousLinearMap.fst ℝ Phase Phase)) (Set.Icc (0 : ℝ) h) :=
    hPfder_cont.clm_comp continuousOn_const
  have hRHS_cont : ContinuousOn (fun r : ℝ =>
      (fderiv ℝ Q (scaledRelativePath b h γ (fun r _ => B r) r w)).comp
        ((fderiv ℝ (scaledPath b h γ r) w.1).comp
          (ContinuousLinearMap.fst ℝ Phase Phase))) (Set.Icc (0 : ℝ) h) :=
    hQrel_cont.clm_comp hInner
  refine hRHS_cont.congr ?_
  intro r hr
  have hreldiff : DifferentiableAt ℝ (fun w' : Phase × Phase =>
      scaledRelativePath b h γ (fun r _ => B r) r w') w := by
    have hfun : (fun w'' : Phase × Phase =>
        scaledRelativePath b h γ (fun r _ => B r) r w'') =
        fun w'' => scaledPath b h γ r w''.1 - scalePhase b h (B r) := by
      funext w''
      exact hrel_eq r w''
    rw [hfun]
    exact ((hPdiff r hr w.1).comp w differentiableAt_fst).sub (differentiableAt_const _)
  have hQdiff : DifferentiableAt ℝ Q
      (scaledRelativePath b h γ (fun r _ => B r) r w) :=
    hQcd.differentiable (by simp) _
  change fderiv ℝ (Q ∘ fun w' : Phase × Phase =>
      scaledRelativePath b h γ (fun r _ => B r) r w') w =
    (fderiv ℝ Q (scaledRelativePath b h γ (fun r _ => B r) r w)).comp
      ((fderiv ℝ (scaledPath b h γ r) w.1).comp
        (ContinuousLinearMap.fst ℝ Phase Phase))
  rw [fderiv_comp w hQdiff hreldiff, hfder_rel r hr w]

/-- The `hQmeasAll` regularity input of `scaledPathDerivInput_sumUpdate` for
the independent-flow base family, at orders `i ≤ 1`. -/
lemma continuousOn_iteratedFDeriv_scaledPredictionQ_independent_one
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ}
    {lval : ℝ} {Φ : ℝ → ℝ → Phase → Phase} {s h b : ℝ}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hhpos : 0 < h) (hhle : h ≤ 1)
    (hχ : SmoothCutoff χ) (hN : 1 ≤ N) (hl : 0 < lval)
    {B : ℝ → Phase} (hB : ContinuousOn B (Set.Icc (0 : ℝ) h))
    (w : Phase × Phase) :
    ∀ i, i ≤ 1 → ContinuousOn (fun r : ℝ =>
      iteratedFDeriv ℝ i
        (fun w' : Phase × Phase =>
          scaledPredictionQ α χ row N lval b h
            (scaledRelativePath b h
              (fun r z => independentPath Φ s r z)
              (fun r _ => B r) r w')) w)
      (Set.Icc (0 : ℝ) h) := by
  intro i hi
  let γ : ℝ → Phase → Phase := fun r z => independentPath Φ s r z
  let F : ℝ → Phase × Phase → Pos := fun r w' =>
    scaledPredictionQ α χ row N lval b h
      (scaledRelativePath b h γ (fun r _ => B r) r w')
  interval_cases i
  · have hrel_cont : ContinuousOn (fun r : ℝ =>
        scaledRelativePath b h γ (fun r _ => B r) r w) (Set.Icc (0 : ℝ) h) := by
      have hPcont : ContinuousOn (fun r : ℝ => scaledPath b h γ r w.1)
          (Set.Icc (0 : ℝ) h) := by
        have hind := continuousOn_independentPath hΦ hs hT hhle (unscalePhase b h w.1)
        have hscale_cont : Continuous (scalePhase b h) := continuous_scalePhase_fun b h
        have hcomp := hscale_cont.comp_continuousOn hind
        simpa [γ, scaledPath, Function.comp_def] using hcomp
      have hBscaled : ContinuousOn (fun r : ℝ => scalePhase b h (B r))
          (Set.Icc (0 : ℝ) h) := by
        have hscale_cont : Continuous (scalePhase b h) := continuous_scalePhase_fun b h
        exact hscale_cont.comp_continuousOn hB
      refine (hPcont.sub hBscaled).congr ?_
      intro r hr
      unfold scaledRelativePath
      simp [scaledPath]
    have hQcd : ContDiff ℝ (⊤ : ℕ∞) (fun q : Phase =>
        scaledPredictionQ α χ row N lval b h q) :=
      contDiff_scaledPredictionQ hχ row hN hl b h
    have hcont : ContinuousOn (fun r : ℝ => F r w) (Set.Icc (0 : ℝ) h) :=
      hQcd.continuous.comp_continuousOn hrel_cont
    exact continuousOn_iteratedFDeriv_zero_of_continuous hcont
  · have hfder := continuousOn_fderiv_scaledPredictionQ_rel_independent
      (row := row) (b := b) hΦ hs hT hhpos hhle hχ hN hl hB w
    exact continuousOn_iteratedFDeriv_one_of_fderiv hfder

end RieszChaos
