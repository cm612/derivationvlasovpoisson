module

public import RieszChaos.ProofsB.S5.S5DerivAux
public import RieszChaos.ProofsB.S4.S4Integral
public import RieszChaos.ProofsB.S4.S4VelocityGlobal
public import RieszChaos.ProofsB.S5.Base.S5IndependentBase

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos


/-! ## Continuity of parameter interval integrals on a closed interval -/

/-- A function continuous on `X × [a,b]` has a continuous parameter integral
over `[a,b]`. -/
lemma continuous_intervalIntegral_of_continuousOn_Icc
    {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn (fun p : X × ℝ => F p.1 p.2)
      ((univ : Set X) ×ˢ Set.Icc a b)) :
    Continuous (fun x : X => ∫ r in a..b, F x r) := by
  let cs : ℝ → ℝ := fun r => max a (min b r)
  have hcs_cont : Continuous cs := by
    unfold cs
    fun_prop
  have hcs_mem : ∀ r : ℝ, cs r ∈ Set.Icc a b := by
    intro r
    constructor
    · exact le_max_left a _
    · have h1 : min b r ≤ b := min_le_left b r
      exact max_le hab h1
  let Fext : X → ℝ → E := fun x r => F x (cs r)
  have hFext : Continuous (fun p : X × ℝ => Fext p.1 p.2) := by
    have hmap : Continuous (fun p : X × ℝ => (p.1, cs p.2)) :=
      continuous_fst.prodMk (hcs_cont.comp continuous_snd)
    have hcomp := hF.comp_continuous hmap (fun p => ⟨mem_univ _, hcs_mem p.2⟩)
    simpa [Fext, Function.comp_def] using hcomp
  have heq : ∀ x : X, ∫ r in a..b, F x r = ∫ r in a..b, Fext x r := by
    intro x
    refine intervalIntegral.integral_congr ?_
    intro r hr
    rw [Set.uIcc_of_le hab] at hr
    simp only [Fext, cs]
    rw [min_eq_right hr.2, max_eq_right hr.1]
  simp_rw [heq]
  have hcont := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := (volume : Measure ℝ)) (a₀ := a)
    (f := fun x : X => fun r : ℝ => Fext x r) hFext
    (s := fun _ : X => b) continuous_const
  simpa [Fext] using hcont

/-- Joint continuity of `(x,u) ↦ ∫_0^u F(x,r) dr` on `X × [0,h]` when `F` is
continuous on `X × [0,h]`. -/
lemma continuousOn_intervalIntegral_parameter
    {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → ℝ → E} {h : ℝ} (hh : 0 ≤ h)
    (hF : ContinuousOn (fun p : X × ℝ => F p.1 p.2)
      ((univ : Set X) ×ˢ Set.Icc 0 h)) :
    ContinuousOn (fun p : X × ℝ => ∫ r in (0 : ℝ)..p.2, F p.1 r)
      ((univ : Set X) ×ˢ Set.Icc 0 h) := by
  let cs : ℝ → ℝ := fun r => max 0 (min h r)
  have hcs_cont : Continuous cs := by
    unfold cs
    fun_prop
  have hcs_mem : ∀ r : ℝ, cs r ∈ Set.Icc 0 h := by
    intro r
    constructor
    · exact le_max_left 0 _
    · exact max_le hh (min_le_left h r)
  let Fext : X → ℝ → E := fun x r => F x (cs r)
  have hFext : Continuous (fun p : X × ℝ => Fext p.1 p.2) := by
    have hmap : Continuous (fun p : X × ℝ => (p.1, cs p.2)) :=
      continuous_fst.prodMk (hcs_cont.comp continuous_snd)
    have hcomp := hF.comp_continuous hmap (fun p => ⟨mem_univ _, hcs_mem p.2⟩)
    simpa [Fext, Function.comp_def] using hcomp
  let Gext : (X × ℝ) → ℝ → E := fun q r => Fext q.1 r
  have hGext : Continuous (fun p : (X × ℝ) × ℝ => Gext p.1 p.2) := by
    have hmap : Continuous (fun p : (X × ℝ) × ℝ => (p.1.1, p.2)) :=
      continuous_fst.fst.prodMk continuous_snd
    simpa [Gext, Function.comp_def] using hFext.comp hmap
  have hcont := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := (volume : Measure ℝ)) (a₀ := 0)
    (f := Gext) hGext (s := fun p : X × ℝ => p.2) continuous_snd
  have hcontOn : ContinuousOn (fun p : X × ℝ => ∫ r in (0 : ℝ)..p.2, Fext p.1 r)
      ((univ : Set X) ×ˢ Set.Icc 0 h) := by
    simpa [Gext] using hcont.continuousOn
  refine hcontOn.congr ?_
  intro p hp
  have hp2 : p.2 ∈ Set.Icc 0 h := hp.2
  refine intervalIntegral.integral_congr ?_
  intro r hr
  rw [Set.uIcc_of_le hp2.1] at hr
  simp only [Fext, cs]
  rw [min_eq_right (le_trans hr.2 hp2.2), max_eq_right hr.1]

/-! ## Smoothness of the scaled force and of the majorant in the initial phase -/

/-- `scaledPredictionQ` is smooth in `q`, from S1/S4 smoothness of `predictionQ`. -/
lemma contDiff_scaledPredictionQ {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (b h : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun q : Phase => scaledPredictionQ α χ row N lval b h q) := by
  let A : Phase →L[ℝ] Phase :=
    ((b : ℝ) • ContinuousLinearMap.fst ℝ Pos Pos).prod
      (((b / h : ℝ)) • ContinuousLinearMap.snd ℝ Pos Pos)
  let out : Pos →L[ℝ] Pos := ((h / b : ℝ)) • ContinuousLinearMap.id ℝ Pos
  have hA_apply : ∀ p : Phase, A p = (b • p.1, (b / h : ℝ) • p.2) := by
    intro p; rfl
  have hfun : (fun q : Phase => scaledPredictionQ α χ row N lval b h q) =
      fun q : Phase => out (predictionQ α χ row N lval (A q).1 (A q).2) := by
    funext q
    simp [scaledPredictionQ, out, A]
  let Qfun : Phase → Pos := fun q => predictionQ α χ row N lval q.1 q.2
  have hQcd : ContDiff ℝ (⊤ : ℕ∞) Qfun := by
    simpa [Qfun] using contDiff_predictionQ' hχ row hN hl
  rw [hfun]
  have hQcomp : ContDiff ℝ (⊤ : ℕ∞) (fun q : Phase => Qfun (A q)) :=
    hQcd.comp A.contDiff
  exact out.contDiff.comp hQcomp

lemma contDiff_scaledPredictionQ_of_le {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {N : ℕ} {lval : ℝ} (hχ : SmoothCutoff χ) (hN : 1 ≤ N) (hl : 0 < lval)
    (b h : ℝ) (j : ℕ) :
    ContDiff ℝ (j : ℕ∞)
      (fun q : Phase => scaledPredictionQ α χ row N lval b h q) :=
  (contDiff_scaledPredictionQ hχ row hN hl b h).of_le
    (WithTop.coe_le_coe.mpr le_top)

/-- Continuity in `r` of the independent majorant `MAt` for arbitrary initial
phases. -/
lemma continuousOn_predictionMAt_all
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s h : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T) (hhle : h ≤ 1)
    (row : ScalesRow) (N : ℕ) (lval : ℝ) (hN : 1 ≤ N) (hl : 0 < lval)
    (z₁ z₂ : Phase) :
    ContinuousOn (fun r : ℝ => predictionMAt row N lval Φ s r z₁ z₂)
      (Set.Icc (0 : ℝ) h) :=
  continuousOn_predictionMAt_ind hΦ hs hT hhle row N lval hN hl z₁ z₂

/-- Continuity in `r` of the force along two continuous paths. -/
lemma continuousOn_predictionQ_sub_paths
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ}
    (hχ : SmoothCutoff χ)
    {γ B : ℝ → Phase} {h : ℝ}
    (hγ : ContinuousOn γ (Set.Icc (0 : ℝ) h))
    (hB : ContinuousOn B (Set.Icc (0 : ℝ) h)) :
    ContinuousOn (fun r : ℝ => predictionQ α χ row N lval
      (position (γ r - B r)) (velocity (γ r - B r)))
      (Set.Icc (0 : ℝ) h) :=
  continuousOn_predictionQ_comp hχ (hγ.sub hB)

/-! ## Smoothness of the scaled velocity summand in the pair variable -/

end RieszChaos
