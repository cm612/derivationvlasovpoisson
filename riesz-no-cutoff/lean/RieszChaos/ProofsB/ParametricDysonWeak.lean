module

public import RieszChaos.ProofsB.BackwardTestDyson
public import RieszChaos.ProofsB.ParametricWeakGlobal
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Order.Filter.AtTopBot.Finset
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Filter Topology Set
open scoped Topology BigOperators BoundedContinuousFunction
open RieszChaos RieszChaos.Proofs

@[expose] public section

namespace RieszChaos.ProofsB

namespace M6Weak

noncomputable section

/-- Pointwise generator family: bounded endomorphisms of `CbOne` realizing the
transposed pulled-back kernel integral, uniformly bounded in norm, and sending
jointly continuous `CbOne`-families to jointly continuous families (value and
phase-derivative components). -/
structure IsParametricGeneratorFamily (T : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (G : ℝ → CbOneCLM) : Prop where
  realize : ∀ t ∈ profileTimeInterval T, ∀ b : CbOne, ∀ z : Phase,
    (G t b : CbOneAmbient).1 z =
      ∫ z' : Phase, transposedKernel (pulledBackKernel 2 f Φ t) z z' *
        ((b : CbOneAmbient).1 z') ∂(vlasovMeasure f 0)
  bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ profileTimeInterval T, ‖G t‖ ≤ M
  param_val : ∀ (u : ℝ → CbOne) (B : ℝ), 0 ≤ B →
      (∀ s ∈ profileTimeInterval T, ‖u s‖ ≤ B) →
      ContinuousOn (fun p : ℝ × Phase => ((u p.1 : CbOneAmbient).1) p.2)
        (profileTimeInterval T ×ˢ (univ : Set Phase)) →
      ContinuousOn (fun p : ℝ × Phase =>
          ((G p.1 (u p.1) : CbOneAmbient).1) p.2)
        (profileTimeInterval T ×ˢ (univ : Set Phase))

/-! ## Elementary calculus helpers -/

lemma fderiv_slice_eq {F : ℝ × Phase → ℝ} {t : ℝ} {z : Phase}
    (hF : DifferentiableAt ℝ F (t, z)) :
    fderiv ℝ (fun z' => F (t, z')) z =
      (fderiv ℝ F (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ Phase) := by
  have h1 : HasFDerivAt F (fderiv ℝ F (t, z)) (t, z) := hF.hasFDerivAt
  have h2 : HasFDerivAt (fun w : Phase => (t, w))
      (ContinuousLinearMap.inr ℝ ℝ Phase) z := by
    have h0 : HasFDerivAt (fun _ : Phase => t) (0 : Phase →L[ℝ] ℝ) z :=
      hasFDerivAt_const t z
    have h1 : HasFDerivAt (fun w : Phase => w) (ContinuousLinearMap.id ℝ Phase) z :=
      hasFDerivAt_id z
    have h2' := h0.prodMk h1
    have hder : ContinuousLinearMap.prod (0 : Phase →L[ℝ] ℝ) (ContinuousLinearMap.id ℝ Phase) =
        ContinuousLinearMap.inr ℝ ℝ Phase := by
      ext w <;> simp
    rw [hder] at h2'
    exact h2'
  have h3 := h1.comp z h2
  have hfun : (F ∘ fun w : Phase => (t, w)) = fun z' => F (t, z') := rfl
  rw [hfun] at h3
  exact h3.fderiv

lemma continuous_slice_fderiv {F : ℝ × Phase → ℝ} (hF : ContDiff ℝ 1 F) :
    Continuous (fun p : ℝ × Phase => fderiv ℝ (fun z' => F (p.1, z')) p.2) := by
  have hfd : Continuous (fun p : ℝ × Phase => fderiv ℝ F p) :=
    hF.continuous_fderiv (by simp)
  have hcomp : Continuous fun p : ℝ × Phase =>
      (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ Phase) := by
    fun_prop
  refine hcomp.congr fun p => ?_
  exact (fderiv_slice_eq (hF.differentiable one_ne_zero p)).symm

lemma abs_intervalIntegral_le_pow {g : ℝ → ℝ} {t₀ t C : ℝ} (hC : 0 ≤ C) (n : ℕ)
    (hg : ∀ s ∈ uIcc t₀ t, |g s| ≤ C * |s - t₀| ^ n) :
    |∫ s in t₀..t, g s| ≤ C * |t - t₀| ^ (n + 1) / (n + 1) := by
  have hcont : Continuous fun s : ℝ => C * |s - t₀| ^ n :=
    continuous_const.mul ((continuous_id.sub continuous_const).abs.pow n)
  have key : ‖∫ s in t₀..t, g s‖ ≤
      |∫ s in t₀..t, C * |s - t₀| ^ n| := by
    refine intervalIntegral.norm_integral_le_abs_of_norm_le ?_
      (hcont.intervalIntegrable t₀ t)
    refine ae_restrict_of_forall_mem measurableSet_uIoc (fun s hs => ?_)
    have hs' : s ∈ uIcc t₀ t := Set.uIoc_subset_uIcc hs
    rw [Real.norm_eq_abs]
    exact hg s hs'
  rw [Real.norm_eq_abs, RieszChaos.Proofs.pr_abs_integral_pow_eq C t₀ t n hC] at key
  simpa [mul_div_assoc] using key

lemma hasFDerivAt_intervalIntegral_z {h : ℝ → Phase → ℝ}
    {dh : ℝ → Phase → (Phase →L[ℝ] ℝ)} {t₀ t : ℝ} {z : Phase}
    (hh : Continuous fun p : ℝ × Phase => h p.1 p.2)
    (hdh : Continuous fun p : ℝ × Phase => dh p.1 p.2)
    (hdiff : ∀ s w, HasFDerivAt (fun z' => h s z') (dh s w) w) :
    HasFDerivAt (fun z' => ∫ s in t₀..t, h s z')
      (∫ s in t₀..t, dh s z) z := by
  have hswap : Continuous fun p : Phase × ℝ => h p.2 p.1 :=
    hh.comp (continuous_snd.prodMk continuous_fst)
  have hswap' : Continuous fun p : Phase × ℝ => dh p.2 p.1 :=
    hdh.comp (continuous_snd.prodMk continuous_fst)
  have hmain : HasFDerivAt (fun x : Phase => ∫ s in t₀..t, h s x)
      (∫ s in t₀..t, fderiv ℝ (fun y : Phase => h s y) z) z := by
    refine intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
      (μ := volume) (𝕜 := ℝ) (E := ℝ) (H := Phase)
      (f := fun x : Phase => fun s : ℝ => h s x) (x₀ := z) (u := univ)
      Filter.univ_mem ?_ ?_ ?_
    · exact hswap.continuousOn
    · intro s hs
      exact fun x _ => (hdiff s x).differentiableAt.differentiableWithinAt
    · refine hswap'.continuousOn.congr ?_
      intro p hp
      exact (hdiff p.2 p.1).fderiv
  have heq : (∫ s in t₀..t, fderiv ℝ (fun y : Phase => h s y) z) =
      ∫ s in t₀..t, dh s z := by
    refine intervalIntegral.integral_congr ?_
    intro s hs
    exact (hdiff s z).fderiv
  rw [heq] at hmain
  exact hmain

lemma hasDerivAt_intervalIntegral_t {h : ℝ → Phase → ℝ}
    (hh : Continuous fun p : ℝ × Phase => h p.1 p.2) (t₀ : ℝ) (t : ℝ) (z : Phase) :
    HasDerivAt (fun r => ∫ s in t₀..r, h s z) (h t z) t := by
  have hc : Continuous fun s : ℝ => h s z :=
    hh.comp (continuous_id.prodMk continuous_const)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable t₀ t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

end

namespace ParametricDysonAux

open RieszChaos RieszChaos.Proofs

variable {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-- A uniform bound on the generator norm. -/
noncomputable def genM {G : ℝ → CbOneCLM} (hG : IsParametricGeneratorFamily T f Φ G) : ℝ :=
  Classical.choose hG.bound

lemma genM_nonneg {G : ℝ → CbOneCLM} (hG : IsParametricGeneratorFamily T f Φ G) :
    0 ≤ genM hG := (Classical.choose_spec hG.bound).1

lemma genM_bound {G : ℝ → CbOneCLM} (hG : IsParametricGeneratorFamily T f Φ G)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) : ‖G t‖ ≤ genM hG :=
  (Classical.choose_spec hG.bound).2 t ht

/-- The Dyson size function `A * (4 M |t - t₀|)^n / n!`. -/
noncomputable def Bsize {G : ℝ → CbOneCLM} (hG : IsParametricGeneratorFamily T f Φ G)
    (A : ℝ) (t₀ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  A * (4 * genM hG * |t - t₀|) ^ n / (n.factorial : ℝ)

lemma Bsize_nonneg {G : ℝ → CbOneCLM} (hG : IsParametricGeneratorFamily T f Φ G)
    {A : ℝ} (hA0 : 0 ≤ A) (t₀ : ℝ) (n : ℕ) (t : ℝ) :
    0 ≤ Bsize hG A t₀ n t := by
  unfold Bsize
  have hM0 := genM_nonneg hG
  exact div_nonneg (mul_nonneg hA0 (pow_nonneg (by positivity) n)) (by positivity)

/-- Maximum of `Bsize` on the profile interval. -/
noncomputable def Bmax {G : ℝ → CbOneCLM} (hG : IsParametricGeneratorFamily T f Φ G)
    (A : ℝ) (n : ℕ) : ℝ :=
  A * (4 * genM hG * (T + 1)) ^ n / (n.factorial : ℝ)

lemma Bsize_le_Bmax {G : ℝ → CbOneCLM} (hG : IsParametricGeneratorFamily T f Φ G)
    {A : ℝ} (hA0 : 0 ≤ A) {t₀ t : ℝ}
    (ht : t ∈ profileTimeInterval T) (ht₀ : t₀ ∈ profileTimeInterval T) (n : ℕ) :
    Bsize hG A t₀ n t ≤ Bmax hG A n := by
  unfold Bsize Bmax
  have hM0 := genM_nonneg hG
  have hdist : |t - t₀| ≤ T + 1 := by
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2, ht₀.1, ht₀.2]
  have hbase : 4 * genM hG * |t - t₀| ≤ 4 * genM hG * (T + 1) := by gcongr
  have hpow : (4 * genM hG * |t - t₀|) ^ n ≤ (4 * genM hG * (T + 1)) ^ n :=
    pow_le_pow_left₀ (by positivity) hbase n
  have hfac : 0 < (n.factorial : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_left hpow hA0
  exact div_le_div_of_nonneg_right this hfac.le

lemma Bmax_nonneg {G : ℝ → CbOneCLM} (hG : IsParametricGeneratorFamily T f Φ G)
    {A : ℝ} (hA0 : 0 ≤ A) (hT : 0 ≤ T + 1) (n : ℕ) : 0 ≤ Bmax hG A n := by
  unfold Bmax
  have hM0 := genM_nonneg hG
  exact div_nonneg (mul_nonneg hA0 (pow_nonneg (by positivity) n)) (by positivity)

/-- A crude global-in-time size bound used only to get local summability. -/
noncomputable def crudeBound {G : ℝ → CbOneCLM} (hG : IsParametricGeneratorFamily T f Φ G)
    (A : ℝ) (t₀ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  A * ((n : ℝ) + 1) * (|t - t₀| + 1) *
    (4 * genM hG * (T + 1) + 2 * genM hG + 1) ^ n / (n.factorial : ℝ)

lemma crudeBound_nonneg {G : ℝ → CbOneCLM} (hG : IsParametricGeneratorFamily T f Φ G)
    {A : ℝ} (hA0 : 0 ≤ A) (hT : 0 ≤ T + 1) (t₀ : ℝ) (n : ℕ) (t : ℝ) :
    0 ≤ crudeBound hG A t₀ n t := by
  unfold crudeBound
  have hM0 := genM_nonneg hG
  exact div_nonneg (by positivity) (by positivity)

/-- Integrating an (arbitrary normed-space valued) function bounded in norm by
`genM * Bsize n` over `t₀..t` gives at most `Bsize (n+1) / 4`. -/
lemma norm_intervalIntegral_le_Bsize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → CbOneCLM}
    (hG : IsParametricGeneratorFamily T f Φ G)
    {A : ℝ} (hA0 : 0 ≤ A) (t₀ : ℝ) (n : ℕ) {t : ℝ} {g : ℝ → E}
    (hg : ∀ s ∈ uIcc t₀ t, ‖g s‖ ≤ genM hG * Bsize hG A t₀ n s) :
    ‖∫ s in t₀..t, g s‖ ≤ Bsize hG A t₀ (n + 1) t / 4 := by
  have hM0 := genM_nonneg hG
  have hfacn : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  set C : ℝ := A * genM hG * (4 * genM hG) ^ n / (n.factorial : ℝ) with hCdef
  have hC0 : 0 ≤ C := by rw [hCdef]; have := genM_nonneg hG; positivity
  have hg' : ∀ s ∈ uIcc t₀ t, ‖g s‖ ≤ C * |s - t₀| ^ n := by
    intro s hs
    have h1 := hg s hs
    have h2 : genM hG * Bsize hG A t₀ n s =
        A * genM hG * (4 * genM hG) ^ n * |s - t₀| ^ n / (n.factorial : ℝ) := by
      unfold Bsize
      rw [mul_pow]
      ring
    rw [h2] at h1
    calc ‖g s‖ ≤ A * genM hG * (4 * genM hG) ^ n * |s - t₀| ^ n / (n.factorial : ℝ) := h1
      _ = C * |s - t₀| ^ n := by rw [hCdef]; ring
  have hcont : Continuous fun s : ℝ => C * |s - t₀| ^ n :=
    continuous_const.mul ((continuous_id.sub continuous_const).abs.pow n)
  have key : ‖∫ s in t₀..t, g s‖ ≤ |∫ s in t₀..t, C * |s - t₀| ^ n| := by
    refine intervalIntegral.norm_integral_le_abs_of_norm_le ?_
      (hcont.intervalIntegrable t₀ t)
    refine ae_restrict_of_forall_mem measurableSet_uIoc (fun s hs => ?_)
    exact hg' s (Set.uIoc_subset_uIcc hs)
  rw [RieszChaos.Proofs.pr_abs_integral_pow_eq C t₀ t n hC0] at key
  have hEq : C * |t - t₀| ^ (n + 1) / (n + 1) = Bsize hG A t₀ (n + 1) t / 4 := by
    unfold Bsize
    rw [hCdef, Nat.factorial_succ, mul_pow]
    push_cast
    field_simp
    ring
  have key' : ‖∫ s in t₀..t, g s‖ ≤ C * |t - t₀| ^ (n + 1) / (n + 1) := by
    simpa [mul_div_assoc] using key
  rwa [hEq] at key'

/-- The package of data carried through the Duhamel induction at step `n`. -/
structure GoodFun {G : ℝ → CbOneCLM} (hG : IsParametricGeneratorFamily T f Φ G)
    (φ : Phase → ℝ) (A : ℝ) (t₀ : ℝ) (n : ℕ) where
  F : ℝ → Phase → ℝ
  hcd : ContDiff ℝ 1 (fun p : ℝ × Phase => F p.1 p.2)
  hbd : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
    |F t z| + ‖fderiv ℝ (fun z' => F t z') z‖ ≤ Bsize hG A t₀ n t
  hcrude : ∀ t : ℝ, ∀ z : Phase,
    |F t z| + ‖fderiv ℝ (fun z' => F t z') z‖ ≤ crudeBound hG A t₀ n t
  dt : ℝ → Phase → ℝ
  hdt : ∀ t z, HasDerivAt (fun r => F r z) (dt t z) t
  hdt_cont : Continuous fun p : ℝ × Phase => dt p.1 p.2
  hdt_bound : ∀ t z, |dt t z| ≤ if n = 0 then 0 else genM hG * Bmax hG A (n - 1)
  ht0 : ∀ z, F t₀ z = if n = 0 then φ z else 0
  witness : ℝ → CbOne
  hdt_witness : ∀ t ∈ profileTimeInterval T, ∀ z,
    dt t z = ((G t (witness t) : CbOneAmbient).1) z

lemma contDiff_slice {F : ℝ × Phase → ℝ} (hF : ContDiff ℝ 1 F) (s : ℝ) :
    ContDiff ℝ 1 (fun z : Phase => F (s, z)) :=
  hF.comp (contDiff_const.prodMk contDiff_id)

/-- Package a `C¹`-bounded slice of a `GoodFun` family as an element of
`CbOne`, using a junk value outside the time interval. -/
noncomputable def packAt {G : ℝ → CbOneCLM} (hG : IsParametricGeneratorFamily T f Φ G)
    {φ : Phase → ℝ} {A : ℝ} (hA0 : 0 ≤ A) {t₀ : ℝ} {n : ℕ}
    (X : GoodFun (T := T) (f := f) (Φ := Φ) hG φ A t₀ n) (t : ℝ) : CbOne := by
  classical
  exact if ht : t ∈ profileTimeInterval T then
    toCbOne (X.F t) ⟨Bsize_nonneg hG hA0 t₀ n t, contDiff_slice X.hcd t,
      fun z => X.hbd t ht z⟩
  else 0

lemma packAt_eq {G : ℝ → CbOneCLM} (hG : IsParametricGeneratorFamily T f Φ G)
    {φ : Phase → ℝ} {A : ℝ} (hA0 : 0 ≤ A) {t₀ : ℝ} {n : ℕ}
    (X : GoodFun (T := T) (f := f) (Φ := Φ) hG φ A t₀ n)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    packAt hG hA0 X t = toCbOne (X.F t)
      ⟨Bsize_nonneg hG hA0 t₀ n t, contDiff_slice X.hcd t,
        fun z => X.hbd t ht z⟩ := by
  simp [packAt, ht]

variable {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-- Base term of the Duhamel series: the constant (in time) terminal test. -/
noncomputable def baseGood {G : ℝ → CbOneCLM} (hG : IsParametricGeneratorFamily T f Φ G)
    (hT : 0 ≤ T + 1) (φ : Phase → ℝ) {A : ℝ} (hφ : IsCbOneBound φ A) (t₀ : ℝ) :
    GoodFun (T := T) (f := f) (Φ := Φ) hG φ A t₀ 0 where
  F := fun _ z => φ z
  hcd := hφ.2.1.comp contDiff_snd
  hbd := by
    intro t ht z
    simpa [Bsize] using hφ.2.2 z
  hcrude := by
    intro t z
    have hA0 : 0 ≤ A := hφ.1
    have hle : A ≤ crudeBound (T := T) (f := f) (Φ := Φ) hG A t₀ 0 t := by
      unfold crudeBound
      simp only [Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one]
      push_cast
      have hnonneg : 0 ≤ |t - t₀| := abs_nonneg _
      nlinarith
    exact (hφ.2.2 z).trans hle
  dt := fun _ _ => 0
  hdt := fun t z => hasDerivAt_const (x := t) (c := φ z)
  hdt_cont := continuous_const
  hdt_bound := by
    intro t z
    simp
  ht0 := by
    intro z
    simp
  witness := fun _ => 0
  hdt_witness := by
    intro t ht z
    have h0 : G t (0 : CbOne) = 0 := map_zero (G t)
    rw [h0]
    rfl


lemma abs_eval_le_norm_CbOne (x : CbOne) (z : Phase) :
    |((x : CbOneAmbient).1) z| ≤ ‖x‖ := by
  have hle := BoundedContinuousFunction.norm_coe_le_norm (x : CbOneAmbient).1 z
  have hmax : ‖(x : CbOneAmbient).1‖ ≤ ‖x‖ := by
    rw [norm_CbOne_eq]; exact le_max_left _ _
  have h := hle.trans hmax
  simpa [Real.norm_eq_abs] using h

lemma norm_deriv_eval_le_norm_CbOne (x : CbOne) (z : Phase) :
    ‖((x : CbOneAmbient).2) z‖ ≤ ‖x‖ := by
  have hle := BoundedContinuousFunction.norm_coe_le_norm (x : CbOneAmbient).2 z
  have hmax : ‖(x : CbOneAmbient).2‖ ≤ ‖x‖ := by
    rw [norm_CbOne_eq]; exact le_max_right _ _
  exact hle.trans hmax

lemma two_mul_Bmax_mul_abs_le_crude {G : ℝ → CbOneCLM}
    (hG : IsParametricGeneratorFamily T f Φ G) {A : ℝ} (hA0 : 0 ≤ A)
    (hT : 0 ≤ T + 1) (t₀ : ℝ) (n : ℕ) (t : ℝ) :
    2 * (genM hG * Bmax hG A n) * |t - t₀| ≤ crudeBound hG A t₀ (n + 1) t := by
  have hM0 := genM_nonneg hG
  set C : ℝ := 4 * genM hG * (T + 1) with hCdef
  have hC0 : 0 ≤ C := by rw [hCdef]; positivity
  set K : ℝ := 4 * genM hG * (T + 1) + 2 * genM hG + 1 with hKdef
  have hK_C : C ≤ K := by
    rw [hCdef, hKdef]
    have h : 0 ≤ 2 * genM hG := by positivity
    linarith
  have hK_2M : 2 * genM hG ≤ K := by
    rw [hKdef]
    have h : 0 ≤ 4 * genM hG * (T + 1) := by positivity
    linarith
  have hK0 : 0 ≤ K := le_trans (by positivity : 0 ≤ 2 * genM hG) hK_2M
  have hK1 : (1 : ℝ) ≤ K := by
    rw [hKdef]
    have h : 0 ≤ 4 * genM hG * (T + 1) := by positivity
    have h2 : 0 ≤ 2 * genM hG := by positivity
    linarith
  have hfact_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hfact_succ : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hBmax : Bmax hG A n = A * C ^ n / (n.factorial : ℝ) := by
    unfold Bmax; rw [hCdef]
  have hcrude : crudeBound hG A t₀ (n + 1) t =
      A * (((n : ℝ) + 1) + 1) * (|t - t₀| + 1) * K ^ (n + 1) /
        (((n : ℝ) + 1) * (n.factorial : ℝ)) := by
    unfold crudeBound
    rw [hfact_succ, ← hKdef]
    push_cast
    ring
  rw [hcrude, hBmax]
  have hL : 2 * (genM hG * (A * C ^ n / (n.factorial : ℝ))) * |t - t₀| =
      A * (2 * genM hG) * |t - t₀| * C ^ n / (n.factorial : ℝ) := by ring
  rw [hL]
  have hden1 : (0 : ℝ) < (n.factorial : ℝ) := hfact_pos
  have hden2 : (0 : ℝ) < ((n : ℝ) + 1) * (n.factorial : ℝ) := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have hnn : (0 : ℝ) ≤ |t - t₀| := abs_nonneg _
  have hkey : (2 * genM hG) * |t - t₀| * C ^ n * ((n : ℝ) + 1) ≤
      (((n : ℝ) + 1) + 1) * (|t - t₀| + 1) * K ^ (n + 1) := by
    have h1 : (2 * genM hG) ≤ K := hK_2M
    have h2 : |t - t₀| ≤ |t - t₀| + 1 := by linarith
    have h3 : C ^ n ≤ K ^ n := pow_le_pow_left₀ hC0 hK_C n
    have h4 : K ^ n ≤ K ^ (n + 1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_right (pow_nonneg hK0 n) hK1
    have h5 : ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) + 1 := by linarith
    calc (2 * genM hG) * |t - t₀| * C ^ n * ((n : ℝ) + 1)
        ≤ K * (|t - t₀| + 1) * K ^ n * (((n : ℝ) + 1) + 1) := by
          gcongr
      _ = (((n : ℝ) + 1) + 1) * (|t - t₀| + 1) * K ^ (n + 1) := by
          rw [pow_succ']
          ring
  have hA := mul_le_mul_of_nonneg_left hkey hA0
  have hfac := mul_le_mul_of_nonneg_right hA hfact_pos.le
  have hEqL : A * (2 * genM hG) * |t - t₀| * C ^ n * (((n : ℝ) + 1) * (n.factorial : ℝ)) =
      A * ((2 * genM hG) * |t - t₀| * C ^ n * ((n : ℝ) + 1)) * (n.factorial : ℝ) := by ac_rfl
  have hEqR : A * (((n : ℝ) + 1) + 1) * (|t - t₀| + 1) * K ^ (n + 1) * (n.factorial : ℝ) =
      A * ((((n : ℝ) + 1) + 1) * (|t - t₀| + 1) * K ^ (n + 1)) * (n.factorial : ℝ) := by ac_rfl
  rw [hEqL, hEqR]
  exact hfac


/-- One Duhamel step: integrate the generator action on the previous term. -/
noncomputable def stepGood {G : ℝ → CbOneCLM}
    (hG : IsParametricGeneratorFamily T f Φ G)
    (hbase : PathLossProfile T f)
    (φ : Phase → ℝ) {A : ℝ} (hφ : IsCbOneBound φ A)
    (t₀ : ℝ) (ht₀ : t₀ ∈ profileTimeInterval T) (n : ℕ)
    (X : GoodFun (T := T) (f := f) (Φ := Φ) hG φ A t₀ n) :
    GoodFun (T := T) (f := f) (Φ := Φ) hG φ A t₀ (n + 1) := by
  classical
  have hA0 : 0 ≤ A := hφ.1
  have hT : 0 < T := hbase.hT
  have hT1 : (0 : ℝ) ≤ T + 1 := by linarith
  let cl : ℝ → ℝ := fun s => (Set.projIcc (0 : ℝ) (T + 1) hT1 s : ℝ)
  have hcl_cont : Continuous cl := continuous_subtype_val.comp continuous_projIcc
  have hcl_mem : ∀ s, cl s ∈ profileTimeInterval T :=
    fun s => (Set.projIcc (0 : ℝ) (T + 1) hT1 s).2
  have hcl_eq : ∀ s ∈ profileTimeInterval T, cl s = s := by
    intro s hs
    simp [cl, Set.projIcc_of_mem hT1 hs]
  let Fn : ℝ → Phase → ℝ := X.F
  have hboundS : ∀ s ∈ profileTimeInterval T, IsCbOneBound (Fn s) (Bsize hG A t₀ n s) := by
    intro s hs
    exact ⟨Bsize_nonneg hG hA0 t₀ n s, contDiff_slice X.hcd s, fun z => X.hbd s hs z⟩
  let u : ℝ → CbOne := fun s => packAt hG hA0 X s
  have hu_eq : ∀ s (hs : s ∈ profileTimeInterval T),
      u s = toCbOne (Fn s) (hboundS s hs) := by
    intro s hs
    change packAt hG hA0 X s = toCbOne (Fn s) (hboundS s hs)
    rw [packAt_eq hG hA0 X hs]
  have hu_bound : ∀ s ∈ profileTimeInterval T, ‖u s‖ ≤ Bmax hG A n := by
    intro s hs
    rw [hu_eq s hs]
    exact (norm_toCbOne_le (Fn s) (hboundS s hs)).trans (Bsize_le_Bmax hG hA0 hs ht₀ n)
  have hu_val_cont : ContinuousOn
      (fun p : ℝ × Phase => ((u p.1 : CbOneAmbient).1) p.2)
      (profileTimeInterval T ×ˢ (univ : Set Phase)) := by
    have hcont : Continuous (fun p : ℝ × Phase => Fn p.1 p.2) := X.hcd.continuous
    refine ContinuousOn.congr hcont.continuousOn ?_
    intro p hp
    have hpeq : u p.1 = toCbOne (Fn p.1) (hboundS p.1 hp.1) := hu_eq p.1 hp.1
    simp [hpeq]
  have hu_der_cont : ContinuousOn
      (fun p : ℝ × Phase => ((u p.1 : CbOneAmbient).2) p.2)
      (profileTimeInterval T ×ˢ (univ : Set Phase)) := by
    refine ContinuousOn.congr (continuous_slice_fderiv X.hcd).continuousOn ?_
    intro p hp
    have hpeq : u p.1 = toCbOne (Fn p.1) (hboundS p.1 hp.1) := hu_eq p.1 hp.1
    simp [hpeq, Fn]
  have hBmax0 : 0 ≤ Bmax hG A n := Bmax_nonneg hG hA0 hT1 n
  have hact := hG.param_val u (Bmax hG A n) hBmax0 hu_bound hu_val_cont
  let h : ℝ → Phase → ℝ :=
    fun s z => ((G (cl s) (u (cl s)) : CbOneAmbient).1) z
  let dh : ℝ → Phase → (Phase →L[ℝ] ℝ) :=
    fun s z => ((G (cl s) (u (cl s)) : CbOneAmbient).2) z
  have hmap : Continuous fun p : ℝ × Phase => (cl p.1, p.2) :=
    (hcl_cont.comp continuous_fst).prodMk continuous_snd
  have hmaps : ∀ p : ℝ × Phase,
      (cl p.1, p.2) ∈ profileTimeInterval T ×ˢ (univ : Set Phase) :=
    fun p => ⟨hcl_mem p.1, mem_univ _⟩
  have hcont : Continuous fun p : ℝ × Phase => h p.1 p.2 := by
    have hc := hact.comp_continuous hmap hmaps
    simpa [Function.comp_def, h] using hc
  have hstep_bound : ∀ s z, |h s z| ≤ genM hG * Bmax hG A n := by
    intro s z
    have h1 : |((G (cl s) (u (cl s)) : CbOneAmbient).1) z| ≤
        ‖G (cl s) (u (cl s))‖ := abs_eval_le_norm_CbOne _ z
    have h2 : ‖G (cl s) (u (cl s))‖ ≤ genM hG * Bmax hG A n := by
      calc ‖G (cl s) (u (cl s))‖ ≤ ‖G (cl s)‖ * ‖u (cl s)‖ := (G (cl s)).le_opNorm _
        _ ≤ genM hG * Bmax hG A n :=
            mul_le_mul (genM_bound hG (hcl_mem s)) (hu_bound (cl s) (hcl_mem s))
              (norm_nonneg _) (genM_nonneg hG)
    simpa [h] using h1.trans h2
  have hdh_bound : ∀ s z, ‖dh s z‖ ≤ genM hG * Bmax hG A n := by
    intro s z
    have h1 : ‖dh s z‖ ≤ ‖G (cl s) (u (cl s))‖ := by
      have := norm_deriv_eval_le_norm_CbOne (G (cl s) (u (cl s))) z
      simpa [dh] using this
    have h2 : ‖G (cl s) (u (cl s))‖ ≤ genM hG * Bmax hG A n := by
      calc ‖G (cl s) (u (cl s))‖ ≤ ‖G (cl s)‖ * ‖u (cl s)‖ := (G (cl s)).le_opNorm _
        _ ≤ genM hG * Bmax hG A n :=
            mul_le_mul (genM_bound hG (hcl_mem s)) (hu_bound (cl s) (hcl_mem s))
              (norm_nonneg _) (genM_nonneg hG)
    exact h1.trans h2
  have hdiff : ∀ s w, HasFDerivAt (fun z' => h s z') (dh s w) w := by
    intro s w
    have hx := (G (cl s) (u (cl s)) : CbOne).property
    have hderiv : fderiv ℝ (fun z' => h s z') w = dh s w := by
      have h2 := (hx.2 w).symm
      simpa [h, dh] using h2
    have hf := (hx.1.differentiable_one w).hasFDerivAt
    have hfun : ((G (cl s) (u (cl s)) : CbOneAmbient).1.toFun) = fun z' => h s z' := by
      funext z'; rfl
    have hf' : HasFDerivAt (fun z' => h s z')
        (fderiv ℝ (fun z' => h s z') w) w := by
      rw [hfun] at hf
      exact hf
    rw [hderiv] at hf'
    exact hf'
  have hdiff_cd : ∀ s : ℝ, ContDiff ℝ 1 (fun z' => h s z') := by
    intro s
    have hx := (G (cl s) (u (cl s)) : CbOne).property
    simpa [h] using hx.1
  have hbd_all : ∀ s : ℝ, ∀ w : Phase,
      ‖fderiv ℝ (fun z' => h s z') w‖ ≤ genM hG * Bmax hG A n := by
    intro s w
    have h1 : fderiv ℝ (fun z' => h s z') w = dh s w := by
      have hx := (G (cl s) (u (cl s)) : CbOne).property
      have h2 := (hx.2 w).symm
      simpa [h, dh] using h2
    rw [h1]
    exact hdh_bound s w
  let F' : ℝ → Phase → ℝ := fun t z => ∫ s in t₀..t, h s z
  have hderiv_t : ∀ t z, HasDerivAt (fun r => F' r z) (h t z) t :=
    fun t z => hasDerivAt_intervalIntegral_t hcont t₀ t z
  have hderiv_z : ∀ t z, HasFDerivAt (fun z' => F' t z')
      (∫ s in t₀..t, dh s z) z := by
    intro t z
    have hEq : (∫ s in t₀..t, fderiv ℝ (fun z' => h s z') z) =
        ∫ s in t₀..t, dh s z := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      exact (hdiff s z).fderiv
    have hmain := m6_hasFDerivAt_intervalIntegral_z (t₀ := t₀) (t := t) (z := z)
      (C := genM hG * Bmax hG A n) hcont
      (fun s hs => hdiff_cd s) (fun s hs w => hbd_all s w)
    rw [hEq] at hmain
    exact hmain
  let f1 : ℝ → Phase → (ℝ →L[ℝ] ℝ) := fun t z =>
    ContinuousLinearMap.toSpanSingleton ℝ (h t z)
  let f2 : ℝ → Phase → (Phase →L[ℝ] ℝ) := fun t z => ∫ s in t₀..t, dh s z
  have hf1_cont : Continuous fun p : ℝ × Phase => f1 p.1 p.2 := by
    have hc : Continuous fun p : ℝ × Phase => h p.1 p.2 := hcont
    exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp hc
  have hf2_cont : Continuous fun p : ℝ × Phase => f2 p.1 p.2 := by
    have hcont2 : Continuous fun p : ℝ × Phase =>
        ∫ s in t₀..p.1, fderiv ℝ (fun z' => h s z') p.2 :=
      m6_continuous_intervalIntegral_fderiv (h := h) (t₀ := t₀) (C := genM hG * Bmax hG A n)
        hcont hdiff_cd hbd_all
    have hfun : (fun p : ℝ × Phase => f2 p.1 p.2) =
        fun p : ℝ × Phase => ∫ s in t₀..p.1, fderiv ℝ (fun z' => h s z') p.2 := by
      funext p
      refine intervalIntegral.integral_congr fun s hs => ?_
      exact (hdiff s p.2).fderiv.symm
    rw [hfun]
    exact hcont2
  have hstrict : ∀ p : ℝ × Phase,
      HasStrictFDerivAt (fun q : ℝ × Phase => F' q.1 q.2)
        ((f1 p.1 p.2).coprod (f2 p.1 p.2)) p := by
    intro p
    refine hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ)
      (f := fun t z => F' t z) (f₁ := f1) (f₂ := f2) ?_ ?_ ?_ ?_
    · refine Filter.Eventually.of_forall fun v => ?_
      have hd := hasDerivAt_iff_hasFDerivAt.mp (hderiv_t v.1 v.2)
      change HasFDerivAt (fun t => F' t v.2)
        (ContinuousLinearMap.toSpanSingleton ℝ (h v.1 v.2)) v.1
      exact hd
    · refine Filter.Eventually.of_forall fun v => ?_
      change HasFDerivAt (fun z => F' v.1 z) (∫ s in t₀..v.1, dh s v.2) v.2
      exact hderiv_z v.1 v.2
    · exact hf1_cont.continuousAt
    · exact hf2_cont.continuousAt
  have hcd' : ContDiff ℝ 1 (fun p : ℝ × Phase => F' p.1 p.2) := by
    rw [contDiff_one_iff_hasFDerivAt]
    let Fd : ℝ × Phase → (ℝ × Phase →L[ℝ] ℝ) :=
      fun p => (f1 p.1 p.2).coprod (f2 p.1 p.2)
    have hFd : Continuous Fd := by
      exact (ContinuousLinearMap.coprodEquivL ℝ).continuous.comp (hf1_cont.prodMk hf2_cont)
    exact ⟨Fd, hFd, fun p => (hstrict p).hasFDerivAt⟩
  have hsub : ∀ t ∈ profileTimeInterval T, uIcc t₀ t ⊆ profileTimeInterval T := by
    intro t ht
    exact Set.uIcc_subset_Icc ht₀ ht
  have hval_step : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      |F' t z| ≤ Bsize hG A t₀ (n + 1) t / 4 := by
    intro t ht z
    have hb := norm_intervalIntegral_le_Bsize hG hA0 t₀ n (t := t)
      (g := fun s : ℝ => h s z) (fun s hs => ?_)
    · rw [Real.norm_eq_abs] at hb
      simpa [F'] using hb
    have hsS : s ∈ profileTimeInterval T := hsub t ht hs
    have hcl : cl s = s := hcl_eq s hsS
    have hx : |h s z| ≤ genM hG * Bsize hG A t₀ n s := by
      have h1 : |((G (cl s) (u (cl s)) : CbOneAmbient).1) z| ≤ ‖G (cl s) (u (cl s))‖ :=
        abs_eval_le_norm_CbOne (G (cl s) (u (cl s))) z
      have h2 : ‖G (cl s) (u (cl s))‖ ≤ genM hG * Bsize hG A t₀ n s := by
        have hgs : ‖u (cl s)‖ ≤ Bsize hG A t₀ n s := by
          rw [hcl, hu_eq s hsS]
          exact norm_toCbOne_le (Fn s) (hboundS s hsS)
        calc ‖G (cl s) (u (cl s))‖ ≤ ‖G (cl s)‖ * ‖u (cl s)‖ :=
              (G (cl s)).le_opNorm _
          _ ≤ genM hG * Bsize hG A t₀ n s :=
              mul_le_mul (genM_bound hG (hcl_mem s)) hgs (norm_nonneg _) (genM_nonneg hG)
      simpa [h] using h1.trans h2
    exact hx
  have hder_step : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖fderiv ℝ (fun z' => F' t z') z‖ ≤ Bsize hG A t₀ (n + 1) t / 4 := by
    intro t ht z
    rw [(hderiv_z t z).fderiv]
    have hbound : ∀ s ∈ uIcc t₀ t, ‖dh s z‖ ≤ genM hG * Bsize hG A t₀ n s := by
      intro s hs
      have hsS : s ∈ profileTimeInterval T := hsub t ht hs
      have hcl : cl s = s := hcl_eq s hsS
      have h1 : ‖dh s z‖ ≤ ‖G (cl s) (u (cl s))‖ := by
        have := norm_deriv_eval_le_norm_CbOne (G (cl s) (u (cl s))) z
        simpa [dh] using this
      have h2 : ‖G (cl s) (u (cl s))‖ ≤ genM hG * Bsize hG A t₀ n s := by
        have hgs : ‖u (cl s)‖ ≤ Bsize hG A t₀ n s := by
          rw [hcl, hu_eq s hsS]
          exact norm_toCbOne_le (Fn s) (hboundS s hsS)
        calc ‖G (cl s) (u (cl s))‖ ≤ ‖G (cl s)‖ * ‖u (cl s)‖ :=
              (G (cl s)).le_opNorm _
          _ ≤ genM hG * Bsize hG A t₀ n s :=
              mul_le_mul (genM_bound hG (hcl_mem s)) hgs (norm_nonneg _) (genM_nonneg hG)
      exact h1.trans h2
    exact norm_intervalIntegral_le_Bsize hG hA0 t₀ n hbound
  have hbd' : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      |F' t z| + ‖fderiv ℝ (fun z' => F' t z') z‖ ≤ Bsize hG A t₀ (n + 1) t := by
    intro t ht z
    have h1 := hval_step t ht z
    have h2 := hder_step t ht z
    have hnn := Bsize_nonneg hG hA0 t₀ (n + 1) t
    linarith
  have hcrude' : ∀ t : ℝ, ∀ z : Phase,
      |F' t z| + ‖fderiv ℝ (fun z' => F' t z') z‖ ≤ crudeBound hG A t₀ (n + 1) t := by
    intro t z
    have hHb : ∀ s : ℝ, |h s z| ≤ genM hG * Bmax hG A n := fun s => hstep_bound s z
    have hHbd : ∀ s : ℝ, ‖dh s z‖ ≤ genM hG * Bmax hG A n := fun s => hdh_bound s z
    have hC0 : 0 ≤ genM hG * Bmax hG A n :=
      mul_nonneg (genM_nonneg hG) (Bmax_nonneg hG hA0 hT1 n)
    have hFval : |F' t z| ≤ (genM hG * Bmax hG A n) * |t - t₀| := by
      have key : ‖∫ s in t₀..t, h s z‖ ≤
          |∫ s in t₀..t, (genM hG * Bmax hG A n) * (1 : ℝ)| := by
        refine intervalIntegral.norm_integral_le_abs_of_norm_le ?_
          (intervalIntegrable_const)
        refine Filter.Eventually.of_forall fun s => ?_
        rw [Real.norm_eq_abs]
        simpa using hHb s
      rw [Real.norm_eq_abs] at key
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, abs_mul,
        abs_of_nonneg hC0] at key
      simpa [F', mul_comm] using key
    have hFder : ‖fderiv ℝ (fun z' => F' t z') z‖ ≤ (genM hG * Bmax hG A n) * |t - t₀| := by
      rw [(hderiv_z t z).fderiv]
      have key : ‖∫ s in t₀..t, dh s z‖ ≤
          |∫ s in t₀..t, (genM hG * Bmax hG A n) * (1 : ℝ)| := by
        refine intervalIntegral.norm_integral_le_abs_of_norm_le ?_
          (intervalIntegrable_const)
        refine Filter.Eventually.of_forall fun s => ?_
        simpa using hHbd s
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, abs_mul,
        abs_of_nonneg hC0] at key
      simpa [mul_comm] using key
    calc |F' t z| + ‖fderiv ℝ (fun z' => F' t z') z‖
        ≤ (genM hG * Bmax hG A n) * |t - t₀| + (genM hG * Bmax hG A n) * |t - t₀| :=
          add_le_add hFval hFder
      _ = 2 * (genM hG * Bmax hG A n) * |t - t₀| := by ring
      _ ≤ crudeBound hG A t₀ (n + 1) t := two_mul_Bmax_mul_abs_le_crude hG hA0 hT1 t₀ n t
  refine ⟨F', hcd', hbd', hcrude', h, hderiv_t, hcont,
    fun t z => by simpa using hstep_bound t z, ?_, u, ?_⟩
  · intro z
    have hne : n + 1 ≠ 0 := Nat.succ_ne_zero n
    simp [F', hne]
  · intro t ht z
    have hcl : cl t = t := hcl_eq t ht
    simp [h, hcl]


/-- The Duhamel series terms, defined recursively by `stepGood`. -/
noncomputable def seqGood {G : ℝ → CbOneCLM}
    (hG : IsParametricGeneratorFamily T f Φ G)
    (hbase : PathLossProfile T f)
    (φ : Phase → ℝ) {A : ℝ} (hφ : IsCbOneBound φ A)
    (t₀ : ℝ) (ht₀ : t₀ ∈ profileTimeInterval T) (n : ℕ) :
    GoodFun (T := T) (f := f) (Φ := Φ) hG φ A t₀ n :=
  match n with
  | 0 => baseGood hG (by linarith [hbase.hT]) φ hφ t₀
  | n + 1 =>
      stepGood (T := T) (f := f) (Φ := Φ) hG hbase φ hφ t₀ ht₀ n
        (seqGood hG hbase φ hφ t₀ ht₀ n)

/-- Summability of the crude bounds. -/
lemma summable_crudeBound {G : ℝ → CbOneCLM}
    (hG : IsParametricGeneratorFamily T f Φ G) {A : ℝ} (hA0 : 0 ≤ A)
    (t₀ : ℝ) (hT : 0 ≤ T + 1) (t : ℝ) :
    Summable fun n : ℕ => crudeBound (T := T) (f := f) (Φ := Φ) hG A t₀ n t := by
  have hM0 := genM_nonneg hG
  set K : ℝ := 4 * genM hG * (T + 1) + 2 * genM hG + 1 with hKdef
  have hK0 : 0 ≤ K := by rw [hKdef]; positivity
  have hnat : ∀ n : ℕ, (n : ℝ) + 1 ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
        have h2 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) := by
          rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 2) n]
        have h4 : (n : ℝ) + 1 + 1 ≤ ((n : ℝ) + 1) * 2 := by nlinarith
        have h5 : ((n : ℝ) + 1) * 2 ≤ (2 : ℝ) ^ n * 2 := by nlinarith
        have h6 : (2 : ℝ) ^ n * 2 = (2 : ℝ) ^ (n + 1) := by rw [pow_succ]
        push_cast
        linarith
  have hmajor : ∀ n : ℕ, crudeBound (T := T) (f := f) (Φ := Φ) hG A t₀ n t ≤
      A * (|t - t₀| + 1) * ((2 * K) ^ n / (n.factorial : ℝ)) := by
    intro n
    unfold crudeBound
    have hcoef : 0 ≤ A * (|t - t₀| + 1) := by positivity
    have hle : ((n : ℝ) + 1) * K ^ n ≤ (2 * K) ^ n := by
      calc ((n : ℝ) + 1) * K ^ n ≤ (2 : ℝ) ^ n * K ^ n :=
            mul_le_mul_of_nonneg_right (hnat n) (pow_nonneg hK0 n)
        _ = (2 * K) ^ n := by rw [mul_pow]
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    have hm := mul_le_mul_of_nonneg_left hle hcoef
    calc A * ((n : ℝ) + 1) * (|t - t₀| + 1) * K ^ n / (n.factorial : ℝ)
        = (A * (|t - t₀| + 1)) * (((n : ℝ) + 1) * K ^ n) / (n.factorial : ℝ) := by ring
      _ ≤ (A * (|t - t₀| + 1)) * ((2 * K) ^ n) / (n.factorial : ℝ) := by gcongr
      _ = A * (|t - t₀| + 1) * ((2 * K) ^ n / (n.factorial : ℝ)) := by ring
  have hs : Summable fun n : ℕ =>
      A * (|t - t₀| + 1) * ((2 * K) ^ n / (n.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial (2 * K)).mul_left _
  exact Summable.of_nonneg_of_le (fun n => by unfold crudeBound; positivity) hmajor hs


lemma exp_eq_tsum_pow_div_factorial (x : ℝ) :
    Real.exp x = ∑' n : ℕ, x ^ n / (n.factorial : ℝ) := by
  rw [Real.exp_eq_exp_ℝ]
  exact congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) x

lemma summable_Bsize {G : ℝ → CbOneCLM} (hG : IsParametricGeneratorFamily T f Φ G)
    (A t₀ : ℝ) (t : ℝ) :
    Summable fun n : ℕ => Bsize hG A t₀ n t := by
  have h := (Real.summable_pow_div_factorial (4 * genM hG * |t - t₀|)).mul_left A
  simpa [Bsize, mul_div_assoc] using h

lemma summable_Bmax {G : ℝ → CbOneCLM} (hG : IsParametricGeneratorFamily T f Φ G)
    (A : ℝ) :
    Summable fun n : ℕ => Bmax hG A n := by
  have h := (Real.summable_pow_div_factorial (4 * genM hG * (T + 1))).mul_left A
  simpa [Bmax, mul_div_assoc] using h

lemma summable_dtBound {G : ℝ → CbOneCLM} (hG : IsParametricGeneratorFamily T f Φ G)
    (A : ℝ) :
    Summable fun n : ℕ => if n = 0 then (0 : ℝ) else genM hG * Bmax hG A (n - 1) := by
  have hM0 := genM_nonneg hG
  have hg : Summable fun n : ℕ =>
      genM hG * A * (4 * genM hG * (T + 1)) ^ n / (n.factorial : ℝ) := by
    have h := (Real.summable_pow_div_factorial (4 * genM hG * (T + 1))).mul_left
      (genM hG * A)
    simpa [mul_div_assoc] using h
  have hshift : Summable fun n : ℕ =>
      (if (n + 1) = 0 then (0 : ℝ) else genM hG * Bmax hG A ((n + 1) - 1)) := by
    refine hg.congr ?_
    intro n
    have hne : n + 1 ≠ 0 := Nat.succ_ne_zero n
    simp only [hne, if_false, Nat.add_sub_cancel]
    unfold Bmax
    ring
  exact ((summable_nat_add_iff 1).mp hshift)


set_option maxHeartbeats 2000000 in
theorem exists_backwardTest_terminal_of_weakParametricGenerator
    {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    (G : ℝ → CbOneCLM) (hG : IsParametricGeneratorFamily T f Φ G) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (φ : Phase → ℝ) (A : ℝ), IsCbOneBound φ A →
        ∀ t₀ ∈ profileTimeInterval T,
          ∃ a : ℝ → Phase → ℝ,
            IsBackwardTest 2 T f Φ a ∧ a t₀ = φ ∧
            ∀ t ∈ profileTimeInterval T, IsCbOneBound (a t) (C * A) := by
  have hTpos : 0 < T := hbase.hT
  have hT1 : (0 : ℝ) ≤ T + 1 := by linarith
  set M : ℝ := genM hG with hMdef
  have hM0 : 0 ≤ M := genM_nonneg hG
  refine ⟨2 * Real.exp (4 * M * (T + 1)), by positivity, ?_⟩
  intro φ A hφ t₀ ht₀
  have hA0 : 0 ≤ A := hφ.1
  let sq : (n : ℕ) → GoodFun (T := T) (f := f) (Φ := Φ) hG φ A t₀ n :=
    fun n => seqGood hG hbase φ hφ t₀ ht₀ n
  let F : ℕ → ℝ → Phase → ℝ := fun n => (sq n).F
  let D : ℕ → ℝ → Phase → (Phase →L[ℝ] ℝ) := fun n t z => fderiv ℝ (fun z' => F n t z') z
  let a : ℝ → Phase → ℝ := fun t z => ∑' n, F n t z
  let az : ℝ → Phase → (Phase →L[ℝ] ℝ) := fun t z => ∑' n, D n t z
  have hcrude_summable : ∀ t : ℝ, Summable fun n : ℕ => crudeBound hG A t₀ n t :=
    fun t => summable_crudeBound hG hA0 t₀ hT1 t
  have hDt : ∀ n t z, HasFDerivAt (fun z' => F n t z') (D n t z) z := by
    intro n t z
    have hslice : ContDiff ℝ 1 (fun z' => F n t z') := contDiff_slice (sq n).hcd t
    exact (hslice.differentiable one_ne_zero z).hasFDerivAt
  have hD_bound : ∀ n t z, ‖D n t z‖ ≤ crudeBound hG A t₀ n t := by
    intro n t z
    have h := (sq n).hcrude t z
    have hnn : 0 ≤ |F n t z| := abs_nonneg _
    linarith
  have hF_bound : ∀ n t z, ‖F n t z‖ ≤ crudeBound hG A t₀ n t := by
    intro n t z
    have h := (sq n).hcrude t z
    have hnn : 0 ≤ ‖D n t z‖ := norm_nonneg _
    rw [Real.norm_eq_abs]; linarith
  have haz : ∀ t z, HasFDerivAt (fun z' => a t z') (az t z) z := by
    intro t z
    have hs := hcrude_summable t
    refine hasFDerivAt_tsum (u := fun n => crudeBound hG A t₀ n t) (x₀ := (0 : Phase)) hs
      (f := fun (n : ℕ) (z' : Phase) => F n t z')
      (f' := fun (n : ℕ) (z' : Phase) => D n t z')
      (fun n w => hDt n t w) (fun n w => hD_bound n t w) ?_ z
    exact Summable.of_norm_bounded hs (fun n => hF_bound n t 0)
  have ha_time : ∀ t z, HasDerivAt (fun r => a r z)
      (∑' n, (sq n).dt t z) t := by
    intro t z
    have hs := summable_dtBound (T := T) (f := f) (Φ := Φ) hG A
    refine hasDerivAt_tsum (u := fun n => if n = 0 then (0 : ℝ) else M * Bmax hG A (n - 1))
      (y₀ := t₀) hs
      (g := fun n r => F n r z) (g' := fun n r => (sq n).dt r z)
      (fun n r => (sq n).hdt r z) ?_ ?_ t
    · intro n r
      have hb := (sq n).hdt_bound r z
      simpa [Real.norm_eq_abs] using hb
    · exact Summable.of_norm_bounded (hcrude_summable t₀) (fun n => hF_bound n t₀ z)
  have hBmax_summable : Summable fun n : ℕ => Bmax hG A n := summable_Bmax hG A
  have ha_cont_S : ContinuousOn (fun p : ℝ × Phase => a p.1 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Phase)) := by
    refine continuousOn_tsum (u := fun n => Bmax hG A n)
      (f := fun (n : ℕ) (p : ℝ × Phase) => F n p.1 p.2)
      (fun n => (sq n).hcd.continuous.continuousOn)
      hBmax_summable ?_
    intro n p hp
    have h := (sq n).hbd p.1 hp.1 p.2
    have hB := Bsize_le_Bmax hG hA0 hp.1 ht₀ n
    have h1 : |F n p.1 p.2| ≤ Bsize hG A t₀ n p.1 := by
      have hnn : 0 ≤ ‖D n p.1 p.2‖ := norm_nonneg _
      linarith
    rw [Real.norm_eq_abs]
    exact h1.trans hB
  have haz_cont_S : ContinuousOn (fun p : ℝ × Phase => az p.1 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Phase)) := by
    refine continuousOn_tsum (u := fun n => Bmax hG A n)
      (f := fun (n : ℕ) (p : ℝ × Phase) => D n p.1 p.2)
      (fun n => (continuous_slice_fderiv (sq n).hcd).continuousOn) hBmax_summable ?_
    intro n p hp
    change ‖fderiv ℝ (fun z' => (sq n).F p.1 z') p.2‖ ≤ Bmax hG A n
    have h := (sq n).hbd p.1 hp.1 p.2
    have hB := Bsize_le_Bmax hG hA0 hp.1 ht₀ n
    have hDle : ‖fderiv ℝ (fun z' => (sq n).F p.1 z') p.2‖ ≤ Bsize hG A t₀ n p.1 := by
      have hnn := abs_nonneg ((sq n).F p.1 p.2)
      linarith
    exact hDle.trans hB
  have hdtSum_cont : Continuous (fun p : ℝ × Phase => ∑' n, (sq n).dt p.1 p.2) := by
    refine continuous_tsum (u := fun n => if n = 0 then (0 : ℝ) else M * Bmax hG A (n - 1))
      (f := fun (n : ℕ) (p : ℝ × Phase) => (sq n).dt p.1 p.2) (fun n => (sq n).hdt_cont)
      (summable_dtBound (T := T) (f := f) (Φ := Φ) hG A) ?_
    intro n p
    exact (sq n).hdt_bound p.1 p.2


  -- open neighbourhood of the profile interval
  let U : Set ℝ := Metric.ball t₀ (T + 2)
  have hUopen : IsOpen U := Metric.isOpen_ball
  have hS_U : profileTimeInterval T ⊆ U := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq]
    have hdist : |t - t₀| ≤ T + 1 := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2, ht₀.1, ht₀.2]
    linarith
  let Kc : ℝ := 4 * M * (T + 1) + 2 * M + 1
  have hKc0 : 0 ≤ Kc := by
    unfold Kc
    have h4 : 0 ≤ 4 * M * (T + 1) := mul_nonneg (by positivity) hT1
    have h2 : 0 ≤ 2 * M := by positivity
    linarith
  have hW_summable : Summable fun n : ℕ =>
      A * (T + 3) * (((2 * Kc) ^ n) / (n.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial (2 * Kc)).mul_left _
  have hnat_le : ∀ n : ℕ, (n : ℝ) + 1 ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
        have h4 : (n : ℝ) + 1 + 1 ≤ ((n : ℝ) + 1) * 2 := by nlinarith
        have h5 : ((n : ℝ) + 1) * 2 ≤ (2 : ℝ) ^ n * 2 := by nlinarith
        have h6 : (2 : ℝ) ^ n * 2 = (2 : ℝ) ^ (n + 1) := by rw [pow_succ]
        push_cast
        linarith
  have haz_cont_U : ContinuousOn (fun p : ℝ × Phase => az p.1 p.2)
      (U ×ˢ (univ : Set Phase)) := by
    refine continuousOn_tsum (u := fun n => A * (T + 3) * (((2 * Kc) ^ n) / (n.factorial : ℝ)))
      (f := fun (n : ℕ) (p : ℝ × Phase) => D n p.1 p.2)
      (fun n => (continuous_slice_fderiv (sq n).hcd).continuousOn) hW_summable ?_
    intro n p hp
    have hpU : |p.1 - t₀| < T + 2 := by
      have h := hp.1
      rw [Metric.mem_ball, Real.dist_eq] at h
      exact h
    have hbound : crudeBound hG A t₀ n p.1 ≤ A * (T + 3) * (((2 * Kc) ^ n) / (n.factorial : ℝ)) := by
      unfold crudeBound
      have hKceq : (4 * genM hG * (T + 1) + 2 * genM hG + 1) = Kc := by
        unfold Kc; rw [← hMdef]
      rw [hKceq]
      have h1 : |p.1 - t₀| + 1 ≤ T + 3 := by linarith
      have h2 : ((n : ℝ) + 1) * Kc ^ n ≤ (2 * Kc) ^ n := by
        calc ((n : ℝ) + 1) * Kc ^ n ≤ (2 : ℝ) ^ n * Kc ^ n :=
              mul_le_mul_of_nonneg_right (hnat_le n) (pow_nonneg hKc0 n)
          _ = (2 * Kc) ^ n := by rw [mul_pow]
      have hA0' : 0 ≤ A := hA0
      have hfac : (0 : ℝ) < (n.factorial : ℝ) := by positivity
      calc A * ((n : ℝ) + 1) * (|p.1 - t₀| + 1) * Kc ^ n / (n.factorial : ℝ)
          = A * (|p.1 - t₀| + 1) * (((n : ℝ) + 1) * Kc ^ n) / (n.factorial : ℝ) := by ring
        _ ≤ A * (T + 3) * ((2 * Kc) ^ n) / (n.factorial : ℝ) := by gcongr
        _ = A * (T + 3) * (((2 * Kc) ^ n) / (n.factorial : ℝ)) := by ring
    exact (hD_bound n p.1 p.2).trans hbound
  let dtSum : ℝ × Phase → ℝ := fun p => ∑' n, (sq n).dt p.1 p.2
  have hdtsum_cont : Continuous dtSum := hdtSum_cont
  let Fd : ℝ × Phase → (ℝ × Phase →L[ℝ] ℝ) := fun p =>
    (ContinuousLinearMap.toSpanSingleton ℝ (dtSum p)).coprod (az p.1 p.2)
  have hUset_open : IsOpen (U ×ˢ (univ : Set Phase)) := hUopen.prod isOpen_univ
  have hFd_contOn : ContinuousOn Fd (U ×ˢ (univ : Set Phase)) := by
    have h1 : ContinuousOn
        (fun p : ℝ × Phase => ContinuousLinearMap.toSpanSingleton ℝ (dtSum p))
        (U ×ˢ (univ : Set Phase)) :=
      ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp
        hdtsum_cont).continuousOn
    have h2 : ContinuousOn (fun p : ℝ × Phase => az p.1 p.2) (U ×ˢ (univ : Set Phase)) :=
      haz_cont_U
    exact (ContinuousLinearMap.coprodEquivL ℝ).continuous.comp_continuousOn (h1.prodMk h2)
  have hstrictU : ∀ p ∈ U ×ˢ (univ : Set Phase),
      HasStrictFDerivAt (fun q : ℝ × Phase => a q.1 q.2) (Fd p) p := by
    intro p hp
    refine hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ)
      (f := fun t z => a t z) (f₁ := fun t z =>
        ContinuousLinearMap.toSpanSingleton ℝ (dtSum (t, z)))
      (f₂ := fun t z => az t z) ?_ ?_ ?_ ?_
    · refine Filter.Eventually.of_forall fun v => ?_
      have hd := hasDerivAt_iff_hasFDerivAt.mp (ha_time v.1 v.2)
      change HasFDerivAt (fun t => a t v.2)
        (ContinuousLinearMap.toSpanSingleton ℝ (dtSum (v.1, v.2))) v.1
      exact hd
    · refine Filter.Eventually.of_forall fun v => ?_
      change HasFDerivAt (fun z => a v.1 z) (az v.1 v.2) v.2
      exact haz v.1 v.2
    · have hc : Continuous fun p : ℝ × Phase =>
          ContinuousLinearMap.toSpanSingleton ℝ (dtSum p) :=
        (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp hdtsum_cont
      exact hc.continuousAt
    · exact haz_cont_U.continuousAt (hUset_open.mem_nhds hp)
  have hcd_Uset : ContDiffOn ℝ 1 (fun p : ℝ × Phase => a p.1 p.2)
      (U ×ˢ (univ : Set Phase)) := by
    have hdiff : DifferentiableOn ℝ (fun p : ℝ × Phase => a p.1 p.2)
        (U ×ˢ (univ : Set Phase)) := by
      intro p hp
      exact (hstrictU p hp).hasFDerivAt.differentiableAt.differentiableWithinAt
    have hcontFd : ContinuousOn (fderiv ℝ (fun p : ℝ × Phase => a p.1 p.2))
        (U ×ˢ (univ : Set Phase)) := by
      refine hFd_contOn.congr ?_
      intro p hp
      exact (hstrictU p hp).hasFDerivAt.fderiv
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen hUset_open]
    refine ⟨hdiff, ?_, ?_⟩
    · intro h; exact absurd h (by simp)
    · rw [contDiffOn_zero]; exact hcontFd


  have hexp_tsum : ∀ t : ℝ,
      (∑' n : ℕ, Bsize hG A t₀ n t) = A * Real.exp (4 * M * |t - t₀|) := by
    intro t
    unfold Bsize
    have hfun : (fun n : ℕ => A * (4 * genM hG * |t - t₀|) ^ n / (n.factorial : ℝ)) =
        fun n : ℕ => A * ((4 * genM hG * |t - t₀|) ^ n / (n.factorial : ℝ)) := by
      funext n; rw [mul_div_assoc]
    rw [hfun, tsum_mul_left, ← exp_eq_tsum_pow_div_factorial]
  have hContDiffOn_S : ContDiffOn ℝ 1 (fun p : ℝ × Phase => a p.1 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    hcd_Uset.mono (fun p hp => ⟨hS_U hp.1, hp.2⟩)
  have hBound_fun : ∀ t ∈ profileTimeInterval T, IsCbOneBound (a t)
      (2 * Real.exp (4 * M * (T + 1)) * A) := by
    intro t ht
    have hdist : |t - t₀| ≤ T + 1 := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2, ht₀.1, ht₀.2]
    have hexp_le : Real.exp (4 * M * |t - t₀|) ≤ Real.exp (4 * M * (T + 1)) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left hdist (by positivity)
    have hterm_val : ∀ n z, |F n t z| ≤ Bsize hG A t₀ n t := by
      intro n z
      have h := (sq n).hbd t ht z
      have hnn : 0 ≤ ‖D n t z‖ := norm_nonneg _
      linarith
    have hterm_der : ∀ n z, ‖D n t z‖ ≤ Bsize hG A t₀ n t := by
      intro n z
      have h := (sq n).hbd t ht z
      have hnn : 0 ≤ |F n t z| := abs_nonneg _
      linarith
    have hval_z : ∀ z : Phase, |a t z| ≤ A * Real.exp (4 * M * (T + 1)) := by
      intro z
      have hFsum_abs : Summable fun n : ℕ => |F n t z| :=
        Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => hterm_val n z)
          (summable_Bsize hG A t₀ t)
      calc |a t z| = |∑' n, F n t z| := rfl
        _ ≤ ∑' n, |F n t z| := by
            simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun n : ℕ => F n t z) hFsum_abs
        _ ≤ ∑' n, Bsize hG A t₀ n t :=
            hFsum_abs.tsum_le_tsum (fun n => hterm_val n z) (summable_Bsize hG A t₀ t)
        _ = A * Real.exp (4 * M * |t - t₀|) := hexp_tsum t
        _ ≤ A * Real.exp (4 * M * (T + 1)) := mul_le_mul_of_nonneg_left hexp_le hA0
    have hder_z : ∀ z : Phase, ‖az t z‖ ≤ A * Real.exp (4 * M * (T + 1)) := by
      intro z
      have hDsum : Summable fun n : ℕ => ‖D n t z‖ :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hterm_der n z)
          (summable_Bsize hG A t₀ t)
      calc ‖az t z‖ = ‖∑' n, D n t z‖ := rfl
        _ ≤ ∑' n, ‖D n t z‖ := norm_tsum_le_tsum_norm hDsum
        _ ≤ ∑' n, Bsize hG A t₀ n t :=
            hDsum.tsum_le_tsum (fun n => hterm_der n z) (summable_Bsize hG A t₀ t)
        _ = A * Real.exp (4 * M * |t - t₀|) := hexp_tsum t
        _ ≤ A * Real.exp (4 * M * (T + 1)) := mul_le_mul_of_nonneg_left hexp_le hA0
    have hslice_cd : ContDiff ℝ 1 (fun z : Phase => a t z) := by
      have hcomp : ContDiffOn ℝ 1 (fun z : Phase => a t z) (univ : Set Phase) := by
        have hinner : ContDiffOn ℝ 1 (fun z : Phase => (t, z)) (univ : Set Phase) :=
          contDiffOn_const.prodMk contDiffOn_id
        exact ContDiffOn.comp hcd_Uset hinner
          (by intro z _; exact ⟨hS_U ht, mem_univ z⟩)
      exact contDiffOn_univ.mp hcomp
    refine ⟨?_, hslice_cd, ?_⟩
    · positivity
    · intro z
      have h1 := hval_z z
      have h2 := hder_z z
      rw [(haz t z).fderiv]
      calc |a t z| + ‖az t z‖ ≤ A * Real.exp (4 * M * (T + 1)) +
            A * Real.exp (4 * M * (T + 1)) := add_le_add h1 h2
        _ = 2 * Real.exp (4 * M * (T + 1)) * A := by ring


  have heq_tsum : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      (∑' m : ℕ, (sq m).dt t z) =
        ∫ z' : Phase, transposedKernel (pulledBackKernel 2 f Φ t) z z' * a t z'
          ∂(vlasovMeasure f 0) := by
    intro t ht z
    let At : CbOne := toCbOne (a t) (hBound_fun t ht)
    let boundM : ∀ m : ℕ, IsCbOneBound (F m t) (Bsize hG A t₀ m t) := fun m =>
      ⟨Bsize_nonneg hG hA0 t₀ m t, contDiff_slice (sq m).hcd t,
        fun z' => (sq m).hbd t ht z'⟩
    let Um : ℕ → CbOne := fun m => packAt hG hA0 (sq m) t
    have hUm_eq : ∀ m, Um m = toCbOne (F m t) (boundM m) := by
      intro m
      change packAt hG hA0 (sq m) t = toCbOne (F m t) (boundM m)
      rw [packAt_eq hG hA0 (sq m) ht]
    have hUm_norm : ∀ m, ‖Um m‖ ≤ Bsize hG A t₀ m t := fun m => by
      rw [hUm_eq m]
      exact norm_toCbOne_le (F m t) (boundM m)
    have hUm_summable : Summable Um :=
      Summable.of_norm_bounded (f := Um) (g := fun m => Bsize hG A t₀ m t)
        (summable_Bsize hG A t₀ t) hUm_norm
    have hsum1 : Summable fun m : ℕ => ((Um m : CbOneAmbient).1) := by
      refine Summable.of_norm_bounded (f := fun m : ℕ => ((Um m : CbOneAmbient).1))
        (g := fun m => Bsize hG A t₀ m t) (summable_Bsize hG A t₀ t) fun m => ?_
      have h1 : ‖((Um m : CbOneAmbient).1)‖ ≤ ‖Um m‖ := by
        rw [norm_CbOne_eq]; exact le_max_left _ _
      exact h1.trans (hUm_norm m)
    have hsum2 : Summable fun m : ℕ => ((Um m : CbOneAmbient).2) := by
      refine Summable.of_norm_bounded (f := fun m : ℕ => ((Um m : CbOneAmbient).2))
        (g := fun m => Bsize hG A t₀ m t) (summable_Bsize hG A t₀ t) fun m => ?_
      have h1 : ‖((Um m : CbOneAmbient).2)‖ ≤ ‖Um m‖ := by
        rw [norm_CbOne_eq]; exact le_max_right _ _
      exact h1.trans (hUm_norm m)
    have hsum_amb : Summable fun m : ℕ => (Um m : CbOneAmbient) := by
      refine Summable.of_norm_bounded (f := fun m : ℕ => (Um m : CbOneAmbient))
        (g := fun m => Bsize hG A t₀ m t) (summable_Bsize hG A t₀ t) fun m => ?_
      change ‖Um m‖ ≤ Bsize hG A t₀ m t
      exact hUm_norm m
    have hAt_amb : (∑' m : ℕ, (Um m : CbOneAmbient)) = (At : CbOneAmbient) := by
      apply Prod.ext
      · apply BoundedContinuousFunction.ext
        intro z'
        let ev1 : CbOneAmbient →L[ℝ] ℝ :=
          (BoundedContinuousFunction.evalCLM ℝ z').comp
            (ContinuousLinearMap.fst ℝ (Phase →ᵇ ℝ) (Phase →ᵇ (Phase →L[ℝ] ℝ)))
        have h1 := ev1.map_tsum hsum_amb
        have hterm : ∀ m : ℕ, ev1 (Um m : CbOneAmbient) = F m t z' := by
          intro m; rw [hUm_eq m]; simp [ev1]
        have hL : ev1 (∑' m : ℕ, (Um m : CbOneAmbient)) = ∑' m : ℕ, F m t z' := by
          rw [h1]
          apply tsum_congr
          intro m
          exact hterm m
        have hR : ev1 (At : CbOneAmbient) = ∑' m : ℕ, F m t z' := by
          change (At : CbOneAmbient).1 z' = ∑' m : ℕ, F m t z'
          rw [show (At : CbOneAmbient).1 z' = a t z' from by simp [At]]
        change ev1 (∑' m : ℕ, (Um m : CbOneAmbient)) = ev1 (At : CbOneAmbient)
        rw [hL, hR]
      · apply BoundedContinuousFunction.ext
        intro z'
        let ev2 : CbOneAmbient →L[ℝ] (Phase →L[ℝ] ℝ) :=
          (BoundedContinuousFunction.evalCLM ℝ z').comp
            (ContinuousLinearMap.snd ℝ (Phase →ᵇ ℝ) (Phase →ᵇ (Phase →L[ℝ] ℝ)))
        have h1 := ev2.map_tsum hsum_amb
        have hterm : ∀ m : ℕ, ev2 (Um m : CbOneAmbient) = D m t z' := by
          intro m; rw [hUm_eq m]; simp [ev2, D]
        have hL : ev2 (∑' m : ℕ, (Um m : CbOneAmbient)) = ∑' m : ℕ, D m t z' := by
          rw [h1]
          apply tsum_congr
          intro m
          exact hterm m
        have hR : ev2 (At : CbOneAmbient) = ∑' m : ℕ, D m t z' := by
          have hAt2 : ev2 (At : CbOneAmbient) = fderiv ℝ (a t) z' := by
            simp [ev2, At]
          have hfeq : fderiv ℝ (a t) z' = az t z' := by
            change fderiv ℝ (fun z'' => a t z'') z' = az t z'
            exact (haz t z').fderiv
          rw [hAt2, hfeq]
        change ev2 (∑' m : ℕ, (Um m : CbOneAmbient)) = ev2 (At : CbOneAmbient)
        rw [hL, hR]
    have hAt_tsum : (∑' m : ℕ, Um m) = At := by
      apply Subtype.ext
      apply Prod.ext
      · apply BoundedContinuousFunction.ext
        intro z'
        have h := (evalCbOneCLM z').map_tsum hUm_summable
        have hterm : ∀ m : ℕ, evalCbOneCLM z' (Um m) = F m t z' := by
          intro m; rw [hUm_eq m]; simp [evalCbOneCLM_apply]
        have hval : evalCbOneCLM z' (∑' m : ℕ, Um m) = a t z' := by
          rw [h]
          simp_rw [hterm]
          rfl
        have hAtval : evalCbOneCLM z' At = a t z' := by
          simp [At, evalCbOneCLM_apply]
        change evalCbOneCLM z' (∑' m : ℕ, Um m) = evalCbOneCLM z' At
        rw [hval, hAtval]
      · apply BoundedContinuousFunction.ext
        intro z'
        let derEval : CbOne →L[ℝ] (Phase →L[ℝ] ℝ) :=
          LinearMap.mkContinuous
            { toFun := fun b : CbOne => ((b : CbOneAmbient).2) z'
              map_add' := fun x y => by
                change (((x : CbOneAmbient).2 + (y : CbOneAmbient).2) z') =
                  ((x : CbOneAmbient).2) z' + ((y : CbOneAmbient).2) z'
                exact BoundedContinuousFunction.add_apply _ _ _
              map_smul' := fun c x => by
                change ((c • (x : CbOneAmbient).2) z') = c • ((x : CbOneAmbient).2) z'
                exact BoundedContinuousFunction.smul_apply _ _ _ }
            1 (fun b => by
              change ‖((b : CbOneAmbient).2) z'‖ ≤ 1 * ‖b‖
              rw [one_mul]
              exact norm_deriv_eval_le_norm_CbOne b z')
        have h := derEval.map_tsum hUm_summable
        have hterm : ∀ m : ℕ, derEval (Um m) = D m t z' := by
          intro m; rw [hUm_eq m]; simp [derEval, D]
        have hval : derEval (∑' m : ℕ, Um m) = az t z' := by
          rw [h]
          simp_rw [hterm]
          rfl
        have hAtval : derEval At = az t z' := by
          have h2 : derEval At = ((At : CbOneAmbient).2) z' := rfl
          rw [h2]
          have hfeq : fderiv ℝ (a t) z' = az t z' := by
            change fderiv ℝ (fun z'' => a t z'') z' = az t z'
            exact (haz t z').fderiv
          simpa [At, hfeq] using (toCbOne_val_deriv_apply (a t) (hBound_fun t ht) z')
        change derEval (∑' m : ℕ, Um m) = derEval At
        rw [hval, hAtval]
    have hUm_hasSum : HasSum Um At := by
      have h := hUm_summable.hasSum
      rwa [hAt_tsum] at h
    have hUm_tendsto : Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N, Um m) atTop (𝓝 At) :=
      (show Tendsto (fun s : Finset ℕ => ∑ m ∈ s, Um m) atTop (𝓝 At) from hUm_hasSum).comp
        tendsto_finset_range
    have hG_tendsto : Tendsto (fun N : ℕ => G t (∑ m ∈ Finset.range N, Um m)) atTop
        (𝓝 (G t At)) :=
      ((G t).continuous.tendsto At).comp hUm_tendsto
    have heval_tendsto : Tendsto (fun N : ℕ =>
        ((G t (∑ m ∈ Finset.range N, Um m) : CbOneAmbient).1) z) atTop
        (𝓝 (((G t At : CbOne) : CbOneAmbient).1 z)) :=
      ((evalCbOneCLM z).continuous.tendsto _).comp hG_tendsto
    have hwit_eq : ∀ m : ℕ, (sq (m + 1)).witness t = Um m := by
      intro m
      simp [sq, seqGood, stepGood, Um, packAt, ht]

    have hpartial_eq : ∀ N : ℕ,
        ((G t (∑ m ∈ Finset.range N, Um m) : CbOneAmbient).1) z =
          ∑ m ∈ Finset.range N, (sq (m + 1)).dt t z := by
      intro N
      have hlin0 : G t (∑ m ∈ Finset.range N, Um m) =
          ∑ m ∈ Finset.range N, G t (Um m) :=
        map_sum (G t) (fun m => Um m) (Finset.range N)
      have hsum_eval : ((G t (∑ m ∈ Finset.range N, Um m) : CbOneAmbient).1) z =
          ∑ m ∈ Finset.range N, ((G t (Um m) : CbOneAmbient).1) z := by
        change evalCbOneCLM z (G t (∑ m ∈ Finset.range N, Um m)) =
          ∑ m ∈ Finset.range N, evalCbOneCLM z (G t (Um m))
        rw [hlin0, map_sum]
      rw [hsum_eval]
      refine Finset.sum_congr rfl fun m hm => ?_
      change ((G t (Um m) : CbOneAmbient).1) z = (sq (m + 1)).dt t z
      rw [(sq (m + 1)).hdt_witness t ht z, hwit_eq m]
    have hs_shift : Summable fun m : ℕ => (sq (m + 1)).dt t z := by
      have hs := summable_dtBound (T := T) (f := f) (Φ := Φ) hG A
      have hsh : Summable fun m : ℕ =>
          (if m + 1 = 0 then (0 : ℝ) else M * Bmax hG A (m + 1 - 1)) :=
        (summable_nat_add_iff 1).mpr hs
      refine Summable.of_norm_bounded hsh fun m => ?_
      have hb := (sq (m + 1)).hdt_bound t z
      have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
      have hb' : |(sq (m + 1)).dt t z| ≤ M * Bmax hG A ((m + 1) - 1) := by
        simpa [hne] using hb
      simpa [Real.norm_eq_abs, Nat.add_sub_cancel] using hb'
    have hshift_tendsto : Tendsto (fun N : ℕ =>
        ∑ m ∈ Finset.range N, (sq (m + 1)).dt t z) atTop
        (𝓝 (∑' m : ℕ, (sq (m + 1)).dt t z)) :=
      (hs_shift.hasSum).comp tendsto_finset_range
    have hGeq_shift : (((G t At : CbOne) : CbOneAmbient).1 z) =
        ∑' m : ℕ, (sq (m + 1)).dt t z := by
      have h1 : Tendsto (fun N : ℕ =>
          ∑ m ∈ Finset.range N, (sq (m + 1)).dt t z) atTop
          (𝓝 (((G t At : CbOne) : CbOneAmbient).1 z)) := by
        have hfun : (fun N : ℕ => ∑ m ∈ Finset.range N, (sq (m + 1)).dt t z) =
            fun N : ℕ => ((G t (∑ m ∈ Finset.range N, Um m) : CbOneAmbient).1) z := by
          funext N; exact (hpartial_eq N).symm
        rw [hfun]
        exact heval_tendsto
      exact tendsto_nhds_unique h1 hshift_tendsto
    have hdt0 : (sq 0).dt t z = 0 := by
      have hw0 : (sq 0).witness t = 0 := by
        simp [sq, seqGood, baseGood]
      have h := (sq 0).hdt_witness t ht z
      rw [h, hw0]
      have h0 : G t (0 : CbOne) = 0 := map_zero (G t)
      rw [h0]
      rfl
    have hfull : Summable fun n : ℕ => (sq n).dt t z := by
      have hs := summable_dtBound (T := T) (f := f) (Φ := Φ) hG A
      refine Summable.of_norm_bounded hs fun n => ?_
      have hb := (sq n).hdt_bound t z
      simpa [Real.norm_eq_abs] using hb
    have hsum_eq_shift : (∑' n : ℕ, (sq n).dt t z) =
        ∑' m : ℕ, (sq (m + 1)).dt t z := by
      have hcomp : Tendsto (fun N : ℕ =>
          ∑ n ∈ Finset.range (N + 1), (sq n).dt t z) atTop
          (𝓝 (∑' n : ℕ, (sq n).dt t z)) :=
        (show Tendsto (fun s : Finset ℕ => ∑ n ∈ s, (sq n).dt t z) atTop
            (𝓝 (∑' n : ℕ, (sq n).dt t z)) from hfull.hasSum).comp
          (tendsto_finset_range.comp (tendsto_add_atTop_nat 1))
      have hdecomp : Tendsto (fun N : ℕ =>
          ∑ n ∈ Finset.range (N + 1), (sq n).dt t z) atTop
          (𝓝 (∑' m : ℕ, (sq (m + 1)).dt t z)) := by
        have hfun : (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), (sq n).dt t z) =
            fun N : ℕ => ∑ m ∈ Finset.range N, (sq (m + 1)).dt t z := by
          funext N
          rw [Finset.sum_range_succ' (fun n => (sq n).dt t z) N, hdt0, add_zero]
        rw [hfun]
        exact hshift_tendsto
      exact tendsto_nhds_unique hcomp hdecomp
    have hGeq_full : (((G t At : CbOne) : CbOneAmbient).1 z) =
        ∑' n : ℕ, (sq n).dt t z := by
      rw [hGeq_shift, ← hsum_eq_shift]
    have hreal := hG.realize t ht At z
    have hIntEq : (∫ z' : Phase,
        transposedKernel (pulledBackKernel 2 f Φ t) z z' * a t z'
          ∂(vlasovMeasure f 0)) = (((G t At : CbOne) : CbOneAmbient).1 z) := by
      rw [hreal]
      apply integral_congr_ae
      filter_upwards with z'
      simp [At]
    exact hGeq_full.symm.trans hIntEq.symm

  have ha_t0 : a t₀ = φ := by
    funext z
    have hterm : ∀ n : ℕ, F n t₀ z = if n = 0 then φ z else (0 : ℝ) := fun n => (sq n).ht0 z
    rw [show a t₀ z = ∑' n, F n t₀ z from rfl]
    simp_rw [hterm]
    rw [tsum_eq_single 0]
    · simp
    · intro b hb
      simp [hb]
  refine ⟨a, ?_, ha_t0, hBound_fun⟩
  refine ⟨hContDiffOn_S, ⟨2 * Real.exp (4 * M * (T + 1)) * A, hBound_fun⟩, ?_⟩
  intro t ht z
  have hd := ha_time t z
  rw [heq_tsum t ht z] at hd
  exact hd.hasDerivWithinAt

end ParametricDysonAux

end M6Weak

end RieszChaos.ProofsB
