module
public import ChaosF.Setting.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory

/-- Relative velocity stability from one encounter. This is the purely
deterministic velocity argument of the Section 5 FutureMatrixSpeed proof,
with no Section 5 sampling or future-step imports. -/
theorem ratio_velocity_stability {X V F : ℝ→Pos} {a b o t : ℝ} (L r w : ℝ)
    (ho : o∈Icc a b) (ht : t∈Icc a b) (hL : 0≤L)
    (hL₁ : L*(b-a)≤1/16) (hL₂ : L*(b-a)^2≤1/16)
    (hr : 0≤r) (hw : 0<w) (hrw : r≤w)
    (hX : ∀ s∈Icc a b,HasDerivAt X (V s) s)
    (hV : ∀ s∈Icc a b,HasDerivAt V (F s) s)
    (hF : ∀ s∈Icc a b,‖F s‖≤L*‖X s‖)
    (hpos : ‖X t‖≤r) (hvel : ‖V o‖≤w) :
    ∀ s∈Icc a b,‖V s-V o‖≤w/4 := by
  have hc : ContinuousOn V (Icc a b) := fun s hs=>(hV s hs).continuousAt.continuousWithinAt
  let M := sSup ((fun s=>‖V s‖) '' Icc a b)
  have hMup : BddAbove ((fun s=>‖V s‖) '' Icc a b) := (isCompact_Icc.image_of_continuousOn hc.norm).bddAbove
  have hMne : ((fun s=>‖V s‖) '' Icc a b).Nonempty := ⟨‖V o‖,o,ho,rfl⟩
  have hMs (s : ℝ) (hs : s∈Icc a b) : ‖V s‖≤M := le_csSup hMup ⟨s,hs,rfl⟩
  have hM : 0≤M := (norm_nonneg _).trans (hMs o ho)
  have hlen : 0≤b-a := by linarith [ho.1,ho.2]
  have hdist (s s' : ℝ) (hs : s∈Icc a b) (hs' : s'∈Icc a b) : ‖s-s'‖≤b-a := by
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [hs.1,hs.2,hs'.1,hs'.2]
  have hXb (s : ℝ) (hs : s∈Icc a b) : ‖X s‖≤r+M*(b-a) := by
    have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs=>(hX s hs).hasDerivWithinAt) hMs ht hs
    have hh := h.trans (mul_le_mul_of_nonneg_left (hdist s t hs ht) hM)
    linarith [norm_sub_norm_le (X s) (X t),hpos]
  have hFb (s : ℝ) (hs : s∈Icc a b) : ‖F s‖≤L*(r+M*(b-a)) :=
    (hF s hs).trans (mul_le_mul_of_nonneg_left (hXb s hs) hL)
  have hVb (s : ℝ) (hs : s∈Icc a b) : ‖V s-V o‖≤r/16+M/16 := by
    have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs=>(hV s hs).hasDerivWithinAt) hFb ho hs
    refine (h.trans (mul_le_mul_of_nonneg_left (hdist s o hs ho) (by positivity))).trans ?_
    have h₁ := mul_le_mul_of_nonneg_right hL₁ hr
    have h₂ := mul_le_mul_of_nonneg_right hL₂ hM
    nlinarith only [h₁,h₂]
  have hM' : M≤w+r/16+M/16 := by
    apply csSup_le hMne
    rintro z ⟨s,hs,rfl⟩
    linarith [norm_sub_norm_le (V s) (V o),hVb s hs,hvel]
  have hM2 : M≤2*w := by linarith
  intro s hs
  exact (hVb s hs).trans (by linarith)

end ChaosF.Proofs
