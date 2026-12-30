module

public import RieszChaos.ProofsB.Dense.ShortFrame
public import RieszChaos.Information.FixedDefs
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Uniform inverse Vlasov flow error from a bounded field -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set

/-- The backward trajectory's deviation from the ballistic phase point
is uniform in the terminal velocity. This avoids a weighted log-distance
restriction in the continuity argument. -/
theorem dense_inverse_ballistic_error {α T : ℝ} {f : ℝ→Phase→ℝ}
    {Φ : ℝ→ℝ→Phase→Phase} (hT : 0 ≤ T) (hΦ : DenseShortFrame α T f Φ)
    (C : ℝ) (hC : 0 ≤ C) (hE : ∀ s∈fixedTimeInterval T, ∀ x,
      ‖rieszField α f s x‖ ≤ C) {t : ℝ} (ht : t∈fixedTimeInterval T) (z : Phase) :
    ‖Φ 0 t z - (z.1-t • z.2,z.2)‖ ≤ C*T*max 1 T := by
  let I := fixedTimeInterval T
  have h0 : (0:ℝ)∈I := ⟨le_rfl,hT⟩
  have htraj (s : ℝ) (hs : s∈I) :
      HasDerivWithinAt (fun q=>Φ q t z) (velocity (Φ s t z),
        rieszField α f s (position (Φ s t z))) I s :=
    hΦ.deriv s hs t ht z
  have hEnd : Φ t t z=z := hΦ.identity t ht z
  have hVel (s : ℝ) (hs : s∈I) : ‖(Φ s t z).2-z.2‖ ≤ C*T := by
    have hDer (q : ℝ) (hq : q∈I) : HasDerivWithinAt (fun r=>(Φ r t z).2)
        (rieszField α f q (position (Φ q t z))) I q :=
      (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt q (htraj q hq)
    have H := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le hDer
      (fun q hq=>hE q hq _) ht hs
    rw [hEnd,Real.norm_eq_abs] at H
    have hsT : |s-t| ≤ T := by rw [abs_le]; constructor <;> linarith [hs.1,hs.2,ht.1,ht.2]
    exact H.trans (mul_le_mul_of_nonneg_left hsT hC)
  let P (s : ℝ) := (Φ s t z).1-(z.1+(s-t) • z.2)
  have hDerP (s : ℝ) (hs : s∈I) : HasDerivWithinAt P ((Φ s t z).2-z.2) I s := by
    have hX : HasDerivWithinAt (fun r=>(Φ r t z).1) ((Φ s t z).2) I s :=
      (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt s (htraj s hs)
    have hFree : HasDerivWithinAt (fun r=>z.1+(r-t) • z.2) z.2 I s := by
      have hh := ((hasDerivWithinAt_id s I).sub_const t).smul_const z.2
      simpa using hh.const_add z.1
    exact hX.sub hFree
  have hP := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    hDerP hVel ht h0
  have hPt : P t=0 := by simp [P,hEnd]
  rw [hPt,sub_zero,Real.norm_eq_abs,zero_sub,abs_neg,abs_of_nonneg ht.1] at hP
  rw [Prod.norm_def]
  apply max_le
  · change ‖(Φ 0 t z).1-(z.1-t • z.2)‖ ≤ _
    have hh : P 0 = (Φ 0 t z).1-(z.1-t • z.2) := by simp [P,sub_eq_add_neg]
    rw [← hh]
    exact hP.trans (mul_le_mul_of_nonneg_left (ht.2.trans (le_max_right _ _)) (mul_nonneg hC hT))
  · change ‖(Φ 0 t z).2-z.2‖ ≤ _
    exact (hVel 0 h0).trans (le_mul_of_one_le_right (mul_nonneg hC hT) (le_max_left _ _))

end RieszChaos.ProofsB
