module

public import RieszChaos.ProofsB.Dense.LogCharacteristic

/-! # The actual Vlasov log-characteristic identity in integral form -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory

/-- Integrate the two-profile characteristic identity on the genuine
observation interval. The reference flow is held fixed as the other
profile varies in a parameter. -/
theorem dense_log_characteristic_integral {T t : ℝ} {x : FixedDatumRaw}
    (hx : IsFiniteFixedDatum 1 T x) {f : ℝ→Phase→ℝ}
    {Φ : ℝ→ℝ→Phase→Phase} (H : DenseShortFrame 2 T f Φ)
    (ht : t∈fixedTimeInterval T) (z : Phase) :
    let g := fixedDatumProfile x
    let A (s : ℝ) := inner ℝ (velocityScore g s (Φ s 0 z))
      (rieszField 2 f s (position (Φ s 0 z)) - rieszField 2 g s (position (Φ s 0 z)))
    IntervalIntegrable A volume 0 t →
    Real.log (g t (Φ t 0 z))=Real.log (g 0 z)+∫ s in (0:ℝ)..t,A s := by
  intro g A hI
  have hsub : Icc 0 t ⊆ fixedTimeInterval T := Icc_subset_Icc_right ht.2
  have hD (s : ℝ) (hs : s∈fixedTimeInterval T) :
      HasDerivWithinAt (fun r=>Real.log (g r (Φ r 0 z))) (A s) (fixedTimeInterval T) s :=
    dense_log_on_vlasov_characteristic hx H hs z
  have hcont : ContinuousOn (fun r=>Real.log (g r (Φ r 0 z))) (Icc 0 t) :=
    fun r hr=>(hD r (hsub hr)).continuousWithinAt.mono hsub
  have hd' (s : ℝ) (hs : s∈Ico 0 t) :
      HasDerivWithinAt (fun r=>Real.log (g r (Φ r 0 z))) (A s) (Ici s) s := by
    apply HasDerivWithinAt.mono_of_mem_nhdsWithin (hD s (hsub (Ico_subset_Icc_self hs)))
    exact Icc_mem_nhdsGE_of_mem ⟨hs.1,hs.2.trans_le ht.2⟩
  have hEq := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hcont
    (fun s hs => (hd' s ⟨hs.1.le,hs.2⟩).mono Ioi_subset_Ici_self) hI
  rw [H.identity 0 ⟨le_rfl,hx.hT.le⟩] at hEq
  linarith

end RieszChaos.ProofsB
