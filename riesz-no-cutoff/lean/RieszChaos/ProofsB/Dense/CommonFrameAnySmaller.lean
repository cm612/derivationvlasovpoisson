module

public import RieszChaos.ProofsB.Dense.CommonFrameFromExistence

/-! # Preserve common profile bounds on an independently selected smaller horizon -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set

/-- The user-supplied compatible profiles are needed only on the
final observation interval, not a larger existence interval used
to choose common field and score constants. -/
theorem dense_common_frame_any_smaller {A : ℝ} (hA : 0≤A) :
    ∃ T₀ : ℝ,0<T₀ ∧ ∀ T : ℝ,0<T → T≤T₀ → ∀ (X : CbSmoothProfile→FixedDatumRaw),
      (∀ u∈profileOA (A+1),fixedDatumInitial (X u)=normalizedExpDensity u) →
      (∀ u∈profileOA (A+1),IsSmoothFixedDatum T (X u)) →
      Nonempty (DenseCommonFrameBounds (A+1) T X) := by
  obtain ⟨τ,K,B,hτ,hK,hB,H⟩ := dense_picard_profile_frame hA
  let C := (8*Real.pi*K+2)*B
  have hC : 0<C := by dsimp [C]; positivity
  let T₀ := min τ (1/(2*C))
  have hT₀ : 0<T₀ := lt_min hτ (by positivity)
  refine ⟨T₀,hT₀,?_⟩
  intro T hT hTT X hinit hx
  have htτ : T≤τ := hTT.trans (min_le_left _ _)
  have hST : ((8*Real.pi*K+2)*B)*T≤1/2 := by
    change C*T≤1/2
    calc
      _ ≤ C*(1/(2*C)) := mul_le_mul_of_nonneg_left (hTT.trans (min_le_right _ _)) hC.le
      _ = _ := by field_simp
  classical
  have hchoice (u : CbSmoothProfile) (hu : u∈profileOA (A+1)) :
      ∃ Φ : ℝ→ℝ→Phase→Phase,
        DenseShortFrame 2 T (fixedDatumProfile (X u)) Φ ∧
        (∀ t∈fixedTimeInterval T,∀ y,
          |spatialDensity (fixedDatumProfile (X u)) t y|≤K ∧
          ‖rieszField 2 (fixedDatumProfile (X u)) t y‖≤K) ∧
        (∀ t∈fixedTimeInterval T,∀ z,‖velocityScore (fixedDatumProfile (X u)) t z‖≤B) := by
    obtain ⟨f,Φ,hf0,hclass,hΦ,htr,hpos,hmass,hfield,hscore⟩ := H u hu
    have hs : fixedTimeInterval T⊆fixedTimeInterval τ := Icc_subset_Icc le_rfl htτ
    have he := dense_profile_agrees (hx u hu) hu (hinit u hu)
      (dense_classical_restrict hclass hT htτ) (dense_short_frame_restrict hΦ htτ)
      (fun t ht=>htr t (hs ht)) (fun t _=>hpos t) (fun t _=>hmass t)
      hK.le hK.le (fun t _ y=>(hfield t y).1) (fun t _ y=>(hfield t y).2.1)
    have hFrame := dense_short_frame_restrict hΦ htτ
    refine ⟨Φ,⟨hFrame.identity,hFrame.composition,?_⟩,?_,?_⟩
    · intro s hs' t ht z
      have H' := hFrame.deriv s hs' t ht z
      have he' : rieszField 2 f s=rieszField 2 (fixedDatumProfile (X u)) s := by
        unfold rieszField spatialDensity
        simp only [he s hs']
      simpa only [he'] using H'
    · intro t ht y
      have hρ' : spatialDensity f t=spatialDensity (fixedDatumProfile (X u)) t := by
        unfold spatialDensity
        simp only [he t ht]
      have he' : rieszField 2 f t=rieszField 2 (fixedDatumProfile (X u)) t := by
        unfold rieszField
        simp only [hρ']
      rw [← hρ',← he']
      exact ⟨(hfield t y).1,(hfield t y).2.1⟩
    · intro t ht z
      have he' : velocityScore f t=velocityScore (fixedDatumProfile (X u)) t := by
        unfold velocityScore
        simp only [he t ht]
      rw [← he']
      exact hscore t (hs ht) z
  let frames (u : CbSmoothProfile) := if h : u∈profileOA (A+1) then (hchoice u h).choose else fun _ _ z=>z
  have hf (u : CbSmoothProfile) (hu : u∈profileOA (A+1)) :
      frames u=(hchoice u hu).choose := dif_pos hu
  refine ⟨⟨frames,?_,K,K,B,hK.le,hK.le,hB.le,hST,?_,?_,?_⟩⟩
  · intro u hu
    rw [hf u hu]
    exact (hchoice u hu).choose_spec.1
  · intro u hu t ht y
    exact ((hchoice u hu).choose_spec.2.1 t ht y).2
  · intro u hu t ht y
    exact ((hchoice u hu).choose_spec.2.1 t ht y).1
  · intro u hu t ht z
    exact (hchoice u hu).choose_spec.2.2 t ht z

end RieszChaos.ProofsB
