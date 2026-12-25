module

public import RieszChaos.ProofsB.Dense.ProfileTransfer

/-! # Uniform frame bounds for every compatible family in the dense statement -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set

/-- Restrict the classical equation to a smaller nondegenerate closed strip. -/
theorem dense_classical_restrict {α T T' : ℝ} {f : ℝ→Phase→ℝ}
    (h : IsFixedClassicalVlasovOn α T f) (hT' : 0<T') (hle : T'≤T) :
    IsFixedClassicalVlasovOn α T' f := by
  have hs : fixedTimeInterval T'⊆fixedTimeInterval T := Icc_subset_Icc le_rfl hle
  have hsub := prod_mono hs (Subset.rfl : (univ : Set Phase)⊆univ)
  refine ⟨h.contDiffOn.mono hsub,fun t ht=>h.integrable t (hs ht),
    fun t ht=>h.spatialDensity_integrable t (hs ht),fun t ht=>h.field_integrable t (hs ht),?_⟩
  intro t ht z
  have hu : UniqueDiffWithinAt ℝ (fixedTimeInterval T'×ˢ(univ:Set Phase)) (t,z) :=
    ((uniqueDiffOn_Icc hT').prod uniqueDiffOn_univ) (t,z) ⟨ht,mem_univ z⟩
  have hd := ((h.contDiffOn.differentiableOn one_ne_zero) (t,z) ⟨hs ht,mem_univ z⟩).hasFDerivWithinAt
  have he := (hd.mono hsub).fderivWithin hu
  rw [he]
  exact h.equation t (hs ht) z

theorem dense_short_frame_restrict {α T T' : ℝ} {f : ℝ→Phase→ℝ}
    {Φ : ℝ→ℝ→Phase→Phase} (h : DenseShortFrame α T f Φ) (hle : T'≤T) :
    DenseShortFrame α T' f Φ := by
  have hs : fixedTimeInterval T'⊆fixedTimeInterval T := Icc_subset_Icc le_rfl hle
  exact ⟨fun s ht=>h.identity s (hs ht),fun t ht s hₛ r hr=>h.composition t (hs ht) s (hs hₛ) r (hs hr),
    fun s hₛ t ht z=>(h.deriv s (hs hₛ) t (hs ht) z).mono hs⟩

/-- Choose one observation time horizon depending only on the outer
profile bound. Every smooth compatible family inherits the same
field, density and score bounds by short-time existence and uniqueness. -/
theorem dense_common_frame_extended {A : ℝ} (hA : 0≤A) :
    ∃ T : ℝ,0<T ∧ ∀ (X : CbSmoothProfile→FixedDatumRaw),
      (∀ u∈profileOA (A+1),fixedDatumInitial (X u)=normalizedExpDensity u) →
      (∀ u∈profileOA (A+1),IsSmoothFixedDatum T (X u)) →
      Nonempty (DenseCommonFrameBounds (A+1) T X) := by
  obtain ⟨τ,K,B,hτ,hK,hB,H⟩ := dense_picard_profile_frame hA
  let C := (8*Real.pi*K+2)*B
  have hC : 0<C := by dsimp [C]; positivity
  let T := min τ (1/(2*C))
  have hT : 0<T := lt_min hτ (by positivity)
  have htτ : T≤τ := min_le_left _ _
  have hST : ((8*Real.pi*K+2)*B)*T≤1/2 := by
    change C*T≤1/2
    calc
      _ ≤ C*(1/(2*C)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
      _ = _ := by field_simp
  refine ⟨T,hT,?_⟩
  intro X hinit hx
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

/-- Restrict the common bounds from the supplied outer ball to the
inner ball in the category and random conclusions. -/
theorem dense_common_frame_from_existence {A : ℝ} (hA : 0≤A) :
    ∃ T : ℝ,0<T ∧ ∀ (X : CbSmoothProfile→FixedDatumRaw),
      (∀ u∈profileOA (A+1),fixedDatumInitial (X u)=normalizedExpDensity u) →
      (∀ u∈profileOA (A+1),IsSmoothFixedDatum T (X u)) →
      Nonempty (DenseCommonFrameBounds A T X) := by
  obtain ⟨T,hT,H⟩ := dense_common_frame_extended hA
  refine ⟨T,hT,?_⟩
  intro X hi hx
  obtain ⟨B⟩ := H X hi hx
  have hsub : profileOA A⊆profileOA (A+1) :=
    fun u hu=>(show cbNorm16 u<A from hu).trans (by linarith)
  exact ⟨⟨B.frame,fun u hu=>B.hFrame u (hsub hu),B.C,B.R,B.Q,B.hC,B.hR,B.hQ,B.timeSmall,
    fun u hu=>B.field u (hsub hu),fun u hu=>B.density u (hsub hu),
    fun u hu=>B.score u (hsub hu)⟩⟩

end RieszChaos.ProofsB
