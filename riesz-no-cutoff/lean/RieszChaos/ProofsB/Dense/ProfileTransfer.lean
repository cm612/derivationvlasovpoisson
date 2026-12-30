module

public import RieszChaos.ProofsB.Dense.LogTransportUniqueness
public import RieszChaos.ProofsB.Dense.ProfilePicardFamily
public import RieszChaos.ProofsB.Dense.SmoothDatumFrame
public import RieszChaos.ProofsB.Dense.UniformProfileContinuity

/-! # Transfer the constructed profile to every compatible supplied datum -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped RealInnerProductSpace

/-- The constructed short-time profile and the arbitrary smooth solution
with the same initial data agree on their whole common interval. The
bounded log-distance follows from backward ballistic comparison. -/
theorem dense_profile_agrees {T : ℝ} {x : FixedDatumRaw} (hx : IsSmoothFixedDatum T x)
    {u : CbSmoothProfile} {A : ℝ} (hu : u∈profileOA A)
    (hi : fixedDatumInitial x=normalizedExpDensity u)
    {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hC : IsFixedClassicalVlasovOn 2 T f) (hΦ : DenseShortFrame 2 T f Φ)
    (htr : ∀ t∈fixedTimeInterval T,∀ z,f t z=normalizedExpDensity u (Φ 0 t z))
    (hp : ∀ t∈fixedTimeInterval T,∀ z,0<f t z)
    (hM : ∀ t∈fixedTimeInterval T,∫ z,f t z=1)
    {R E : ℝ} (hR : 0≤R) (hE : 0≤E)
    (hρ : ∀ t∈fixedTimeInterval T,∀ y, |spatialDensity f t y|≤R)
    (he : ∀ t∈fixedTimeInterval T,∀ y, ‖rieszField 2 f t y‖≤E) :
    ∀ t∈fixedTimeInterval T,f t=fixedDatumProfile x t := by
  let g := fixedDatumProfile x
  let Δ (t : ℝ) (z : Phase) := Real.log (f t z)-Real.log (g t z)
  obtain ⟨Ψ,hΨ,_⟩ := dense_smooth_datum_frame hx
  obtain ⟨R',hR',hρ'⟩ := soft_exists_spatialDensity_bound (dense_smooth_to_soft hx)
  obtain ⟨E',hE',he'⟩ := hx.field_boundedLipschitz.bounded
  let C := max E E'
  have hC0 : 0≤C := hE.trans (le_max_left _ _)
  have he₁ : ∀ t∈fixedTimeInterval T,∀ y,‖rieszField 2 f t y‖≤C :=
    fun t ht y=>(he t ht y).trans (le_max_left _ _)
  have he₂ : ∀ t∈fixedTimeInterval T,∀ y,‖rieszField 2 g t y‖≤C :=
    fun t ht y=>(he' t ht (y,0)).trans (le_max_right _ _)
  have h0 : (0:ℝ)∈fixedTimeInterval T := ⟨le_rfl,hx.hT.le⟩
  have hf0 : f 0=normalizedExpDensity u := by
    funext z
    rw [htr 0 h0,hΦ.identity 0 h0]
  have hg0 : g 0=normalizedExpDensity u := hx.initial_eq.trans hi
  have hfinite (t : ℝ) (ht : t∈fixedTimeInterval T) (z : Phase) :
      |Δ t z| ≤ (2+A)*(2*C*T*max 1 T) := by
    have H := dense_log_transport_identity (hx.toFinite 1) hΨ ht z
    change Real.log (g t z)=Real.log (g 0 (Ψ 0 t z)) at H
    unfold Δ
    rw [H,hg0,htr t ht]
    have hf := dense_inverse_ballistic_error hx.hT.le hΦ C hC0 he₁ ht z
    have hg := dense_inverse_ballistic_error hx.hT.le hΨ C hC0 he₂ ht z
    let q : Phase := (z.1-t • z.2,z.2)
    have hn : ‖Φ 0 t z-Ψ 0 t z‖≤2*C*T*max 1 T := by
      rw [show Φ 0 t z-Ψ 0 t z=(Φ 0 t z-q)-(Ψ 0 t z-q) by abel]
      exact (norm_sub_le _ _).trans (by dsimp [q]; linarith only [hf,hg])
    have hA : 0≤A := (cbNorm16_nonneg u).trans (show cbNorm16 u<A from hu).le
    exact (dense_initial_log_lipschitz hu _ _).trans (mul_le_mul_of_nonneg_left hn (by linarith))
  obtain ⟨B,hB,hscore⟩ := hx.score_boundedLipschitz.bounded
  let S := max R R'
  have hS : 0≤S := hR.trans (le_max_left _ _)
  let K := (8*Real.pi*S+2)*B
  have hK : 0≤K := by dsimp [K]; positivity
  let D (t : ℝ) (z : Phase) :=
    -inner ℝ (velocityScore g t (Φ t 0 z))
      (rieszField 2 f t (position (Φ t 0 z))-rieszField 2 g t (position (Φ t 0 z)))
  have hz := dense_log_transport_unique Δ (fun t=>Φ t 0) hx.hT.le hK
    (fun t ht z=>⟨Φ 0 t z,(hΦ.composition t ht 0 h0 t ht z).trans (hΦ.identity t ht z)⟩)
    (fun z=>by unfold Δ; rw [hf0,hg0,sub_self])
    ⟨_,hfinite⟩ D ?_ ?_
  · intro t ht
    funext z
    exact Real.log_injOn_pos (hp t ht z) (hx.positive t ht z) (sub_eq_zero.mp (hz t ht z))
  · intro z t ht
    have hf : HasDerivWithinAt (fun s=>Real.log (f s (Φ s 0 z))) 0 (fixedTimeInterval T) t := by
      apply (hasDerivWithinAt_const t (fixedTimeInterval T) (Real.log (normalizedExpDensity u z))).congr
      · intro s hs
        rw [htr s hs,hΦ.composition 0 h0 s (show s∈fixedTimeInterval T from hs) 0 h0,hΦ.identity 0 h0]
      · rw [htr t ht,hΦ.composition 0 h0 t ht 0 h0,hΦ.identity 0 h0]
    have hg := dense_log_on_vlasov_characteristic (hx.toFinite 1) hΦ ht z
    convert hf.sub hg using 1 <;> first | rfl | simp [Δ,D,g,Pi.sub_apply,fixedTimeInterval]
  · intro t ht z M hM0 hbd
    have H := w1_field_log_stability ht hS hM0 hC hx.classical (hp t ht) (hx.positive t ht)
      (hM t ht) (hx.mass_one t ht)
      (fun y=>(hρ t ht y).trans (le_max_left _ _))
      (fun y=>(hρ' t ht y).trans (le_max_right _ _)) hbd
    unfold D K
    rw [abs_neg]
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul (hscore t ht _) (H _)
      (norm_nonneg _) hB).trans_eq (by ring))

end RieszChaos.ProofsB
