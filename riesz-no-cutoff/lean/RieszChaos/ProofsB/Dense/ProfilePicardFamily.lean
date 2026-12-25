module

public import RieszChaos.ProofsB.Dense.ProfilePicardInput
public import RieszChaos.ProofsB.Dense.ShortFrame
public import RieszChaos.ProofsB.InfoData.PerturbScore

/-! # A common classical short-time window for the dense initial profiles -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory

/-- The uniform window and the field, density and score caps depend only
on the profile ball. The datum is the exact normalized exponential,
not an oscillatory surrogate. -/
theorem dense_picard_profile_frame {A : ℝ} (hA : 0≤A) :
    ∃ τ K B : ℝ,0<τ ∧ 0<K ∧ 0<B ∧
      ∀ u∈profileOA (A+1),
        ∃ (f : ℝ→Phase→ℝ) (Φ : ℝ→ℝ→Phase→Phase),
          f 0=normalizedExpDensity u ∧ IsFixedClassicalVlasovOn 2 τ f ∧
          DenseShortFrame 2 τ f Φ ∧
          (∀ t∈fixedTimeInterval τ,∀ z, f t z=normalizedExpDensity u (Φ 0 t z)) ∧
          (∀ t z,0<f t z) ∧ (∀ t,∫ z,f t z=1) ∧
          (∀ t x, |spatialDensity f t x|≤K ∧ ‖rieszField 2 f t x‖≤K ∧
            ‖fderiv ℝ (rieszField 2 f t) x‖≤K) ∧
          (∀ t∈fixedTimeInterval τ,∀ z,‖velocityScore f t z‖≤B) := by
  obtain ⟨τ,K,hτ,hK,H⟩ := w1_perturb_classical_global 6 (densePicardBounds A)
  let R := (2+3*|densePicardBounds A 1|)*Real.exp ((1+K)*τ)+(1+K)*Real.exp ((1+K)*τ)+K
  let B := 1+R*(1+τ)
  have hR : 0≤R := by unfold R; positivity
  refine ⟨τ,K,B,hτ,hK,by unfold B; positivity,?_⟩
  intro u hu
  let η : ParameterSpace 0 := 0
  let a := (2:ℝ)^(-(31:ℝ))
  let b := densePicardBackground u
  let e : Fin 0→Phase→ℝ := fun _ _=>0
  have hη : η∈doubledParameterBox a 0 := fun i=>Fin.elim0 i
  have hInput := dense_picard_input hA hu
  have he : w1PerturbDatum 1 b e η = normalizedExpDensity u := dense_picard_initial u η
  obtain ⟨f,Φ,hinit,hclass,hΦ,htrans,hpos,hmass,hGc,hGd,hDG,hfields⟩ :=
    H 1 le_rfl 2 0 a b e hInput η hη
  let G := CoulombCutoff.selfField 1 f
  let V := CoulombCutoff.vlasovField G
  let L : NNReal := ⟨K,hK.le⟩
  have hV : CoulombCutoff.IsTimeDepFlow V Φ :=
    (CoulombCutoff.isVlasovCharacteristic_iff 1 f Φ).mp hΦ
  have hVc : Continuous (Function.uncurry V) := by
    have hg := hGc.comp (show Continuous (fun p : ℝ×Phase=>(p.1,p.2.1)) by fun_prop)
    unfold V G CoulombCutoff.vlasovField Function.uncurry
    exact continuous_snd.snd.prodMk hg
  have hLip (t : ℝ) : LipschitzWith L (G t) := by
    apply lipschitzWith_of_nnNorm_fderiv_le (hGd t)
    intro x
    rw [← NNReal.coe_le_coe,coe_nnNorm]
    change ‖fderiv ℝ (CoulombCutoff.selfField 1 f t) x‖≤K
    rw [← w1_riesz_coulomb_field]
    simpa only [mul_one] using (hfields t x).2.2
  have hFrame : DenseShortFrame 2 τ f Φ := by
    apply dense_short_frame_of_clamped_flow hVc (CoulombCutoff.lipschitzWith_vlasovField hLip) hV
    intro t _ z
    unfold V G CoulombCutoff.vlasovField RieszChaos.vlasovField
    rw [w1_riesz_coulomb_field]
    rfl
  have hscore := w1_perturb_score_on_flow hInput η hη 1 τ K le_rfl hτ hK
    f Φ hΦ htrans hpos hGc hGd hDG
    (fun t x=>(hfields t x).2.1) (fun t x=>(hfields t x).2.2)
  refine ⟨f,Φ,hinit.trans he,by simpa only [div_one] using hclass,hFrame,
    fun t ht z=>by simpa only [div_one,he] using htrans t (by simpa only [div_one] using ht) z,
    hpos,hmass,fun t x=>by simpa only [mul_one] using hfields t x,?_⟩
  intro t ht z
  have h := hscore t (by simpa only [div_one] using ht) z
  let v := (1*Real.cos (1*(velocity z) 0)) • EuclideanSpace.single (0:Fin 3) (1:ℝ)
  have hv : ‖v‖≤1 := by
    unfold v
    simp [norm_smul,PiLp.norm_single,Real.norm_eq_abs,Real.abs_cos_le_one]
  exact (norm_le_insert' (velocityScore f t z) v).trans (by
    have h' : ‖velocityScore f t z-v‖≤R*(1+τ*1) := h
    dsimp [B]
    rw [mul_one] at h'
    linarith)

end RieszChaos.ProofsB
