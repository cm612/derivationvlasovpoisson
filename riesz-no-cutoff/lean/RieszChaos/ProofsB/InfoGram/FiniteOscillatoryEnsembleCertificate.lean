module

public import RieszChaos.ProofsB.InfoGram.FiniteOscillatoryEnsemble
public import RieszChaos.ProofsB.InfoGram.FiniteReferenceDensity
public import RieszChaos.ProofsB.InfoGram.FinitePosteriorLimit
public import RieszChaos.ProofsB.InfoGram.FixedFullBlockFromFull

/-! # Active finite blocks retain the common spectrum and gap for either reference -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory RieszChaos.Proofs

set_option maxHeartbeats 1600000 in
theorem fixed_oscillatory_ensemble_certificate
    {M : ℕ} {T R K V L E S F₀ f₀ : ℝ} {m : ℕ → ℕ} {a : ℕ → ℝ}
    {Sflow : ∀ N : ℕ,ℝ  →  Config N  →  Config N}
    {X : DenseGridParams R m → FixedDatumRaw} {Y : ℕ → DenseGridParams R m → FixedDatumRaw}
    (H : FiniteOscillatoryEnsemble M T R K V L E S F₀ f₀ m a Sflow X Y)
    {j N : ℕ} {t c C G Kc : ℝ} (hN : 2  ≤  N) (hT : 0 < T) (ht : t∈fixedTimeInterval T)
    (ha : 0 < a j) (hc : 0 < c) (hG : 0 < G) (hKc : 0  ≤  Kc)
    (p : DenseGridParams R m)
    (hCard : (Fintype.card {z // z∈tbCentres R (m j)}:ℝ)  ≤  Kc*(m j:ℝ)^6)
    (hBud : ((Kc*(2*H.Cstar^2))*(m j:ℝ)^24/N)^2  ≤  min ((c/4)^2) ((G/4)/16)) :
    let act := finiteGridActive j p
    let Pn (n : ℕ) : ParameterizedLaw (Fintype.card {z // z∈tbCentres R (m j)}) :=
      ⟨fun η=>fixedDatumProfile (Y n (act η)) 0,fun _ s η=>fixedDatumProfile (Y n (act η)) s⟩
    (∀ n>j,FisherSpectralBounds (Pn n) (a j) N t c C ∧
      ∀ η∈doubledParameterBox (a j) _,G ≤ posteriorFullHSSq (Pn n) (a j) N t η)  → 
    ∀ choice : FixedQChoice,
      let Q : ParameterizedLaw (Fintype.card {z // z∈tbCentres R (m j)}) :=
        ⟨fun η=>fixedDatumProfile (X (act η)) 0,fun n r η=>fixedQ choice (fixedDatumProfile (X (act η))) n r⟩
      FisherSpectralBounds Q (a j) N t (c/4) (C+3*c/4) ∧ PosteriorDerivativeBounds Q (a j) N t (m j) H.Cstar ∧
        PosteriorDensityAssumptions Q (a j) N t ∧
        ∀ η∈doubledParameterBox (a j) _,G/16 ≤ posteriorFullHSSq Q (a j) N t η := by
  intro act Pn href choice Q
  let ell := Fintype.card {z // z∈tbCentres R (m j)}
  have hAct : Continuous act := by
    apply continuous_pi
    intro l
    by_cases hl : l=j
    · subst l
      change Continuous (fun η : ParameterSpace ell=>Function.update p j η j)
      rw [show (fun η : ParameterSpace ell=>Function.update p j η j)=id from funext fun η=>Function.update_self j η p]
      change Continuous (id : ParameterSpace ell → ParameterSpace ell)
      exact continuous_id
    · change Continuous (fun η : ParameterSpace ell=>Function.update p j η l)
      simp only [Function.update_of_ne hl,continuous_const]
  let f (η : ParameterSpace ell) := fixedDatumProfile (X (act η))
  let Qt : ParameterizedLaw ell := ⟨fun η=>f η 0,fun _ s η=>f η s⟩
  have hD choice := H.regular j p N t choice (by omega) ht
  have hDen (choice : FixedQChoice) :=
    fixed_finite_reference_density hT.le ht ha (show 0<N by omega) choice
      (fun η=>X (act η)) (fun η=>(H.finite (act η)).toFixedDatumCore)
      (fun s hs=>(H.joint s hs).comp ((hAct.comp continuous_fst).prodMk continuous_snd)) (hD choice)
  have hLIM := fixed_finite_posterior_limit (C:=C) ha hc hG H.Cstar_pos.le Pn Qt (hD .pure) (hDen .pure) (?_) (?_)
  · have Hq := fixed_full_block_certificate_from_full (N₀:=N) ha hN (by omega) hKc H.Cstar_pos.le
      (by positivity : 0<c/2) (by positivity : 0 ≤ G/4) hCard (by simpa only [show c/2/2=c/4 by ring] using hBud) (fun η=>f η 0) f
      hLIM.1 hLIM.2 hD hDen choice
    obtain ⟨hs,hd,hden,hg⟩ := Hq
    have e₁ : c/2/2=c/4 := by ring
    have e₂ : C+c/2+c/4=C+3*c/4 := by ring
    have e₃ : G/4/4=G/16 := by ring
    rw [e₁,e₂] at hs
    rw [e₃] at hg
    exact ⟨hs,hd,hden,hg⟩
  · filter_upwards [eventually_gt_atTop j] with n hn
    have hDr : PosteriorDerivativeBounds (Pn n) (a j) N t (m j) H.Cstar :=
      H.regular_approx j n p N t .pure hn (by omega) ht
    exact ⟨(href n hn).1,(href n hn).2,hDr,fixed_finite_reference_density hT.le ht ha (by omega) .pure
      (fun η=>Y n (act η)) (fun η=>(H.smooth n (act η)).toFixedDatumCore)
      (fun s hs=>(H.joint_approx n s hs).comp ((hAct.comp continuous_fst).prodMk continuous_snd)) hDr⟩
  · intro e he
    filter_upwards [H.log_error e he] with n hn η _ z
    exact ⟨hn (act η) 0 ⟨le_rfl,hT.le⟩ z,hn (act η) t ht z⟩

end RieszChaos.ProofsB
