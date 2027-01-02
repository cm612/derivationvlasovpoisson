module

public import VPFPChaos.Tracking.H3.Close.FluxPair
public import VPFPChaos.Tracking.H3.Close.FinDensityRep
public import VPFPChaos.Tracking.H3.Close.FiniteDensity
public import VPFPChaos.Tracking.H3.Close.FiniteWeight
public import VPFPChaos.Tracking.H3.Close.H3ClosingAux
public import VPFPChaos.Tracking.H3.FluxH3

/-!
# Flux representation: measurable path representative and invariance

For an almost-everywhere solution `Z` of the H3 subsystem equations we build a
jointly measurable path `Z'` equal to `Z` on `[0,T]` almost everywhere.  We then
record the invariance of the weighted measures, densities, and flux pairings
under this replacement.
-/

@[expose] public section

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.H3
open VPFPChaos.Tracking.Support
open VPFPChaos.Tracking.F1
open VPFPChaos.Tracking.F3

namespace VPFPChaos.Tracking.H3Close

/-- Measurability of the uncurried path evaluation `(u, path) ↦ path u`. -/
lemma trkH3M_pathVal_uncurry_measurable {Tnn : ℝ≥0} :
    Measurable (Function.uncurry (trkF1_pathVal (Tnn := Tnn))) := by
  classical
  let X := Icc (0 : ℝ) (Tnn : ℝ)
  let Cm := C(X, Phase)
  have heval : Measurable (fun p : X × Cm => p.2 p.1) := by
    have hcont : Continuous (fun p : X × Cm => p.2 p.1) :=
      (continuous_eval (F := Cm) (X := X) (Y := Phase)).comp continuous_swap
    exact hcont.measurable
  have hsum : Measurable (Sum.elim (fun p : X × Cm => p.2 p.1)
      (fun _ : X × Unit => (0 : Phase))) :=
    Measurable.sumElim heval measurable_const
  let e : X × (Cm ⊕ Unit) ≃ᵐ (X × Cm) ⊕ (X × Unit) :=
    MeasurableEquiv.prodSumDistrib X Cm Unit
  have hcomp : Measurable (fun p : X × (Cm ⊕ Unit) =>
      Sum.elim (fun q : X × Cm => q.2 q.1)
        (fun _ : X × Unit => (0 : Phase)) (e p)) :=
    hsum.comp e.measurable
  convert hcomp using 1
  funext p
  rcases p with ⟨u, c | c⟩
  · simp [e, MeasurableEquiv.prodSumDistrib, MeasurableEquiv.prodComm,
      MeasurableEquiv.sumProdDistrib, MeasurableEquiv.sumCongr, trkF1_pathVal]
  · simp [e, MeasurableEquiv.prodSumDistrib, MeasurableEquiv.prodComm,
      MeasurableEquiv.sumProdDistrib, MeasurableEquiv.sumCongr, trkF1_pathVal]

/-- A measurable version of the canonical path, using a measurable choice of
`pathMap`. -/
noncomputable def trkH3M_ZcanPathM {n : ℕ} (I : Interaction) (Tnn : ℝ≥0)
    (pm : Config n × Noise n → Fin n → CemPath Tnn)
    (ω : Config n × Noise n) (r : ℝ) : Config n :=
  fun i => if h : r ∈ Icc (0 : ℝ) (Tnn : ℝ) then
    trkF1_pathVal ⟨r, h⟩ (pm ω i) else 0

/-- Joint measurability of the measurable canonical path. -/
lemma trkH3M_ZcanPathM_measurable {n : ℕ} {I : Interaction} {Tnn : ℝ≥0}
    {pm : Config n × Noise n → Fin n → CemPath Tnn} (hpm : Measurable pm) :
    Measurable (Function.uncurry (trkH3M_ZcanPathM I Tnn pm)) := by
  classical
  refine measurable_pi_iff.2 fun i => ?_
  let Ω := Config n × Noise n
  let s : Set (Ω × ℝ) := {p | p.2 ∈ Icc (0 : ℝ) (Tnn : ℝ)}
  have hs : MeasurableSet s := measurableSet_Icc.preimage measurable_snd
  let F : s → Phase := fun q =>
    trkF1_pathVal ⟨q.1.2, q.2⟩ (pm q.1.1 i)
  have hF : Measurable F := by
    have hval := trkH3M_pathVal_uncurry_measurable (Tnn := Tnn)
    have hsub : Measurable (fun q : s =>
        ((⟨q.1.2, q.2⟩ : Icc (0 : ℝ) (Tnn : ℝ)), pm q.1.1 i)) := by
      refine Measurable.prodMk ?_ ?_
      · exact (measurable_snd.comp measurable_subtypeVal).subtype_mk
      · exact (measurable_pi_apply i).comp (hpm.comp
          (measurable_fst.comp measurable_subtypeVal))
    simpa [F, Function.comp_def] using hval.comp hsub
  have hd : Measurable (fun x : Ω × ℝ =>
      if hx : x ∈ s then F ⟨x, hx⟩ else (0 : Phase)) :=
    Measurable.dite (s := s) hF (g := fun _ : {x : Ω × ℝ // x ∉ s} => (0 : Phase))
      measurable_const hs
  simpa [Function.uncurry, trkH3M_ZcanPathM, s, F] using hd

/-- Existence of a jointly measurable path representative equal to an a.e. solution
of the H3 subsystem on `[0,T]` almost everywhere. -/
lemma trkH3M_exists_measurable_path
    {T C0 m κ ν L0 C₀' : ℝ} {N n : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hN : 2 ≤ N) (hL0 : 0 < L0) (hIn : InRange L0 ν N)
    (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH3_IsSolN N ν T ω.1 ω.2 (Z ω)) :
    ∃ Z' : Config n × Noise n → ℝ → Config n,
      Measurable (Function.uncurry Z') ∧
      (∀ᵐ ω ∂(sampleLaw n fIn W), ∀ r (hr : r ∈ Icc (0 : ℝ) T), Z' ω r = Z ω r) ∧
      (∀ᵐ ω ∂(sampleLaw n fIn W), trkH3_IsSolN N ν T ω.1 ω.2 (Z' ω)) := by
  classical
  have hNpos : 0 < N := by omega
  have hnpos : 0 < n := trkF3_n_pos_of_lower hN hnlow
  have hνpos : 0 < ν := trkF3_nu_pos_of_inRange hL0 hN hIn
  have : IsProbabilityMeasure (initialMeasure fIn) := trkF3_initialMeasure_isProb hD.mass
  let I : Interaction := trkF1_scaledI N n hNpos hnpos ν hνpos
  let Tnn : ℝ≥0 := ⟨T, hT.le⟩
  let μinit : Measure (Config n) := Measure.pi fun _ : Fin n => initialMeasure fIn
  let P : Measure (Config n × Noise n) := sampleLaw n fIn W
  have hZf : ∀ᵐ ω ∂P, trkF1_IsSolN N ν T ω.1 ω.2 (Z ω) := by
    filter_upwards [hZ] with ω hω
    exact ⟨hω.continuousOn, hω.noCollision, hω.position, hω.velocity⟩
  have hpmA : AEMeasurable (fun ω : Config n × Noise n => pathMap I Tnn ω.1 ω.2) P :=
    pathMap_aemeasurable_of I Tnn μinit W hD.wiener
  rcases hpmA with ⟨pm, hpm_meas, hpm_ae⟩
  let Z' : Config n × Noise n → ℝ → Config n :=
    fun ω r => trkH3M_ZcanPathM I Tnn pm ω r
  have hZ'meas : Measurable (Function.uncurry Z') :=
    trkH3M_ZcanPathM_measurable (I := I) (Tnn := Tnn) (pm := pm) hpm_meas
  have hcan := trkF3_canonical_eq_ae_ref
    (T := T) (C0 := C0) (m := m) (κ := κ) (ν := ν) (L0 := L0) (C₀' := C₀')
    (N := N) (n := n) hT hN hL0 hIn hnlow hD hZf
  have hae : ∀ᵐ ω ∂P, ∀ r (hr : r ∈ Icc (0 : ℝ) T), Z' ω r = Z ω r := by
    filter_upwards [hcan, hpm_ae] with ω hω hpm
    have hpm_i : pm ω = pathMap I Tnn ω.1 ω.2 := hpm.symm
    intro r hr
    rw [hω r hr]
    have hmem : r ∈ Icc (0 : ℝ) (Tnn : ℝ) := ⟨hr.1, hr.2⟩
    change trkH3M_ZcanPathM I Tnn pm ω r =
      fun i : Fin n => trkF1_pathVal (Tnn := Tnn) ⟨r, hmem⟩ (pathMap I Tnn ω.1 ω.2 i)
    funext i
    simp only [trkH3M_ZcanPathM, hmem, ↓reduceDIte]
    rw [hpm_i]
  refine ⟨Z', hZ'meas, hae, ?_⟩
  filter_upwards [hZ, hae] with ω hsol hpath
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcont := hsol.continuousOn
    rw [continuousOn_iff_continuous_restrict] at hcont ⊢
    refine hcont.congr ?_
    intro x
    exact (hpath x x.2).symm
  · intro t ht i j hij
    rw [hpath t ht]
    exact hsol.noCollision t ht i j hij
  · intro t ht i
    have hpos := hsol.position t ht i
    have hint : (∫ s in (0 : ℝ)..t, (Z' ω s i).2) =
        ∫ s in (0 : ℝ)..t, (Z ω s i).2 := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le ht.1] at hs
      have hsI : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
      exact congrArg Prod.snd (congrFun (hpath s hsI) i)
    rw [hint, ← hpos]
    exact congrArg Prod.fst (congrFun (hpath t ht) i)
  · intro t ht i
    have hvel := hsol.velocity t ht i
    have hint : (∫ s in (0 : ℝ)..t, trkH3_forceN N (Z' ω s) i) =
        ∫ s in (0 : ℝ)..t, trkH3_forceN N (Z ω s) i := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le ht.1] at hs
      have hsI : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
      rw [show Z ω s = Z' ω s from (hpath s hsI).symm]
    rw [hint, ← hvel]
    exact congrArg Prod.snd (congrFun (hpath t ht) i)

end VPFPChaos.Tracking.H3Close

namespace VPFPChaos.Tracking.H3Close

open VPFPChaos.Tracking.X3

/-- The weighted marginal on the sample space depends only on the path on `[0,T]`. -/
lemma trkH3M_weight_congr_path
    {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ} {E : ℝ → Pos → Pos}
    {n k : ℕ} {hk : k ≤ n} {α : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {Z₁ Z₂ : Config n × Noise n → ℝ → Config n} {t s : ℝ}
    (hT : 0 < T) (hs : s ∈ Icc (0 : ℝ) t) (ht : t ≤ T)
    (hpath : ∀ᵐ ω ∂(sampleLaw n fIn W), ∀ r (hr : r ∈ Icc (0 : ℝ) T),
      Z₁ ω r = Z₂ ω r) :
    ∀ᵐ ω ∂(sampleLaw n fIn W),
      trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z₁ t s ω =
        trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z₂ t s ω := by
  filter_upwards [hpath] with ω hω
  have h1 : trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z₁ t s ω =
      trkH3WeightPath φ m N b M0 T E k hk α u Gfun mfun (fun r => Z₁ ω r) t s := rfl
  have h2 : trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z₂ t s ω =
      trkH3WeightPath φ m N b M0 T E k hk α u Gfun mfun (fun r => Z₂ ω r) t s := rfl
  rw [h1, h2]
  exact trkH3WeightPath_congr_path hT hs ht hω

/-- The weighted measure on the sample space depends only on the path on `[0,T]`. -/
lemma trkH3M_muw_congr_path
    {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ} {E : ℝ → Pos → Pos}
    {n k : ℕ} {hk : k ≤ n} {α : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {Z₁ Z₂ : Config n × Noise n → ℝ → Config n} {t s : ℝ}
    (hT : 0 < T) (hs : s ∈ Icc (0 : ℝ) t) (ht : t ≤ T)
    (hpath : ∀ᵐ ω ∂(sampleLaw n fIn W), ∀ r (hr : r ∈ Icc (0 : ℝ) T),
      Z₁ ω r = Z₂ ω r) :
    trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z₁ t s =
      trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z₂ t s := by
  unfold trkH3_m6_μw
  refine withDensity_congr_ae ?_
  exact (trkH3M_weight_congr_path (φ := φ) (m := m) (N := N) (b := b) (M0 := M0)
    (T := T) (E := E) (hk := hk) (α := α) (u := u) (Gfun := Gfun)
    (mfun := mfun) (fIn := fIn) (W := W) (Z₁ := Z₁) (Z₂ := Z₂)
    hT hs ht hpath).mono fun ω hω => congrArg ENNReal.ofReal hω

/-- The stopped weighted marginal depends only on the path on `[0,T]`. -/
lemma trkH3M_hk_congr_path
    {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ} {E : ℝ → Pos → Pos}
    {n k : ℕ} {hk : k ≤ n} {α : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {Z₁ Z₂ : Config n × Noise n → ℝ → Config n} {t s : ℝ}
    (hT : 0 < T) (hs : s ∈ Icc (0 : ℝ) t) (ht : t ≤ T)
    (hpath : ∀ᵐ ω ∂(sampleLaw n fIn W), ∀ r (hr : r ∈ Icc (0 : ℝ) T),
      Z₁ ω r = Z₂ ω r) :
    trkH3_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z₁ t s =
      trkH3_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z₂ t s := by
  have hμw := trkH3M_muw_congr_path (φ := φ) (m := m) (N := N) (b := b)
    (M0 := M0) (T := T) (E := E) (hk := hk) (α := α) (u := u)
    (Gfun := Gfun) (mfun := mfun) (fIn := fIn) (W := W)
    hT hs ht hpath
  let P : Measure (Config n × Noise n) := sampleLaw n fIn W
  let μ₂ := trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z₂ t s
  have hac : μ₂ ≪ P := withDensity_absolutelyContinuous P _
  have hproj : (fun ω (i : Fin k) => Z₁ ω s (Fin.castLE hk i)) =ᵐ[μ₂]
      fun ω (i : Fin k) => Z₂ ω s (Fin.castLE hk i) := by
    filter_upwards [hac.ae_le hpath] with ω hω
    funext i
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht⟩
    exact congrFun (hω s hsT) (Fin.castLE hk i)
  calc trkH3_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z₁ t s
      = (trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z₁ t s).map
          (fun ω (i : Fin k) => Z₁ ω s (Fin.castLE hk i)) := rfl
    _ = μ₂.map (fun ω (i : Fin k) => Z₁ ω s (Fin.castLE hk i)) := by rw [hμw]
    _ = μ₂.map (fun ω (i : Fin k) => Z₂ ω s (Fin.castLE hk i)) := Measure.map_congr hproj
    _ = trkH3_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z₂ t s := rfl

/-- The stopped density depends only on the path on `[0,T]`. -/
lemma trkH3M_hdens_congr_path
    {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ} {E : ℝ → Pos → Pos}
    {n k : ℕ} {hk : k ≤ n} {α : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {Z₁ Z₂ : Config n × Noise n → ℝ → Config n} {t s : ℝ}
    (hT : 0 < T) (hs : s ∈ Icc (0 : ℝ) t) (ht : t ≤ T)
    (hpath : ∀ᵐ ω ∂(sampleLaw n fIn W), ∀ r (hr : r ∈ Icc (0 : ℝ) T),
      Z₁ ω r = Z₂ ω r) :
    trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z₁ t s =
      trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z₂ t s := by
  unfold trkH3_hdens
  rw [trkH3M_hk_congr_path (φ := φ) (m := m) (N := N) (b := b) (M0 := M0)
    (T := T) (E := E) (hk := hk) (α := α) (u := u) (Gfun := Gfun)
    (mfun := mfun) (fIn := fIn) (W := W) hT hs ht hpath]

/-- The flux pairing depends only on the path on `[0,T]`. -/
lemma trkH3M_fluxPair_congr_path
    {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ} {E : ℝ → Pos → Pos}
    {n k : ℕ} {hk : k ≤ n} {α : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {Z₁ Z₂ : Config n × Noise n → ℝ → Config n} {t s : ℝ}
    (hT : 0 < T) (hs : s ∈ Icc (0 : ℝ) t) (ht : t ≤ T)
    (hpath : ∀ᵐ ω ∂(sampleLaw n fIn W), ∀ r (hr : r ∈ Icc (0 : ℝ) T),
      Z₁ ω r = Z₂ ω r)
    (ψ : (Fin k → Phase) → ℝ) :
    trkH3_fluxPair φ m N b M0 T E k hk α u Gfun mfun fIn W Z₁ t s ψ =
      trkH3_fluxPair φ m N b M0 T E k hk α u Gfun mfun fIn W Z₂ t s ψ := by
  unfold trkH3_fluxPair
  refine integral_congr_ae ?_
  filter_upwards [trkH3M_weight_congr_path (φ := φ) (m := m) (N := N) (b := b)
    (M0 := M0) (T := T) (E := E) (hk := hk) (α := α) (u := u)
    (Gfun := Gfun) (mfun := mfun) (fIn := fIn) (W := W) hT hs ht hpath,
    hpath] with ω hw hp
  rw [hw]
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht⟩
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hZi := congrFun (hp s hsT) (Fin.castLE hk i)
  have hZj : ∀ j : Fin n, Z₁ ω s j = Z₂ ω s j := fun j => congrFun (hp s hsT) j
  have hc : trkH3_c φ (trkH3_a N) N E (Z₁ ω) s (Fin.castLE hk i) =
      trkH3_c φ (trkH3_a N) N E (Z₂ ω) s (Fin.castLE hk i) := by
    unfold trkH3_c trkH3_D
    have hxi : (Z₁ ω s (Fin.castLE hk i)).1 = (Z₂ ω s (Fin.castLE hk i)).1 :=
      congrArg Prod.fst hZi
    let S₁ : Pos := ∑ j : Fin n, trkH3_Ka φ (trkH3_a N)
      ((Z₁ ω s (Fin.castLE hk i)).1 - (Z₁ ω s j).1)
    let S₂ : Pos := ∑ j : Fin n, trkH3_Ka φ (trkH3_a N)
      ((Z₂ ω s (Fin.castLE hk i)).1 - (Z₂ ω s j).1)
    have hS : S₁ = S₂ := by
      dsimp [S₁, S₂]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hxi]
      exact congrArg (trkH3_Ka φ (trkH3_a N)) (by
        rw [show (Z₁ ω s j).1 = (Z₂ ω s j).1 from congrArg Prod.fst (hZj j)])
    change (N : ℝ)⁻¹ • S₁ - E s (Z₁ ω s (Fin.castLE hk i)).1 =
      (N : ℝ)⁻¹ • S₂ - E s (Z₂ ω s (Fin.castLE hk i)).1
    rw [hS, hxi]
  have hsum : (∑ j : Fin n, if k ≤ (j : ℕ) then
      trkH3_A φ (trkH3_a N)
        ((Z₁ ω s (Fin.castLE hk i)).1 - (Z₁ ω s j).1) else 0) =
      ∑ j : Fin n, if k ≤ (j : ℕ) then
      trkH3_A φ (trkH3_a N)
        ((Z₂ ω s (Fin.castLE hk i)).1 - (Z₂ ω s j).1) else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hZj j, hZi]
  have hgrad : gradient (fun v : Pos => ψ (Function.update
        (fun l : Fin k => Z₁ ω s (Fin.castLE hk l)) i
        (((fun l : Fin k => Z₁ ω s (Fin.castLE hk l)) i).1, v)))
        ((fun l : Fin k => Z₁ ω s (Fin.castLE hk l)) i).2 =
      gradient (fun v : Pos => ψ (Function.update
        (fun l : Fin k => Z₂ ω s (Fin.castLE hk l)) i
        (((fun l : Fin k => Z₂ ω s (Fin.castLE hk l)) i).1, v)))
        ((fun l : Fin k => Z₂ ω s (Fin.castLE hk l)) i).2 := by
    have hfun : (fun l : Fin k => Z₁ ω s (Fin.castLE hk l)) =
        fun l : Fin k => Z₂ ω s (Fin.castLE hk l) := by
      funext l; exact congrFun (hp s hsT) (Fin.castLE hk l)
    rw [hfun]
  rw [hc, hsum, hgrad]

/-- The projection to the first `k` phases is measurable for a jointly measurable
path. -/
lemma trkH3M_proj_measurable
    {n k : ℕ} (hk : k ≤ n) {Z : Config n × Noise n → ℝ → Config n}
    (hZ : Measurable (Function.uncurry Z)) (s : ℝ) :
    Measurable (fun ω : Config n × Noise n =>
      fun i : Fin k => Z ω s (Fin.castLE hk i)) := by
  have hZslice : Measurable (fun ω : Config n × Noise n => Z ω s) :=
    hZ.comp (measurable_id.prodMk measurable_const)
  have hcoord : Measurable (fun z : Config n => fun i : Fin k => z (Fin.castLE hk i)) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (Fin.castLE hk i)
  exact hcoord.comp hZslice

/-- Componentwise measurability of the `c`-part of the H3 flux for a jointly
measurable path and a continuous field `E`. -/
lemma trkH3M_fluxC_measurable
    {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) {N : ℕ} (hN : 1 ≤ N)
    {E : ℝ → Pos → Pos} (hE : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    {n k : ℕ} (hk : k ≤ n) {Z : Config n × Noise n → ℝ → Config n}
    (hZ : Measurable (Function.uncurry Z)) (s : ℝ) :
    ∀ (i : Fin k) (r : Fin 3), Measurable (fun ω : Config n × Noise n =>
      (trkH3_m6_fluxC φ N E k Z s hk ω i).ofLp r) := by
  classical
  have hZslice : Measurable (fun ω : Config n × Noise n => Z ω s) :=
    hZ.comp (measurable_id.prodMk measurable_const)
  have ha_pos : 0 < trkH3_a N := trkSupport_trkH3_a_pos hN
  have hφ' : trkF1_Mollifier φ :=
    ⟨hφ.nonneg, hφ.radial, hφ.contDiff, hφ.support, hφ.integral⟩
  have hKa_cont : Continuous (trkH3_Ka φ (trkH3_a N)) :=
    trkF3_Ka_continuous (φ := φ) hφ' (a := trkH3_a N) ha_pos
  have hcAt_cont : Continuous (fun z : Config n => fun i : Fin n =>
      trkH3_c φ (trkH3_a N) N E (fun _ => z) s i) := by
    refine continuous_pi fun i => ?_
    unfold trkH3_c trkH3_D
    have hsum0 : Continuous (fun z : Config n =>
        ∑ j : Fin n, trkH3_Ka φ (trkH3_a N) ((z i).1 - (z j).1)) := by
      refine continuous_finsetSum _ fun j _ => ?_
      have hzi : Continuous (fun z : Config n => (z i).1) :=
        continuous_fst.comp (continuous_apply i)
      have hzj : Continuous (fun z : Config n => (z j).1) :=
        continuous_fst.comp (continuous_apply j)
      exact hKa_cont.comp (hzi.sub hzj)
    have hsum : Continuous (fun z : Config n =>
        (N : ℝ)⁻¹ • ∑ j : Fin n, trkH3_Ka φ (trkH3_a N) ((z i).1 - (z j).1)) :=
      hsum0.const_smul (N : ℝ)⁻¹
    have hEcont : Continuous (fun z : Config n => E s (z i).1) := by
      have hzi : Continuous (fun z : Config n => (z i).1) :=
        continuous_fst.comp (continuous_apply i)
      exact hE.comp (continuous_const.prodMk hzi)
    have hsub := hsum.sub hEcont
    convert hsub using 1
  intro i r
  have hzm : Measurable (fun ω : Config n × Noise n =>
      trkH3_c φ (trkH3_a N) N E (fun _ => Z ω s) s (Fin.castLE hk i)) :=
    (measurable_pi_apply (Fin.castLE hk i)).comp (hcAt_cont.measurable.comp hZslice)
  have hcoord : Measurable (fun v : Pos => (v.ofLp r)) :=
    (measurable_pi_apply r).comp (WithLp.measurable_ofLp 2 (Fin 3 → ℝ))
  exact hcoord.comp hzm

/-- Componentwise measurability of the exterior `A`-part of the H3 flux for a
jointly measurable path. -/
lemma trkH3M_fluxExt_measurable
    {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) {N : ℕ} (hN : 1 ≤ N)
    {n k : ℕ} (hk : k ≤ n) {Z : Config n × Noise n → ℝ → Config n}
    (hZ : Measurable (Function.uncurry Z)) (s : ℝ) :
    ∀ (i : Fin k) (r : Fin 3), Measurable (fun ω : Config n × Noise n =>
      (trkH3_m6_fluxExt φ N k Z s hk ω i).ofLp r) := by
  classical
  have hZslice : Measurable (fun ω : Config n × Noise n => Z ω s) :=
    hZ.comp (measurable_id.prodMk measurable_const)
  have hA : Measurable (fun x : Pos => trkH3_A φ (trkH3_a N) x) :=
    trkH3Close_A_measurable hφ (trkSupport_trkH3_a_pos hN)
  have hcoord : ∀ l : Fin n, Measurable (fun ω : Config n × Noise n =>
      (Z ω s l).1) := fun l =>
    measurable_fst.comp ((measurable_pi_apply l).comp hZslice)
  intro i r
  have hterm : ∀ j : Fin n, Measurable (fun ω : Config n × Noise n =>
      if k ≤ (j : ℕ) then
        trkH3_A φ (trkH3_a N)
          ((Z ω s (Fin.castLE hk i)).1 - (Z ω s j).1) else 0) := by
    intro j
    have hmeas : Measurable (fun ω : Config n × Noise n =>
        trkH3_A φ (trkH3_a N)
          ((Z ω s (Fin.castLE hk i)).1 - (Z ω s j).1)) :=
      hA.comp ((hcoord (Fin.castLE hk i)).sub (hcoord j))
    by_cases hj : k ≤ (j : ℕ)
    · have hEq : (fun ω : Config n × Noise n =>
          if k ≤ (j : ℕ) then
            trkH3_A φ (trkH3_a N)
              ((Z ω s (Fin.castLE hk i)).1 - (Z ω s j).1) else 0) =
          fun ω => trkH3_A φ (trkH3_a N)
            ((Z ω s (Fin.castLE hk i)).1 - (Z ω s j).1) := by
        funext ω; simp [hj]
      rw [hEq]; exact hmeas
    · have hEq : (fun ω : Config n × Noise n =>
          if k ≤ (j : ℕ) then
            trkH3_A φ (trkH3_a N)
              ((Z ω s (Fin.castLE hk i)).1 - (Z ω s j).1) else 0) =
          fun _ => (0 : Pos) := by
        funext ω; simp [hj]
      rw [hEq]; exact measurable_const
  have hsumM : Measurable (fun ω : Config n × Noise n =>
      ∑ j : Fin n, if k ≤ (j : ℕ) then
        trkH3_A φ (trkH3_a N)
          ((Z ω s (Fin.castLE hk i)).1 - (Z ω s j).1) else 0) :=
    Finset.measurable_sum Finset.univ fun j _ => hterm j
  have hvec : Measurable (fun ω : Config n × Noise n =>
      trkH3_m6_fluxExt φ N k Z s hk ω i) := by
    unfold trkH3_m6_fluxExt
    exact hsumM.const_smul (N : ℝ)⁻¹
  have hcoordv : Measurable (fun v : Pos => (v.ofLp r)) :=
    (measurable_pi_apply r).comp (WithLp.measurable_ofLp 2 (Fin 3 → ℝ))
  exact hcoordv.comp hvec

end VPFPChaos.Tracking.H3Close
