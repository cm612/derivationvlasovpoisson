module

public import VPFPChaos.Tracking.H3.FluxH3
public import VPFPChaos.Tracking.X3.Permutation
public import VPFPChaos.Tracking.X3.CanonicalSymmetry
public import VPFPChaos.Tracking.F3.MeasurabilityRef
public import VPFPChaos.Tracking.H2.Support

/-!
# Permutation symmetry of the H3 paths, weights and weighted marginals

Relabelling particles by a permutation of `Fin n` commutes with the H3 stopping
time and `c`-profile, leaves the weighted marginal invariant when the permutation
fixes the retained labels `< k`, and identifies the exterior flux of a tail label
with that of label `k`.
-/

@[expose] public section

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X3

namespace VPFPChaos.Tracking.H3Close

/-- The `H3` and `F1` subsystem force are definitionally equal. -/
lemma trkH3_forceN_eq : trkH3_forceN = trkF1_forceN := rfl

/-- The `c`-profile is equivariant under relabelling the path. -/
lemma trkH3_c_permPath (φ : Pos → ℝ) (N : ℕ) (E : ℝ → Pos → Pos) {n : ℕ}
    (Z : ℝ → Config n) (t : ℝ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    trkH3_c φ (trkH3_a N) N E (fun r => trkX3_permConfig σ (Z r)) t i =
      trkH3_c φ (trkH3_a N) N E Z t (σ i) := by
  unfold trkH3_c trkH3_D
  simp only [trkX3_permConfig_apply]
  congr 1
  rw [← Equiv.sum_comp σ (fun j : Fin n =>
    trkH3_Ka φ (trkH3_a N) ((Z t (σ i)).1 - (Z t j).1))]

/-- The initial inverse-distance restriction is invariant under relabelling. -/
lemma trkH3_initOK_perm (N : ℕ) (M0 : ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (X : Fin n → Pos) :
    trkH3_initOK N M0 (fun i => X (σ i)) ↔ trkH3_initOK N M0 X := by
  have hsum : ∀ i : Fin n,
      (∑ j ∈ Finset.univ.erase i, trkH3_invLen (X (σ i) - X (σ j))) =
        ∑ j ∈ Finset.univ.erase (σ i), trkH3_invLen (X (σ i) - X j) := by
    intro i
    exact (trkX3_sum_erase_perm σ (fun j : Fin n =>
      trkH3_invLen (X (σ i) - X j)) i).symm
  constructor
  · intro h i
    have hi := h (σ.symm i)
    have hsi : σ (σ.symm i) = i := σ.apply_symm_apply i
    have h' : (∑ j ∈ Finset.univ.erase (σ.symm i),
        trkH3_invLen (X i - X (σ j))) =
        ∑ j ∈ Finset.univ.erase i, trkH3_invLen (X i - X j) := by
      simpa [hsi] using hsum (σ.symm i)
    rw [← h']
    simpa [hsi] using hi
  · intro h i
    have hi := h (σ i)
    rw [hsum i]
    exact hi

/-- The bad event is invariant under relabelling the path. -/
lemma trkH3_bad_permPath (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (Z : ℝ → Config n) (t : ℝ)
    (σ : Equiv.Perm (Fin n)) :
    trkH3_bad φ m N b E (fun r => trkX3_permConfig σ (Z r)) t ↔
      trkH3_bad φ m N b E Z t := by
  unfold trkH3_bad
  have hc : (∃ i : Fin n, trkH3_B b N ≤
      ‖trkH3_c φ (trkH3_a N) N E (fun r => trkX3_permConfig σ (Z r)) t i‖) ↔
      (∃ i : Fin n, trkH3_B b N ≤ ‖trkH3_c φ (trkH3_a N) N E Z t i‖) := by
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨σ i, by rwa [trkH3_c_permPath φ N E Z t σ i] at hi⟩
    · rintro ⟨i, hi⟩
      refine ⟨σ.symm i, ?_⟩
      rw [trkH3_c_permPath φ N E Z t σ (σ.symm i)]
      simpa using hi
  have hv : (∃ i : Fin n, (N : ℝ) ≤
      ‖((trkX3_permConfig σ (Z t)) i).2‖) ↔
      (∃ i : Fin n, (N : ℝ) ≤ ‖(Z t i).2‖) := by
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨σ i, by simpa [trkX3_permConfig_apply] using hi⟩
    · rintro ⟨i, hi⟩
      refine ⟨σ.symm i, ?_⟩
      simpa [trkX3_permConfig_apply] using hi
  have hx : (∃ i : Fin n, (N : ℝ) ^ (trkH3_J m) ≤
      ‖((trkX3_permConfig σ (Z t)) i).1‖) ↔
      (∃ i : Fin n, (N : ℝ) ^ (trkH3_J m) ≤ ‖(Z t i).1‖) := by
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨σ i, by simpa [trkX3_permConfig_apply] using hi⟩
    · rintro ⟨i, hi⟩
      refine ⟨σ.symm i, ?_⟩
      simpa [trkX3_permConfig_apply] using hi
  have hsep : (∃ i j : Fin n, i ≠ j ∧
      ‖((trkX3_permConfig σ (Z t)) i).1 - ((trkX3_permConfig σ (Z t)) j).1‖ ≤
        (N : ℝ) ^ (-4 : ℝ)) ↔
      (∃ i j : Fin n, i ≠ j ∧ ‖(Z t i).1 - (Z t j).1‖ ≤ (N : ℝ) ^ (-4 : ℝ)) := by
    constructor
    · rintro ⟨i, j, hij, hle⟩
      refine ⟨σ i, σ j, fun h => hij (σ.injective h), ?_⟩
      simpa [trkX3_permConfig_apply] using hle
    · rintro ⟨i, j, hij, hle⟩
      refine ⟨σ.symm i, σ.symm j, fun h => hij (by simpa using congrArg σ h), ?_⟩
      simpa [trkX3_permConfig_apply] using hle
  exact or_congr hc (or_congr hv (or_congr hx hsep))

/-- The stopping time is invariant under relabelling the path. -/
lemma trkH3_tau_permPath (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (Z : ℝ → Config n)
    (σ : Equiv.Perm (Fin n)) :
    trkH3_tau φ m N b M0 T E (fun r => trkX3_permConfig σ (Z r)) =
      trkH3_tau φ m N b M0 T E Z := by
  unfold trkH3_tau
  have hinit : trkH3_initOK N M0
        (fun i : Fin n => ((fun r => trkX3_permConfig σ (Z r)) 0 i).1) ↔
      trkH3_initOK N M0 (fun i : Fin n => (Z 0 i).1) := by
    simpa [trkX3_permConfig_apply] using
      trkH3_initOK_perm N M0 σ (fun i : Fin n => (Z 0 i).1)
  have hset : {t : ℝ | 0 ≤ t ∧ t ≤ T ∧
        trkH3_bad φ m N b E (fun r => trkX3_permConfig σ (Z r)) t} =
      {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkH3_bad φ m N b E Z t} := by
    ext t
    simp only [Set.mem_ofPred_eq]
    rw [trkH3_bad_permPath φ m N b E Z t σ]
  by_cases hi : trkH3_initOK N M0 (fun i : Fin n => (Z 0 i).1)
  · have hi' : trkH3_initOK N M0
        (fun i : Fin n => ((fun r => trkX3_permConfig σ (Z r)) 0 i).1) :=
      hinit.mpr hi
    rw [if_neg (not_not.mpr hi'), if_neg (not_not.mpr hi)]
    by_cases hne : {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkH3_bad φ m N b E Z t}.Nonempty
    · have hne' : {t : ℝ | 0 ≤ t ∧ t ≤ T ∧
          trkH3_bad φ m N b E (fun r => trkX3_permConfig σ (Z r)) t}.Nonempty := by
        rwa [hset]
      rw [dif_pos hne', dif_pos hne, hset]
    · have hne' : ¬ {t : ℝ | 0 ≤ t ∧ t ≤ T ∧
          trkH3_bad φ m N b E (fun r => trkX3_permConfig σ (Z r)) t}.Nonempty := by
        rwa [hset]
      rw [dif_neg hne', dif_neg hne]
  · have hi' : ¬ trkH3_initOK N M0
        (fun i : Fin n => ((fun r => trkX3_permConfig σ (Z r)) 0 i).1) :=
      fun h => hi (hinit.mp h)
    rw [if_pos hi, if_pos hi']

/-- The stopping indicator is invariant under relabelling the path. -/
lemma trkH3_chi_permPath (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (Z : ℝ → Config n) (s : ℝ)
    (σ : Equiv.Perm (Fin n)) :
    trkH3_chi φ m N b M0 T E (fun r => trkX3_permConfig σ (Z r)) s =
      trkH3_chi φ m N b M0 T E Z s := by
  unfold trkH3_chi
  rw [trkH3_tau_permPath φ m N b M0 T E Z σ]

/-- A permutation fixing all indices `< k` preserves the tail set `{k, …}`. -/
lemma trkH3_tail_iff_of_fix {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (hfix : ∀ i : Fin n, (i : ℕ) < k → σ i = i) (j : Fin n) :
    k ≤ (σ j : ℕ) ↔ k ≤ (j : ℕ) := by
  constructor
  · intro hle
    by_contra hj
    have hjk : (j : ℕ) < k := not_le.mp hj
    have hσj : σ j = j := hfix j hjk
    have : (σ j : ℕ) = (j : ℕ) := congrArg Fin.val hσj
    omega
  · intro hle
    by_contra h
    have hlt : (σ j : ℕ) < k := not_le.mp h
    have hfixσ : σ (σ j) = σ j := hfix (σ j) hlt
    have hinj : σ j = j := by
      have h1 : σ.symm (σ (σ j)) = σ.symm (σ j) := congrArg σ.symm hfixσ
      rwa [σ.symm_apply_apply, σ.symm_apply_apply] at h1
    have hval : (σ j : ℕ) = (j : ℕ) := congrArg Fin.val hinj
    omega

/-- The H3 weight of a path `Z` (no sample coordinate). -/
noncomputable def trkH3WeightPath (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (_hk : k ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (Z : ℝ → Config n) (t s : ℝ) : ℝ :=
  trkH3_chi φ m N b M0 T E Z s *
    Real.exp (α * (∑ j : Fin n, if k ≤ (j : ℕ) then
        (u s (Z s j) - mfun t) else 0)
      - α * ∫ r in (0 : ℝ)..s, ∑ j : Fin n,
          inner ℝ (trkH3_c φ (trkH3_a N) N E Z r j) (Gfun r (Z r j)))

/-- The interface weight with a constant-in-sample path is `trkH3WeightPath`. -/
lemma trkH3_weight_eq_weightPath (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (Z : ℝ → Config n) (t s : ℝ) :
    trkH3_weight φ m N b M0 T E k hk α u Gfun mfun (fun _ => Z) t s
        (Classical.choice ⟨(0 : Config n × Noise n)⟩) =
      trkH3WeightPath φ m N b M0 T E k hk α u Gfun mfun Z t s := by
  unfold trkH3_weight trkH3WeightPath
  rfl

/-- The path weight is invariant under a tail relabelling fixing `< k`. -/
lemma trkH3WeightPath_permPath (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (Z : ℝ → Config n) (t s : ℝ) (σ : Equiv.Perm (Fin n))
    (hfix : ∀ i : Fin n, (i : ℕ) < k → σ i = i) :
    trkH3WeightPath φ m N b M0 T E k hk α u Gfun mfun
        (fun r => trkX3_permConfig σ (Z r)) t s =
      trkH3WeightPath φ m N b M0 T E k hk α u Gfun mfun Z t s := by
  unfold trkH3WeightPath
  have hchi := trkH3_chi_permPath φ m N b M0 T E Z s σ
  rw [hchi]
  congr 1
  have hS : (∑ j : Fin n, if k ≤ (j : ℕ) then
      (u s ((fun r => trkX3_permConfig σ (Z r)) s j) - mfun t) else 0) =
      ∑ j : Fin n, if k ≤ (j : ℕ) then (u s (Z s j) - mfun t) else 0 := by
    calc (∑ j : Fin n, if k ≤ (j : ℕ) then
          (u s ((fun r => trkX3_permConfig σ (Z r)) s j) - mfun t) else 0)
        = ∑ j : Fin n, if k ≤ (j : ℕ) then
            (u s (Z s (σ j)) - mfun t) else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [trkX3_permConfig_apply]
      _ = ∑ j : Fin n, if k ≤ (σ j : ℕ) then
            (u s (Z s (σ j)) - mfun t) else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases h : k ≤ (j : ℕ)
            · have h' : k ≤ (σ j : ℕ) := (trkH3_tail_iff_of_fix σ hfix j).mpr h
              simp [h, h']
            · have h' : ¬ k ≤ (σ j : ℕ) := fun hh =>
                h ((trkH3_tail_iff_of_fix σ hfix j).mp hh)
              simp [h, h']
      _ = ∑ j : Fin n, if k ≤ (j : ℕ) then (u s (Z s j) - mfun t) else 0 :=
            Equiv.sum_comp σ (fun j : Fin n =>
              if k ≤ (j : ℕ) then u s (Z s j) - mfun t else 0)
  have hI : (∫ r in (0 : ℝ)..s, ∑ j : Fin n,
        inner ℝ (trkH3_c φ (trkH3_a N) N E
          (fun r => trkX3_permConfig σ (Z r)) r j)
          (Gfun r ((fun r => trkX3_permConfig σ (Z r)) r j))) =
      ∫ r in (0 : ℝ)..s, ∑ j : Fin n,
        inner ℝ (trkH3_c φ (trkH3_a N) N E Z r j) (Gfun r (Z r j)) := by
    refine intervalIntegral.integral_congr fun r _ => ?_
    calc (∑ j : Fin n, inner ℝ (trkH3_c φ (trkH3_a N) N E
            (fun r => trkX3_permConfig σ (Z r)) r j)
            (Gfun r ((fun r => trkX3_permConfig σ (Z r)) r j)))
        = ∑ j : Fin n, inner ℝ (trkH3_c φ (trkH3_a N) N E Z r (σ j))
            (Gfun r (Z r (σ j))) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [trkH3_c_permPath φ N E Z r σ j]
            simp [trkX3_permConfig_apply]
      _ = ∑ j : Fin n, inner ℝ (trkH3_c φ (trkH3_a N) N E Z r j)
            (Gfun r (Z r j)) :=
            Equiv.sum_comp σ (fun j : Fin n =>
              inner ℝ (trkH3_c φ (trkH3_a N) N E Z r j) (Gfun r (Z r j)))
  rw [hS, hI]

/-- The product measure `sampleLaw` is invariant under particle relabelling, for
`RefData`. -/
lemma trkH3_measurePreserving_permSample_ref
    {T C0 m κ ν C₀' : ℝ} {N n : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (trkX3_permSampleEquiv (N := n) σ)
      (sampleLaw n fIn W) (sampleLaw n fIn W) := by
  haveI : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  have : SigmaFinite (initialMeasure fIn) := by
    unfold initialMeasure
    infer_instance
  have : SigmaFinite W := inferInstance
  have hInit := measurePreserving_piCongrLeft
    (α := fun _ : Fin n => Phase) (μ := fun _ : Fin n => initialMeasure fIn)
    (f := σ.symm)
  have hW := measurePreserving_piCongrLeft
    (α := fun _ : Fin n => C(ℝ≥0, Pos)) (μ := fun _ : Fin n => W)
    (f := σ.symm)
  have hprod := hInit.prod hW
  rw [sampleLaw]
  change MeasurePreserving
    (Prod.map (⇑(trkX3_permEquiv Phase σ)) (⇑(trkX3_permEquiv (C(ℝ≥0, Pos)) σ)))
    ((Measure.pi fun _ : Fin n => initialMeasure fIn).prod
      (Measure.pi fun _ : Fin n => W))
    ((Measure.pi fun _ : Fin n => initialMeasure fIn).prod
      (Measure.pi fun _ : Fin n => W))
  exact hprod

/-- Almost-everywhere permutation covariance of any a.e. solution of the H3
subsystem equations, under `RefData`. -/
lemma trkH3_path_perm_ae
    {T C0 m κ ν L0 C₀' : ℝ} {N n : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hN : 2 ≤ N) (hL0 : 0 < L0) (hIn : InRange L0 ν N)
    (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH3_IsSolN N ν T ω.1 ω.2 (Z ω))
    (σ : Equiv.Perm (Fin n)) :
    ∀ᵐ ω ∂(sampleLaw n fIn W), ∀ t (ht : t ∈ Icc (0 : ℝ) T),
      Z (trkX3_permSample σ ω) t = trkX3_permConfig σ (Z ω t) := by
  have hNpos : 0 < N := by omega
  have hnpos : 0 < n := VPFPChaos.Tracking.F3.trkF3_n_pos_of_lower hN hnlow
  have hνpos : 0 < ν := VPFPChaos.Tracking.F3.trkF3_nu_pos_of_inRange hL0 hN hIn
  have : IsProbabilityMeasure (initialMeasure fIn) :=
    VPFPChaos.Tracking.F3.trkF3_initialMeasure_isProb hD.mass
  let P : Measure (Config n × Noise n) := sampleLaw n fIn W
  have hmp := trkH3_measurePreserving_permSample_ref (N := N) hD σ
  have hms : MeasurePreserving (trkX3_permSampleEquiv (N := n) σ) P P := hmp
  have hZf : ∀ᵐ ω ∂P, trkF1_IsSolN N ν T ω.1 ω.2 (Z ω) := by
    filter_upwards [hZ] with ω hω
    exact ⟨hω.continuousOn, hω.noCollision, hω.position, hω.velocity⟩
  have hcan := VPFPChaos.Tracking.F3.trkF3_canonical_eq_ae_ref
    (T := T) (C0 := C0) (m := m) (κ := κ) (ν := ν) (L0 := L0) (C₀' := C₀')
    (N := N) (n := n) hT hN hL0 hIn hnlow hD hZf
  have hcanPerm : ∀ᵐ ω ∂P, ∀ t (ht : t ∈ Icc (0 : ℝ) T),
      Z (trkX3_permSampleEquiv (N := n) σ ω) t =
        VPFPChaos.Tracking.F1.trkF1_Zcan
          (VPFPChaos.Tracking.F1.trkF1_scaledI N n hNpos hnpos ν hνpos)
          ⟨T, hT.le⟩ (trkX3_permSampleEquiv (N := n) σ ω) ⟨t, ht⟩ :=
    hms.quasiMeasurePreserving.ae hcan
  have hnoise := VPFPChaos.Tracking.F1.trkF1_ae_noise_zero fIn W hD.wiener n
  filter_upwards [hZf, hcan, hcanPerm, hnoise] with ω hsolω hω hωp hw0
  intro t ht
  let I : Interaction :=
    VPFPChaos.Tracking.F1.trkF1_scaledI N n hNpos hnpos ν hνpos
  let Tnn : ℝ≥0 := ⟨T, hT.le⟩
  let ωπ : Config n × Noise n := trkX3_permSample σ ω
  have hsolπ : trkF1_IsSolN N ν T ωπ.1 ωπ.2
      (fun t => trkX3_permConfig σ (Z ω t)) :=
    trkX3_isSolN_perm σ hsolω
  have hw0π : ∀ i : Fin n, VPFPChaos.noiseAt (ωπ.2 i) 0 = 0 := by
    intro i
    simpa [ωπ, trkX3_permSample, trkX3_permConfig] using hw0 (σ i)
  have huniq := VPFPChaos.Tracking.F1.trkF1_Zcan_eq_of_isSolN
    (N := N) (n := n) hNpos hnpos hνpos (Tnn := Tnn) hsolπ hw0π t ht
  have hπcan := hωp t ht
  have hπcan' : Z ωπ t = VPFPChaos.Tracking.F1.trkF1_Zcan I Tnn ωπ ⟨t, ht⟩ := by
    have hp : trkX3_permSampleEquiv (N := n) σ ω = ωπ := trkX3_permSampleEquiv_apply σ ω
    rw [← hp]
    exact hωp t ht
  have hωcan : Z ω t = VPFPChaos.Tracking.F1.trkF1_Zcan I Tnn ω ⟨t, ht⟩ := by
    simpa [I, Tnn, P, sampleLaw] using hω t ht
  calc Z ωπ t = VPFPChaos.Tracking.F1.trkF1_Zcan I Tnn ωπ ⟨t, ht⟩ := hπcan'
    _ = trkX3_permConfig σ (Z ω t) := by
      rw [← huniq]

end VPFPChaos.Tracking.H3Close
