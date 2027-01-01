module

public import VPFPChaos.Tracking.X3.CanonicalSymmetry
public import VPFPChaos.Tracking.X3.Bridge

/-!
# X3 support: exchangeability of deviations and stopped-event moments

Building on the permutation symmetry of the canonical solution, this module
proves that the X1 stopping time depends only on the path on `[0,T]`, is
invariant under relabelling, and that the `L^p` moments of the maximal
deviation `trkR3E` are equal for all particle labels, both on the whole space
and weighted by the symmetric good-event indicator `{T < τ}`.

Main declarations: `trkX3_tau_perm`, `trkX3_tau_congr`,
`trkX3_lintegral_e_eq`, `trkX3_lintegral_indicator_e_eq`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X3

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface

/-- The initial inverse-distance restriction is permutation invariant. -/
lemma trkX3_initOK_perm {N n : ℕ} {M0 : ℝ} (σ : Equiv.Perm (Fin n))
    (X : Fin n → Pos) :
    trkX1_initOK N M0 (trkX3_permConfig σ X) ↔ trkX1_initOK N M0 X := by
  unfold trkX1_initOK
  constructor
  · intro h i
    have hi := h (σ.symm i)
    have hfun : (fun j : Fin n => trkX1_invLen (trkX3_permConfig σ X (σ.symm i) -
        trkX3_permConfig σ X j)) =
        (fun j : Fin n => trkX1_invLen (X i - X (σ j))) := by
      funext j
      simp [trkX3_permConfig]
    rw [hfun] at hi
    have hsum := trkX3_sum_erase_perm σ (fun k => trkX1_invLen (X i - X k)) (σ.symm i)
    -- hsum : sum over erase (σ (σ.symm i)) = sum over erase (σ.symm i) of f(σ _)
    have hσ : σ (σ.symm i) = i := σ.apply_symm_apply i
    rw [hσ] at hsum
    rw [hsum]
    exact hi
  · intro h i
    have hi := h (σ i)
    have hsum := trkX3_sum_erase_perm σ (fun k => trkX1_invLen (X (σ i) - X k)) i
    -- hsum : sum erase (σ i) f = sum erase i f(σ _)
    have hfun : (fun j : Fin n => trkX1_invLen (trkX3_permConfig σ X i -
        trkX3_permConfig σ X j)) =
        (fun j : Fin n => trkX1_invLen (X (σ i) - X (σ j))) := by
      funext j; rfl
    rw [hfun, ← hsum]
    exact hi

/-- The regular field `D` is invariant under permutation of the source positions. -/
lemma trkX3_D_perm (φ : Pos → ℝ) (a : ℝ) (N : ℕ) (E : ℝ → Pos → Pos)
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (Z : ℝ → Config n) (t : ℝ) (x : Pos) :
    trkX1_D φ a N E (fun s => trkX3_permConfig σ (Z s)) t x =
      trkX1_D φ a N E Z t x := by
  have hsum : (∑ j : Fin n, trkX1_Ka φ a (x - (Z t (σ j)).1)) =
      ∑ j : Fin n, trkX1_Ka φ a (x - (Z t j).1) :=
    Equiv.sum_comp σ (fun k : Fin n => trkX1_Ka φ a (x - (Z t k).1))
  simp only [trkX1_D, trkX3_permConfig]
  rw [hsum]

/-- Under a particle permutation, `c_i` is transported to `c_{σ i}`. -/
lemma trkX3_c_perm (φ : Pos → ℝ) (a : ℝ) (N : ℕ) (E : ℝ → Pos → Pos)
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (Z : ℝ → Config n) (t : ℝ) (i : Fin n) :
    trkX1_c φ a N E (fun s => trkX3_permConfig σ (Z s)) t i =
      trkX1_c φ a N E Z t (σ i) := by
  unfold trkX1_c
  rw [trkX3_D_perm]
  rfl

/-- The last three stopping conditions are invariant under relabelling. -/
lemma trkX3_lastBad_perm {m : ℝ} {N n : ℕ} (σ : Equiv.Perm (Fin n))
    (Z : ℝ → Config n) (t : ℝ) :
    trkX1_lastBad m N (fun s => trkX3_permConfig σ (Z s)) t ↔
      trkX1_lastBad m N Z t := by
  unfold trkX1_lastBad
  constructor
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, j, hij, hi⟩)
    · exact Or.inl ⟨σ i, by simpa [trkX3_permConfig] using hi⟩
    · exact Or.inr (Or.inl ⟨σ i, by simpa [trkX3_permConfig] using hi⟩)
    · exact Or.inr (Or.inr ⟨σ i, σ j, fun h => hij (σ.injective h),
        by simpa [trkX3_permConfig] using hi⟩)
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, j, hij, hi⟩)
    · refine Or.inl ⟨σ.symm i, ?_⟩
      simpa [trkX3_permConfig] using hi
    · refine Or.inr (Or.inl ⟨σ.symm i, ?_⟩)
      simpa [trkX3_permConfig] using hi
    · refine Or.inr (Or.inr ⟨σ.symm i, σ.symm j, fun h => hij ?_, ?_⟩)
      · simpa using congrArg σ h
      · simpa [trkX3_permConfig] using hi

/-- The complete non-initial stopping condition is invariant under relabelling. -/
lemma trkX3_bad_perm (φ : Pos → ℝ) (m : ℝ) (N n : ℕ) (b : ℝ) (E : ℝ → Pos → Pos)
    (σ : Equiv.Perm (Fin n)) (Z : ℝ → Config n) (t : ℝ) :
    trkX1_bad φ m N b E (fun s => trkX3_permConfig σ (Z s)) t ↔
      trkX1_bad φ m N b E Z t := by
  unfold trkX1_bad
  constructor
  · rintro (⟨i, hi⟩ | hlast)
    · refine Or.inl ⟨σ i, ?_⟩
      simpa [trkX3_c_perm] using hi
    · exact Or.inr ((trkX3_lastBad_perm σ Z t).mp hlast)
  · rintro (⟨i, hi⟩ | hlast)
    · refine Or.inl ⟨σ.symm i, ?_⟩
      have hc := trkX3_c_perm φ (trkX1_a N) N E σ Z t (σ.symm i)
      -- left side at σ.symm i equals right at σ (σ.symm i) = i
      have hσ : σ (σ.symm i) = i := σ.apply_symm_apply i
      rw [hσ] at hc
      rw [hc]
      exact hi
    · exact Or.inr ((trkX3_lastBad_perm σ Z t).mpr hlast)

/-- The stopping time is invariant under relabelling the particle path. -/
lemma trkX3_tau_perm (φ : Pos → ℝ) (m : ℝ) (N n : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) (σ : Equiv.Perm (Fin n)) (Z : ℝ → Config n) :
    trkX1_tau φ m N b M0 T E (fun s => trkX3_permConfig σ (Z s)) =
      trkX1_tau φ m N b M0 T E Z := by
  classical
  have hinit : trkX1_initOK N M0 (fun i : Fin n => (trkX3_permConfig σ (Z 0) i).1) ↔
      trkX1_initOK N M0 (fun i : Fin n => (Z 0 i).1) :=
    trkX3_initOK_perm (N := N) (M0 := M0) σ (fun i : Fin n => (Z 0 i).1)
  have hset : {t : ℝ | 0 ≤ t ∧ t ≤ T ∧
      trkX1_bad φ m N b E (fun s => trkX3_permConfig σ (Z s)) t} =
      {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkX1_bad φ m N b E Z t} := by
    ext t
    simp only [Set.mem_setOf_eq]
    exact and_congr_right (fun _ => and_congr_right (fun _ =>
      trkX3_bad_perm φ m N n b E σ Z t))
  unfold trkX1_tau
  simp only [hinit, hset]

/-- The stopping time depends only on the path restricted to `[0,T]`. -/
lemma trkX3_tau_congr (φ : Pos → ℝ) (m : ℝ) (N n : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {Z Z' : ℝ → Config n} (hT : 0 ≤ T)
    (h : ∀ t, t ∈ Icc (0 : ℝ) T → Z t = Z' t) :
    trkX1_tau φ m N b M0 T E Z = trkX1_tau φ m N b M0 T E Z' := by
  classical
  have h0 : Z 0 = Z' 0 := h 0 ⟨le_rfl, hT⟩
  have hinit : trkX1_initOK N M0 (fun i : Fin n => (Z 0 i).1) ↔
      trkX1_initOK N M0 (fun i : Fin n => (Z' 0 i).1) := by
    rw [h0]
  have hset : {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkX1_bad φ m N b E Z t} =
      {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkX1_bad φ m N b E Z' t} := by
    ext t
    constructor
    · intro ht
      refine ⟨ht.1, ht.2.1, ?_⟩
      have hbad := (show trkX1_bad φ m N b E Z t ↔ trkX1_bad φ m N b E Z' t from by
        unfold trkX1_bad trkX1_c trkX1_lastBad trkX1_D
        rw [h t ⟨ht.1, ht.2.1⟩])
      exact hbad.mp ht.2.2
    · intro ht
      refine ⟨ht.1, ht.2.1, ?_⟩
      have hbad := (show trkX1_bad φ m N b E Z t ↔ trkX1_bad φ m N b E Z' t from by
        unfold trkX1_bad trkX1_c trkX1_lastBad trkX1_D
        rw [h t ⟨ht.1, ht.2.1⟩])
      exact hbad.mpr ht.2.2
  unfold trkX1_tau
  simp only [hinit, hset]

/-- All particles have the same `L^p` moment of the maximal deviation `trkR3E`. -/
lemma trkX3_lintegral_e_eq
    {T C0 m κ ν L0 : ℝ} {N : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hN : 2 ≤ N) (hL0 : 0 < L0) (hIn : InRange L0 ν N)
    (hData : IsData T C0 m κ ν fIn W E γ)
    {Z : Config N × Noise N → ℝ → Config N} (hSol : Solves T ν fIn W Z)
    (i j : Fin N) (p : ℝ) :
    (∫⁻ ω, (trkR3E N Z γ ω i T) ^ p ∂(sampleLaw N fIn W)) =
      ∫⁻ ω, (trkR3E N Z γ ω j T) ^ p ∂(sampleLaw N fIn W) := by
  by_cases hij : i = j
  · subst j; rfl
  · let σ : Equiv.Perm (Fin N) := Equiv.swap i j
    have hσi : σ i = j := by
      simp [σ, Equiv.swap_apply_left, hij]
    have hMP := trkX3_measurePreserving_permSample (N := N) hData σ
    have hperm := trkX3_e_perm_ae (N := N) hT hN hL0 hIn hData hSol σ
    let f : Config N × Noise N → ℝ≥0∞ := fun ω => (trkR3E N Z γ ω i T) ^ p
    have hcongr : f ∘ (trkX3_permSampleEquiv σ) =ᵐ[sampleLaw N fIn W]
        (fun ω => (trkR3E N Z γ ω j T) ^ p) := by
      filter_upwards [hperm] with ω hω
      have hp : trkX3_permSampleEquiv σ ω = trkX3_permSample σ ω :=
        trkX3_permSampleEquiv_apply σ ω
      simp only [Function.comp_apply, f, hp, hω i, hσi]
    calc (∫⁻ ω, (trkR3E N Z γ ω i T) ^ p ∂(sampleLaw N fIn W))
        = ∫⁻ ω, f (trkX3_permSampleEquiv σ ω) ∂(sampleLaw N fIn W) :=
          (hMP.lintegral_map_equiv f (trkX3_permSampleEquiv σ))
      _ = ∫⁻ ω, (trkR3E N Z γ ω j T) ^ p ∂(sampleLaw N fIn W) :=
          lintegral_congr_ae hcongr

/-- Relabelling preserves the stopped-event `L^p` moment of `trkR3E`. -/
lemma trkX3_lintegral_indicator_e_eq
    {T C0 m κ ν L0 : ℝ} {N : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hN : 2 ≤ N) (hL0 : 0 < L0) (hIn : InRange L0 ν N)
    (hData : IsData T C0 m κ ν fIn W E γ)
    {Z : Config N × Noise N → ℝ → Config N} (hSol : Solves T ν fIn W Z)
    (φ : Pos → ℝ) (m b M0 : ℝ) (E' : ℝ → Pos → Pos) (i j : Fin N) (p : ℝ) :
    (∫⁻ ω, Set.indicator
        {ω : Config N × Noise N |
          T < trkX1_tau φ m N b M0 T E' (Z ω)}
        (fun ω => (trkR3E N Z γ ω i T) ^ p) ω ∂(sampleLaw N fIn W)) =
      ∫⁻ ω, Set.indicator
        {ω : Config N × Noise N |
          T < trkX1_tau φ m N b M0 T E' (Z ω)}
        (fun ω => (trkR3E N Z γ ω j T) ^ p) ω ∂(sampleLaw N fIn W) := by
  by_cases hij : i = j
  · subst j; rfl
  · let σ : Equiv.Perm (Fin N) := Equiv.swap i j
    have hσi : σ i = j := by
      simp [σ, Equiv.swap_apply_left]
    have hMP := trkX3_measurePreserving_permSample (N := N) hData σ
    have hpath := trkX3_path_perm_ae (N := N) hT hN hL0 hIn hData hSol σ
    have hperm := trkX3_e_perm_ae (N := N) hT hN hL0 hIn hData hSol σ
    let f : Config N × Noise N → ℝ≥0∞ := fun ω =>
      Set.indicator {ω : Config N × Noise N |
            T < trkX1_tau φ m N b M0 T E' (Z ω)}
        (fun ω => (trkR3E N Z γ ω i T) ^ p) ω
    have hcongr : f ∘ (trkX3_permSampleEquiv σ) =ᵐ[sampleLaw N fIn W]
        (fun ω => Set.indicator {ω : Config N × Noise N |
            T < trkX1_tau φ m N b M0 T E' (Z ω)}
          (fun ω => (trkR3E N Z γ ω j T) ^ p) ω) := by
      filter_upwards [hpath, hperm] with ω hω hωe
      have hp : trkX3_permSampleEquiv σ ω = trkX3_permSample σ ω :=
        trkX3_permSampleEquiv_apply σ ω
      have hτeq : trkX1_tau φ m N b M0 T E' (Z (trkX3_permSample σ ω)) =
          trkX1_tau φ m N b M0 T E' (Z ω) := by
        have hcongr_path : trkX1_tau φ m N b M0 T E' (Z (trkX3_permSample σ ω)) =
            trkX1_tau φ m N b M0 T E' (fun s => trkX3_permConfig σ (Z ω s)) := by
          apply trkX3_tau_congr φ m N N b M0 T E' hT.le
          intro t ht
          exact hω t ht
        rw [hcongr_path, trkX3_tau_perm]
      simp only [Function.comp_apply, f, hp, Set.indicator_apply, Set.mem_ofPred_eq,
        hωe i, hσi, hτeq]
    calc (∫⁻ ω, Set.indicator
          {ω : Config N × Noise N |
            T < trkX1_tau φ m N b M0 T E' (Z ω)}
          (fun ω => (trkR3E N Z γ ω i T) ^ p) ω ∂(sampleLaw N fIn W))
        = ∫⁻ ω, f (trkX3_permSampleEquiv σ ω) ∂(sampleLaw N fIn W) :=
          (hMP.lintegral_map_equiv f (trkX3_permSampleEquiv σ))
      _ = ∫⁻ ω, Set.indicator
          {ω : Config N × Noise N |
            T < trkX1_tau φ m N b M0 T E' (Z ω)}
          (fun ω => (trkR3E N Z γ ω j T) ^ p) ω ∂(sampleLaw N fIn W) :=
          lintegral_congr_ae hcongr

end VPFPChaos.Tracking.X3
