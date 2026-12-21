module

public import CoulombCutoff.MainTheoremLong
public import CoulombCutoff.Long.S2Law.TransferAux
public import CoulombCutoff.Long.S4Pair.MeasPre

/-!
# Many tests at deterministic times (rev3 `eq:manytests`)

Realises `eq:manytests` of rev3 (L248-261; node B.1.9, R3.1.3): if `𝒜_j` are tests at deterministic
times `t_j ∈ [0,T]`, then
`ℙ(∃ j : Z(t_j) ∈ 𝒜_j) ≤ C N^{-D} + exp(C N^{α_β + ν}) ∑_j f_{t_j}^{⊗N}(𝒜_j)`.
"Indeed the exceptional probability is paid only once, and on the complement the density ratio is
bounded at each time."

Lean form: finitely many tests `𝒜_j ⊆ Config N`, `j < m`, arbitrary sets (outer measures on both
sides, D3), with `ℙ` the `initialLaw`-measure of `{Z₀ | ∃ j, Φ(t_j) Z₀ ∈ 𝒜_j}` and
`f_t^{⊗N}` is `productLaw f t N`. Hypotheses of Theorem 1 as in `LongMainStatement`; `C` depends on
`ω, T, β, c, C₀, D, ν` and the datum and is chosen before `f`, `N`, `K_ε`, `Φ`, `m`, `t_j`, `𝒜_j`.

The conditional deduction uses only the standard axioms. The unconditional corollary
inherits the dependencies of `long_main_holds`.

Main declarations: `manytests_bound_of_long_main`, `manytests_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open scoped ENNReal

/-- Transfer a test at a single time on a set where both densities are positive.
Only that set, not the whole configuration space, needs positivity. -/
private theorem manytests_transfer_pos {fin : Phase → ℝ} {f : ℝ → Phase → ℝ} {N : ℕ}
    {Φ : ℝ → Config N → Config N} {t : ℝ} (hΦm : Measurable (Φ t)) (hfm : Measurable (f t))
    (hf0 : ∀ z, 0 ≤ f t z)
    (hlaw : (initialLaw fin N).map (Φ t) =
      volume.withDensity (fun Z => ENNReal.ofReal (jointDensity Φ fin t Z)))
    (S G : Set (Config N)) (q : ℝ)
    (hG : ∀ Z₀ ∈ G, 0 < jointDensity Φ fin t (Φ t Z₀) ∧
      0 < ∏ i, f t ((Φ t Z₀) i) ∧ logRatio Φ f fin t Z₀ ≤ q) :
    initialLaw fin N (G ∩ Φ t ⁻¹' S) ≤
      ENNReal.ofReal (Real.exp q) * productLaw f t N S := by
  classical
  have : SigmaFinite (volume : Measure (Config N)) :=
    @Measure.pi.sigmaFinite (Fin N) (fun _ => Phase) _ _ (fun _ => volume) (fun _ => inferInstance)
  let d : Config N → ℝ≥0∞ := fun Z => ∏ i, ENNReal.ofReal (f t (Z i))
  have hd : Measurable d := Finset.measurable_prod _ fun i _ =>
    ENNReal.measurable_ofReal.comp (hfm.comp (measurable_pi_apply i))
  let S' := S ∩ {Z | ENNReal.ofReal (jointDensity Φ fin t Z) ≤ ENNReal.ofReal (Real.exp q) * d Z}
  have hsub : G ∩ Φ t ⁻¹' S ⊆ Φ t ⁻¹' S' := by
    rintro Z₀ ⟨hg, hs⟩
    refine ⟨hs, ?_⟩
    obtain ⟨hp, hfp, hl⟩ := hG Z₀ hg
    show ENNReal.ofReal (jointDensity Φ fin t (Φ t Z₀)) ≤ ENNReal.ofReal (Real.exp q) * d (Φ t Z₀)
    rw [show d (Φ t Z₀) = ENNReal.ofReal (∏ i, f t ((Φ t Z₀) i)) by
      exact (ENNReal.ofReal_prod_of_nonneg fun i _ => hf0 ((Φ t Z₀) i)).symm,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    apply (Real.log_le_log_iff hp (mul_pos (Real.exp_pos _) hfp)).1
    rw [Real.log_mul (Real.exp_pos _).ne' hfp.ne', Real.log_exp]
    unfold logRatio at hl
    linarith
  calc
    _ ≤ initialLaw fin N (Φ t ⁻¹' S') := measure_mono hsub
    _ ≤ ((initialLaw fin N).map (Φ t)) S' := Measure.le_map_apply hΦm.aemeasurable S'
    _ = ∫⁻ Z in S', ENNReal.ofReal (jointDensity Φ fin t Z) := by
      rw [hlaw, withDensity_apply']
    _ ≤ ∫⁻ Z in S, ENNReal.ofReal (Real.exp q) * d Z := by
      refine (setLIntegral_mono (measurable_const.mul hd) (fun Z (hZ : Z ∈ S') => hZ.2)).trans ?_
      exact lintegral_mono_set Set.inter_subset_left
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      change _ = initialLaw (f t) N S
      rw [initialLaw_eq_withDensity hfm, withDensity_apply']

/-- The many-tests inequality follows from the joint good event in the long main theorem. -/
theorem manytests_bound_of_long_main (hmain : LongMainStatement) :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25), ∀ c : ℝ, 0 < c →
    ∀ C₀ D ν : ℝ, 0 < D → 0 < ν →
    ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin → ∃ C : ℝ,
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      (β ≤ 67 / 120 ∨ DispersionHyp ω f T c) →
      ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
      ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      ∀ m : ℕ, ∀ t : Fin m → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) T) → ∀ A : Fin m → Set (Config N),
        initialLaw fin N {Z₀ | ∃ j, Φ (t j) Z₀ ∈ A j} ≤
          ENNReal.ofReal (C * (N : ℝ) ^ (-D)) +
            ENNReal.ofReal (Real.exp (C * (N : ℝ) ^ (alphaBeta β + ν))) *
              ∑ j, productLaw f (t j) N (A j) := by
  classical
  intro ω hω T hT β hβ c hc C₀ D ν hD hν W n fin hfin
  obtain ⟨C, hC⟩ := hmain ω hω T hT β hβ c hc C₀ D ν hD hν W n fin hfin
  refine ⟨C, ?_⟩
  intro f hf hf0 hdisp N hN Kε hK Φ hΦ m t ht A
  have hsign : ω = 1 ∨ ω = -1 := by simpa using hω
  obtain ⟨φ, hφ⟩ := exists_vlasovCharacteristic hsign hf
  obtain ⟨hlaw, hbad, _⟩ := hC f hf hf0 hdisp φ hφ N hN Kε hK Φ hΦ
  have hε : 0 < cutoffScale β N :=
    Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hΦm (s : ℝ) : Measurable (Φ s) :=
    measurable_particleFlow_of_cutoff hε (hK.nonneg_C₀ hε) hK hΦ s
  let q := C * (N : ℝ) ^ (alphaBeta β + ν)
  let G : Set (Config N) := {Z₀ | (∀ i, ∀ s ∈ Set.Icc (0 : ℝ) T,
        phaseDist (Φ s Z₀ i) (φ s 0 (Z₀ i)) ≤ C * etaScale β N) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, 0 < jointDensity Φ fin s (Φ s Z₀) ∧
        0 < ∏ i, f s (Φ s Z₀ i) ∧ |logRatio Φ f fin s Z₀| ≤ q}
  let E (j : Fin m) : Set (Config N) := G ∩ Φ (t j) ⁻¹' A j
  have hcover : {Z₀ | ∃ j, Φ (t j) Z₀ ∈ A j} ⊆ Gᶜ ∪ ⋃ j, E j := by
    rintro Z₀ ⟨j, hj⟩
    by_cases h : Z₀ ∈ G
    · exact Or.inr (Set.mem_iUnion.2 ⟨j, h, hj⟩)
    · exact Or.inl h
  have htbound (j : Fin m) :
      initialLaw fin N (E j) ≤ ENNReal.ofReal (Real.exp q) * productLaw f (t j) N (A j) := by
    have hfm : Measurable (f (t j)) :=
      (hf.contDiff.continuous.comp (continuous_const.prodMk continuous_id)).measurable
    refine manytests_transfer_pos (hΦm (t j)) hfm (hf.nonneg (t j)) (hlaw (t j)) (A j) G q ?_
    intro Z₀ hG
    obtain ⟨hpos, hprod, hlog⟩ := hG.2 (t j) (ht j)
    exact ⟨hpos, hprod, (le_abs_self _).trans hlog⟩
  calc
    _ ≤ initialLaw fin N (Gᶜ ∪ ⋃ j, E j) := measure_mono hcover
    _ ≤ initialLaw fin N Gᶜ + initialLaw fin N (⋃ j, E j) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (C * (N : ℝ) ^ (-D)) + ∑ j, initialLaw fin N (E j) :=
      add_le_add hbad (measure_iUnion_fintype_le _ _)
    _ ≤ ENNReal.ofReal (C * (N : ℝ) ^ (-D)) +
          ∑ j, ENNReal.ofReal (Real.exp q) * productLaw f (t j) N (A j) :=
      add_le_add le_rfl (Finset.sum_le_sum fun j _ => htbound j)
    _ = _ := by rw [← Finset.mul_sum]

/-- **`eq:manytests`** (rev3 L248-253, R3.1.3; B.1.9). -/
theorem manytests_bound :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25), ∀ c : ℝ, 0 < c →
    ∀ C₀ D ν : ℝ, 0 < D → 0 < ν →
    ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin → ∃ C : ℝ,
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      (β ≤ 67 / 120 ∨ DispersionHyp ω f T c) →
      ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
      ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      ∀ m : ℕ, ∀ t : Fin m → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) T) → ∀ A : Fin m → Set (Config N),
        initialLaw fin N {Z₀ | ∃ j, Φ (t j) Z₀ ∈ A j} ≤
          ENNReal.ofReal (C * (N : ℝ) ^ (-D)) +
            ENNReal.ofReal (Real.exp (C * (N : ℝ) ^ (alphaBeta β + ν))) *
              ∑ j, productLaw f (t j) N (A j) := by
  exact manytests_bound_of_long_main long_main_holds

end CoulombCutoff
