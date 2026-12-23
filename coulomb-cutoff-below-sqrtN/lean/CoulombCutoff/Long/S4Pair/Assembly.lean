module

public import CoulombCutoff.Long.S4Pair.ADiff
public import CoulombCutoff.Long.S4Pair.AssemblyAuxFixed
public import CoulombCutoff.Long.S4Pair.ShortAverageProof
public import CoulombCutoff.Long.S3Shift.Transfer
public import CoulombCutoff.Long.S3Shift.Projection
public import CoulombCutoff.Long.S2Law.LogDerivative
public import CoulombCutoff.Infra.Potential.CutoffError

/-!
# Proposition 5 of rev3 from the pieces of §§3-4 (assembly of node B.2.1)

The assembly of Proposition 5 (`prop:log`, `LogCorrectionStatement`, L668-681) from the statements
of §3 (the change of velocities, B.3.x) and §4 (the pair terms, B.4.1-B.4.15); rev3 L1073-1517,
in particular the averaging over colourings at the end of §4.6 (L1440-1446: "averaging proves
`eq:fixed`").

Route (informal), with the loose ends of G51 resolved without a change of statement:
* constants: the regimes `c₁ ∈ (0, c₁⁰]`, `cc ∈ (0, θ c₁]` of `velocityChange_exists` (B.3.7),
  `int_R_small` (B.4.14) and `P_locally_lipschitz` (B.4.15) are each of the form `∀ c₁ ≤ c₁⁰`,
  `∀ cc ≤ θ c₁`; take the minimum of the thresholds;
* `P := Pfull N tl` for the map `tl` of `IsShiftMap` (B.3.7) and the maximal row-good set `𝒢` of
  `goodSet_maximal` (B.4.10), both independent of `A`;
* `Q(t, Z)` is the derivative of `P` at `(t, Z)` in the direction `(1, particleField K_ε Z)` where
  it exists and has absolute value `≤ N^k`, and `0` otherwise. `P` is locally Lipschitz (B.4.15
  (1)), so along every trajectory `s ↦ P(s, Φ_s Z₀)` is Lipschitz on `[0, T]`, hence the integral
  of its a.e. derivative, and at every differentiability point that derivative is the
  directional derivative (local Lipschitz bound on `P` and `Φ_{s} Z₀ = Z + (s-t) F + o(s-t)`);
  B.4.15 (3) bounds it by `N^k` at those points in `(0, T)`;
* `R = logR` (`AssemblyAux`): `min(Rlong, M)`, `M = N^{k₀+5}`, at the regular points
  `regSet` (`t ∈ (0, T)`, `P` differentiable with derivative along the field `≤ N^{k₀}`, the path
  `s ↦ tl(s, Ψ_{s-t} Z)` differentiable at `t`, and, where the cutoff of `eq:inverse` is one near
  `t`, the objects of the fixed-time identity differentiable at `(t, tl t Z)`), and `M` elsewhere;
  `Rlong` (`eq:R`) is taken with `e_i = eVelPath` along that path and `𝒢 = 𝒢fun(t, tl t Z)`;
  then `0 ≤ R`, `|Q| + R ≤ 2M ≤ N^{k₀+6}`; along a.e. trajectory a.e. time is regular
  (`ae_traj_regSet`: Rademacher along the Lipschitz trajectory, Fubini and volume preservation,
  `extraDiff_ae_along_flow`), so `∫ R ≤ ∫ Rlong` and B.4.14 applies (`int_logR_le`); the flow of
  `K_ε` is unique (I1), so the fixed flow `Ψ` in `R` is every `Φ` of the statement;
* `M ≥ |𝓡| + N^{k₀}` (`PairEnv.Rcal_poly_bound`, `|𝓡| ≤ C N⁴`), so at the irregular points the
  fixed-time inequality `|𝓡 - Q| ≤ C A p + R` holds trivially;
* `G` is the graph of `t ↦ LogCorrectionBad(t)` over `[0, T]`, measurable since `P` is continuous,
  `Q, R, 𝓡` are measurable and `eq:occ` is closed (`measurableSet_logCorrectionBad_graph`);
* the fixed-time clause is `fixed_time_core`: `eq:replace` (B.4.11), `eq:pairtotal` (B.4.5), the
  common-label terms (B.4.12), the conditional second moment (B.4.13) averaged over colourings,
  transferred through the change of variables (B.3.10); `|P| ≪ p` from `|P_0| ≪ p` (B.4.5,
  B.4.10) and `|T_1| ≼ 1` (B.4.11); `𝓡 + 𝔇_N T_1` by `taylor_identity` (B.4.11), whose
  regularity hypotheses on `g` are the first two clauses of `referenceDensity_bounds` (B.2.8, G51);
* small `N` (`N < N₁`, below the thresholds of the pieces): `P = Q = R = 0`
  (`log_correction_of_eventually`).

Decomposition (B.2.1): proved here from `fixed_time_core`, `logR_measurable`,
`extraDiff_ae_along_flow` (`AssemblyAuxFixed`, risk H) and the pieces of §§2-4.
Differs from the paper: `R` is capped by `M` and set to `M` off the regular points (the paper
leaves the a.e. choices implicit, L1509-1517); `Q` is capped by `N^{k₀}`.

Main declarations: `ObsCorrectionEventually`, `obs_correction_eventually`, `log_correction_eventually`, `log_correction_of_pieces`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory in
/-- Proposition 5 for large `N` and a general observable (rev3 L668-681 for the score, L2228-2242
for `ψ = ∇_v b_s`; B.2.1, B.7.3): as `LogCorrectionEventually`, with `𝓡 = PairEnv.Rcal` of the
observable `ob`; all constants are chosen before `ob`. -/
def ObsCorrectionEventually : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∃ C c₁ k : ℝ, ∃ N₀ : ℝ → ℝ → ℝ → ℕ, ∃ cR CR : ℝ → ℝ → ℝ → ℝ, ∃ N₁ : ℕ,
    0 < c₁ ∧ (∀ B Cs D : ℝ, 0 < cR B Cs D) ∧ (∀ B Cs D : ℝ, 0 ≤ CR B Cs D) ∧
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
      ∀ ob : PairObs, PairSolObs ω T β c C₀ fin f φ N Kε ob → N₁ ≤ N →
      ∃ P Q R : ℝ → Config N → ℝ,
        Measurable (Function.uncurry R) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N, 0 ≤ R t Z ∧ |Q t Z| + R t Z ≤ (N : ℝ) ^ k) ∧
        (∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
          ∀ᵐ Z₀ ∂(volume : Measure (Config N)),
            ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T,
              IntervalIntegrable (fun r => Q r (Φ r Z₀)) volume s t ∧
              P t (Φ t Z₀) - P s (Φ s Z₀) = ∫ r in s..t, Q r (Φ r Z₀)) ∧
        (∀ A : ℝ, 1 ≤ A → ∀ C₁ C₂ : ℝ, 0 < C₁ → N₀ A C₁ C₂ ≤ N →
          ∃ G : Set (ℝ × Config N), MeasurableSet G ∧
            ∀ t ∈ Set.Icc (0 : ℝ) T,
              (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ : PairEnv).CorrectionBad
                  P Q R β κ C c₁ A C₁ C₂ t ⊆
                Prod.mk t ⁻¹' G ∧
              Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
                  (Prod.mk t ⁻¹' G) ≤
                ENNReal.ofReal (Real.exp (-(A * pLong β κ N)))) ∧
        (∀ B Cs D : ℝ, 0 < B → 0 < Cs → 0 < D →
          ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
            initialLaw fin N {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T,
                (∀ t ∈ Set.Icc (0 : ℝ) ts,
                  logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin t Z₀ ≤ B * pLong β κ N ∧
                  ∀ i, phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ Cs * etaScale β N) ∧
                CR B Cs D * lScale N ^ (-cR B Cs D) * pLong β κ N <
                  ∫ t in (0 : ℝ)..ts, R t (Φ t Z₀)} ≤
              ENNReal.ofReal (CR B Cs D * (N : ℝ) ^ (-D)))

open MeasureTheory Set in
/-- **Proposition 5 for large `N`** (rev3 L668-681, L1073-1517, L2228-2242; B.2.1, B.7.3), for
both observables. Route in the module docstring: `P = Pfull N tl`, `Q = flowDerivCap K_ε P N^{k₀}`, `R = logR` with `M = N^{k₀+5}`, for the
map `tl` of `velocityChange_exists` (B.3.7), the maximal row-good set of `goodSet_maximal`
(B.4.10) and the particle flow `Ψ` of `exists_particleFlow`. -/
theorem obs_correction_eventually : ObsCorrectionEventually := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨hω, hT, hβ, hc, hκ, hχ, hfin, hϕ, hCg⟩ := id hD
  have hLD : LongData ω T β c κ W n fin ϕ Cg := ⟨hω, hT, hβ, hc, hκ, hfin, hϕ, hCg⟩
  obtain ⟨Cb, hCb, c₁F, θF, hc₁F, hθF, HF⟩ := fixed_time_core ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨K, -, HV⟩ := velocityChange_exists
  obtain ⟨c₁V, θV, σ₀, Kd, hc₁V, hθV, -, HV⟩ := HV ω T β c κ W n fin ϕ Cg hLD χ hχ C₀ Cb hCb
  obtain ⟨c₁A, θA, hc₁A, hθA, HA⟩ := P_locally_lipschitz ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb
  obtain ⟨c₁S, θS, hc₁S, hθS, HS⟩ := int_R_small ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb
  obtain ⟨c₁M, θM, hc₁M, hθM, HM⟩ := logR_measurable ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb
  obtain ⟨c₁X, θX, hc₁X, hθX, HX⟩ :=
    extraDiff_ae_along_flow ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb
  -- common thresholds for the cutoff constants of `eq:inverse`
  set c₁s := min (min (min c₁F c₁V) (min c₁A c₁S)) (min c₁M c₁X) with hc₁s_def
  set θ := min (min (min θF θV) (min θA θS)) (min θM θX) with hθ_def
  have hc₁s : 0 < c₁s := lt_min (lt_min (lt_min hc₁F hc₁V) (lt_min hc₁A hc₁S)) (lt_min hc₁M hc₁X)
  have hθ : 0 < θ := lt_min (lt_min (lt_min hθF hθV) (lt_min hθA hθS)) (lt_min hθM hθX)
  set cc := θ * c₁s with hcc_def
  have hcc : 0 < cc := mul_pos hθ hc₁s
  have hcF : c₁s ≤ c₁F := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcV : c₁s ≤ c₁V := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hcA : c₁s ≤ c₁A := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcS : c₁s ≤ c₁S := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcM : c₁s ≤ c₁M := (min_le_right _ _).trans (min_le_left _ _)
  have hcX : c₁s ≤ c₁X := (min_le_right _ _).trans (min_le_right _ _)
  have hθF' : cc ≤ θF * c₁s := mul_le_mul_of_nonneg_right
    ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))) hc₁s.le
  have hθV' : cc ≤ θV * c₁s := mul_le_mul_of_nonneg_right
    ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))) hc₁s.le
  have hθA' : cc ≤ θA * c₁s := mul_le_mul_of_nonneg_right
    ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hc₁s.le
  have hθS' : cc ≤ θS * c₁s := mul_le_mul_of_nonneg_right
    ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) hc₁s.le
  have hθM' : cc ≤ θM * c₁s := mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans (min_le_left _ _)) hc₁s.le
  have hθX' : cc ≤ θX * c₁s := mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans (min_le_right _ _)) hc₁s.le
  obtain ⟨σ, hσ, C, c₁', hc₁', HF⟩ := HF c₁s hc₁s hcF cc hcc hθF'
  obtain ⟨⟨N₀V, HV⟩, -⟩ := HV c₁s hc₁s hcV cc hcc hθV'
  obtain ⟨k₀, N₀A, HA⟩ := HA c₁s hc₁s hcA cc hcc hθA'
  obtain ⟨cR, CR, hcR, N₀S, HS⟩ := HS c₁s hc₁s hcS cc hcc hθS' σ hσ
  obtain ⟨N₀M, HM⟩ := HM c₁s hc₁s hcM cc hcc hθM'
  obtain ⟨N₀X, HX⟩ := HX c₁s hc₁s hcX cc hcc hθX'
  obtain ⟨Cp, hCp⟩ := PairEnv.Rcal_poly_bound hD
  set k₀' := max k₀ 0 with hk₀'_def
  classical
  refine ⟨C, c₁', k₀' + 6,
    fun A C₁ C₂ => if h : 1 ≤ A ∧ 0 < C₁ then Classical.choose (HF A h.1 C₁ C₂ h.2) else 0,
    cR, fun B Cs D => max (CR B Cs D) 0,
    max (max (max N₀V N₀A) (max N₀S N₀M)) (max N₀X ⌈|Cp| + 1⌉₊),
    hc₁', hcR, fun _ _ _ => le_max_right _ _, ?_⟩
  intro f φ N Kε ob hPS hN₁
  obtain ⟨⟨hf, hf0, hdisp, hφ, hN2, hK⟩, -⟩ := id hPS
  simp only [max_le_iff] at hN₁
  obtain ⟨⟨⟨hNV, hNA⟩, hNS, hNM⟩, hNX, hNp⟩ := hN₁
  have hLS : LongSolution ω T β c fin f φ := ⟨hf, hf0, hdisp, hφ⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  have hε : 0 < cutoffScale β N := by unfold cutoffScale; positivity
  have hC₀ : 0 ≤ C₀ := hK.nonneg_C₀ hε
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he_def
  -- the change of variables `tl` of `eq:inverse`
  have hex : ∀ (t : ℝ) (Z : Config N), ∃ Zt : Config N, t ∈ Icc (0 : ℝ) T →
      (∀ i, ‖(Zt i).2 - (Z i).2‖ ≤ c₁s * cutoffScale β N / mLong β κ N) ∧
      IsVelocityChange (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε Cb
        (cutoffScale β N) cc (mLong β κ N) t Z Zt := by
    intro t Z
    by_cases ht : t ∈ Icc (0 : ℝ) T
    · obtain ⟨Zt, hZt, -⟩ := HV f φ hLS N hNV Kε hK t ht Z
      exact ⟨Zt, fun _ => hZt⟩
    · exact ⟨Z, fun h => absurd h ht⟩
  choose tl htl using hex
  have hTL : e.IsShiftMap Cb cc c₁s T N tl := fun t ht Z => htl t Z ht
  obtain ⟨𝒢fun, h𝒢max, h𝒢meas⟩ :=
    goodSet_maximal ω T β c C₀ κ χ W n fin ϕ Cg hD f φ N Kε ob hPS σ hσ
  obtain ⟨Ψ, hΨ⟩ := exists_particleFlow (N := N) hε hC₀ hK
  obtain ⟨-, -, -, hFc⟩ := hΨ.long_facts hε hK
  obtain ⟨htlL, hPL, hPdiff, hPbd⟩ := HA f φ N Kε ob hPS hNA tl hTL
  set M₀ : ℝ := (N : ℝ) ^ k₀' with hM₀_def
  set M : ℝ := (N : ℝ) ^ (k₀' + 5) with hM_def
  have hM₀ : 0 ≤ M₀ := Real.rpow_nonneg hN0.le _
  have hM : 0 ≤ M := Real.rpow_nonneg hN0.le _
  have hk₀' : 0 ≤ k₀' := le_max_right _ _
  have hM₀1 : 1 ≤ M₀ := Real.one_le_rpow hN1 hk₀'
  have hMeq : M = M₀ * ((N : ℝ) * (N : ℝ) ^ (4 : ℕ)) := by
    rw [hM_def, hM₀_def, Real.rpow_add hN0, Real.rpow_ofNat]
    ring
  have hbd : ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ → ∀ Z₀ : Config N,
      ∀ t ∈ Ioo (0 : ℝ) T, ∀ q : ℝ,
      HasDerivAt (fun s => e.Pfull N tl s (Φ s Z₀)) q t →
      DifferentiableAt ℝ (fun s => tl s (Φ s Z₀)) t → |q| ≤ M₀ := by
    intro Φ hΦ Z₀ t ht q hq hd
    have h1 := hPbd Φ hΦ Z₀ ∅ t ht q hq hd
    have h2 := Rlong_nonneg e hCb.le N t (tl t (Φ t Z₀))
      (fun i => e.eVelPath (fun s => tl s (Φ s Z₀)) t i) ∅
    have h3 : (N : ℝ) ^ k₀ ≤ M₀ := Real.rpow_le_rpow_of_exponent_le hN1 (le_max_left _ _)
    linarith
  have hRb : ∀ t ∈ Icc (0 : ℝ) T, ∀ Z : Config N,
      |e.Rcal t Z| + M₀ ≤ M := by
    intro t ht Z
    have h1 := hCp f φ N Kε ob hPS e rfl t ht Z
    have hNp' : |Cp| + 1 ≤ (N : ℝ) := (Nat.ceil_le).1 hNp
    have hN4 : (1 : ℝ) ≤ (N : ℝ) ^ (4 : ℕ) := one_le_pow₀ hN1
    have h2 : Cp * (N : ℝ) ^ (4 : ℕ) ≤ |Cp| * (N : ℝ) ^ (4 : ℕ) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have h3 : (|Cp| + 1) * (N : ℝ) ^ (4 : ℕ) ≤ (N : ℝ) * (N : ℝ) ^ (4 : ℕ) :=
      mul_le_mul_of_nonneg_right hNp' (by positivity)
    have h4 : |Cp| * (N : ℝ) ^ (4 : ℕ) + 1 ≤ (N : ℝ) * (N : ℝ) ^ (4 : ℕ) := by nlinarith
    have h5 : M₀ * (|Cp| * (N : ℝ) ^ (4 : ℕ) + 1) ≤ M := by
      rw [hMeq]; exact mul_le_mul_of_nonneg_left h4 hM₀
    have h6 : |Cp| * (N : ℝ) ^ (4 : ℕ) ≤ M₀ * (|Cp| * (N : ℝ) ^ (4 : ℕ)) :=
      le_mul_of_one_le_left (by positivity) hM₀1
    nlinarith
  refine ⟨e.Pfull N tl, flowDerivCap Kε (e.Pfull N tl) M₀, e.logR Cb cc N T M₀ M tl Ψ 𝒢fun,
    HM f φ N Kε ob hPS hNM e rfl tl hTL 𝒢fun h𝒢meas Ψ hΨ M₀ M, ?_, ?_, ?_, ?_⟩
  · -- `0 ≤ R` and `|Q| + R ≤ N^k`
    intro t _ Z
    refine ⟨e.logR_nonneg hCb.le cc N T M₀ hM tl Ψ 𝒢fun t Z, ?_⟩
    have h1 := abs_flowDerivCap_le Kε (e.Pfull N tl) hM₀ t Z
    have h2 := e.logR_le Cb cc N T M₀ M tl Ψ 𝒢fun t Z
    have h3 : M₀ ≤ M := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have h4 : 2 * M ≤ (N : ℝ) ^ (k₀' + 6) := by
      rw [show k₀' + 6 = (k₀' + 5) + 1 by ring, Real.rpow_add hN0, Real.rpow_one]
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
      nlinarith
    linarith
  · -- the flow identity
    intro Φ hΦ
    obtain ⟨-, hc, hmp, hF⟩ := hΦ.long_facts hε hK
    exact flow_identity_flowDerivCap hΦ hc hmp hF htlL hPL hPdiff (hbd Φ hΦ)
  · -- the fixed-time clause
    intro A hA C₁ C₂ hC₁ hN₀
    simp only [hA, hC₁, and_self, ↓reduceDIte] at hN₀
    have hspec := Classical.choose_spec (HF A hA C₁ C₂ hC₁)
    refine ⟨{q : ℝ × Config N | q.1 ∈ Icc (0 : ℝ) T ∧
      q.2 ∈ e.CorrectionBad (e.Pfull N tl)
        (flowDerivCap Kε (e.Pfull N tl) M₀) (e.logR Cb cc N T M₀ M tl Ψ 𝒢fun) β κ C c₁' A C₁ C₂
        q.1}, ?_, ?_⟩
    · exact measurableSet_logCorrectionBad_graph e hPL.continuousOn
        (measurable_flowDerivCap hFc _ _) (HM f φ N Kε ob hPS hNM e rfl tl hTL 𝒢fun h𝒢meas Ψ hΨ M₀ M)
        (PairEnv.measurable_Rcal_clamp hD hPS e rfl)
    · intro t ht
      refine ⟨fun Z hZ => ⟨ht, hZ⟩, ?_⟩
      have e1 : Prod.mk t ⁻¹' {q : ℝ × Config N | q.1 ∈ Icc (0 : ℝ) T ∧
          q.2 ∈ e.CorrectionBad (e.Pfull N tl)
            (flowDerivCap Kε (e.Pfull N tl) M₀) (e.logR Cb cc N T M₀ M tl Ψ 𝒢fun) β κ C c₁' A C₁
            C₂ q.1} =
          e.CorrectionBad (e.Pfull N tl)
            (flowDerivCap Kε (e.Pfull N tl) M₀) (e.logR Cb cc N T M₀ M tl Ψ 𝒢fun) β κ C c₁' A C₁
            C₂ t := by
        ext Z
        simp only [mem_preimage, mem_ofPred_eq, ht, true_and]
      rw [e1]
      exact hspec f φ N Kε ob hPS hN₀ e rfl tl hTL 𝒢fun h𝒢max Ψ hΨ M₀ M hM₀ hRb t ht
  · -- `∫ R ≪ p` along the flow
    intro B Cs D hB hCs hD' Φ hΦ
    have hΦΨ : Φ = Ψ := hΦ.eq_of_cutoffKernel hε hK hΨ
    rw [← hΦΨ]
    obtain ⟨hg, hc, hmp, hF⟩ := hΦ.long_facts hε hK
    have hreg := ae_traj_regSet e hΦ hc hmp hF hg htlL hPdiff (hbd Φ hΦ)
      (HX f φ N Kε ob hPS hNX e rfl tl hTL Φ hΦ)
    have hS' := HS f φ N Kε ob hPS hNS tl hTL 𝒢fun h𝒢max h𝒢meas B Cs D hB hCs hD' Φ hΦ
    have hL0 : 0 ≤ lScale N := Real.rpow_nonneg hN0.le _
    have hp0 : 0 ≤ pLong β κ N := Real.rpow_nonneg hL0 _
    have hLc : 0 ≤ lScale N ^ (-cR B Cs D) := Real.rpow_nonneg hL0 _
    have ha : 0 ≤ max (CR B Cs D) 0 * lScale N ^ (-cR B Cs D) * pLong β κ N :=
      mul_nonneg (mul_nonneg (le_max_right _ _) hLc) hp0
    refine int_logR_le e hCb.le hM hg (initialLaw_absolutelyContinuous_long hfin N) hreg
      (fun ts Z₀ => ∀ t ∈ Icc (0 : ℝ) ts,
        logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin t Z₀ ≤ B * pLong β κ N ∧
        ∀ i, phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ Cs * etaScale β N) ha ?_
    refine le_trans (measure_mono ?_) (hS'.trans (ENNReal.ofReal_le_ofReal ?_))
    · rintro Z₀ ⟨ts, hts, hcond, hlt⟩
      refine ⟨ts, hts, hcond, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hlt⟩
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hLc) hp0
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hN0.le _)

/-- **Proposition 5 for large `N`** (rev3 L668-681, L1073-1517; B.2.1): `obs_correction_eventually`
for the score. -/
theorem log_correction_eventually : LogCorrectionEventually := by
  intro ω hω T hT β hβ c hc C₀ κ hκ W n fin hfin ϕ hϕ Cg hCg
  obtain ⟨χ, hχ⟩ := exists_cutoffProfile
  obtain ⟨C, c₁, k, N₀, cR, CR, N₁, hc₁, hcR, hCR, H⟩ := obs_correction_eventually ω T β c C₀ κ χ
    W n fin ϕ Cg ⟨hω, hT, hβ, hc, hκ, hχ, hfin, hϕ, hCg⟩
  refine ⟨C, c₁, k, N₀, cR, CR, N₁, hc₁, hcR, hCR, ?_⟩
  intro f hf hf0 hdisp φ hφ N hN2 hN₁ Kε hK
  obtain ⟨P, Q, R, hR, hbd, hflow, hfix, hint⟩ := H f φ N Kε .score
    (PairSol.toObs ⟨hf, hf0, hdisp, hφ, hN2, hK⟩) hN₁
  refine ⟨P, Q, R, hR, hbd, hflow, fun A hA C₁ C₂ hC₁ hN₀ => ?_, hint⟩
  obtain ⟨G, hG, h⟩ := hfix A hA C₁ C₂ hC₁ hN₀
  refine ⟨G, hG, fun t ht => ⟨?_, (h t ht).2⟩⟩
  have h1 := (h t ht).1
  rwa [PairEnv.correctionBad_score _ rfl] at h1

/-- **Proposition 5 from the pieces of §§3-4** (rev3 L668-681, L1073-1517; B.2.1). Route in the
module docstring: `log_correction_eventually` for `N ≥ N₁`, and `log_correction_of_eventually`
(`P = Q = R = 0`) for `N < N₁`. -/
theorem log_correction_of_pieces : LogCorrectionStatement :=
  log_correction_of_eventually log_correction_eventually

end CoulombCutoff
