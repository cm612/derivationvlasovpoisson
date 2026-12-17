module

public import CoulombCutoff.Long.S4Pair.ShortAverage
public import Mathlib.Analysis.Calculus.Rademacher
public import CoulombCutoff.Short.S4Average.AssemblyFlowAux
public import CoulombCutoff.Long.S4Pair.MeasAuxLipAe
public import CoulombCutoff.Long.S3Shift.Inverse
public import CoulombCutoff.Long.S4Pair.ADiffTl

/-!
# rev3 §4.7: decomposition of `P_locally_lipschitz` (node B.4.15)

Auxiliary to `P_locally_lipschitz` (`ADiff.lean`; rev3 L1509-1517); no numbered statement is
realised here.  `ADiffStatement` is the conjunction of four claims, with common constants
`c₁⁰, θ` and `N₀`; they are proved separately, each with its own constants, and combined by taking
`min` of the thresholds `c₁⁰, θ` and `max` of the `N₀` (the hypotheses `c₁ ≤ c₁⁰`,
`cc ≤ θ c₁` are monotone):
* `ADiffTlStatement` (`adiff_tl_lipschitz`, proved via `tl_locLip_of_contraction` of `ADiffTl`):
  `tl` is locally Lipschitz in `(t, Z)` ("the implicit change is locally Lipschitz by
  contraction", B.3.7);
* `ADiffPStatement` (`adiff_P_lipschitz`, sorried, risk H): `P = P_0 - T_1` is locally Lipschitz
  in `(t, Z)` on `[0, T] × Config N` (the tools of `MeasAuxLip*`: `P^l`, the weights, `d`, `ψ`;
  composed with `tl`);
* `adiff_ae_differentiable` (proved): Rademacher from the local Lipschitz property, the boundary
  `{0, T} × Config N` being null;
* `ADiffBoundStatement` (`adiff_path_bound`, sorried, risk H): `|q| + R ≤ N^k` along paths,
  "polynomial bounds even outside the good sets" (translation of the time integrals, the variation
  equation and the uniform contraction).

Main declarations: `adiff_tl_lipschitz`, `adiff_P_lipschitz`, `adiff_ae_differentiable`,
`adiff_path_bound` (the combination into `ADiffStatement` is `P_locally_lipschitz`).
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology

/-- The environment of §4 built from the data (the one displayed in `ADiffStatement`). -/
noncomputable def adiffEnv (ω β κ : ℝ) (χ : ℝ → ℝ) (f : ℝ → Phase → ℝ) (W : Phase → ℝ)
    (fin : Phase → ℝ) (ϕ : Phase → ℝ) (Cg : ℝ) (φ : ℝ → ℝ → Phase → Phase) (N : ℕ)
    (Kε : Pos → Pos) : PairEnv :=
  ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩

/-- Local Lipschitz continuity of the change of variables `tl` (rev3 L1511-1512: "the implicit
change is locally Lipschitz by contraction"; B.4.15). -/
def ADiffTlStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ Cb : ℝ, 0 < Cb → ∃ c₁₀ θ : ℝ, 0 < c₁₀ ∧ 0 < θ ∧
  ∀ c₁ : ℝ, 0 < c₁ → c₁ ≤ c₁₀ → ∀ cc : ℝ, 0 < cc → cc ≤ θ * c₁ →
  ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ,
    ∀ Kε : Pos → Pos, PairSol ω T β c C₀ fin f φ N Kε → N₀ ≤ N →
    ∀ tl : ℝ → Config N → Config N,
      (adiffEnv ω β κ χ f W fin ϕ Cg φ N Kε).IsShiftMap Cb cc c₁ T N tl →
      LocallyLipschitzOn (Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set (Config N)))
          (fun q : ℝ × Config N => tl q.1 q.2)

/-- Local Lipschitz continuity of `P = P_0 - T_1` (rev3 L1509-1517; B.4.15). -/
def ADiffPStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ Cb : ℝ, 0 < Cb → ∃ c₁₀ θ : ℝ, 0 < c₁₀ ∧ 0 < θ ∧
  ∀ c₁ : ℝ, 0 < c₁ → c₁ ≤ c₁₀ → ∀ cc : ℝ, 0 < cc → cc ≤ θ * c₁ →
  ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ,
    ∀ Kε : Pos → Pos, PairSol ω T β c C₀ fin f φ N Kε → N₀ ≤ N →
    ∀ tl : ℝ → Config N → Config N,
      (adiffEnv ω β κ χ f W fin ϕ Cg φ N Kε).IsShiftMap Cb cc c₁ T N tl →
      LocallyLipschitzOn (Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set (Config N)))
          (fun q : ℝ × Config N => (adiffEnv ω β κ χ f W fin ϕ Cg φ N Kε).Pfull N tl q.1 q.2)

/-- Polynomial bound of `|q| + R` along the actual paths (rev3 L1514-1517; B.4.15). -/
def ADiffBoundStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ Cb : ℝ, 0 < Cb → ∃ c₁₀ θ : ℝ, 0 < c₁₀ ∧ 0 < θ ∧
  ∀ c₁ : ℝ, 0 < c₁ → c₁ ≤ c₁₀ → ∀ cc : ℝ, 0 < cc → cc ≤ θ * c₁ →
  ∃ k : ℝ, ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ,
    ∀ Kε : Pos → Pos, PairSol ω T β c C₀ fin f φ N Kε → N₀ ≤ N →
    ∀ tl : ℝ → Config N → Config N,
      (adiffEnv ω β κ χ f W fin ϕ Cg φ N Kε).IsShiftMap Cb cc c₁ T N tl →
      ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ → ∀ Z₀ : Config N,
        ∀ 𝒢 : Finset (Fin N), ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ q : ℝ,
          HasDerivAt (fun s =>
            (adiffEnv ω β κ χ f W fin ϕ Cg φ N Kε).Pfull N tl s (Φ s Z₀)) q t →
          DifferentiableAt ℝ (fun s => tl s (Φ s Z₀)) t →
            |q| + (adiffEnv ω β κ χ f W fin ϕ Cg φ N Kε).Rlong Cb N t (tl t (Φ t Z₀))
                (fun i => (adiffEnv ω β κ χ f W fin ϕ Cg φ N Kε).eVelPath
                  (fun s => tl s (Φ s Z₀)) t i) 𝒢 ≤ (N : ℝ) ^ k

/-- **`tl` is locally Lipschitz** (B.4.15, claim (0)).  Informal proof: the map
`Z̃ ↦ Z̃ - (0, χ(m max_j B_j^+(Z)/(cε)) d(Z̃))` is a contraction in the velocities on the ball
`‖ṽ - v‖ ≤ c₁ ε/m` (`B_i, J_i` domination of `∇_v d`; `velocityChange_exists`, B.3.7), uniformly in
`(t, Z)` and Lipschitz in `(t, Z)` (the cutoff `χ(m B^+(Z)/(cε))` and `d` are locally Lipschitz in
`(t, Z, Z̃)` by `MeasAuxLip*`); the fixed point of a contraction depending Lipschitz-continuously on
a parameter is Lipschitz in the parameter. -/
theorem adiff_tl_lipschitz : ADiffTlStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hD.ω_mem, hD.T_pos, hD.β_mem, hD.c_pos, hD.κ_mem, hD.datum, hD.mollifier, hD.moll_const⟩
  obtain ⟨K₂, hK₂, N₀, H⟩ := dPair_ball_lipschitz ω T β c κ W n fin ϕ Cg hLD χ hD.profile C₀ Cb hCb
  refine ⟨1 / 64, 1 / (8 * (K₂ + 1)), by norm_num, by positivity, ?_⟩
  intro c₁ hc₁ hc₁le cc hcc hccle
  refine ⟨max N₀ 2, ?_⟩
  intro f φ N Kε hS hN tl htl
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hε : 0 < cutoffScale β N := Real.rpow_pos_of_pos hNp _
  have hm : 0 < mLong β κ N := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hNp _) _
  have hC₀ := hS.kernel.nonneg_C₀ hε
  have hK0 : Kε 0 = 0 := by
    have := hS.kernel.odd 0
    rw [neg_zero] at this
    have h2 : (2 : ℝ) • Kε 0 = 0 := by rw [two_smul]; nth_rewrite 1 [this]; exact neg_add_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have hθ : cc * (K₂ + 1) ≤ 1 / 8 := by
    have h1 : cc ≤ 1 / (8 * (K₂ + 1)) := hccle.trans (by
      have : c₁ ≤ 1 := hc₁le.trans (by norm_num)
      nlinarith [show (0 : ℝ) < 1 / (8 * (K₂ + 1)) by positivity])
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hsol : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  exact tl_locLip_of_contraction (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) hS.sol
    hS.char hD.profile (Lk := C₀ * (cutoffScale β N ^ 3)⁻¹) (by positivity)
    (fun x y => hS.kernel.lipschitz x y) hK0 (by omega) hm hε hcc hCb.le hK₂ hθ
    (hc₁le.trans (by norm_num))
    (fun t ht z z' v₁ v₁' v₂ v₂' h1 h2 h3 h4 =>
      H f φ hsol N hN0 Kε hS.kernel t ht z z' v₁ v₁' v₂ v₂' h1 h2 h3 h4)
    tl htl

/-- **`P` is locally Lipschitz** (B.4.15, claim (1)).  Risk H.  Informal proof: `P = P_0 - T_1 =
∑_{i<j}(w_i w_j P^τ_{ij} + (1 - w_i w_j) P^m_{ij}) - ∑_i (ℓ(z_i) - ℓ(z̃_i) + ψ(z̃_i)·(ṽ_i - v_i))`
with `Z̃ = tl(t, Z)`; `P^l_{ij}`, the weights `w_i` (`MeasAuxLipWeight`), `ℓ = log g_t` and `ψ` are
locally Lipschitz in `(t, z, z')` (`MeasAuxLipPrim`, `MeasAuxLipU`, `RefDensityScore`), `tl` is
(claim (0)), and sums and products of locally Lipschitz functions are locally Lipschitz
(`MeasAuxLipTools`). -/
theorem adiff_P_lipschitz : ADiffPStatement := by
  sorry

/-- **Polynomial bound along paths** (B.4.15, claim (3)).  Risk H.  Informal proof: along the path
`Z̃(s) = tl(s, Φ_s Z₀)`, `|q| ≤ |𝔇_N P|` is bounded by the Lipschitz constants of `P` (polynomial
in `N`: `|∇P^l| ≲ N^a` by the translation of the time integral and the variation equation),
`R = ∑ (|B^m| + |h^m| B_i + |g^m| |e_i|)` has `|B^m|, |h^m|, |g^m|` polynomially bounded
(`primPB_poly_le`-type bounds for `K^τ`, uniform contraction), `B_i ≤ N^a` and `|e_i|` is bounded by
`∑ |C_{ik}| + |R^*_i|` (`eq:res`) with `‖R^*‖ ≲ N^a` by the uniform contraction (`∇d` bounded by
`J_i`, `J_i ≤ N^a`). -/
theorem adiff_path_bound : ADiffBoundStatement := by
  sorry

/-- **Rademacher on an open set** for a locally Lipschitz function (copy of
`measAuxAe_ae_differentiableAt_of_locallyLipschitzOn`, which lives downstream of this module). -/
theorem adiff_rademacher_open {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (μ : Measure E)
    [μ.IsAddHaarMeasure] {U : Set E} (hU : IsOpen U) {f : E → F} (hf : LocallyLipschitzOn U f) :
    ∀ᵐ x ∂μ, x ∈ U → DifferentiableAt ℝ f x := by
  have hV : ∀ x : U, ∃ V : Set E, IsOpen V ∧ (x : E) ∈ V ∧ ∃ K, LipschitzOnWith K f V := by
    intro x
    obtain ⟨K, t, ht, hK⟩ := hf x.2
    rw [nhdsWithin_eq_nhds.2 (hU.mem_nhds x.2)] at ht
    obtain ⟨V, hVt, hVo, hxV⟩ := mem_nhds_iff.1 ht
    exact ⟨V, hVo, hxV, K, hK.mono hVt⟩
  choose V hVo hxV K hK using hV
  obtain ⟨S, hSc, hSU⟩ := TopologicalSpace.isOpen_iUnion_countable V hVo
  have hcov : U ⊆ ⋃ x ∈ S, V x := by
    intro y hy
    rw [hSU]
    exact mem_iUnion.2 ⟨⟨y, hy⟩, hxV _⟩
  have h1 : ∀ x ∈ S, ∀ᵐ y ∂μ, y ∈ V x → DifferentiableAt ℝ f y := fun x _ => by
    filter_upwards [(hK x).ae_differentiableWithinAt_of_mem (μ := μ)] with y hy hyV
    exact (hy hyV).differentiableAt ((hVo x).mem_nhds hyV)
  have h2 := (ae_ball_iff hSc).2 h1
  filter_upwards [h2] with y hy hyU
  obtain ⟨x, hxS, hyx⟩ := mem_iUnion₂.1 (hcov hyU)
  exact hy x hxS hyx

/-- **Rademacher** (B.4.15, claim (2)): a function locally Lipschitz on `[0, T] × Config N` is
differentiable a.e. on it (cover the open part by Lipschitz patches; `{0, T} × Config N` is null). -/
theorem adiff_ae_differentiable {N : ℕ} {T : ℝ} {F : ℝ × Config N → ℝ}
    (hF : LocallyLipschitzOn (Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set (Config N))) F) :
    ∀ᵐ p ∂(volume.restrict (Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set (Config N)))),
      DifferentiableAt ℝ F p := by
  have := timeConfig_isAddHaar N
  have := config_sigmaFinite N
  have hU : IsOpen (Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (Config N))) :=
    isOpen_Ioo.prod isOpen_univ
  have hF' : LocallyLipschitzOn (Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (Config N))) F :=
    hF.mono (Set.prod_mono Set.Ioo_subset_Icc_self subset_rfl)
  have h1 := adiff_rademacher_open
    (volume : Measure (ℝ × Config N)) hU hF'
  have hnull : (volume : Measure (ℝ × Config N))
      (({0, T} : Set ℝ) ×ˢ (Set.univ : Set (Config N))) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    have : (volume : Measure ℝ) ({0, T} : Set ℝ) = 0 :=
      (Set.toFinite _).measure_zero _
    rw [this, zero_mul]
  have h2 : ∀ᵐ p ∂(volume : Measure (ℝ × Config N)),
      p ∉ (({0, T} : Set ℝ) ×ˢ (Set.univ : Set (Config N))) := by
    exact (measure_eq_zero_iff_ae_notMem).1 hnull
  rw [ae_restrict_iff' (measurableSet_Icc.prod MeasurableSet.univ)]
  filter_upwards [h1, h2] with p hp1 hp2 hpI
  refine hp1 ⟨?_, trivial⟩
  have hp2' : p.1 ≠ 0 ∧ p.1 ≠ T := by
    refine ⟨fun h => hp2 ⟨by simp [h], trivial⟩, fun h => hp2 ⟨by simp [h], trivial⟩⟩
  exact ⟨lt_of_le_of_ne hpI.1.1 (Ne.symm hp2'.1), lt_of_le_of_ne hpI.1.2 hp2'.2⟩

end CoulombCutoff
