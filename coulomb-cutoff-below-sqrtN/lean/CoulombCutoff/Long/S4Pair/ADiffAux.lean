module

public import CoulombCutoff.Long.S4Pair.ShortAverage
public import Mathlib.Analysis.Calculus.Rademacher
public import CoulombCutoff.Short.S4Average.AssemblyFlowAux
public import CoulombCutoff.Long.S4Pair.MeasAuxLipAe
public import CoulombCutoff.Long.S3Shift.Inverse
public import CoulombCutoff.Long.S4Pair.ADiffTl
public import CoulombCutoff.Long.S4Pair.ADiffHelpers
public import CoulombCutoff.Long.S4Pair.TaylorAux
public import CoulombCutoff.Long.S4Pair.Cap
public import CoulombCutoff.Long.S4Pair.CapAux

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
* `ADiffPStatement` (`adiff_P_lipschitz`, risk H): `P = P_0 - T_1` is locally Lipschitz
  in `(t, Z)` on `[0, T] × Config N` (the tools of `MeasAuxLip*`: `P^l`, the weights, `d`, `ψ`;
  composed with `tl`);
* `adiff_ae_differentiable` (proved): Rademacher from the local Lipschitz property, the boundary
  `{0, T} × Config N` being null;
* `ADiffBoundStatement` (`adiff_path_bound`): `|q| + R ≤ N^k` along paths,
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

/-- A uniform spatial derivative bound and a material derivative controlled by a continuous
gradient imply local Lipschitz continuity on the closed time window. -/
private theorem adiff_score_locLip_of_material {T B : ℝ} {ψ : ℝ × Phase → Pos} {ℓ : ℝ × Phase → ℝ}
    {F : ℝ × Phase → Phase}
    (hℓ : ContDiff ℝ 1 ℓ) (hFc : Continuous F)
    (hmat : ∀ q : ℝ × Phase, DifferentiableAt ℝ ψ q → ∀ w : Pos,
      inner ℝ (fderiv ℝ ψ q (1, F q)) w = -fderiv ℝ ℓ q (0, (w, 0)))
    (hψ : ∀ t ∈ Ioo (-1 : ℝ) (T + 1), ∀ z : Phase,
      DifferentiableAt ℝ ψ (t, z))
    (hB : ∀ t ∈ Icc (-1 : ℝ) (T + 1), ∀ z : Phase,
      ‖fderiv ℝ (fun z => ψ (t,z)) z‖ ≤ B) :
    LocallyLipschitzOn (Icc (0 : ℝ) T ×ˢ (univ : Set Phase))
      ψ := by
  intro p hp
  let U := Metric.closedBall p (1 / 2)
  have hpU : p ∈ U := Metric.mem_closedBall_self (by norm_num)
  have htimes : ∀ q ∈ U, q.1 ∈ Ioo (-1 : ℝ) (T + 1) := by
    intro q hq
    have hq' := Metric.mem_closedBall.1 hq
    have hdist : |q.1 - p.1| ≤ (1 / 2 : ℝ) := by
      rw [← Real.dist_eq]
      exact (show dist q.1 p.1 ≤ dist q p by rw [Prod.dist_eq]; exact le_max_left _ _).trans hq'
    exact ⟨by linarith [(abs_le.1 hdist).1, hp.1.1],
      by linarith [(abs_le.1 hdist).2, hp.1.2]⟩
  have hcU : IsCompact U := isCompact_closedBall _ _
  obtain ⟨A, hA⟩ := hcU.exists_bound_of_continuousOn
    (hℓ.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨M, hM⟩ := hcU.exists_bound_of_continuousOn hFc.continuousOn
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA p hpU)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM p hpU)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB p.1 (Ioo_subset_Icc_self (htimes p hpU)) p.2)
  let K : NNReal := ⟨A + B * (1 + M), by positivity⟩
  have hL : LipschitzOnWith K ψ U := by
    refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun q hq => hψ q.1 (htimes q hq) q.2) ?_ (convex_closedBall p (1 / 2))
    intro q hq
    have hd : DifferentiableAt ℝ ψ q := hψ q.1 (htimes q hq) q.2
    let D := fderiv ℝ ψ q
    let W := D (1, F q)
    have hW : ‖W‖ ≤ A := by
      have hh := hmat q hd W
      change inner ℝ W W = -fderiv ℝ ℓ q (0, (W, 0)) at hh
      have hb := (fderiv ℝ ℓ q).le_opNorm (0, (W, 0))
      simp only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg W),
        max_eq_left (norm_nonneg W)] at hb
      rw [real_inner_self_eq_norm_sq] at hh
      by_contra! h
      have h1 : ‖W‖ ^ 2 ≤ A * ‖W‖ := by
        calc ‖W‖ ^ 2 ≤ ‖fderiv ℝ ℓ q (0, (W, 0))‖ := by
               rw [Real.norm_eq_abs, ← abs_neg, ← hh, abs_of_nonneg (by positivity)]
          _ ≤ ‖fderiv ℝ ℓ q‖ * ‖W‖ := hb
          _ ≤ A * ‖W‖ := mul_le_mul_of_nonneg_right (hA q hq) (norm_nonneg _)
      nlinarith [mul_pos (sub_pos.2 h) (show 0 < ‖W‖ from hA0.trans_lt h)]
    have hs (u : Phase) : D (0, u) = fderiv ℝ (fun z => ψ (q.1,z)) q.2 u := by
      have he : HasFDerivAt (fun z : Phase => (q.1, z))
          ((0 : Phase →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Phase)) q.2 :=
        (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
      exact (congrArg (fun L : Phase →L[ℝ] Pos => L u) (hd.hasFDerivAt.comp q.2 he).fderiv).symm
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    change ‖D‖ ≤ A + B * (1 + M)
    refine ContinuousLinearMap.opNorm_le_bound D K.2 fun u => ?_
    have hu : u = u.1 • ((1 : ℝ), F q) + (0, u.2 - u.1 • F q) := by
      refine Prod.ext (by simp) ?_
      change u.2 = u.1 • F q + (u.2 - u.1 • F q)
      abel
    have hdu : D u = u.1 • W + D (0, u.2 - u.1 • F q) := by
      nth_rewrite 1 [hu]
      simp only [map_add, map_smul, W]
    have hspace := hB q.1 (Ioo_subset_Icc_self (htimes q hq)) q.2
    calc ‖D u‖ ≤ |u.1| * ‖W‖ + B * ‖u.2 - u.1 • F q‖ := by
           rw [hdu, hs]
           refine (norm_add_le _ _).trans ?_
           rw [norm_smul, Real.norm_eq_abs]
           exact add_le_add le_rfl (((fderiv ℝ (fun z => ψ (q.1,z)) q.2).le_opNorm _).trans
             (mul_le_mul_of_nonneg_right hspace (norm_nonneg _)))
      _ ≤ ‖u‖ * A + B * (‖u‖ + ‖u‖ * M) := by
          have h1 : |u.1| ≤ ‖u‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le u
          have h2 := norm_snd_le u
          have h3 := hM q hq
          have h4 := norm_sub_le u.2 (u.1 • F q)
          rw [norm_smul, Real.norm_eq_abs] at h4
          exact add_le_add (mul_le_mul h1 hW (norm_nonneg _) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left
              (h4.trans (add_le_add h2 (mul_le_mul h1 h3 (norm_nonneg _) (norm_nonneg _)))) hB0)
      _ = (A + B * (1 + M)) * ‖u‖ := by ring
  exact ⟨K, U, mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds _ (by norm_num)), hL⟩

/-- The score is locally Lipschitz on the closed time window by its bounded spatial derivative
and the identity `D₀ ψ = -∇ₓ log g`. -/
private theorem adiff_score_locLip (e : PairEnv) {T B : ℝ}
    (hsol : IsClassicalVPSolution e.ω e.f)
    (hchar : IsVlasovCharacteristic e.ω e.f e.φ)
    (hg : ContDiff ℝ 1 (fun p : ℝ × Phase => e.g p.1 p.2))
    (hpos : ∀ t z, 0 < e.g t z)
    (htr : ∀ s t z, e.g s (e.φ s t z) = e.g t z)
    (hψ : ∀ t ∈ Ioo (-1 : ℝ) (T + 1), ∀ z : Phase,
      DifferentiableAt ℝ (fun p : ℝ × Phase => score e.g p.1 p.2) (t, z))
    (hB : ∀ t ∈ Icc (-1 : ℝ) (T + 1), ∀ z : Phase,
      ‖fderiv ℝ (score e.g t) z‖ ≤ B) :
    LocallyLipschitzOn (Icc (0 : ℝ) T ×ˢ (univ : Set Phase))
      (fun p : ℝ × Phase => score e.g p.1 p.2) := by
  have hc1 : Continuous (fun p : ℝ × Phase => p.2.2) := continuous_snd.snd
  have hp : Continuous (fun p : ℝ × Phase => (p.1, p.2.1)) :=
    continuous_fst.prodMk continuous_snd.fst
  have hc2 : Continuous (fun p : ℝ × Phase => selfField e.ω e.f p.1 p.2.1) :=
    Continuous.comp
      (g := fun p : ℝ × Pos => selfField e.ω e.f p.1 p.2)
      (f := fun p : ℝ × Phase => (p.1, p.2.1)) hsol.field_continuous hp
  refine adiff_score_locLip_of_material (B := B)
    (ψ := fun p => score e.g p.1 p.2)
    (ℓ := fun p => Real.log (e.g p.1 p.2))
    (F := fun p => (p.2.2, selfField e.ω e.f p.1 p.2.1))
    (hg.log (fun p => (hpos p.1 p.2).ne'))
    (hc1.prodMk hc2)
    (fun q hq w => taylor_dzero_score e hsol hchar hg hpos htr q.1 q.2 hq w) hψ hB

private theorem adiff_locLip_mul {X : Type*} [PseudoEMetricSpace X] {S : Set X} {f g : X → ℝ}
    (hf : LocallyLipschitzOn S f) (hg : LocallyLipschitzOn S g) :
    LocallyLipschitzOn S (fun x => f x * g x) :=
  measAuxAe_locallyLipschitzOn_comp
    (g := fun p : ℝ × ℝ => p.1 * p.2) (f := fun x => (f x, g x))
    (show ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1 * p.2) from
      contDiff_fst.mul contDiff_snd).locallyLipschitz.locallyLipschitzOn
    (measAuxAe_locallyLipschitzOn_prodMk hf hg) (fun _ _ => mem_univ _)

private theorem adiff_locLip_inner {X : Type*} [PseudoEMetricSpace X] {S : Set X} {f g : X → Pos}
    (hf : LocallyLipschitzOn S f) (hg : LocallyLipschitzOn S g) :
    LocallyLipschitzOn S (fun x => inner ℝ (f x) (g x)) :=
  measAuxAe_locallyLipschitzOn_comp
    (g := fun p : Pos × Pos => inner ℝ p.1 p.2) (f := fun x => (f x, g x))
    (show ContDiff ℝ 1 (fun p : Pos × Pos => inner ℝ p.1 p.2) from
      contDiff_inner).locallyLipschitz.locallyLipschitzOn
    (measAuxAe_locallyLipschitzOn_prodMk hf hg) (fun _ _ => mem_univ _)

set_option maxHeartbeats 1000000 in
/-- **`P` is locally Lipschitz** (B.4.15, claim (1)).  Risk H.  Informal proof: `P = P_0 - T_1 =
∑_{i<j}(w_i w_j P^τ_{ij} + (1 - w_i w_j) P^m_{ij}) - ∑_i (ℓ(z_i) - ℓ(z̃_i) + ψ(z̃_i)·(ṽ_i - v_i))`
with `Z̃ = tl(t, Z)`; `P^l_{ij}`, the weights `w_i` (`MeasAuxLipWeight`), `ℓ = log g_t` and `ψ` are
locally Lipschitz in `(t, z, z')` (`MeasAuxLipPrim`, `MeasAuxLipU`, `RefDensityScore`), `tl` is
(claim (0)), and sums and products of locally Lipschitz functions are locally Lipschitz
(`MeasAuxLipTools`). -/
theorem adiff_P_lipschitz : ADiffPStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb
  obtain ⟨c₁₀, θ, hc₁₀, hθ, H⟩ := adiff_tl_lipschitz ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb
  refine ⟨c₁₀, θ, hc₁₀, hθ, ?_⟩
  intro c₁ hc₁ hc₁le cc hcc hccle
  obtain ⟨N₀, HN⟩ := H c₁ hc₁ hc₁le cc hcc hccle
  refine ⟨N₀, ?_⟩
  intro f φ N Kε hS hN tl htl
  have htlL := HN f φ N Kε hS hN tl htl
  let e := adiffEnv ω β κ χ f W fin ϕ Cg φ N Kε
  let S := Icc (0 : ℝ) T ×ˢ (univ : Set (Config N))
  let S₁ := Icc (0 : ℝ) T ×ˢ (univ : Set Phase)
  let S₂ := Icc (0 : ℝ) T ×ˢ (univ : Set (Phase × Phase))
  have hω : ω = 1 ∨ ω = -1 := by simpa using hD.ω_mem
  have hN0 : (0 : ℝ) < N := by have := hS.two_le; positivity
  have hN1 : 1 ≤ N := by have := hS.two_le; omega
  have hN1' : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by have := hS.two_le; omega)
  have hL : 1 < lScale N := Real.one_lt_rpow hN1' (by norm_num)
  have hτ : 0 < tauLong β κ N := Real.rpow_pos_of_pos (fixedCore_lScale_pos hN1) _
  have hτ1 : tauLong β κ N < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hL (by linarith [gammaExp_pos hD.β_mem.1 hD.κ_mem.1])
  have hm : 0 < mLong β κ N := Real.rpow_pos_of_pos (fixedCore_lScale_pos hN1) _
  have hm1 := (measAux_mLong_mem hD.β_mem.1 hD.κ_mem.1 hS.two_le).2
  have hr : 0 < r0Long β κ N := Real.rpow_pos_of_pos (mul_pos hN0 hτ) _
  have hε : 0 < cutoffScale β N := by unfold cutoffScale; positivity
  have hprim (l : ℝ) (hl : 0 < l) (hl1 : l < 1) :
      LocallyLipschitzOn S₂ (fun q : ℝ × Phase × Phase => e.primP N l q.1 q.2.1 q.2.2) :=
    e.primP_locLip_Icc_of_lt_one hD hS rfl hl hl1
  have hweight (i : Fin N) : LocallyLipschitzOn S
      (fun q : ℝ × Config N => e.weight N q.1 q.2 i) :=
    (locLip_of_cboxLip fun T₀ ρ hT₀ hρ =>
      e.weight_lip hS.sol hS.char hD.profile N hτ hr.ne' hm hε.ne' i hT₀ hρ).locallyLipschitzOn
  have hprojT : LocallyLipschitzOn S (Prod.fst : ℝ × Config N → ℝ) :=
    LipschitzWith.prod_fst.locallyLipschitz.locallyLipschitzOn
  have hev (i : Fin N) : LipschitzWith 1 (fun q : ℝ × Config N => q.2 i) :=
    LipschitzWith.of_edist_le fun p q =>
      (edist_le_pi_edist _ _ i).trans (by rw [Prod.edist_eq]; exact le_max_right _ _)
  have hprojP (i j : Fin N) :
      LocallyLipschitzOn S (fun q : ℝ × Config N => (q.1, q.2 i, q.2 j)) :=
    measAuxAe_locallyLipschitzOn_prodMk hprojT
      (measAuxAe_locallyLipschitzOn_prodMk (hev i).locallyLipschitz.locallyLipschitzOn
        (hev j).locallyLipschitz.locallyLipschitzOn)
  have hprim' (l : ℝ) (hl : 0 < l) (hl1 : l < 1) (i j : Fin N) :
      LocallyLipschitzOn S (fun q : ℝ × Config N => e.primP N l q.1 (q.2 i) (q.2 j)) :=
    measAuxAe_locallyLipschitzOn_comp
      (g := fun q : ℝ × Phase × Phase => e.primP N l q.1 q.2.1 q.2.2)
      (f := fun q : ℝ × Config N => (q.1, q.2 i, q.2 j))
      (hprim l hl hl1) (hprojP i j) (fun _ hq => ⟨hq.1, mem_univ _⟩)
  have hconst : LocallyLipschitzOn S (fun _ => (1 : ℝ)) :=
    (LocallyLipschitz.const _).locallyLipschitzOn
  have hP0 : LocallyLipschitzOn S (fun q : ℝ × Config N => e.P0 N q.1 q.2) := by
    unfold PairEnv.P0
    refine measAuxAe_locallyLipschitzOn_sum _ fun i _ =>
      measAuxAe_locallyLipschitzOn_sum _ fun j _ => ?_
    have hw := adiff_locLip_mul (hweight i) (hweight j)
    exact (adiff_locLip_mul hw (hprim' _ hτ hτ1 i j)).add
      (adiff_locLip_mul (hconst.sub hw) (hprim' _ hm hm1 i j))
  have hshift : LocallyLipschitzOn S (fun q : ℝ × Config N => (q.1, tl q.1 q.2)) :=
    measAuxAe_locallyLipschitzOn_prodMk hprojT htlL
  have hmaps : MapsTo (fun q : ℝ × Config N => (q.1, tl q.1 q.2)) S S :=
    fun _ hq => ⟨hq.1, mem_univ _⟩
  have hP0shift := measAuxAe_locallyLipschitzOn_comp hP0 hshift hmaps
  obtain ⟨_, Cσ, _, hRD⟩ := referenceDensity_bounds hD.ω_mem hD.T_pos hD.datum hD.mollifier hD.moll_const
  obtain ⟨hg, hψ, hbt⟩ := hRD f hS.sol hS.init φ hS.char N hS.two_le
  have htr : ∀ s t z, e.g s (φ s t z) = e.g t z := fun s t z => by
    show initialReference ϕ Cg W fin N (φ 0 s (φ s t z)) = initialReference ϕ Cg W fin N (φ 0 t z)
    rw [IsVlasovCharacteristic.comp hω hS.sol hS.char 0 s t z]
  have hpos : ∀ t z, 0 < e.g t z := fun t z => by
    rw [← htr 0 t z]
    exact (hbt 0 ⟨by norm_num, by linarith [hD.T_pos]⟩).2.1 _
  have hlog : ContDiff ℝ 1 (fun p : ℝ × Phase => Real.log (e.g p.1 p.2)) :=
    hg.log (fun p => (hpos p.1 p.2).ne')
  have hscore : LocallyLipschitzOn S₁ (fun p : ℝ × Phase => score e.g p.1 p.2) :=
    adiff_score_locLip e hS.sol hS.char hg hpos htr hψ (B := Cσ 1 * (N : ℝ) ^ (1 : ℝ))
      (fun t ht z => (le_add_of_nonneg_left (norm_nonneg _)).trans
        ((hbt t ht).2.2.2.2.2.2.2.1 1 one_pos z))
  have hproto (i : Fin N) : LocallyLipschitzOn S (fun q : ℝ × Config N => (q.1, q.2 i)) :=
    measAuxAe_locallyLipschitzOn_prodMk hprojT (hev i).locallyLipschitz.locallyLipschitzOn
  have hprot' (i : Fin N) : LocallyLipschitzOn S (fun q : ℝ × Config N => (q.1, tl q.1 q.2 i)) :=
    measAuxAe_locallyLipschitzOn_comp
      (g := fun q : ℝ × Config N => (q.1, q.2 i))
      (f := fun q : ℝ × Config N => (q.1, tl q.1 q.2)) (hproto i) hshift hmaps
  have hprotM' (i : Fin N) : MapsTo (fun q : ℝ × Config N => (q.1, tl q.1 q.2 i)) S S₁ :=
    fun _ hq => ⟨hq.1, mem_univ _⟩
  have hvel (i : Fin N) : LocallyLipschitzOn S (fun q : ℝ × Config N => (q.2 i).2) :=
    (LipschitzWith.prod_snd.comp (hev i)).locallyLipschitz.locallyLipschitzOn
  have hT1 : LocallyLipschitzOn S (fun q : ℝ × Config N => e.T1of q.1 q.2 (tl q.1 q.2)) := by
    unfold PairEnv.T1of
    refine measAuxAe_locallyLipschitzOn_sum _ fun i _ => ?_
    have hlogold := measAuxAe_locallyLipschitzOn_comp hlog.locallyLipschitz.locallyLipschitzOn
      (hproto i) (fun _ _ => mem_univ _)
    have hlognew := measAuxAe_locallyLipschitzOn_comp hlog.locallyLipschitz.locallyLipschitzOn
      (hprot' i) (fun _ _ => mem_univ _)
    have hscnew := measAuxAe_locallyLipschitzOn_comp hscore (hprot' i) (hprotM' i)
    have hvnew := measAuxAe_locallyLipschitzOn_comp (hvel i) hshift hmaps
    exact (hlogold.sub hlognew).add (adiff_locLip_inner hscnew (hvnew.sub (hvel i)))
  exact hP0shift.sub hT1

/-- Combine the co-moving increment estimates and the independently bounded omitted
pair remainder. The bound is uniform in the starting configuration once the input
constants are, and never requires a bound on the derivative of an individual summand. -/
theorem adiff_q_Rlong_of_increments (e : PairEnv) {N : ℕ} (X Y : ℝ → Config N)
    (Cb t : ℝ) (G : Finset (Fin N)) {q W P L T₁ P' H V B E : ℝ}
    (hW : 0 ≤ W) (hP : 0 ≤ P) (hL : 0 ≤ L) (hT₁ : 0 ≤ T₁)
    (hP' : 0 ≤ P') (hH : 0 ≤ H) (hV : 0 ≤ V) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hq : HasDerivAt (fun s => e.P0 N s (Y s) - e.T1of s (X s) (Y s)) q t)
    (hw : ∀ᶠ s in 𝓝 t, ∀ i, e.weight N s (Y s) i ∈ Icc (0 : ℝ) 1)
    (hdw : ∀ᶠ s in 𝓝 t, ∀ i, ‖e.weight N s (Y s) i - e.weight N t (Y t) i‖ ≤ W * ‖s-t‖)
    (hp : ∀ l ∈ ({tauLong e.β e.κ N, mLong e.β e.κ N} : Set ℝ), ∀ i j,
      ‖e.primP N l t (Y t i) (Y t j)‖ ≤ P)
    (hdp : ∀ᶠ s in 𝓝 t, ∀ l ∈ ({tauLong e.β e.κ N, mLong e.β e.κ N} : Set ℝ), ∀ i j,
      ‖e.primP N l s (Y s i) (Y s j) - e.primP N l t (Y t i) (Y t j)‖ ≤ L * ‖s-t‖)
    (hdt : ∀ᶠ s in 𝓝 t, ‖e.T1of s (X s) (Y s) - e.T1of t (X t) (Y t)‖ ≤ T₁ * ‖s-t‖)
    (hp' : ∀ i j, |e.primB N (mLong e.β e.κ N) t (Y t i) (Y t j)| ≤ P')
    (hh : ∀ i j, ‖e.hP N (mLong e.β e.κ N) t (Y t i) (Y t j)‖ ≤ H)
    (hv : ∀ i j, ‖e.gP N (mLong e.β e.κ N) t (Y t i) (Y t j)‖ ≤ V)
    (hb : ∀ i, e.Bi Cb N t (Y t) i ≤ B) (he : ∀ i, ‖e.eVelPath Y t i‖ ≤ E) :
    |q| + e.Rlong Cb N t (Y t) (e.eVelPath Y t) G ≤
      (N : ℝ)^2 * (2*L + 4*W*P) + T₁ + (N : ℝ)^2 * (P' + H*B + V*E) := by
  exact add_le_add
    (adiff_q_of_increments (by positivity) hT₁ hq
      (adiff_P0_increment e Y hW hP hL hw hdw hp hdp) hdt)
    (adiff_Rlong_bound e Cb N t (Y t) (e.eVelPath Y t) G hP' hH hV hB hE hp' hh hv hb he)

/-- A non-asymptotic coefficient can be absorbed in one more power of N for large N;
this envelope therefore needs no separate leading constant. -/
private def ADiffPoly (a : ℕ → ℝ) : Prop :=
  ∃ k : ℕ, ∀ᶠ N in atTop, |a N| ≤ (N : ℝ)^k

private theorem adiff_poly_const (a : ℝ) : ADiffPoly (fun _ => a) := by
  obtain ⟨k, hk⟩ := exists_nat_ge |a|
  refine ⟨1, eventually_atTop.2 ⟨k, fun n hn => ?_⟩⟩
  simpa only [pow_one] using hk.trans (by exact_mod_cast hn)

private theorem adiff_poly_add {a b : ℕ → ℝ} (ha : ADiffPoly a) (hb : ADiffPoly b) :
    ADiffPoly (fun n => a n+b n) := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨q,hq⟩ := hb
  refine ⟨max p q + 1, ?_⟩
  filter_upwards [hp, hq, eventually_ge_atTop (2 : ℕ)] with n han hbn hn
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : (1 : ℝ) ≤ n := by linarith
  calc
    _ ≤ (n : ℝ)^p + (n : ℝ)^q := (abs_add_le _ _).trans (add_le_add han hbn)
    _ ≤ (n : ℝ)^max p q + (n : ℝ)^max p q :=
      add_le_add (pow_le_pow_right₀ hn₁ (le_max_left _ _)) (pow_le_pow_right₀ hn₁ (le_max_right _ _))
    _ = 2 * (n : ℝ)^max p q := by ring
    _ ≤ _ := by
      rw [pow_succ, mul_comm ((n : ℝ)^max p q)]
      exact mul_le_mul_of_nonneg_right hn₂ (by positivity)

private theorem adiff_poly_mul {a b : ℕ → ℝ} (ha : ADiffPoly a) (hb : ADiffPoly b) :
    ADiffPoly (fun n => a n*b n) := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨q,hq⟩ := hb
  refine ⟨p+q, ?_⟩
  filter_upwards [hp,hq] with n han hbn
  rw [abs_mul, pow_add]
  exact mul_le_mul han hbn (abs_nonneg _) (by positivity)

private theorem adiff_poly_rpow (p : ℝ) : ADiffPoly (fun n => (n : ℝ)^p) := by
  obtain ⟨k,hk⟩ := exists_nat_ge p
  refine ⟨k, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hk

private theorem adiff_poly_eventuallyEq {a b : ℕ → ℝ} (ha : ADiffPoly a) (hab : a =ᶠ[atTop] b) :
    ADiffPoly b := by
  obtain ⟨k,hk⟩ := ha
  exact ⟨k, hab.mp (hk.mono fun _ h h' => h' ▸ h)⟩

private theorem adiff_poly_log : ADiffPoly (fun n => Real.log (n : ℝ)) := by
  refine ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [abs_of_nonneg (Real.log_nonneg hn₁), pow_one]
  exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)

/-- Uniform kernel bounds with explicit dependence on the cutoff radii. -/
theorem adiff_kernel_bounds {ω ε C₀ m M : ℝ} {K : Pos → Pos} {χ : ℝ → ℝ}
    (hω : ω ∈ ({1,-1} : Set ℝ)) (hε : 0 < ε) (hm : 0 < m)
    (hK : IsCutoffKernel ω ε C₀ K) (hχ : IsCutoffProfile χ) (hM : 0 ≤ M)
    (hMl : ∀ a b, |χ a-χ b| ≤ M* |a-b|) :
    let B := (|C₀|+1) * (ε^2)⁻¹
    let L := M / m * B + C₀ * (ε^3)⁻¹
    (∀ x, ‖K x‖ ≤ B) ∧ (∀ x, ‖kernelCut χ K m x‖ ≤ B) ∧
    ∀ x y, ‖kernelCut χ K m x - kernelCut χ K m y‖ ≤ L*‖x-y‖ := by
  let B := (|C₀|+1) * (ε^2)⁻¹
  have hb (x : Pos) : ‖K x‖ ≤ B := by
    have hh := cap_cutoffKernel_norm_le hω hε hK x
    refine hh.trans ?_
    dsimp [B]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hε.le (le_max_right _ _) 2)).trans_eq (by ring)
  have hc (x : Pos) : |χ (‖x‖/m)| ≤ 1 := by
    obtain ⟨h0,h1⟩ := hχ.mem_Icc_fixedCore (‖x‖/m)
    rwa [abs_of_nonneg h0]
  refine ⟨hb, ?_, ?_⟩
  · intro x
    unfold kernelCut
    rw [norm_smul, Real.norm_eq_abs]
    simpa only [one_mul] using mul_le_mul (hc x) (hb x) (norm_nonneg _) zero_le_one
  · exact smul_lip_bound hc (radial_profile_lip hM hm hMl) hb hK.lipschitz

/-- A common set of primitive estimates used for both averaging lengths, with
constants that can be bounded once for all configurations and times. -/
private theorem adiff_primitive_env {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε)
    {l B L F : ℝ} (hl : 0 < l) (hl1 : l < 1) (hB : 0 ≤ B) (hL : 0 ≤ L) (hF : 0 ≤ F)
    (hU_bdd : let e := adiffEnv ω β κ χ f W fin ϕ Cg φ N Kε
      ∀ σ ∈ Icc 0 (T+1), (∀ a b, ‖e.ctx.Ukernel (e.Ktau N) σ a b‖ ≤ B) ∧
      ∀ a a' b b', ‖e.ctx.Ukernel (e.Ktau N) σ a b - e.ctx.Ukernel (e.Ktau N) σ a' b'‖ ≤
        L*(‖a-a'‖+‖b-b'‖))
    (hflow : ∀ s ∈ Icc (-1 : ℝ) (T+1), ∀ u ∈ Icc (-1 : ℝ) (T+1), ∀ a a',
      ‖φ s u a - φ s u a'‖ ≤ F*‖a-a'‖) :
    let e := adiffEnv ω β κ χ f W fin ϕ Cg φ N Kε
    ∀ u ∈ Icc 0 T,
      (∀ a b, ‖e.primP N l u a b‖ ≤ B) ∧
      (∀ a b, ‖e.primB N l u a b‖ ≤ B) ∧
      (∀ a b a' b', ‖e.primP N l u a b - e.primP N l u a' b'‖ ≤ (L*F)*(‖a-a'‖+‖b-b'‖)) ∧
      (∀ a b, ‖e.hP N l u a b‖ ≤ L*F ∧ ‖e.gP N l u a b‖ ≤ L*F) ∧
      (∀ a b, u ∈ Ioo 0 T → ∃ δ > 0, ContinuousOn
        (fun v => e.ctx.Ukernel (e.Ktau N) v (e.φ v u a) (e.φ v u b)) (Ioo (u-δ) (u+l+δ))) := by
  intro e u hu
  obtain ⟨U,hUc,hUr⟩ := e.measAux_Ukernel_rep hD hS rfl hl.le hl1
  have hc := IsVlasovCharacteristic.continuous_aux hS.sol hS.char
  have hex (a : Phase) : Continuous (fun v : ℝ => φ v u a) :=
    hc.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have hcv (a b : Phase) : Continuous fun v : ℝ => U v (φ v u a) (φ v u b) :=
    hUc.comp (continuous_id.prodMk ((hex a).prodMk (hex b)))
  have ht (s : ℝ) (hs : s ∈ Icc 0 l) : u+s ∈ Icc 0 (T+l) :=
    ⟨by linarith [hs.1,hu.1], by linarith [hs.2,hu.2]⟩
  have ht' (s : ℝ) (hs : s ∈ Icc 0 l) : u+s ∈ Icc 0 (T+1) :=
    ⟨(ht s hs).1, by linarith [(ht s hs).2]⟩
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from le_trans (by decide) hS.two_le)
  have hi : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN
  have hn : (0 : ℝ) < N := by linarith
  obtain ⟨hP,hB',hL',hG'⟩ := adiff_primitive_bounds e (N := N) (t := u) hl hB hL hF
    (fun a b => ((hcv a b).comp (continuous_const.add continuous_id)).continuousOn.congr fun s hs => by
      rw [uIcc_of_le hl.le] at hs
      exact hUr _ (ht s hs) _ _)
    (fun s hs => (hU_bdd _ (ht' s hs)).1)
    (fun s hs a b a' b' => (hU_bdd _ (ht' s hs)).2 a a' b b')
    (fun s hs => hflow _ ⟨by linarith [(ht' s hs).1],(ht' s hs).2⟩ _
      ⟨by linarith [hu.1],by linarith [hu.2]⟩)
  have hbl : B*l ≤ B := mul_le_of_le_one_right hB hl1.le
  have hll : (N : ℝ)⁻¹ * (L*F*l) ≤ L*F :=
    (mul_le_of_le_one_left (by positivity) hi).trans (mul_le_of_le_one_right (by positivity) hl1.le)
  refine ⟨fun a b => (hP a b).trans ((mul_le_of_le_one_left (by positivity) hi).trans hbl),
    ?_, fun a b a' b' => (hL' a b a' b').trans (mul_le_mul_of_nonneg_right hll (by positivity)),
    fun a b => ⟨((hG' a b).1).trans hll,((hG' a b).2).trans hll⟩, ?_⟩
  · intro a b
    refine (hB' a b).trans ?_
    calc
      _ = (N : ℝ)⁻¹ * B := by field_simp [hn.ne',hl.ne']
      _ ≤ B := mul_le_of_le_one_left hB hi
  · intro a b hu'
    let δ := min u (T-u)
    have hδ : 0 < δ := lt_min hu'.1 (sub_pos.2 hu'.2)
    refine ⟨δ, hδ, (hcv a b).continuousOn.congr ?_⟩
    intro v hv
    apply hUr
    exact ⟨by linarith [hv.1,show δ ≤ u from min_le_left _ _],
      by linarith [hv.2,show δ ≤ T-u from min_le_right _ _]⟩

private theorem adiff_poly_nat : ADiffPoly (fun n => (n : ℝ)) := by
  simpa only [Real.rpow_one] using adiff_poly_rpow 1

private theorem adiff_poly_abs {a : ℕ → ℝ} (ha : ADiffPoly a) : ADiffPoly (fun n => |a n|) := by
  obtain ⟨k,hk⟩ := ha
  exact ⟨k, hk.mono fun _ h => by simpa only [abs_abs] using h⟩

private theorem adiff_poly_pow {a : ℕ → ℝ} (ha : ADiffPoly a) (k : ℕ) :
    ADiffPoly (fun n => a n ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using adiff_poly_const 1
  | succ k hk => simpa only [pow_succ] using adiff_poly_mul hk ha

private theorem adiff_poly_eps (β : ℝ) : ADiffPoly (cutoffScale β) :=
  adiff_poly_rpow (-β)

private theorem adiff_poly_eps_inv (β : ℝ) : ADiffPoly (fun N => (cutoffScale β N)⁻¹) :=
  adiff_poly_eventuallyEq (adiff_poly_rpow β) (Eventually.of_forall fun N => by
    simp only [cutoffScale, ← Real.rpow_neg (Nat.cast_nonneg N), neg_neg])

private theorem adiff_poly_lscale (v : ℝ) : ADiffPoly (fun n => lScale n ^ v) :=
  adiff_poly_eventuallyEq (adiff_poly_rpow ((1/42:ℝ)*v)) (Eventually.of_forall fun N => by
    change (N : ℝ)^((1/42:ℝ)*v) = ((N : ℝ)^(1/42:ℝ))^v
    rw [Real.rpow_mul (Nat.cast_nonneg N)])

private theorem adiff_poly_lscale_inv (v : ℝ) : ADiffPoly (fun n => (lScale n ^ v)⁻¹) :=
  adiff_poly_eventuallyEq (adiff_poly_lscale (-v)) (Eventually.of_forall fun N => by
    change lScale N ^ (-v) = (lScale N ^ v)⁻¹
    exact Real.rpow_neg (x := lScale N) (Real.rpow_nonneg (Nat.cast_nonneg N) _) v)

private theorem adiff_poly_r0_inv (β κ : ℝ) : ADiffPoly (fun n => (r0Long β κ n)⁻¹) := by
  refine adiff_poly_eventuallyEq (adiff_poly_rpow ((1+(1/42:ℝ)*(-gammaExp β κ)) * (1/2:ℝ))) ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hτ : tauLong β κ N = (N : ℝ)^((1/42:ℝ)*(-gammaExp β κ)) := by
    rw [tauLong,lScale,Real.rpow_mul hn.le]
  have hNτ : (N : ℝ) * tauLong β κ N = (N : ℝ)^(1+(1/42:ℝ)*(-gammaExp β κ)) := by
    rw [hτ, Real.rpow_add hn, Real.rpow_one]
  rw [r0Long,hNτ, ← Real.rpow_neg (Real.rpow_nonneg hn.le _),neg_neg, ← Real.rpow_mul hn.le]

set_option maxHeartbeats 2500000 in
/-- **Polynomial bound along paths** (B.4.15, claim (3)).
For the derivative of `Pfull`, compare each shifted state to the Vlasov characteristic
through the base point. Translation controls the moving integral endpoints and weights;
fixed-time spatial estimates multiply only the shifted velocity and acceleration defects.
The omitted-pair remainder uses the same acceleration estimate, obtained by perturbing
the entire soft-cutoff fixed-point equation rather than assuming the cutoff equals one.
Crude polynomial envelopes suffice here; no optimal exponent is asserted. -/
theorem adiff_path_bound : ADiffBoundStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hD.ω_mem,hD.T_pos,hD.β_mem,hD.c_pos,hD.κ_mem,hD.datum,hD.mollifier,hD.moll_const⟩
  obtain ⟨K₂,hK₂,N₂,H₂⟩ := dPair_ball_lipschitz ω T β c κ W n fin ϕ Cg hLD χ hD.profile C₀ Cb hCb
  obtain ⟨N₁,hN₁⟩ := two_tau_log_sq_le hD.β_mem.1 hD.κ_mem.1 (δ := 1/2) (by norm_num)
  obtain ⟨Nτ,hNτ⟩ := capAux_tau_small hD.β_mem.1 hD.κ_mem.1 (δ := 1/2) (by norm_num)
  obtain ⟨M,hM,hMl⟩ := profile_lipschitz hD.profile
  obtain ⟨Cv,α,hvp⟩ := vp_bounds_long ω hD.ω_mem T hD.T_pos W n fin hD.datum
  obtain ⟨_,Cσ,_,href⟩ := referenceDensity_bounds hD.ω_mem hD.T_pos hD.datum hD.mollifier hD.moll_const
  refine ⟨1/64,1/(8*(K₂+1)),by norm_num,by positivity,?_⟩
  intro c₁ hc₁ hc₁le cc hcc hccle
  have hθ : cc*(K₂+1) ≤ 1/8 := by
    have hh : cc ≤ 1 / (8*(K₂+1)) := hccle.trans
      (mul_le_of_le_one_right (by positivity) (hc₁le.trans (by norm_num)))
    rw [le_div_iff₀ (by positivity : 0 < 8*(K₂+1))] at hh
    linarith
  let m := mLong β κ
  let τ := tauLong β κ
  let ε := cutoffScale β
  let r := r0Long β κ
  let F := |Cv|
  let S (N : ℕ) := |Cσ 1| * (N : ℝ)
  let B (N : ℕ) := (|C₀|+1) * (ε N ^ 2)⁻¹
  let K (l : ℝ) (N : ℕ) := M/l * B N + C₀ * (ε N ^ 3)⁻¹
  let U (N : ℕ) := B N + F
  let LB (N : ℕ) := 2*Cb*m N*(M/(4*m N)*(ε N^2)⁻¹+(ε N^3)⁻¹)*F
  let LD (N : ℕ) := 2*m N*K (m N) N*F
  let d (N : ℕ) := c₁*ε N/m N
  let Ae (N : ℕ) := (M*m N/(cc*ε N))*(LB N*(1+U N)+1+2*Cb/ε N^2)
  let Le (N : ℕ) := LD N*(1+d N)+1+2*B N
  let E (N : ℕ) := 2*(1+U N+Ae N*(m N*B N)+Le N)
  let H (N : ℕ) := d N+E N
  let BU (N : ℕ) := 4*((S N+S N)*B N)
  let LU (N : ℕ) := 2*(S N*B N+(S N+S N)*K (τ N) N)
  let J (N : ℕ) := LU N*F
  let LP (N : ℕ) := 2*J N*(1+H N)+1+2*BU N
  let A (N : ℕ) := 2*(τ N*Real.log N^2)*(2*(3/(2*r N)*(r N)⁻¹)*F*(1+H N)) +
    2*(τ N*Real.log N^2)*(τ N)⁻¹*(r N)⁻¹+2*(r N)⁻¹
  let C (N : ℕ) := ((N : ℝ)*m N*AStarLong β κ N)⁻¹
  let G (N : ℕ) := C N*(2*(m N*Real.log N^2)*(2*(ε N^3)⁻¹*F*(1+H N)) +
    2*(m N*Real.log N^2)*(m N)⁻¹*(ε N^2)⁻¹+2*(ε N^2)⁻¹)
  let LW (N : ℕ) := M* |(D0Long κ N)⁻¹| * (N : ℝ)*(A N+G N)
  let LT (N : ℕ) := 1+(N : ℝ)*(2*S N*U N+S N*(E N+d N)*d N)
  let BB (N : ℕ) := Cb*m N/ε N^2
  let Total (N : ℕ) := (N : ℝ)^2*(2*LP N+4*LW N*BU N)+LT N+
    (N : ℝ)^2*(BU N+J N*BB N+J N*E N)
  have heps : ADiffPoly ε := adiff_poly_eps β
  have hepsi : ADiffPoly fun N => (ε N)⁻¹ := adiff_poly_eps_inv β
  have hmP : ADiffPoly m := adiff_poly_lscale (-eExp β κ)
  have hmPi : ADiffPoly fun N => (m N)⁻¹ := adiff_poly_lscale_inv (-eExp β κ)
  have hτP : ADiffPoly τ := adiff_poly_lscale (-gammaExp β κ)
  have hτPi : ADiffPoly fun N => (τ N)⁻¹ := adiff_poly_lscale_inv (-gammaExp β κ)
  have hrPi : ADiffPoly fun N => (r N)⁻¹ := adiff_poly_r0_inv β κ
  have haPi : ADiffPoly fun N => (AStarLong β κ N)⁻¹ := adiff_poly_lscale_inv _
  have hdPi : ADiffPoly fun N => (D0Long κ N)⁻¹ := adiff_poly_lscale_inv _
  have hnPi : ADiffPoly fun N => (N : ℝ)⁻¹ :=
    adiff_poly_eventuallyEq (adiff_poly_rpow (-1)) (Eventually.of_forall fun N => by
      change (N : ℝ)^(-1:ℝ) = (N : ℝ)⁻¹
      rw [Real.rpow_neg (Nat.cast_nonneg N),Real.rpow_one])
  have hpS : ADiffPoly S := by
    exact (adiff_poly_mul (adiff_poly_const (|Cσ 1| : ℝ)) adiff_poly_nat)
  have hpB : ADiffPoly B := by
    dsimp only [B]
    simpa only [← inv_pow] using
      (adiff_poly_mul (adiff_poly_const (|C₀|+1 : ℝ)) (adiff_poly_pow hepsi 2))
  have hpKm : ADiffPoly (fun N => K (m N) N) := by
    dsimp only [K]
    simpa only [div_eq_mul_inv, ← inv_pow] using
      (adiff_poly_add (adiff_poly_mul (adiff_poly_mul (adiff_poly_const (M : ℝ)) hmPi) hpB) (adiff_poly_mul (adiff_poly_const (C₀ : ℝ)) (adiff_poly_pow hepsi 3)))
  have hpKτ : ADiffPoly (fun N => K (τ N) N) := by
    dsimp only [K]
    simpa only [div_eq_mul_inv, ← inv_pow] using
      (adiff_poly_add (adiff_poly_mul (adiff_poly_mul (adiff_poly_const (M : ℝ)) hτPi) hpB) (adiff_poly_mul (adiff_poly_const (C₀ : ℝ)) (adiff_poly_pow hepsi 3)))
  have hpU : ADiffPoly U := by
    exact (adiff_poly_add hpB (adiff_poly_const (F : ℝ)))
  have hpLB : ADiffPoly LB := by
    dsimp only [LB]
    simpa only [div_eq_mul_inv, mul_inv_rev, ← inv_pow] using
      (adiff_poly_mul (adiff_poly_mul (adiff_poly_mul (adiff_poly_mul (adiff_poly_const (2 : ℝ)) (adiff_poly_const (Cb : ℝ))) hmP) (adiff_poly_add (adiff_poly_mul (adiff_poly_mul (adiff_poly_const (M : ℝ)) (adiff_poly_mul hmPi (adiff_poly_const (4⁻¹ : ℝ)))) (adiff_poly_pow hepsi 2)) (adiff_poly_pow hepsi 3))) (adiff_poly_const (F : ℝ)))
  have hpLD : ADiffPoly LD := by
    exact (adiff_poly_mul (adiff_poly_mul (adiff_poly_mul (adiff_poly_const (2 : ℝ)) hmP) hpKm) (adiff_poly_const (F : ℝ)))
  have hpd : ADiffPoly d := by
    dsimp only [d]
    simpa only [div_eq_mul_inv] using
      (adiff_poly_mul (adiff_poly_mul (adiff_poly_const (c₁ : ℝ)) heps) hmPi)
  have hpAe : ADiffPoly Ae := by
    dsimp only [Ae]
    simpa only [div_eq_mul_inv, mul_inv_rev, ← inv_pow] using
      (adiff_poly_mul (adiff_poly_mul (adiff_poly_mul (adiff_poly_const (M : ℝ)) hmP) (adiff_poly_mul hepsi (adiff_poly_const (cc⁻¹ : ℝ)))) (adiff_poly_add (adiff_poly_add (adiff_poly_mul hpLB (adiff_poly_add (adiff_poly_const (1 : ℝ)) hpU)) (adiff_poly_const (1 : ℝ))) (adiff_poly_mul (adiff_poly_mul (adiff_poly_const (2 : ℝ)) (adiff_poly_const (Cb : ℝ))) (adiff_poly_pow hepsi 2))))
  have hpLe : ADiffPoly Le := by
    exact (adiff_poly_add (adiff_poly_add (adiff_poly_mul hpLD (adiff_poly_add (adiff_poly_const (1 : ℝ)) hpd)) (adiff_poly_const (1 : ℝ))) (adiff_poly_mul (adiff_poly_const (2 : ℝ)) hpB))
  have hpE : ADiffPoly E := by
    exact (adiff_poly_mul (adiff_poly_const (2 : ℝ)) (adiff_poly_add (adiff_poly_add (adiff_poly_add (adiff_poly_const (1 : ℝ)) hpU) (adiff_poly_mul hpAe (adiff_poly_mul hmP hpB))) hpLe))
  have hpH : ADiffPoly H := by
    exact (adiff_poly_add hpd hpE)
  have hpBU : ADiffPoly BU := by
    exact (adiff_poly_mul (adiff_poly_const (4 : ℝ)) (adiff_poly_mul (adiff_poly_add hpS hpS) hpB))
  have hpLU : ADiffPoly LU := by
    exact (adiff_poly_mul (adiff_poly_const (2 : ℝ)) (adiff_poly_add (adiff_poly_mul hpS hpB) (adiff_poly_mul (adiff_poly_add hpS hpS) hpKτ)))
  have hpJ : ADiffPoly J := by
    exact (adiff_poly_mul hpLU (adiff_poly_const (F : ℝ)))
  have hpLP : ADiffPoly LP := by
    exact (adiff_poly_add (adiff_poly_add (adiff_poly_mul (adiff_poly_mul (adiff_poly_const (2 : ℝ)) hpJ) (adiff_poly_add (adiff_poly_const (1 : ℝ)) hpH)) (adiff_poly_const (1 : ℝ))) (adiff_poly_mul (adiff_poly_const (2 : ℝ)) hpBU))
  have hpA : ADiffPoly A := by
    dsimp only [A]
    simpa only [div_eq_mul_inv, mul_inv_rev] using
      (adiff_poly_add (adiff_poly_add (adiff_poly_mul (adiff_poly_mul (adiff_poly_const (2 : ℝ)) (adiff_poly_mul hτP (adiff_poly_pow adiff_poly_log 2))) (adiff_poly_mul (adiff_poly_mul (adiff_poly_mul (adiff_poly_const (2 : ℝ)) (adiff_poly_mul (adiff_poly_mul (adiff_poly_const (3 : ℝ)) (adiff_poly_mul hrPi (adiff_poly_const (2⁻¹ : ℝ)))) hrPi)) (adiff_poly_const (F : ℝ))) (adiff_poly_add (adiff_poly_const (1 : ℝ)) hpH))) (adiff_poly_mul (adiff_poly_mul (adiff_poly_mul (adiff_poly_const (2 : ℝ)) (adiff_poly_mul hτP (adiff_poly_pow adiff_poly_log 2))) hτPi) hrPi)) (adiff_poly_mul (adiff_poly_const (2 : ℝ)) hrPi))
  have hpC : ADiffPoly C := by
    dsimp only [C]
    simpa only [mul_inv_rev] using
      (adiff_poly_mul haPi (adiff_poly_mul hmPi hnPi))
  have hpG : ADiffPoly G := by
    dsimp only [G]
    simpa only [← inv_pow] using
      (adiff_poly_mul hpC (adiff_poly_add (adiff_poly_add (adiff_poly_mul (adiff_poly_mul (adiff_poly_const (2 : ℝ)) (adiff_poly_mul hmP (adiff_poly_pow adiff_poly_log 2))) (adiff_poly_mul (adiff_poly_mul (adiff_poly_mul (adiff_poly_const (2 : ℝ)) (adiff_poly_pow hepsi 3)) (adiff_poly_const (F : ℝ))) (adiff_poly_add (adiff_poly_const (1 : ℝ)) hpH))) (adiff_poly_mul (adiff_poly_mul (adiff_poly_mul (adiff_poly_const (2 : ℝ)) (adiff_poly_mul hmP (adiff_poly_pow adiff_poly_log 2))) hmPi) (adiff_poly_pow hepsi 2))) (adiff_poly_mul (adiff_poly_const (2 : ℝ)) (adiff_poly_pow hepsi 2))))
  have hpLW : ADiffPoly LW := by
    exact (adiff_poly_mul (adiff_poly_mul (adiff_poly_mul (adiff_poly_const (M : ℝ)) (adiff_poly_abs hdPi)) adiff_poly_nat) (adiff_poly_add hpA hpG))
  have hpLT : ADiffPoly LT := by
    exact (adiff_poly_add (adiff_poly_const (1 : ℝ)) (adiff_poly_mul adiff_poly_nat (adiff_poly_add (adiff_poly_mul (adiff_poly_mul (adiff_poly_const (2 : ℝ)) hpS) hpU) (adiff_poly_mul (adiff_poly_mul hpS (adiff_poly_add hpE hpd)) hpd))))
  have hpBB : ADiffPoly BB := by
    dsimp only [BB]
    simpa only [div_eq_mul_inv, ← inv_pow] using
      (adiff_poly_mul (adiff_poly_mul (adiff_poly_const (Cb : ℝ)) hmP) (adiff_poly_pow hepsi 2))
  have hpoly : ADiffPoly Total := by
    exact (adiff_poly_add (adiff_poly_add (adiff_poly_mul (adiff_poly_pow adiff_poly_nat 2) (adiff_poly_add (adiff_poly_mul (adiff_poly_const (2 : ℝ)) hpLP) (adiff_poly_mul (adiff_poly_mul (adiff_poly_const (4 : ℝ)) hpLW) hpBU))) hpLT) (adiff_poly_mul (adiff_poly_pow adiff_poly_nat 2) (adiff_poly_add (adiff_poly_add hpBU (adiff_poly_mul hpJ hpBB)) (adiff_poly_mul hpJ hpE))))
  obtain ⟨k,hk⟩ := hpoly
  obtain ⟨Np,hNp⟩ := eventually_atTop.1 hk
  refine ⟨k, max 2 (max N₁ (max Nτ (max N₂ Np))), ?_⟩
  intro f φ N Kε hS hN tl htl Φ hΦ Z₀ G₀ t ht q hq hY
  have hN1 : 1 ≤ N := by omega
  have hN₂ : N₂ ≤ N := by omega
  have hN₁' : N₁ ≤ N := by omega
  have hNτ' : Nτ ≤ N := by omega
  have hNp' : Np ≤ N := by omega
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hm0 : 0 < m N := Real.rpow_pos_of_pos (fixedCore_lScale_pos (by omega)) _
  have hτ0 : 0 < τ N := Real.rpow_pos_of_pos (fixedCore_lScale_pos (by omega)) _
  have hε0 : 0 < ε N := Real.rpow_pos_of_pos hn _
  have hr0 : 0 < r N := Real.rpow_pos_of_pos (mul_pos hn hτ0) _
  have hAStar : 0 < AStarLong β κ N := Real.rpow_pos_of_pos (fixedCore_lScale_pos hN1) _
  have hτ1 : τ N < 1 := (hNτ N hNτ').trans_lt (by norm_num)
  have hmτ : m N ≤ τ N := mLong_le_tauLong hD.β_mem hD.κ_mem.1 hN1
  have hm1 : m N < 1 := hmτ.trans_lt hτ1
  have ht' : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hτlog : τ N * Real.log N ^ 2 ≤ 1 := by
    have hh := hN₁ N hN₁'
    linarith
  have hmlog : m N * Real.log N ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_right hmτ (sq_nonneg _)).trans hτlog
  let e := adiffEnv ω β κ χ f W fin ϕ Cg φ N Kε
  let X : ℝ → Config N := fun s => Φ s Z₀
  let Y : ℝ → Config N := fun s => tl s (X s)
  have hshift (s : ℝ) (hs : s ∈ Icc 0 T) := htl s hs (X s)
  have hnear : ∀ᶠ s in 𝓝 t, s ∈ Icc 0 T :=
    mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self
  have hposXY : ∀ᶠ s in 𝓝 t, ∀ i, (Y s i).1 = (X s i).1 :=
    hnear.mono fun s hs i => ((hshift s hs).2 i).1
  let hV := hvp f hS.sol hS.init φ hS.char
  have hflow (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) (T+1)) (u : ℝ)
      (hu : u ∈ Icc (-1 : ℝ) (T+1)) (z z' : Phase) :
      ‖φ s u z-φ s u z'‖ ≤ F*‖z-z'‖ := by
    obtain ⟨hcd,hdd⟩ := hV.flow_bounds s hs u hu
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := φ s u) (s := univ)
      (fun x _ => (hcd.differentiable (by norm_num)) x)
      (fun x _ => ((hdd x).1).trans (le_abs_self _)) convex_univ (mem_univ z') (mem_univ z)
  have htime (s u : ℝ) (hs : s ∈ Icc 0 T) (hu : u ∈ Icc (-1 : ℝ) 1) :
      s+u ∈ Icc (-1 : ℝ) (T+1) :=
    ⟨by linarith [hs.1,hu.1],by linarith [hs.2,hu.2]⟩
  have htime₀ (s : ℝ) (hs : s ∈ Icc 0 T) : s ∈ Icc (-1 : ℝ) (T+1) :=
    ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hBc : 0 ≤ B N := by dsimp [B]; positivity
  have hC₀ := hS.kernel.nonneg_C₀ hε0
  have hKL (l : ℝ) (hl : 0 < l) : 0 ≤ K l N := by dsimp [K]; positivity
  obtain ⟨hKε, hKm, hKmL⟩ := adiff_kernel_bounds hD.ω_mem hε0 hm0 hS.kernel hD.profile hM hMl
  obtain ⟨_, hKτ, hKτL⟩ := adiff_kernel_bounds hD.ω_mem hε0 hτ0 hS.kernel hD.profile hM hMl
  have hKτc : Continuous (e.Ktau N) := by
    refine (LipschitzWith.of_dist_le_mul (K := (K (τ N) N).toNNReal) fun a b => ?_).continuous
    rw [Real.coe_toNNReal _ (hKL _ hτ0),dist_eq_norm,dist_eq_norm]
    exact hKτL a b
  have hforce (i : Fin N) :
      ‖particleForce Kε (X t) i - selfField ω f t (X t i).1‖ ≤ U N := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ((hV.field_le t (htime₀ t ht') _).trans (le_abs_self _)))
    have hh := adiff_pair_row_norm (N := N) (fun z z' : Phase => Kε (z.1-z'.1)) hBc
      (fun _ _ => hKε _) (X t)
    unfold particleForce
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (N : ℝ)⁻¹)]
    exact (mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ i).trans hh) (by positivity)).trans_eq (by field_simp)
  have hflowBack : ∀ᶠ s in 𝓝 t, ∀ u ∈ Icc 0 (m N), ∀ z z',
      ‖e.sctx.pathAt s (-u) z - e.sctx.pathAt s (-u) z'‖ ≤ F*‖z-z'‖ := by
    filter_upwards [hnear] with s hs u hu z z'
    exact hflow _ (htime s (-u) hs ⟨by linarith [hu.2],by linarith [hu.1]⟩) _ (htime₀ s hs) z z'
  have hev : ∀ i, ‖e.eVelPath Y t i‖ ≤ E N := by
    exact adiff_eVel_of_flow_bound e X Y ht hN1 hS.sol hS.char hD.profile (hΦ.deriv Z₀ t) hY
      hm0 hε0 hcc hCb.le hK₂ hθ hc₁le hS.kernel hBc hKm hKmL
      (by dsimp [U,F]; positivity) hM (hKL _ hm0) (abs_nonneg _) hc₁.le hMl hforce hflowBack
      (H₂ f φ ⟨hS.sol,hS.init,hS.disp,hS.char⟩ N hN₂ Kε hS.kernel) hshift
  have hE0 : 0 ≤ E N := (norm_nonneg _).trans (hev ⟨0,by omega⟩)
  have hd0 : 0 ≤ d N := by dsimp [d]; positivity
  have hv (i : Fin N) : ‖(Y t i).2-(X t i).2‖ ≤ d N := (hshift t ht').1 i
  have hYc := adiff_shifted_path_increment e X Y hS.char (hΦ.deriv Z₀ t) hY hposXY
    (H := H N) (add_nonneg hd0 hE0) (fun i => by rw [norm_sub_rev]; exact (hv i).trans (by dsimp [H]; linarith))
    (fun i => (hev i).trans (by dsimp [H]; linarith))
  have hflowW : ∀ᶠ s in 𝓝 t, ∀ l ∈ ({τ N,m N} : Set ℝ),
      ∀ u ∈ Icc (-(l*Real.log N^2)) (l*Real.log N^2), ∀ z z',
      ‖φ (s+u) s z-φ (s+u) s z'‖ ≤ F*‖z-z'‖ := by
    filter_upwards [hnear] with s hs l hl u hu z z'
    have hle : l*Real.log N^2 ≤ 1 := by
      simp only [mem_insert_iff,mem_singleton_iff] at hl
      rcases hl with rfl | rfl
      · exact hτlog
      · exact hmlog
    exact hflow _ (htime s u hs ⟨by linarith [hu.1],by linarith [hu.2]⟩) _ (htime₀ s hs) z z'
  have hweight := adiff_long_weight_path e Y hN1 hS.sol hS.char (add_nonneg hd0 hE0) (abs_nonneg _)
    hM hMl hYc hflowW
  obtain ⟨hg,hψ,hbt⟩ := href f hS.sol hS.init φ hS.char N hS.two_le
  have hω : ω = 1 ∨ ω = -1 := by simpa using hD.ω_mem
  have htr : ∀ s u z, e.g s (φ s u z) = e.g u z := fun s u z => by
    show initialReference ϕ Cg W fin N (φ 0 s (φ s u z)) = initialReference ϕ Cg W fin N (φ 0 u z)
    rw [IsVlasovCharacteristic.comp hω hS.sol hS.char 0 s u z]
  have hgpos : ∀ s z, 0 < e.g s z := fun s z => by
    rw [← htr 0 s z]
    exact (hbt 0 (htime₀ 0 ⟨le_rfl,hD.T_pos.le⟩)).2.1 _
  have hscore (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) (T+1)) (z : Phase) :
      ‖score e.g u z‖ + ‖fderiv ℝ (score e.g u) z‖ ≤ S N := by
    have hh := (hbt u hu).2.2.2.2.2.2.2.1 1 one_pos z
    rw [Real.rpow_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _))
  have hUbdd (u : ℝ) (hu : u ∈ Icc 0 (T+1)) :
      (∀ a b, ‖e.ctx.Ukernel (e.Ktau N) u a b‖ ≤ BU N) ∧
      ∀ a a' b b', ‖e.ctx.Ukernel (e.Ktau N) u a b -
        e.ctx.Ukernel (e.Ktau N) u a' b'‖ ≤ LU N*(‖a-a'‖+‖b-b'‖) := by
    have hu' : u ∈ Icc (-1 : ℝ) (T+1) := ⟨by linarith [hu.1],hu.2⟩
    obtain ⟨hC2,hg0,hgint,-⟩ := hbt u hu'
    have hd := score_differentiable hC2 hg0
    have hLip (a b : Phase) : ‖score e.g u a - score e.g u b‖ ≤ S N * dist a b := by
      rw [dist_eq_norm]
      exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := score e.g u) (s := univ)
        (fun z _ => hd z) (fun z _ => (le_add_of_nonneg_left (norm_nonneg _)).trans (hscore u hu' z))
        convex_univ (mem_univ b) (mem_univ a)
    have : IsProbabilityMeasure (vlasovMeasure e.g u) :=
      vlasovMeasure_isProbability_of (fun z => (hg0 z).le) hgint
    have hh := UQ_bdd_lip (vlasovMeasure e.g u) (ψ := score e.g u) (Q := e.Ktau N)
      (Bψ := S N) (Lψ := S N) (BQ := B N) (LQ := K (τ N) N) hd.continuous hKτc
      (fun z => (le_add_of_nonneg_right (norm_nonneg _)).trans (hscore u hu' z))
      hLip hKτ hKτL (hKL _ hτ0) (by dsimp [S]; positivity)
    simpa only [PairEnv.ctx,AvgCtx.Ukernel, PairEnv.mu,Real.norm_eq_abs,dist_eq_norm, BU, LU]
      using hh
  have hB0 : 0 ≤ BU N := by dsimp [BU,S]; positivity
  have hL0 : 0 ≤ LU N := by dsimp [LU,S]; positivity
  have hJ0 : 0 ≤ J N := mul_nonneg hL0 (abs_nonneg _)
  have hscale (l : ℝ) (hl : l ∈ ({τ N,m N} : Set ℝ)) : 0 < l ∧ l < 1 := by
    simp only [mem_insert_iff,mem_singleton_iff] at hl
    rcases hl with rfl | rfl
    · exact ⟨hτ0,hτ1⟩
    · exact ⟨hm0,hm1⟩
  have hprim (l : ℝ) (hl : l ∈ ({τ N,m N} : Set ℝ)) :=
    adiff_primitive_env hD hS (hscale l hl).1 (hscale l hl).2
      hB0 hL0 (abs_nonneg _) hUbdd hflow
  have hPinc (l : ℝ) (hl : l ∈ ({τ N,m N} : Set ℝ)) :
      ∀ᶠ s in 𝓝 t, ∀ i j, ‖e.primP N l s (Y s i) (Y s j) -
        e.primP N l t (Y t i) (Y t j)‖ ≤ LP N * ‖s-t‖ := by
    have hl0 : 0 < l := by
      simp only [mem_insert_iff,mem_singleton_iff] at hl
      rcases hl with rfl | rfl <;> assumption
    have hbn (i j : Fin N) : ‖-(e.ctx.Ukernel (e.Ktau N) t (Y t i) (Y t j))/(N:ℝ) +
        e.primB N l t (Y t i) (Y t j)‖ ≤ 2*BU N := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_div,norm_neg,Real.norm_eq_abs (N:ℝ),abs_of_pos hn]
      have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN1
      have hh := (div_le_self (norm_nonneg (e.ctx.Ukernel (e.Ktau N) t (Y t i) (Y t j))) hN').trans
        ((hUbdd t ⟨ht'.1,by linarith [ht'.2]⟩).1 _ _)
      exact (add_le_add hh ((hprim l hl t ht').2.1 _ _)).trans_eq (by ring)
    exact adiff_primitive_path_increment e Y hS.sol hS.char hl0 hJ0 hYc
      (hnear.mono fun s hs => (hprim l hl s hs).2.2.1)
      (fun i j => (hprim l hl t ht').2.2.2.2 _ _ ht) hbn
  have hPinc' : ∀ᶠ s in 𝓝 t, ∀ l ∈ ({τ N,m N} : Set ℝ), ∀ i j,
      ‖e.primP N l s (Y s i) (Y s j) - e.primP N l t (Y t i) (Y t j)‖ ≤ LP N*‖s-t‖ := by
    filter_upwards [hPinc (τ N) (by simp), hPinc (m N) (by simp)] with s h1 h2 l hl
    simp only [mem_insert_iff,mem_singleton_iff] at hl
    rcases hl with rfl | rfl <;> assumption
  have htm : t ∈ Ioo (-1 : ℝ) (T+1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hder (i : Fin N) :
      ‖fderiv ℝ (fun v : Pos => score e.g t ((Y t i).1,v)) (Y t i).2‖ ≤ S N ∧
      ‖fderiv ℝ (fun x : Pos => score e.g t (x,(Y t i).2)) (Y t i).1‖ ≤ S N := by
    let ψ := fun z => score e.g t z
    have hψ' : DifferentiableAt ℝ ψ (Y t i) := (score_differentiable (hbt t (htime₀ t ht')).1
      (hbt t (htime₀ t ht')).2.1) _
    have hb : ‖fderiv ℝ ψ (Y t i)‖ ≤ S N :=
      (le_add_of_nonneg_left (norm_nonneg _)).trans (hscore t (htime₀ t ht') (Y t i))
    have hS0 : 0 ≤ S N := by dsimp [S]; positivity
    constructor
    · have hι : HasFDerivAt (fun v : Pos => ((Y t i).1,v))
          ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos)) (Y t i).2 :=
        (hasFDerivAt_const (Y t i).1 (Y t i).2).prodMk (hasFDerivAt_id (Y t i).2)
      change ‖fderiv ℝ (ψ ∘ fun v : Pos => ((Y t i).1,v)) (Y t i).2‖ ≤ S N
      rw [(hψ'.hasFDerivAt.comp (Y t i).2 hι).fderiv]
      apply ContinuousLinearMap.opNorm_le_bound _ hS0
      intro v
      change ‖fderiv ℝ ψ (Y t i) (0,v)‖ ≤ _
      exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))).trans_eq
        (by simp [Prod.norm_def])
    · have hι : HasFDerivAt (fun x : Pos => (x,(Y t i).2))
          ((ContinuousLinearMap.id ℝ Pos).prod (0 : Pos →L[ℝ] Pos)) (Y t i).1 :=
        (hasFDerivAt_id (Y t i).1).prodMk (hasFDerivAt_const (Y t i).2 (Y t i).1)
      change ‖fderiv ℝ (ψ ∘ fun x : Pos => (x,(Y t i).2)) (Y t i).1‖ ≤ S N
      rw [(hψ'.hasFDerivAt.comp (Y t i).1 hι).fderiv]
      apply ContinuousLinearMap.opNorm_le_bound _ hS0
      intro v
      change ‖fderiv ℝ ψ (Y t i) (v,0)‖ ≤ _
      exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))).trans_eq
        (by simp [Prod.norm_def])
  have hT := adiff_T1_increment e hS.sol hS.char hg hgpos htr Φ hΦ Z₀ Y t hposXY hY
    (fun i => hψ t htm (Y t i)) (by dsimp [S]; positivity) (by dsimp [S]; positivity)
    hE0 (by dsimp [U,F]; positivity) hd0
    (fun z => (le_add_of_nonneg_right (norm_nonneg _)).trans (hscore t (htime₀ t ht') z))
    hder hforce hev hv
  have hMprim := hprim (m N) (by simp) t ht'
  have hW0 : 0 ≤ LW N := by dsimp [LW,A,G,C,F]; positivity
  have hP0 : 0 ≤ LP N := by dsimp [LP,H]; positivity
  have hT0 : 0 ≤ LT N := by dsimp [LT,S,U,F]; positivity
  have hBB : 0 ≤ BB N := by dsimp [BB]; positivity
  have hbound := adiff_q_Rlong_of_increments e X Y Cb t G₀ hW0 hB0 hP0 hT0 hB0 hJ0 hJ0 hBB hE0 hq
    (Eventually.of_forall fun _ _ => hD.profile.mem_Icc_fixedCore _) hweight
    (fun l hl i j => (hprim l hl t ht').1 (Y t i) (Y t j)) hPinc' hT
    (fun i j => by simpa only [Real.norm_eq_abs, e, adiffEnv, m] using hMprim.2.1 (Y t i) (Y t j))
    (fun i j => (hMprim.2.2.2.1 _ _).1) (fun i j => (hMprim.2.2.2.1 _ _).2)
    (fun i => adiff_Bi_bound e hCb.le hN1 hε0 hm0.le t (Y t) i) hev
  rw [Real.rpow_natCast]
  exact hbound.trans ((le_abs_self (Total N)).trans (hNp N hNp'))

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
