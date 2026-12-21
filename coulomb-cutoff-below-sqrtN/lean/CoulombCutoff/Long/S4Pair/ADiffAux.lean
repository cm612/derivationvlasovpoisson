module

public import CoulombCutoff.Long.S4Pair.ShortAverage
public import Mathlib.Analysis.Calculus.Rademacher
public import CoulombCutoff.Short.S4Average.AssemblyFlowAux
public import CoulombCutoff.Long.S4Pair.MeasAuxLipAe
public import CoulombCutoff.Long.S3Shift.Inverse
public import CoulombCutoff.Long.S4Pair.ADiffTl
public import CoulombCutoff.Long.S4Pair.ADiffHelpers
public import CoulombCutoff.Long.S4Pair.TaylorAux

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
