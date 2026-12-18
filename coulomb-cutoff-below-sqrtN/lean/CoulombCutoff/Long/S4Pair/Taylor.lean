module

public import CoulombCutoff.Long.S4Pair.R
public import CoulombCutoff.Long.S4Pair.TaylorAux
public import CoulombCutoff.Long.S4Pair.TaylorBoundsAux

/-!
# rev3 §4.4: a Taylor remainder (`eq:taylor`, `eq:replace`, node B.4.11)

Realises L1274-1311.  "Write `d_i = ṽ_i - v_i` also where the auxiliary cutoff in `eq:inverse`
acts." With `ℓ = log g_t`, `T_1 = ∑_i (ℓ(z_i) - ℓ(z̃_i) + ψ_t(z̃_i)·d_i)`, `P = P_0 - T_1`
(`PairEnv.T1of`, `PairEnv.T1`, `PairEnv.Pfull`):
(a) `|T_1| ≼ ∑_i B_i² ≤ 1`;
(b) since `D_0 ψ_t = -∇_x ℓ` and `\dot d_i = e_i - ΔF_i` the position derivatives cancel:
`𝓡 + 𝔇_N T_1 = -∑ ψ_t(z̃_i)·ΔF_i + ∑ ((D_vψ_t)(z̃_i) e_i - (D_xψ_t)(z̃_i) d_i)·d_i`;
(c) `∑_i B_i(|e_i| + B_i) ≪ p` (split `Y` at `r = L^{-10}`, `eq:two`, `eq:bj`, Lemma `disjoint`);
(d) `eq:replace`: `|𝓡 + 𝔇_N T_1 + N⁻¹ ∑_{i<j} U^{K_ε}_t(z̃_i, z̃_j)| ≪ p`.

Lean form:
* (a), (c), (d) are `PairFixedTimeShift` (new variables `Z̃`, `d_i = velocityShift(Z̃)`, original
  variables `S(Z̃)`, `B_i = bRow` with constant `Cb`), for every `ev` solving `eq:res`; in (d) the
  quantity `𝓡 + 𝔇_N T_1` is the right-hand side `taylorRHS` of (b) (which is what the paper
  estimates), with `d = velocityShift(Z̃)` and `e = ev`.
* (b) `taylor_identity` is the identity along a path, with the paper's hypotheses (G18): `g` is
  transported by the characteristics (`g_s(φ_{s,t} z) = g_t(z)`, which gives `D_0 ℓ = 0` and, with
  the variation equation, `D_0 ψ_t = -∇_x ℓ`), positive and jointly `C¹`, and `ψ` is jointly
  differentiable in `(t, z)` at the points `z̃_i(t)` (the paper: "all derivatives can be taken
  almost everywhere", L1509; `ψ` is locally Lipschitz by `eq:score`); `Z(s) = Φ_s Z₀` is a
  trajectory of the particle flow; `Z̃(s)` is any path of new variables with the same positions
  near `t` (the change of variables only changes velocities), differentiable at `t`
  ("`d` differentiable"); `d_i = ṽ_i - v_i` and
  `e_i = \dot ṽ_i - E_t(x_i)` (`eVelPath`). Then `s ↦ T_1(s, Z(s), Z̃(s))` has derivative
  `taylorRHS - 𝓡` at `t`. No hypothesis on the auxiliary cutoff is needed, because `d_i` is
  `ṽ_i - v_i` and not `∑_k d_{ik}` (L1279-1280); where the cutoff is one, `d_i = velocityShift(Z̃)`
  and `e` solves `eq:res` (B.4.1), which is how (b) and (d) combine.
Differs from the paper: (b) is stated as a derivative along trajectories (`HasDerivAt`), not
through the generator; the subpower in (a) is `L^σ`.

Main declarations: `T1BoundStatement`, `taylor_remainder_bound`, `taylor_identity`,
`BiEiStatement`, `ReplaceStatement`.
-/

@[expose] public section

namespace CoulombCutoff

/-- `|T_1| ≼ ∑_i B_i²` (rev3 L1285; B.4.11). -/
def T1BoundStatement : Prop :=
  PairFixedTimeShift fun N σ _ Cb _ _ CA e t Zn =>
    |e.T1 N t Zn| ≤ CA * lScale N ^ σ * ∑ i, e.Bi Cb N t Zn i ^ 2

/-- rev3 L1285 (B.4.11). Route: Taylor's formula for `ℓ`, `eq:score`, `shift_domination`,
`eq:quadrows`. Proof: `T_1` is the sum of the second-order Taylor remainders of `ℓ(x_i, ·)` at
`ṽ_i` in the direction `-d_i` (`s3Det_density_part`), `ψ_t(x, ·)` is `C_σ L^σ`-Lipschitz
(`s3Det_score_lip`, `eq:score`), and `|d_i| ≲ B_i` (`taylor_dom_rows`, `shift_domination`); the
estimate is deterministic (the exceptional set is empty; `eq:quadrows` is not needed). -/
theorem taylor_remainder_bound : T1BoundStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hD.ω_mem, hD.T_pos, hD.β_mem, hD.c_pos, hD.κ_mem, hD.datum, hD.mollifier, hD.moll_const⟩
  obtain ⟨K, hK0, Nd, Hd⟩ := taylor_dom_rows hD
  refine ⟨1, one_pos, fun Cb hCb σ hσ => ?_⟩
  obtain ⟨Cψ, hCψ, Nψ, Hψ⟩ := s3Det_score_lip ω T β c κ W n fin ϕ Cg hLD σ hσ
  refine ⟨0, fun A hA C₁ C₂ hC₁ => ⟨Cψ * (K / Cb) ^ 2, max Nd Nψ, fun f φ N Kε hS hN t ht => ?_⟩⟩
  have hNd : Nd ≤ N := (le_max_left _ _).trans hN
  have hNψ : Nψ ≤ N := (le_max_right _ _).trans hN
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  obtain ⟨-, hgd, hψ⟩ := Hψ f φ hLS N hNψ t ht
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩ with he
  have hL0 : 0 ≤ lScale N ^ σ := Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) _
  have hdet : ∀ Z : Config N,
      |e.T1 N t Z| ≤ Cψ * (K / Cb) ^ 2 * lScale N ^ σ * ∑ i, e.Bi Cb N t Z i ^ 2 := by
    intro Z
    have hT := s3Det_density_part e.sctx Kε (referenceDensity ϕ Cg W fin φ N) (mLong β κ N) t
      (Cψ * lScale N ^ σ) (mul_nonneg hCψ hL0) Z hgd hψ
    have heq : e.T1 N t Z = ∑ i, (Real.log (referenceDensity ϕ Cg W fin φ N t
          (shiftInverse e.sctx Kε (mLong β κ N) t Z i)) -
        Real.log (referenceDensity ϕ Cg W fin φ N t (Z i)) +
        inner ℝ (score (referenceDensity ϕ Cg W fin φ N) t (Z i))
          (velocityShift e.sctx Kε (mLong β κ N) t Z i)) := by
      unfold PairEnv.T1 PairEnv.T1of PairEnv.orig
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [shiftInverse, sub_sub_cancel]
      rfl
    rw [heq]
    refine hT.trans ?_
    have hsq : ∑ i, ‖velocityShift e.sctx Kε (mLong β κ N) t Z i‖ ^ 2 ≤
        (K / Cb) ^ 2 * ∑ i, e.Bi Cb N t Z i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      obtain ⟨hd, -⟩ := Hd f φ N Kε hS hNd t ht Cb hCb Z i
      have hd' : ‖velocityShift e.sctx Kε (mLong β κ N) t Z i‖ ≤ K / Cb * e.Bi Cb N t Z i := hd
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hd' 2
    calc Cψ * lScale N ^ σ * ∑ i, ‖velocityShift e.sctx Kε (mLong β κ N) t Z i‖ ^ 2
        ≤ Cψ * lScale N ^ σ * ((K / Cb) ^ 2 * ∑ i, e.Bi Cb N t Z i ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (mul_nonneg hCψ hL0)
      _ = Cψ * (K / Cb) ^ 2 * lScale N ^ σ * ∑ i, e.Bi Cb N t Z i ^ 2 := by ring
  unfold ParamExcLong
  refine le_trans (le_of_eq ?_) zero_le
  convert MeasureTheory.measure_empty
    (μ := MeasureTheory.Measure.pi fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
  exact iff_of_false (fun hZ => hZ.2 (hdet _)) id

/-- **The identity for `𝓡 + 𝔇_N T_1`** (rev3 L1286-1292; B.4.11), along a trajectory; see the
module docstring. -/
theorem taylor_identity (e : PairEnv) (N : ℕ) (hsol : IsClassicalVPSolution e.ω e.f)
    (hchar : IsVlasovCharacteristic e.ω e.f e.φ)
    (hg : ContDiff ℝ 1 (fun p : ℝ × Phase => e.g p.1 p.2)) (hpos : ∀ t z, 0 < e.g t z)
    (htr : ∀ s t z, e.g s (e.φ s t z) = e.g t z)
    (Φ : ℝ → Config N → Config N) (hΦ : IsParticleFlow e.Kε Φ) (Z₀ : Config N)
    (Zt : ℝ → Config N) (t : ℝ) (hx : ∀ᶠ s in nhds t, ∀ i, (Zt s i).1 = (Φ s Z₀ i).1)
    (hZt : DifferentiableAt ℝ Zt t)
    (hψ : ∀ i, DifferentiableAt ℝ (fun p : ℝ × Phase => score e.g p.1 p.2) (t, Zt t i)) :
    HasDerivAt (fun s => e.T1of s (Φ s Z₀) (Zt s))
      (e.taylorRHS t (Zt t) (fun i => (Zt t i).2 - (Φ t Z₀ i).2) (fun i => e.eVelPath Zt t i) -
        longRcal e.ω e.f e.g e.Kε t (Φ t Z₀)) t := by
  classical
  set ℓF : ℝ × Phase → ℝ := fun p => Real.log (e.g p.1 p.2) with hℓF
  set ψF : ℝ × Phase → Pos := fun p => score e.g p.1 p.2 with hψF
  have hℓd : ∀ p, DifferentiableAt ℝ ℓF p := taylor_log_differentiable e.g hg hpos
  have hZi : ∀ j, HasDerivAt (fun s => Zt s j) (deriv (fun s => Zt s j) t) t := fun j =>
    ((differentiableAt_pi.1 hZt) j).hasDerivAt
  have hΦi : ∀ j, HasDerivAt (fun s => Φ s Z₀ j)
      ((Φ t Z₀ j).2, particleForce e.Kε (Φ t Z₀) j) t := fun j =>
    hasDerivAt_pi.1 (hΦ.deriv Z₀ t) j
  have hx_t : ∀ j, (Zt t j).1 = (Φ t Z₀ j).1 := fun j => (hx.self_of_nhds) j
  have hposd : ∀ j, HasDerivAt (fun s => (Zt s j).1) (Φ t Z₀ j).2 t := fun j => by
    have h1 := taylor_hasDerivAt_fst (hΦi j)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hx] with s hs using hs j
  have hZ1 : ∀ j, (deriv (fun s => Zt s j) t).1 = (Φ t Z₀ j).2 := fun j =>
    (taylor_hasDerivAt_fst (hZi j)).unique (hposd j)
  have hZ2 : ∀ j, (deriv (fun s => Zt s j) t).2 =
      selfField e.ω e.f t (Zt t j).1 + e.eVelPath Zt t j := fun j => by
    have := (taylor_hasDerivAt_snd (hZi j)).deriv
    rw [PairEnv.eVelPath, ← this]; abel
  have hsame : ∀ j, particleForce e.Kε (Φ t Z₀) j = particleForce e.Kε (Zt t) j := fun j => by
    unfold particleForce
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hx_t j, hx_t k]
  have key : ∀ i, HasDerivAt
      (fun s => Real.log (e.g s (Φ s Z₀ i)) - Real.log (e.g s (Zt s i)) +
        inner ℝ (score e.g s (Zt s i)) ((Zt s i).2 - (Φ s Z₀ i).2))
      (-inner ℝ (score e.g t (Zt t i))
          (particleForce e.Kε (Zt t) i - selfField e.ω e.f t (Zt t i).1) +
        inner ℝ
          (fderiv ℝ (fun v : Pos => score e.g t ((Zt t i).1, v)) (Zt t i).2
              (e.eVelPath Zt t i) -
            fderiv ℝ (fun x : Pos => score e.g t (x, (Zt t i).2)) (Zt t i).1
              ((Zt t i).2 - (Φ t Z₀ i).2))
          ((Zt t i).2 - (Φ t Z₀ i).2) +
        inner ℝ (score e.g t (Φ t Z₀ i))
          (particleForce e.Kε (Φ t Z₀) i - selfField e.ω e.f t (Φ t Z₀ i).1)) t := by
    intro i
    set d : Pos := (Zt t i).2 - (Φ t Z₀ i).2 with hd
    set E : Pos := selfField e.ω e.f t (Zt t i).1 with hE
    set ei : Pos := e.eVelPath Zt t i with hei
    set Fi : Pos := particleForce e.Kε (Φ t Z₀) i with hFi
    have hψd : DifferentiableAt ℝ ψF (t, Zt t i) := hψ i
    -- path derivatives
    have hPA : HasDerivAt (fun s : ℝ => (s, Φ s Z₀ i))
        (1, ((Φ t Z₀ i).2, Fi)) t := (hasDerivAt_id t).prodMk (hΦi i)
    have hPB : HasDerivAt (fun s : ℝ => (s, Zt s i))
        (1, deriv (fun s => Zt s i) t) t := (hasDerivAt_id t).prodMk (hZi i)
    have hA := (hℓd (t, Φ t Z₀ i)).hasFDerivAt.comp_hasDerivAt t hPA
    have hB := (hℓd (t, Zt t i)).hasFDerivAt.comp_hasDerivAt t hPB
    have hC := hψd.hasFDerivAt.comp_hasDerivAt t hPB
    have hD : HasDerivAt (fun s => (Zt s i).2 - (Φ s Z₀ i).2)
        ((deriv (fun s => Zt s i) t).2 - Fi) t :=
      (taylor_hasDerivAt_snd (hZi i)).sub (taylor_hasDerivAt_snd (hΦi i))
    have hT := (hA.sub hB).add (HasDerivAt.inner ℝ hC hD)
    refine hT.congr_deriv ?_
    -- the algebra
    have hZd : deriv (fun s => Zt s i) t = ((Φ t Z₀ i).2, E + ei) := Prod.ext (hZ1 i) (hZ2 i)
    have hvA : ((1 : ℝ), ((Φ t Z₀ i).2, Fi)) =
        (1, ((Φ t Z₀ i).2, selfField e.ω e.f t (Φ t Z₀ i).1)) +
          ((0 : ℝ), ((0 : Pos), Fi - selfField e.ω e.f t (Φ t Z₀ i).1)) := by
      refine Prod.ext (by simp) (Prod.ext (by simp) (by simp))
    have hvB : ((1 : ℝ), deriv (fun s => Zt s i) t) =
        (1, ((Zt t i).2, selfField e.ω e.f t (Zt t i).1)) +
          (((0 : ℝ), (-d, (0 : Pos))) + ((0 : ℝ), ((0 : Pos), ei))) := by
      rw [hZd]
      refine Prod.ext (by simp) (Prod.ext ?_ (by simp [hE]))
      · simp [hd]
    have hA0 := taylor_transport_log e hchar hg hpos htr t (Φ t Z₀ i)
    have hB0 := taylor_transport_log e hchar hg hpos htr t (Zt t i)
    have hdz := taylor_dzero_score e hsol hchar hg hpos htr t (Zt t i) (hψ i) d
    have sAv := taylor_slice_v ℓF t (Φ t Z₀ i).1 (Φ t Z₀ i).2 (hℓd _)
      (Fi - selfField e.ω e.f t (Φ t Z₀ i).1)
    have sBv := taylor_slice_v ℓF t (Zt t i).1 (Zt t i).2 (hℓd _) ei
    have sBx := taylor_slice_x ℓF t (Zt t i).1 (Zt t i).2 (hℓd _) d
    have sCv := taylor_slice_v ψF t (Zt t i).1 (Zt t i).2 hψd ei
    have sCx := taylor_slice_x ψF t (Zt t i).1 (Zt t i).2 hψd d
    have iA := taylor_inner_score e.g t (Φ t Z₀ i) (Fi - selfField e.ω e.f t (Φ t Z₀ i).1)
    have iB := taylor_inner_score e.g t (Zt t i) ei
    have hneg : ∀ (G : ℝ × Phase → ℝ), fderiv ℝ G (t, Zt t i) ((0 : ℝ), (-d, (0 : Pos))) =
        -fderiv ℝ G (t, Zt t i) ((0 : ℝ), (d, (0 : Pos))) := fun G => by
      rw [← map_neg]; congr 1; simp
    have hnegψ : fderiv ℝ ψF (t, Zt t i) ((0 : ℝ), (-d, (0 : Pos))) =
        -fderiv ℝ ψF (t, Zt t i) ((0 : ℝ), (d, (0 : Pos))) := by
      rw [← map_neg]; congr 1; simp
    have e1 : fderiv ℝ ℓF (t, Φ t Z₀ i) ((1 : ℝ), ((Φ t Z₀ i).2, Fi)) =
        inner ℝ (score e.g t (Φ t Z₀ i)) (Fi - selfField e.ω e.f t (Φ t Z₀ i).1) := by
      rw [hvA, map_add, hA0, zero_add]
      exact sAv.symm.trans iA.symm
    have e2 : fderiv ℝ ℓF (t, Zt t i) ((1 : ℝ), deriv (fun s => Zt s i) t) =
        -fderiv ℝ ℓF (t, Zt t i) ((0 : ℝ), (d, (0 : Pos))) +
          inner ℝ (score e.g t (Zt t i)) ei := by
      rw [hvB, map_add, map_add, hB0, zero_add, hneg]
      have : fderiv ℝ ℓF (t, Zt t i) ((0 : ℝ), ((0 : Pos), ei)) =
          inner ℝ (score e.g t (Zt t i)) ei := sBv.symm.trans iB.symm
      rw [this]
    have e3 : fderiv ℝ ψF (t, Zt t i) ((1 : ℝ), deriv (fun s => Zt s i) t) =
        fderiv ℝ ψF (t, Zt t i) ((1 : ℝ), ((Zt t i).2, selfField e.ω e.f t (Zt t i).1)) -
          fderiv ℝ (fun x : Pos => score e.g t (x, (Zt t i).2)) (Zt t i).1 d +
          fderiv ℝ (fun v : Pos => score e.g t ((Zt t i).1, v)) (Zt t i).2 ei := by
      rw [hvB, map_add, map_add, hnegψ]
      have h1 : fderiv ℝ ψF (t, Zt t i) ((0 : ℝ), (d, (0 : Pos))) =
          fderiv ℝ (fun x : Pos => score e.g t (x, (Zt t i).2)) (Zt t i).1 d := sCx.symm
      have h2 : fderiv ℝ ψF (t, Zt t i) ((0 : ℝ), ((0 : Pos), ei)) =
          fderiv ℝ (fun v : Pos => score e.g t ((Zt t i).1, v)) (Zt t i).2 ei := sCv.symm
      rw [h1, h2]; abel
    rw [e1, e2, e3, hZd]
    have hψc : (ψF ∘ fun s => (s, Zt s i)) t = score e.g t (Zt t i) := rfl
    have hdz' : inner ℝ (fderiv ℝ ψF (t, Zt t i)
        ((1 : ℝ), ((Zt t i).2, selfField e.ω e.f t (Zt t i).1))) d =
        -fderiv ℝ ℓF (t, Zt t i) ((0 : ℝ), (d, (0 : Pos))) := hdz
    have hsame' : Fi = particleForce e.Kε (Zt t) i := hsame i
    have hxx : (Zt t i).1 = (Φ t Z₀ i).1 := hx_t i
    have hdd : (Zt t i).2 - (Φ t Z₀ i).2 = d := rfl
    simp only [hψc, hdd]
    simp only [inner_add_left, inner_sub_left, inner_sub_right, inner_add_right]
    rw [← hxx]
    simp only [hdz', hsame'.symm]
    ring
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => key i)
  have hfun : (fun s => e.T1of s (Φ s Z₀) (Zt s)) = fun s => ∑ i : Fin N,
      (Real.log (e.g s (Φ s Z₀ i)) - Real.log (e.g s (Zt s i)) +
        inner ℝ (score e.g s (Zt s i)) ((Zt s i).2 - (Φ s Z₀ i).2)) := rfl
  rw [hfun]
  refine hsum.congr_deriv ?_
  unfold PairEnv.taylorRHS longRcal
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

/-- `∑_i B_i (|e_i| + B_i) ≪ p` (rev3 L1293-1305; B.4.11). -/
def BiEiStatement : Prop :=
  PairFixedTimeShift fun N _ c₁ Cb _ _ CA e t Zn =>
    ∀ ev : Fin N → Pos, e.ResidualEq N t Zn ev →
      ∑ i, e.Bi Cb N t Zn i * (‖ev i‖ + e.Bi Cb N t Zn i) ≤ CA * lScale N ^ (-c₁) * pLong e.β e.κ N

/-- rev3 L1293-1305 (B.4.11). Route: split `Y` at `r = L^{-10}`, Bernstein, `eq:two`, `eq:bj`.
Proof: `|e_i| ≲_A r + N⁻¹ ∑_{k≠i} |K^r - K^m|_{ik} + B_i/m` (`ei_split_bound`); after
multiplication by `B_i` and summation this majorant is `≪ p` (`bi_majorant_small`); and
`∑ B_i² ≪ p` (`bi_sq_small`, `eq:quadrows`). -/
theorem Bi_ei_small : BiEiStatement := by
  have h1 : PairFixedTimeShift fun N _ c₁ Cb _ _ CA (e : PairEnv) t Zn =>
      ∀ ev : Fin N → Pos, e.ResidualEq N t Zn ev →
        ∑ i, e.Bi Cb N t Zn i * ‖ev i‖ ≤ CA * lScale N ^ (-c₁) * pLong e.β e.κ N := by
    refine taylor_pfts_two
      (P := fun N _ Cb CA (e : PairEnv) t Zn => ∀ ev : Fin N → Pos, e.ResidualEq N t Zn ev →
        ∀ i, ‖ev i‖ ≤
          CA * (rTaylor N + e.midRow N Zn i + e.Bi Cb N t Zn i / mLong e.β e.κ N))
      (Q := fun N c₁ Cb CA (e : PairEnv) t Zn =>
        ∑ i, e.Bi Cb N t Zn i *
            (rTaylor N + e.midRow N Zn i + e.Bi Cb N t Zn i / mLong e.β e.κ N) ≤
          CA * lScale N ^ (-c₁) * pLong e.β e.κ N)
      (R := fun N c₁ Cb CA (e : PairEnv) t Zn => ∀ ev : Fin N → Pos, e.ResidualEq N t Zn ev →
        ∑ i, e.Bi Cb N t Zn i * ‖ev i‖ ≤ CA * lScale N ^ (-c₁) * pLong e.β e.κ N)
      ei_split_bound bi_majorant_small ?_
    intro ω T β c C₀ κ χ W n fin ϕ Cg hD c₁ c₂ hc₁ hc₂
    refine ⟨c₂, hc₂, fun Cb hCb CA₁ CA₂ => ⟨|CA₁| * |CA₂|, 1,
      fun f φ N Kε hS hN t ht Zn hP hQ ev hev => ?_⟩⟩
    set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩ with he
    have hm := mLong_pos' β κ hN
    have hr0 : 0 ≤ rTaylor N := Real.rpow_nonneg (lScale_pos' hN).le _
    have hB0 : ∀ i, 0 ≤ e.Bi Cb N t Zn i := fun i => by
      show 0 ≤ ∑ k ∈ Finset.univ.erase i, e.Bik Cb N t (Zn i) (Zn k)
      exact Finset.sum_nonneg fun k _ => PairEnv.Bik_nonneg e hCb.le (N := N) hm.le t _ _
    have hmaj0 : ∀ i, 0 ≤ rTaylor N + e.midRow N Zn i + e.Bi Cb N t Zn i / mLong β κ N := by
      intro i
      have : 0 ≤ e.midRow N Zn i := by
        unfold PairEnv.midRow
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      have := div_nonneg (hB0 i) hm.le
      linarith
    have hL : 0 ≤ lScale N ^ (-c₂) * pLong β κ N :=
      mul_nonneg (Real.rpow_nonneg (lScale_pos' hN).le _)
        (Real.rpow_nonneg (lScale_pos' hN).le _)
    calc ∑ i, e.Bi Cb N t Zn i * ‖ev i‖
        ≤ ∑ i, |CA₁| * (e.Bi Cb N t Zn i *
            (rTaylor N + e.midRow N Zn i + e.Bi Cb N t Zn i / mLong β κ N)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h := (hP ev hev i).trans
            (mul_le_mul_of_nonneg_right (le_abs_self CA₁) (hmaj0 i))
          have := mul_le_mul_of_nonneg_left h (hB0 i)
          linarith
      _ = |CA₁| * ∑ i, e.Bi Cb N t Zn i *
            (rTaylor N + e.midRow N Zn i + e.Bi Cb N t Zn i / mLong β κ N) := by
          rw [Finset.mul_sum]
      _ ≤ |CA₁| * (CA₂ * lScale N ^ (-c₂) * pLong β κ N) :=
          mul_le_mul_of_nonneg_left hQ (abs_nonneg _)
      _ ≤ |CA₁| * |CA₂| * lScale N ^ (-c₂) * pLong e.β e.κ N := by
          have := mul_le_mul_of_nonneg_right (le_abs_self CA₂) hL
          have h2 := mul_le_mul_of_nonneg_left this (abs_nonneg CA₁)
          calc |CA₁| * (CA₂ * lScale N ^ (-c₂) * pLong β κ N)
              = |CA₁| * (CA₂ * (lScale N ^ (-c₂) * pLong β κ N)) := by ring
            _ ≤ |CA₁| * (|CA₂| * (lScale N ^ (-c₂) * pLong β κ N)) := h2
            _ = _ := by ring
  refine taylor_pfts_two
    (P := fun N c₁ Cb CA (e : PairEnv) t Zn => ∀ ev : Fin N → Pos, e.ResidualEq N t Zn ev →
      ∑ i, e.Bi Cb N t Zn i * ‖ev i‖ ≤ CA * lScale N ^ (-c₁) * pLong e.β e.κ N)
    (Q := fun N c₁ Cb CA (e : PairEnv) t Zn =>
      ∑ i, e.Bi Cb N t Zn i ^ 2 ≤ CA * lScale N ^ (-c₁) * pLong e.β e.κ N)
    (R := fun N c₁ Cb CA (e : PairEnv) t Zn => ∀ ev : Fin N → Pos, e.ResidualEq N t Zn ev →
      ∑ i, e.Bi Cb N t Zn i * (‖ev i‖ + e.Bi Cb N t Zn i) ≤
        CA * lScale N ^ (-c₁) * pLong e.β e.κ N)
    h1 bi_sq_small ?_
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD c₁ c₂ hc₁ hc₂
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun Cb hCb CA₁ CA₂ => ⟨|CA₁| + |CA₂|, 1,
    fun f φ N Kε hS hN t ht Zn hP hQ ev hev => ?_⟩⟩
  have := taylor_add_small (lScale_one_le hN) (Real.rpow_nonneg (lScale_pos' hN).le _)
    (hP ev hev) hQ
  refine le_trans (le_of_eq ?_) this
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **`eq:replace`** (rev3 L1306-1311; B.4.11): `𝓡 + 𝔇_N T_1`, i.e. the right-hand side of
`taylor_identity` with `d = velocityShift(Z̃)` and `e` solving `eq:res`, is `-N⁻¹ ∑_{i<j} U^{K_ε}_t`
up to `≪ p`. -/
def ReplaceStatement : Prop :=
  PairFixedTimeShift fun N _ c₁ _ _ _ CA e t Zn =>
    ∀ ev : Fin N → Pos, e.ResidualEq N t Zn ev →
      |e.taylorRHS t Zn (e.dRow N t Zn) ev + (N : ℝ)⁻¹ * pairwiseSum (e.UEps t) Zn| ≤
        CA * lScale N ^ (-c₁) * pLong e.β e.κ N

/-- rev3 `eq:replace` (L1306-1311; B.4.11). Route: `Bi_ei_small`, `shift_domination`,
Lemma `disjoint` and `eq:canonical`. Proof: by `eq:canonical` (`canonical_decomposition`),
`𝓡(Z̃) + N⁻¹ ∑_{i<j} U^{K_ε}_t(z̃_i, z̃_j) = ∑_i ψ_t(z̃_i)·(E_t - (1 - 1/N) E^{K_ε})(x_i)`, which
costs `C_σ N^σ` (`σ = c/42`, so `N^σ = L^c ≤ L^{-c} p`); the last sum of the identity is bounded by
`‖∇ψ_t‖_∞ ∑_i (|e_i| + |d_i|)|d_i| ≤ C_σ N^σ (K/C_b)(1 + K/C_b) ∑_i B_i(|e_i| + B_i)`
(`eq:score`, `taylor_dom_rows`), which is `≪ p` by `Bi_ei_small`. Lemma `disjoint` enters only
through `Bi_ei_small`. -/
theorem replace_bound : ReplaceStatement := by
  refine taylor_pfts_one
    (P := fun N c₁ Cb CA (e : PairEnv) t Zn => ∀ ev : Fin N → Pos, e.ResidualEq N t Zn ev →
      ∑ i, e.Bi Cb N t Zn i * (‖ev i‖ + e.Bi Cb N t Zn i) ≤
        CA * lScale N ^ (-c₁) * pLong e.β e.κ N)
    (R := fun N c₁ _ CA (e : PairEnv) t Zn => ∀ ev : Fin N → Pos, e.ResidualEq N t Zn ev →
      |e.taylorRHS t Zn (e.dRow N t Zn) ev + (N : ℝ)⁻¹ * pairwiseSum (e.UEps t) Zn| ≤
        CA * lScale N ^ (-c₁) * pLong e.β e.κ N)
    Bi_ei_small ?_
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD c₁ hc₁
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hD.ω_mem, hD.T_pos, hD.β_mem, hD.c_pos, hD.κ_mem, hD.datum, hD.mollifier, hD.moll_const⟩
  obtain ⟨K, hK0, Nd, Hd⟩ := taylor_dom_rows hD
  obtain ⟨Ccan, Cσ, Hcan⟩ := canonical_decomposition ω T β c κ W n fin ϕ Cg hLD C₀
  obtain ⟨Cr, Cσr, Csα, hRD⟩ := referenceDensity_bounds hD.ω_mem hD.T_pos hD.datum hD.mollifier
    hD.moll_const
  set c₂ : ℝ := min c₁ 1 / 2 with hc₂
  have hmin0 : 0 < min c₁ 1 := lt_min hc₁ one_pos
  have hc₂0 : 0 < c₂ := by rw [hc₂]; positivity
  have h2c₁ : 2 * c₂ ≤ c₁ := by rw [hc₂]; linarith [min_le_left c₁ 1]
  have h2c1 : 2 * c₂ ≤ 1 := by rw [hc₂]; linarith [min_le_right c₁ 1]
  refine ⟨c₂, hc₂0, fun Cb hCb CA₁ => ?_⟩
  set σ' : ℝ := c₂ / 42 with hσ'
  have hσ'0 : 0 < σ' := by rw [hσ']; positivity
  set K' : ℝ := K / Cb with hK'
  have hK'0 : 0 ≤ K' := div_nonneg hK0 hCb.le
  refine ⟨|Cσ σ'| + |Cσr σ'| * (K' * (1 + K')) * |CA₁|, max Nd 2,
    fun f φ N Kε hS hN t ht Zn hP ev hev => ?_⟩
  have hNd : Nd ≤ N := (le_max_left _ _).trans hN
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hN1 : 1 ≤ N := by omega
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  obtain ⟨hcan1, -, -, hcan4⟩ := Hcan f φ hLS N hN2 Kε hS.kernel t ht
  obtain ⟨-, hψd, hRt⟩ := hRD f hS.sol hS.init φ hS.char N hN2
  have htT : t ∈ Set.Icc (-1 : ℝ) (T + 1) :=
    ⟨by linarith [ht.1], by linarith [ht.2, hD.T_pos]⟩
  have htT' : t ∈ Set.Ioo (-1 : ℝ) (T + 1) :=
    ⟨by linarith [ht.1], by linarith [ht.2, hD.T_pos]⟩
  obtain ⟨-, -, -, -, -, -, -, hsc, -⟩ := hRt t htT
  set g := referenceDensity ϕ Cg W fin φ N with hg
  set e : PairEnv := ⟨ω, β, κ, χ, f, g, φ, Kε⟩ with he
  -- scales
  have hL1 : 1 ≤ lScale N := lScale_one_le hN1
  have hL0 : 0 < lScale N := by linarith
  have hNσ : (N : ℝ) ^ σ' = lScale N ^ c₂ := by
    rw [lScale, ← Real.rpow_mul (Nat.cast_nonneg N)]; congr 1; rw [hσ']; ring
  have hLc0 : 0 ≤ lScale N ^ c₂ := Real.rpow_nonneg hL0.le _
  set Lψ : ℝ := |Cσr σ'| * lScale N ^ c₂ with hLψ
  have hLψ0 : 0 ≤ Lψ := mul_nonneg (abs_nonneg _) hLc0
  have hDψ : ∀ z : Phase, ‖fderiv ℝ (score g t) z‖ ≤ Lψ := fun z => by
    have h := hsc σ' hσ'0 z
    rw [hNσ] at h
    have := norm_nonneg (score g t z)
    calc _ ≤ Cσr σ' * lScale N ^ c₂ := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self _) hLc0
  have hdiff : ∀ z : Phase, DifferentiableAt ℝ (score g t) z := fun z =>
    (hψd t htT' z).comp z ((differentiableAt_const t).prodMk differentiableAt_id)
  -- the identity
  set S : ℝ := ∑ i, inner ℝ (score g t (Zn i))
    (selfField ω f t (Zn i).1 - (1 - (N : ℝ)⁻¹) • kernelField Kε g t (Zn i).1) with hSd
  set Q2 : ℝ := ∑ i, inner ℝ
    (fderiv ℝ (fun v : Pos => score g t ((Zn i).1, v)) (Zn i).2 (ev i) -
      fderiv ℝ (fun x : Pos => score g t (x, (Zn i).2)) (Zn i).1 (e.dRow N t Zn i))
    (e.dRow N t Zn i) with hQ2d
  have hid : e.taylorRHS t Zn (e.dRow N t Zn) ev + (N : ℝ)⁻¹ * pairwiseSum (e.UEps t) Zn =
      S + Q2 := by
    have h1 : e.taylorRHS t Zn (e.dRow N t Zn) ev = longRcal ω f g Kε t Zn + Q2 := rfl
    have h2 : pairwiseSum (e.UEps t) Zn = ∑ i, ∑ j ∈ Finset.Ioi i,
        UQ (vlasovMeasure g t) (score g t) Kε (Zn i) (Zn j) := rfl
    rw [h1, h2, hcan1 Zn]
    ring
  -- the two bounds
  have hSb : |S| ≤ |Cσ σ'| * lScale N ^ c₂ := by
    have := hcan4 σ' hσ'0 Zn
    rw [hNσ] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hLc0)
  have hm := mLong_pos' β κ hN1
  have hB0 : ∀ i, 0 ≤ e.Bi Cb N t Zn i := fun i => by
    show 0 ≤ ∑ k ∈ Finset.univ.erase i, e.Bik Cb N t (Zn i) (Zn k)
    exact Finset.sum_nonneg fun k _ => PairEnv.Bik_nonneg e hCb.le (N := N) hm.le t _ _
  have hterm : ∀ i, |inner ℝ
      (fderiv ℝ (fun v : Pos => score g t ((Zn i).1, v)) (Zn i).2 (ev i) -
        fderiv ℝ (fun x : Pos => score g t (x, (Zn i).2)) (Zn i).1 (e.dRow N t Zn i))
      (e.dRow N t Zn i)| ≤
        Lψ * (K' * (1 + K')) * (e.Bi Cb N t Zn i * (‖ev i‖ + e.Bi Cb N t Zn i)) := by
    intro i
    obtain ⟨hd, -⟩ := Hd f φ N Kε hS hNd t ht Cb hCb Zn i
    have hz : DifferentiableAt ℝ (score g t) ((Zn i).1, (Zn i).2) := hdiff (Zn i)
    have hv := taylor_partial_v_le hz (ev i)
    have hx := taylor_partial_x_le hz (e.dRow N t Zn i)
    have hDz := hDψ ((Zn i).1, (Zn i).2)
    set d := e.dRow N t Zn i with hdd
    set B := e.Bi Cb N t Zn i with hBd
    have hd' : ‖d‖ ≤ K' * B := hd
    have hA : ‖fderiv ℝ (fun v : Pos => score g t ((Zn i).1, v)) (Zn i).2 (ev i) -
        fderiv ℝ (fun x : Pos => score g t (x, (Zn i).2)) (Zn i).1 d‖ ≤
          Lψ * (‖ev i‖ + ‖d‖) := by
      refine (norm_sub_le _ _).trans ?_
      have h1 := mul_le_mul_of_nonneg_right hDz (norm_nonneg (ev i))
      have h2 := mul_le_mul_of_nonneg_right hDz (norm_nonneg d)
      linarith
    have hb := hB0 i
    have he0 := norm_nonneg (ev i)
    have hd0 := norm_nonneg d
    have hBd' : (‖ev i‖ + ‖d‖) * ‖d‖ ≤ K' * (1 + K') * (B * (‖ev i‖ + B)) := by
      have k1 : ‖ev i‖ * ‖d‖ ≤ ‖ev i‖ * (K' * B) := mul_le_mul_of_nonneg_left hd' he0
      have k2 : ‖d‖ * ‖d‖ ≤ (K' * B) * (K' * B) := mul_le_mul hd' hd' hd0 (by positivity)
      nlinarith [mul_nonneg hK'0 (mul_nonneg hK'0 (mul_nonneg hb he0)),
        mul_nonneg hK'0 (mul_nonneg hb hb)]
    calc _ ≤ ‖fderiv ℝ (fun v : Pos => score g t ((Zn i).1, v)) (Zn i).2 (ev i) -
          fderiv ℝ (fun x : Pos => score g t (x, (Zn i).2)) (Zn i).1 d‖ * ‖d‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ Lψ * (‖ev i‖ + ‖d‖) * ‖d‖ := mul_le_mul_of_nonneg_right hA hd0
      _ = Lψ * ((‖ev i‖ + ‖d‖) * ‖d‖) := by ring
      _ ≤ Lψ * (K' * (1 + K') * (B * (‖ev i‖ + B))) := mul_le_mul_of_nonneg_left hBd' hLψ0
      _ = _ := by ring
  have hQb : |Q2| ≤ Lψ * (K' * (1 + K')) *
      ∑ i, e.Bi Cb N t Zn i * (‖ev i‖ + e.Bi Cb N t Zn i) := by
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hterm i)
  -- exponents
  have hp0 : 0 ≤ pLong β κ N := Real.rpow_nonneg hL0.le _
  have ha1 : 1 ≤ aExp β κ := by
    have := (aZero_bounds hD.β_mem).1; unfold aExp; linarith [hD.κ_mem.1]
  have ex1 : lScale N ^ c₂ ≤ lScale N ^ (-c₂) * pLong β κ N := by
    unfold pLong
    rw [← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have ex2 : lScale N ^ c₂ * lScale N ^ (-c₁) ≤ lScale N ^ (-c₂) := by
    rw [← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hP' := (hP ev hev).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_abs_self CA₁) (Real.rpow_nonneg hL0.le _)) hp0)
  have hK'' : 0 ≤ K' * (1 + K') := by positivity
  rw [hid]
  calc |S + Q2| ≤ |S| + |Q2| := abs_add_le _ _
    _ ≤ |Cσ σ'| * lScale N ^ c₂ + Lψ * (K' * (1 + K')) *
          (|CA₁| * lScale N ^ (-c₁) * pLong β κ N) :=
        add_le_add hSb (hQb.trans (mul_le_mul_of_nonneg_left hP' (mul_nonneg hLψ0 hK'')))
    _ = |Cσ σ'| * lScale N ^ c₂ + |Cσr σ'| * (K' * (1 + K')) * |CA₁| *
          (lScale N ^ c₂ * lScale N ^ (-c₁)) * pLong β κ N := by
        rw [hLψ]; ring
    _ ≤ |Cσ σ'| * (lScale N ^ (-c₂) * pLong β κ N) + |Cσr σ'| * (K' * (1 + K')) * |CA₁| *
          lScale N ^ (-c₂) * pLong β κ N := by
        gcongr
    _ = (|Cσ σ'| + |Cσr σ'| * (K' * (1 + K')) * |CA₁|) * lScale N ^ (-c₂) *
          pLong e.β e.κ N := by ring

end CoulombCutoff
