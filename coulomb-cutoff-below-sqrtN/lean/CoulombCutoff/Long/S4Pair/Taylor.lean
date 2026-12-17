module

public import CoulombCutoff.Long.S4Pair.R
public import CoulombCutoff.Long.S4Pair.TaylorAux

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
`eq:quadrows`. -/
theorem taylor_remainder_bound : T1BoundStatement := by
  sorry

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

/-- rev3 L1293-1305 (B.4.11). Route: split `Y` at `r = L^{-10}`, Bernstein, `eq:two`, `eq:bj`. -/
theorem Bi_ei_small : BiEiStatement := by
  sorry

/-- **`eq:replace`** (rev3 L1306-1311; B.4.11): `𝓡 + 𝔇_N T_1`, i.e. the right-hand side of
`taylor_identity` with `d = velocityShift(Z̃)` and `e` solving `eq:res`, is `-N⁻¹ ∑_{i<j} U^{K_ε}_t`
up to `≪ p`. -/
def ReplaceStatement : Prop :=
  PairFixedTimeShift fun N _ c₁ _ _ _ CA e t Zn =>
    ∀ ev : Fin N → Pos, e.ResidualEq N t Zn ev →
      |e.taylorRHS t Zn (e.dRow N t Zn) ev + (N : ℝ)⁻¹ * pairwiseSum (e.UEps t) Zn| ≤
        CA * lScale N ^ (-c₁) * pLong e.β e.κ N

/-- rev3 `eq:replace` (L1306-1311; B.4.11). Route: `Bi_ei_small`, `shift_domination`,
Lemma `disjoint` and `eq:canonical`. -/
theorem replace_bound : ReplaceStatement := by
  sorry

end CoulombCutoff
