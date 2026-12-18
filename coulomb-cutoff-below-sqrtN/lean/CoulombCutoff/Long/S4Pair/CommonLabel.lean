module

public import CoulombCutoff.Long.S4Pair.Taylor
public import CoulombCutoff.Long.S4Pair.CommonLabelAux

/-!
# rev3 §4.5: terms with a common label (node B.4.12)

Realises L1313-1362.  Along the shifted paths the derivative of `P^l_{ij}` is
`-U_{ij}/N + B^l_{ij} + g^l_{ij}·e_i + g^l_{ji}·e_j - h^l_{ij}·d_i - h^l_{ji}·d_j`
(`pair_derivative`; the leading term is independent of `l`).  Restricting the long position sum
`∑ w_i w_j h^τ_{ij}·d_i` and the long velocity sum `∑ w_i w_j g^τ_{ij}·e_i` (with `e_i` from
`eq:res`) first in `i, j`, then in `k`, to `𝒢`, and discarding the terms with a common label
(`j = k`, one-body), costs `≪ p` (`position_common_label`, `velocity_common_label`): what is left
are the two signed sums over distinct indices of `𝒢` (`tripleSum`).  (= rev4 A.S4.17.)

Lean form: `PairFixedTimeShift`, for every `ev` solving `eq:res` and every maximal row-good `𝒢`;
`d_{ik} = dPair`, `d_i = velocityShift` (§3 objects at the new variables), `e_i = ev i`, `C_{ik}`
as in `Defs`.  `pair_derivative` is an identity at a point of differentiability of `P^l_{ij}`,
`i ≠ j`, `l > 0`, assuming the continuity in time of `U` along the characteristics (G23).
Differs from the paper: the two claims are stated as the displayed reductions (printed in
prose: "restrict ... to 𝒢 ... we are left with two signed sums on distinct indices"); the sums over
`i ≠ j` are ordered.

Main declarations: `pair_derivative`, `PositionCommonStatement`, `VelocityCommonStatement`.
-/

@[expose] public section

namespace CoulombCutoff

/-- The derivative of `P^l_{ij}` along the shifted dynamics (rev3 L1313-1318; B.4.12), at a point
where `P^l` is jointly differentiable, `l > 0`, with the hypothesis that makes `D_0 P^l = -U_t/N + B^l`
("translating the integral gives", L1119-1120) valid: `u ↦ U_u(φ_{u,t} z̃_i, φ_{u,t} z̃_j)` is
continuous on a neighbourhood of `[t, t + l]` (G23; the Leibniz rule for
`N⁻¹ ∫_t^{t+l} (1 - (u - t)/l) U_u du` needs no more; the density bounds hold only on `[-1, T+1]`). The kernel `K_ε` is odd (`eq:core`), so `U = U^{K^τ}` and `P^l` are symmetric and
the derivative in the second variable is `g^l_{ji}, h^l_{ji}`. -/
theorem pair_derivative (e : PairEnv) (N : ℕ) (hN : 2 ≤ N) (hsol : IsClassicalVPSolution e.ω e.f)
    (hchar : IsVlasovCharacteristic e.ω e.f e.φ) {C₀ : ℝ}
    (hK : IsCutoffKernel e.ω (cutoffScale e.β N) C₀ e.Kε) (l : ℝ) (hl : 0 < l) (t : ℝ)
    (Zn : Config N) (ev : Fin N → Pos) (i j : Fin N) (hij : i ≠ j)
    (hd : DifferentiableAt ℝ (fun q : ℝ × Config N => e.primP N l q.1 (q.2 i) (q.2 j)) (t, Zn))
    (hU : ∃ δ > 0, ContinuousOn
      (fun u => e.ctx.Ukernel (e.Ktau N) u (e.φ u t (Zn i)) (e.φ u t (Zn j)))
      (Set.Ioo (t - δ) (t + l + δ))) :
    e.DNew N (fun s Y => e.primP N l s (Y i) (Y j)) t Zn ev =
      -(e.ctx.Ukernel (e.Ktau N) t (Zn i) (Zn j)) / N + e.primB N l t (Zn i) (Zn j) +
        inner ℝ (e.gP N l t (Zn i) (Zn j)) (ev i) + inner ℝ (e.gP N l t (Zn j) (Zn i)) (ev j) -
        inner ℝ (e.hP N l t (Zn i) (Zn j)) (e.dRow N t Zn i) -
        inner ℝ (e.hP N l t (Zn j) (Zn i)) (e.dRow N t Zn j) := by
  classical
  set Q : ℝ × Phase × Phase → ℝ := fun p => e.primP N l p.1 p.2.1 p.2.2 with hQ
  set f : ℝ × Config N → ℝ := fun q => e.primP N l q.1 (q.2 i) (q.2 j) with hf
  -- `Q` is differentiable at `(t, Zn i, Zn j)`
  set ι : ℝ × Phase × Phase → ℝ × Config N := fun p =>
    (p.1, fun k => if k = i then p.2.1 else if k = j then p.2.2 else Zn k) with hι
  have hιd : Differentiable ℝ ι := by
    refine differentiable_fst.prodMk (differentiable_pi.2 fun k => ?_)
    by_cases hki : k = i
    · subst hki
      simp only [ite_true]
      exact differentiable_fst.comp differentiable_snd
    · by_cases hkj : k = j
      · subst hkj
        simp only [hki, ite_false, ite_true]
        exact differentiable_snd.comp differentiable_snd
      · simp only [hki, hkj, ite_false]
        exact differentiable_const _
  have hι0 : ι (t, Zn i, Zn j) = (t, Zn) := by
    refine Prod.ext rfl (funext fun k => ?_)
    by_cases hki : k = i
    · subst hki; simp [hι]
    · by_cases hkj : k = j
      · subst hkj; simp [hι, hki]
      · simp [hι, hki, hkj]
  have hQf : Q = f ∘ ι := by
    funext p
    simp [hQ, hf, hι, hij.symm]
  have hQd : DifferentiableAt ℝ Q (t, Zn i, Zn j) := by
    rw [hQf]
    have : DifferentiableAt ℝ f (ι (t, Zn i, Zn j)) := by rw [hι0]; exact hd
    exact this.comp _ (hιd _)
  -- `f = Q ∘ π`
  set π : ℝ × Config N →L[ℝ] ℝ × Phase × Phase :=
    (ContinuousLinearMap.fst ℝ ℝ (Config N)).prod
      (((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Config N))).prod
        ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ ℝ (Config N)))) with hπ
  have hfQ : f = Q ∘ π := rfl
  have hDf : fderiv ℝ f (t, Zn) = (fderiv ℝ Q (t, Zn i, Zn j)).comp π := by
    rw [hfQ]
    exact (hQd.hasFDerivAt.comp (t, Zn) π.hasFDerivAt).fderiv
  have hDN : e.DNew N (fun s Y => e.primP N l s (Y i) (Y j)) t Zn ev =
      fderiv ℝ Q (t, Zn i, Zn j) ((1 : ℝ), e.shiftedVel N t Zn ev i, e.shiftedVel N t Zn ev j) := by
    unfold PairEnv.DNew
    show fderiv ℝ f (t, Zn) _ = _
    rw [hDf]
    rfl
  -- the leading term
  have hc : ∀ z : Phase, HasDerivAt (fun h => e.φ (t + h) t z)
      (z.2, selfField e.ω e.f t z.1) 0 := fun z => by
    have h0 : HasDerivAt (fun r => e.φ r t z) (z.2, selfField e.ω e.f t z.1) (t + 0) := by
      rw [add_zero]
      simpa [hchar.self] using hchar.deriv t z t
    exact h0.comp_const_add t 0
  have hQp : HasDerivAt (fun h : ℝ => (t + h, e.φ (t + h) t (Zn i), e.φ (t + h) t (Zn j)))
      (1, ((Zn i).2, selfField e.ω e.f t (Zn i).1),
        ((Zn j).2, selfField e.ω e.f t (Zn j).1)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add t).prodMk ((hc _).prodMk (hc _))
  have hQ0 : HasFDerivAt Q (fderiv ℝ Q (t, Zn i, Zn j))
      (t + 0, e.φ (t + 0) t (Zn i), e.φ (t + 0) t (Zn j)) := by
    rw [add_zero, hchar.self, hchar.self]; exact hQd.hasFDerivAt
  have hlead : fderiv ℝ Q (t, Zn i, Zn j) ((1 : ℝ), ((Zn i).2, selfField e.ω e.f t (Zn i).1),
      ((Zn j).2, selfField e.ω e.f t (Zn j).1)) =
      -(e.ctx.Ukernel (e.Ktau N) t (Zn i) (Zn j)) / N + e.primB N l t (Zn i) (Zn j) := by
    have h1 := hQ0.comp_hasDerivAt 0 hQp
    have h2 := e.comm_primP_leibniz N hsol hchar l hl t (Zn i) (Zn j) hU
    exact h1.unique h2
  -- the partial derivatives
  have hQd1 : DifferentiableAt ℝ Q (t, ((Zn i).1, (Zn i).2), Zn j) := hQd
  have hQd2 : DifferentiableAt ℝ Q (t, Zn i, ((Zn j).1, (Zn j).2)) := hQd
  have hig : ∀ (F : Pos → ℝ) (x w : Pos), inner ℝ (gradient F x) w = fderiv ℝ F x w :=
    fun F x w => by rw [gradient, InnerProductSpace.toDual_symm_apply]
  have gv1 : ∀ w : Pos, fderiv ℝ Q (t, Zn i, Zn j) ((0 : ℝ), (((0 : Pos), w), (0 : Phase))) =
      inner ℝ (e.gP N l t (Zn i) (Zn j)) w := fun w => by
    rw [← comm_slice_v1 Q t (Zn i).1 (Zn i).2 (Zn j) hQd1 w]
    exact (hig _ _ _).symm
  have gx1 : ∀ w : Pos, fderiv ℝ Q (t, Zn i, Zn j) ((0 : ℝ), ((w, (0 : Pos)), (0 : Phase))) =
      inner ℝ (e.hP N l t (Zn i) (Zn j)) w := fun w => by
    rw [← comm_slice_x1 Q t (Zn i).1 (Zn i).2 (Zn j) hQd1 w]
    exact (hig _ _ _).symm
  have gv2 : ∀ w : Pos, fderiv ℝ Q (t, Zn i, Zn j) ((0 : ℝ), ((0 : Phase), ((0 : Pos), w))) =
      inner ℝ (e.gP N l t (Zn j) (Zn i)) w := fun w => by
    rw [← comm_slice_v2 Q t (Zn i) (Zn j).1 (Zn j).2 hQd2 w]
    have : (fun u : Pos => Q (t, Zn i, ((Zn j).1, u))) =
        fun u => e.primP N l t ((Zn j).1, u) (Zn i) := funext fun u =>
      e.comm_primP_symm hK N l t _ _
    rw [this]
    exact (hig _ _ _).symm
  have gx2 : ∀ w : Pos, fderiv ℝ Q (t, Zn i, Zn j) ((0 : ℝ), ((0 : Phase), (w, (0 : Pos)))) =
      inner ℝ (e.hP N l t (Zn j) (Zn i)) w := fun w => by
    rw [← comm_slice_x2 Q t (Zn i) (Zn j).1 (Zn j).2 hQd2 w]
    have : (fun u : Pos => Q (t, Zn i, (u, (Zn j).2))) =
        fun u => e.primP N l t (u, (Zn j).2) (Zn i) := funext fun u =>
      e.comm_primP_symm hK N l t _ _
    rw [this]
    exact (hig _ _ _).symm
  have hvec : ((1 : ℝ), e.shiftedVel N t Zn ev i, e.shiftedVel N t Zn ev j) =
      (1, ((Zn i).2, selfField e.ω e.f t (Zn i).1),
        ((Zn j).2, selfField e.ω e.f t (Zn j).1)) +
      ((((0 : ℝ), ((-e.dRow N t Zn i, (0 : Pos)), (0 : Phase))) +
        ((0 : ℝ), (((0 : Pos), ev i), (0 : Phase)))) +
        (((0 : ℝ), ((0 : Phase), (-e.dRow N t Zn j, (0 : Pos)))) +
        ((0 : ℝ), ((0 : Phase), ((0 : Pos), ev j))))) := by
    refine Prod.ext (by simp) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
    · simp [PairEnv.shiftedVel]; abel
    · simp [PairEnv.shiftedVel]
    · simp [PairEnv.shiftedVel]; abel
    · simp [PairEnv.shiftedVel]
  have hneg1 : fderiv ℝ Q (t, Zn i, Zn j) ((0 : ℝ), ((-e.dRow N t Zn i, (0 : Pos)), (0 : Phase))) =
      -fderiv ℝ Q (t, Zn i, Zn j) ((0 : ℝ), ((e.dRow N t Zn i, (0 : Pos)), (0 : Phase))) := by
    rw [← map_neg]; congr 1; simp
  have hneg2 : fderiv ℝ Q (t, Zn i, Zn j) ((0 : ℝ), ((0 : Phase), (-e.dRow N t Zn j, (0 : Pos)))) =
      -fderiv ℝ Q (t, Zn i, Zn j) ((0 : ℝ), ((0 : Phase), (e.dRow N t Zn j, (0 : Pos)))) := by
    rw [← map_neg]; congr 1; simp
  rw [hDN, hvec, map_add, hlead, map_add, map_add, map_add, hneg1, hneg2, gv1, gx1, gv2, gx2]
  ring

/-- Position terms: `∑_{i≠j} w_i w_j h^τ_{ij}·d_i` is, up to `≪ p`, the signed sum
`∑_{i,j,k ∈ 𝒢 distinct} h^τ_{ij}·d_{ik}` (rev3 L1319-1333, L1352-1358; B.4.12). 
Restricted to `σ ≤ c₁` like `SecondMomentStatement` (orchestrator restatement, DEVLOG 2026-12-18).-/
def PositionCommonStatement : Prop :=
  PairFixedTimeShift fun N σ c₁ _ _ _ CA e t Zn =>
    σ ≤ c₁ →
    ∀ ev : Fin N → Pos, e.ResidualEq N t Zn ev →
    ∀ 𝒢 : Finset (Fin N), IsMaximalRowGood e N t Zn σ 𝒢 →
      |∑ i, ∑ j ∈ Finset.univ.erase i, e.weight N t Zn i * e.weight N t Zn j *
            inner ℝ (e.hP N (tauLong e.β e.κ N) t (Zn i) (Zn j)) (e.dRow N t Zn i) -
        tripleSum 𝒢 (fun i j k => inner ℝ (e.hP N (tauLong e.β e.κ N) t (Zn i) (Zn j))
            (e.dik N t (Zn i) (Zn k)))| ≤
        CA * lScale N ^ (-c₁) * pLong e.β e.κ N

/-- rev3 L1319-1333, L1352-1358 (B.4.12). Route: `eq:active`, `eq:bj`, `eq:two`, Lemma `disjoint`. -/
theorem position_common_label : PositionCommonStatement := by
  sorry

/-- Velocity terms: `∑_{i≠j} w_i w_j g^τ_{ij}·e_i` is, up to `≪ p`, the signed sum
`∑_{i,j,k ∈ 𝒢 distinct} g^τ_{ij}·C_{ik}` (rev3 L1334-1362; B.4.12). 
Restricted to `σ ≤ c₁` like `SecondMomentStatement` (orchestrator restatement, DEVLOG 2026-12-18).-/
def VelocityCommonStatement : Prop :=
  PairFixedTimeShift fun N σ c₁ _ _ _ CA e t Zn =>
    σ ≤ c₁ →
    ∀ ev : Fin N → Pos, e.ResidualEq N t Zn ev →
    ∀ 𝒢 : Finset (Fin N), IsMaximalRowGood e N t Zn σ 𝒢 →
      |∑ i, ∑ j ∈ Finset.univ.erase i, e.weight N t Zn i * e.weight N t Zn j *
            inner ℝ (e.gP N (tauLong e.β e.κ N) t (Zn i) (Zn j)) (ev i) -
        tripleSum 𝒢 (fun i j k => inner ℝ (e.gP N (tauLong e.β e.κ N) t (Zn i) (Zn j))
            (e.Cik N t Zn i k))| ≤
        CA * lScale N ^ (-c₁) * pLong e.β e.κ N

/-- rev3 L1334-1362 (B.4.12). Route: substitute `eq:res`, `eq:active`, `eq:bj`, `eq:two`. -/
theorem common_label_long : VelocityCommonStatement := by
  sorry

end CoulombCutoff
