module

public import CoulombCutoff.Long.S4Pair.Taylor
public import CoulombCutoff.Long.S4Pair.CommonLabelAux
public import CoulombCutoff.Long.S4Pair.CommonLabelSumAux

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

Proof of the two reductions: the deterministic reduction `cl_generic` and the leaves
`cl_pos_repeated`, `cl_vel_repeated`, `cl_vel_residual` (`CommonLabelSumAux.lean`).

Main declarations: `pair_derivative`, `PositionCommonStatement`, `VelocityCommonStatement`,
`position_common_label`, `common_label_long`.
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

/-- rev3 L1319-1333, L1352-1358 (B.4.12). Route: `eq:active`, `eq:bj`, `eq:two`, Lemma `disjoint`.
Proof: `c₁ = min(c_P, κ/8)`; on the events of `eq:active` (`active_and_omission_long`),
`eq:rowsB` (`rowsB_bound`) and of the leaf `cl_pos_repeated` (one exceptional set at parameter
`A`, `each_paramExc_union`), the deterministic reduction `cl_generic` with `F = h^τ`, `D = d`,
the row bound `D_0 M L^σ` of `|h^τ|`, `|d_{ik}| ≤ K B_{ik}` (`shift_domination`), the row and
column bounds `K B_i ≼ m M_1` of `|d|` (`B` symmetric) and `|𝒢ᶜ| ≼ p L^σ` give
`≼ p L^{3σ} D_0 M m M_1 + L^{-c_P} p ≤ C L^{-c₁} p` (`cl_pos_numerics`, `σ ≤ κ/8`). -/
theorem position_common_label : PositionCommonStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hD.ω_mem, hD.T_pos, hD.β_mem, hD.c_pos, hD.κ_mem, hD.datum, hD.mollifier, hD.moll_const⟩
  have hβ := hD.β_mem
  have hκ := hD.κ_mem.1
  obtain ⟨cA, -, HA⟩ := active_and_omission_long ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨cP, hcP, HP⟩ := cl_pos_repeated ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨Cd, Nd, Hd⟩ := shift_domination ω T β c κ W n fin ϕ Cg hLD χ hD.profile C₀
  refine ⟨min cP (κ / 8), lt_min hcP (by linarith), fun Cb hCb σ hσ => ?_⟩
  obtain ⟨_, HA⟩ := HA Cb hCb σ hσ
  obtain ⟨_, HP⟩ := HP Cb hCb σ hσ
  refine ⟨0, fun A hA C₁ C₂ hC₁ => ?_⟩
  obtain ⟨CAa, Na, HA⟩ := HA (A + 1 + 1) (by linarith) C₁ C₂ hC₁
  obtain ⟨CAp, Np, HP⟩ := HP (A + 1 + 1) (by linarith) C₁ C₂ hC₁
  obtain ⟨c₀, -, HR⟩ := rowsB_bound ω T β c κ W n fin ϕ Cg hLD χ hD.profile Cb hCb C₁ C₂ hC₁
  obtain ⟨Cσ, NR, HR⟩ := HR σ hσ (A + 1) (by linarith)
  set K : ℝ := |Cd| / Cb with hK
  have hK0 : 0 ≤ K := div_nonneg (abs_nonneg _) hCb.le
  refine ⟨3 * |CAa| ^ 2 * (K * |Cσ|) + |CAp|, max (max Na Np) (max NR (max Nd 1)),
    fun f φ N Kε ob hS hN t ht => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNa, hNp⟩, hNR, hNd, hN1⟩ := hN
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  have hRB := HR f φ hLS N hNR t ht
  unfold ParamExceptionalAt at hRB
  refine each_paramExc_union hβ hκ hN1 ?_ hRB
    (each_paramExc_union hβ hκ hN1 subset_rfl (HA f φ N Kε ob hS hNa t ht)
      (HP f φ N Kε ob hS hNp t ht))
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  rintro Z ⟨hO, hZ⟩
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hcon
  obtain ⟨hR', hA', hP'⟩ := hcon
  have hRB' := not_not.1 fun h => hR' ⟨hO, h⟩
  have hAct := not_not.1 fun h => hA' ⟨hO, h⟩
  have hRep := not_not.1 fun h => hP' ⟨hO, h⟩
  refine hZ fun hσc ev _ 𝒢 h𝒢 => ?_
  have hσ8 : σ ≤ κ / 8 := hσc.trans (min_le_right _ _)
  -- scales
  set L := lScale N with hLd
  set p := pLong β κ N with hpd
  set m := mLong β κ N with hmd
  have hL1 : 1 ≤ L := lScale_one_le hN1
  have hL0 : 0 < L := by linarith
  have hp0 : 0 ≤ p := (Real.rpow_pos_of_pos hL0 _).le
  have hm : 0 < m := mLong_pos' β κ hN1
  have hLσ : 0 ≤ L ^ σ := Real.rpow_nonneg hL0.le _
  have hD0 : 0 ≤ D0Long κ N := Real.rpow_nonneg hL0.le _
  have hM : 0 ≤ MLong β N := by unfold MLong cutoffScale; positivity
  have hM1 : 0 ≤ M1Long β N := Real.rpow_nonneg hL0.le _
  -- the active bounds
  obtain ⟨hcard, hwG, hrowA, -⟩ := hAct 𝒢 h𝒢
  -- the domination `|d_{ik}| ≤ K B_{ik}`
  have hBik0 : ∀ z z', 0 ≤ e.Bik Cb N t z z' := fun z z' =>
    PairEnv.Bik_nonneg e hCb.le (N := N) hm.le t z z'
  have hdom : ∀ z z' : Phase, ‖e.dik N t z z'‖ ≤ K * e.Bik Cb N t z z' := by
    intro z z'
    have h1 : ‖e.dik N t z z'‖ + m * ‖e.Aik N t z z'‖ ≤
        e.sctx.bPair Cd (cutoffScale β N) N (mLong β κ N) t z z' :=
      (Hd f φ hLS N hNd Kε hS.kernel t ht z z').1
    rw [e.each_bPair_rescale hCb.ne' Cd N t z z'] at h1
    have h2 : Cd / Cb * e.Bik Cb N t z z' ≤ K * e.Bik Cb N t z z' :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self _) hCb.le)
        (hBik0 z z')
    have h3 : 0 ≤ m * ‖e.Aik N t z z'‖ := by positivity
    linarith
  have hBrow : ∀ i, e.Bi Cb N t Z i ≤ |Cσ| * L ^ σ * (m * M1Long β N) := fun i =>
    (hRB'.1 i).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) hLσ) (by positivity))
  set Q : ℝ := K * (|Cσ| * L ^ σ * (m * M1Long β N)) with hQd
  have hQ0 : 0 ≤ Q := by positivity
  have hDrow : ∀ i, ∑ k ∈ Finset.univ.erase i, ‖e.dik N t (Z i) (Z k)‖ ≤ Q := by
    intro i
    calc ∑ k ∈ Finset.univ.erase i, ‖e.dik N t (Z i) (Z k)‖ ≤
        ∑ k ∈ Finset.univ.erase i, K * e.Bik Cb N t (Z i) (Z k) :=
          Finset.sum_le_sum fun k _ => hdom _ _
      _ = K * e.Bi Cb N t Z i := (Finset.mul_sum _ _ _).symm
      _ ≤ Q := mul_le_mul_of_nonneg_left (hBrow i) hK0
  have hDcol : ∀ k, k ∉ 𝒢 → ∑ i ∈ 𝒢, ‖e.dik N t (Z i) (Z k)‖ ≤ Q := by
    intro k hk
    have hsub : 𝒢 ⊆ Finset.univ.erase k := fun i hi =>
      Finset.mem_erase.2 ⟨fun h => hk (h ▸ hi), Finset.mem_univ _⟩
    calc ∑ i ∈ 𝒢, ‖e.dik N t (Z i) (Z k)‖ ≤ ∑ i ∈ 𝒢, K * e.Bik Cb N t (Z k) (Z i) :=
          Finset.sum_le_sum fun i _ => by
            rw [show e.Bik Cb N t (Z k) (Z i) = e.Bik Cb N t (Z i) (Z k) from
              AvgCtx.bPair_symm _ _ _ _ _ _ _ _]
            exact hdom _ _
      _ ≤ ∑ i ∈ Finset.univ.erase k, K * e.Bik Cb N t (Z k) (Z i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ =>
            mul_nonneg hK0 (hBik0 _ _)
      _ = K * e.Bi Cb N t Z k := (Finset.mul_sum _ _ _).symm
      _ ≤ Q := mul_le_mul_of_nonneg_left (hBrow k) hK0
  -- the reduction
  set R : ℝ := |CAa| * L ^ σ * (D0Long κ N * MLong β N) with hRd
  have hR0 : 0 ≤ R := by positivity
  have hw : ∀ i, 0 ≤ e.weight N t Z i ∧ e.weight N t Z i ≤ 1 := fun i =>
    hD.profile.mem_Icc_fixedCore _
  have hgen := cl_generic 𝒢 (fun i => e.weight N t Z i)
    (fun i j => e.hP N (tauLong β κ N) t (Z i) (Z j)) (fun i k => e.dik N t (Z i) (Z k))
    hR0 hQ0 (fun i => (hw i).1) (fun i => (hw i).2) hwG
    (fun i hi => ((hrowA i hi).2.1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) hLσ) (by positivity)))
    (fun i _ => hDrow i) hDcol hRep
  refine (le_of_eq_of_le ?_ hgen).trans ?_
  · rfl
  -- numerics
  have hcard' : ((𝒢ᶜ.card : ℕ) : ℝ) ≤ |CAa| * L ^ σ * p :=
    hcard.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hLσ) hp0)
  have hnum := cl_pos_numerics hβ hκ hN1 hσ8
  have hc₁ : L ^ (-(κ / 8)) ≤ L ^ (-min cP (κ / 8)) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg (min_le_right _ _))
  have hcP' : L ^ (-cP) ≤ L ^ (-min cP (κ / 8)) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg (min_le_left _ _))
  have hX : 2 * R * Q + R * Q = 3 * |CAa| * (K * |Cσ|) *
      (L ^ σ * L ^ σ * (D0Long κ N * MLong β N * (m * M1Long β N))) := by
    rw [hRd, hQd]; ring
  have hY : ((𝒢ᶜ.card : ℕ) : ℝ) * (2 * R * Q + R * Q) ≤
      3 * |CAa| ^ 2 * (K * |Cσ|) * L ^ (-min cP (κ / 8)) * p := by
    rw [hX]
    calc ((𝒢ᶜ.card : ℕ) : ℝ) * (3 * |CAa| * (K * |Cσ|) *
          (L ^ σ * L ^ σ * (D0Long κ N * MLong β N * (m * M1Long β N)))) ≤
        (|CAa| * L ^ σ * p) * (3 * |CAa| * (K * |Cσ|) *
          (L ^ σ * L ^ σ * (D0Long κ N * MLong β N * (m * M1Long β N)))) :=
          mul_le_mul_of_nonneg_right hcard' (by positivity)
      _ = 3 * |CAa| ^ 2 * (K * |Cσ|) * p *
          (L ^ σ * L ^ σ * L ^ σ * (D0Long κ N * MLong β N * (m * M1Long β N))) := by ring
      _ ≤ 3 * |CAa| ^ 2 * (K * |Cσ|) * p * L ^ (-min cP (κ / 8)) :=
          mul_le_mul_of_nonneg_left (hnum.trans hc₁) (by positivity)
      _ = _ := by ring
  have hZ' : CAp * L ^ (-cP) * p ≤ |CAp| * L ^ (-min cP (κ / 8)) * p :=
    mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self _) hcP'
      (Real.rpow_nonneg hL0.le _) (abs_nonneg _)) hp0
  calc ((𝒢ᶜ.card : ℕ) : ℝ) * (2 * R * Q + R * Q) + CAp * L ^ (-cP) * p ≤
      3 * |CAa| ^ 2 * (K * |Cσ|) * L ^ (-min cP (κ / 8)) * p +
        |CAp| * L ^ (-min cP (κ / 8)) * p := add_le_add hY hZ'
    _ = _ := by ring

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

/-- rev3 L1334-1362 (B.4.12). Route: substitute `eq:res`, `eq:active`, `eq:bj`, `eq:two`.
Proof: `c₁ = min(c_2, c_3, κ/8)`; substitute `e_i = ∑_{k≠i} C_{ik} + R^*_i` (`ResidualEq`).  The
`C` part is the deterministic reduction `cl_generic` (`F = g^τ`, `D = C`; row bound `D_0 τ M L^σ`
of `|g^τ|`, row and `𝒢`-column bounds `D_0 A_* L^σ` of `|C|`, all from `eq:active`), with the
repeated partner bounded by the leaf `cl_vel_repeated`; the `R^*` part is bounded by `eq:each`
(`ei_row_bounds`) and the leaf `cl_vel_residual`; the omitted labels cost
`≼ p L^{3σ} D_0² τ M A_* ≤ L^{-κ/8} p` (`cl_vel_numerics`). -/
theorem common_label_long : VelocityCommonStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD
  have hβ := hD.β_mem
  have hκ := hD.κ_mem.1
  obtain ⟨cA, -, HA⟩ := active_and_omission_long ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨cE, -, HE⟩ := ei_row_bounds ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨c2, hc2, H2⟩ := cl_vel_repeated ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨c3, hc3, H3⟩ := cl_vel_residual ω T β c C₀ κ χ W n fin ϕ Cg hD
  set c₁ : ℝ := min (min c2 c3) (κ / 8) with hc₁d
  refine ⟨c₁, lt_min (lt_min hc2 hc3) (by linarith), fun Cb hCb σ hσ => ?_⟩
  obtain ⟨_, HA⟩ := HA Cb hCb σ hσ
  obtain ⟨_, HE⟩ := HE Cb hCb σ hσ
  obtain ⟨_, H2⟩ := H2 Cb hCb σ hσ
  obtain ⟨_, H3⟩ := H3 Cb hCb σ hσ
  refine ⟨0, fun A hA C₁ C₂ hC₁ => ?_⟩
  obtain ⟨CAa, Na, HA⟩ := HA (A + 1) (by linarith) C₁ C₂ hC₁
  obtain ⟨CAe, Ne, HE⟩ := HE (A + 1 + 1) (by linarith) C₁ C₂ hC₁
  obtain ⟨CA2, N2, H2⟩ := H2 (A + 1 + 1 + 1) (by linarith) C₁ C₂ hC₁
  obtain ⟨CA3, N3, H3⟩ := H3 (A + 1 + 1 + 1) (by linarith) C₁ C₂ hC₁
  refine ⟨3 * |CAa| ^ 3 + |CA2| + |CAe| * |CA3|, max (max Na Ne) (max (max N2 N3) 1),
    fun f φ N Kε ob hS hN t ht => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNa, hNe⟩, ⟨hN2, hN3⟩, hN1⟩ := hN
  refine each_paramExc_union hβ hκ hN1 ?_ (HA f φ N Kε ob hS hNa t ht)
    (each_paramExc_union hβ hκ hN1 subset_rfl (HE f φ N Kε ob hS hNe t ht)
      (each_paramExc_union hβ hκ hN1 subset_rfl (H2 f φ N Kε ob hS hN2 t ht)
        (H3 f φ N Kε ob hS hN3 t ht)))
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  rintro Z ⟨hO, hZ⟩
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hcon
  obtain ⟨hA', hE', h2', h3'⟩ := hcon
  have hAct := not_not.1 fun h => hA' ⟨hO, h⟩
  have hEach := not_not.1 fun h => hE' ⟨hO, h⟩
  have hRep := not_not.1 fun h => h2' ⟨hO, h⟩
  have hRes := not_not.1 fun h => h3' ⟨hO, h⟩
  refine hZ fun hσc ev hev 𝒢 h𝒢 => ?_
  have hσ8 : σ ≤ κ / 8 := hσc.trans (min_le_right _ _)
  -- scales
  set L := lScale N with hLd
  set p := pLong β κ N with hpd
  set m := mLong β κ N with hmd
  have hL1 : 1 ≤ L := lScale_one_le hN1
  have hL0 : 0 < L := by linarith
  have hp0 : 0 ≤ p := (Real.rpow_pos_of_pos hL0 _).le
  have hm : 0 < m := mLong_pos' β κ hN1
  have hε : 0 < cutoffScale β N := cutoffScale_pos' β hN1
  have hLσ : 0 ≤ L ^ σ := Real.rpow_nonneg hL0.le _
  have hD0 : 0 ≤ D0Long κ N := Real.rpow_nonneg hL0.le _
  have hM : 0 ≤ MLong β N := by unfold MLong cutoffScale; positivity
  have hτ : 0 ≤ tauLong β κ N := Real.rpow_nonneg hL0.le _
  have hAs : 0 ≤ AStarLong β κ N := Real.rpow_nonneg hL0.le _
  -- the active bounds
  obtain ⟨hcard, hwG, hrowA, hcolA⟩ := hAct 𝒢 h𝒢
  have hw : ∀ i, 0 ≤ e.weight N t Z i ∧ e.weight N t Z i ≤ 1 := fun i =>
    hD.profile.mem_Icc_fixedCore _
  have hq0 : ∀ i, 0 ≤ e.qLab Cb N t Z i := fun i => by
    have : 0 ≤ e.Bi Cb N t Z i := by
      show 0 ≤ ∑ k ∈ Finset.univ.erase i, e.Bik Cb N t (Z i) (Z k)
      exact Finset.sum_nonneg fun k _ => PairEnv.Bik_nonneg e hCb.le (N := N) hm.le t _ _
    unfold PairEnv.qLab
    have := div_nonneg this hm.le
    linarith
  set Q : ℝ := |CAa| * L ^ σ * (D0Long κ N * AStarLong β κ N) with hQd
  have hQ0 : 0 ≤ Q := by positivity
  set R : ℝ := |CAa| * L ^ σ * (D0Long κ N * tauLong β κ N * MLong β N) with hRd
  have hR0 : 0 ≤ R := by positivity
  have hle : ∀ x : ℝ, 0 ≤ x → CAa * L ^ σ * x ≤ |CAa| * L ^ σ * x := fun x hx =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hLσ) hx
  have hDrow : ∀ i, 0 < e.weight N t Z i →
      ∑ k ∈ Finset.univ.erase i, ‖e.Cik N t Z i k‖ ≤ Q := fun i hi => by
    have h1 := (hrowA i hi).2.2.1
    have h2 := hq0 i
    have h3 := hle _ (by positivity : 0 ≤ D0Long κ N * AStarLong β κ N)
    linarith
  have hDcol : ∀ k, k ∉ 𝒢 → ∑ i ∈ 𝒢, ‖e.Cik N t Z i k‖ ≤ Q := fun k hk => by
    have h1 := (hcolA k).2.2
    rw [Finset.erase_eq_of_notMem hk] at h1
    exact h1.trans (hle _ (by positivity))
  have hgen := cl_generic 𝒢 (fun i => e.weight N t Z i)
    (fun i j => e.gP N (tauLong β κ N) t (Z i) (Z j)) (fun i k => e.Cik N t Z i k)
    hR0 hQ0 (fun i => (hw i).1) (fun i => (hw i).2) hwG
    (fun i hi => ((hrowA i hi).1).trans (hle _ (by positivity)))
    hDrow hDcol hRep
  -- the residual part
  set X : Fin N → ℝ := fun i => ∑ k ∈ Finset.univ.erase i,
    e.Jik Cb N t (Z i) (Z k) * (e.qLab Cb N t Z i + e.qLab Cb N t Z k) with hXd
  have hX0 : ∀ i, 0 ≤ X i := fun i => Finset.sum_nonneg fun k _ =>
    mul_nonneg (AvgCtx.jPair_nonneg _ hCb.le hε.le N hm.le t _ _)
      (add_nonneg (hq0 i) (hq0 k))
  have hRstar : ∀ i, ‖e.Rstar N t Z ev i‖ ≤ |CAe| * X i := fun i =>
    ((hEach ev hev).2.2 i).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hX0 i))
  set Y : ℝ := ∑ i, ∑ j ∈ Finset.univ.erase i, e.weight N t Z i * e.weight N t Z j *
    inner ℝ (e.gP N (tauLong β κ N) t (Z i) (Z j)) (e.Rstar N t Z ev i) with hYd
  have hYle : |Y| ≤ |CAe| * (|CA3| * L ^ (-c₁) * p) := by
    have hc3' : L ^ (-c3) ≤ L ^ (-c₁) := Real.rpow_le_rpow_of_exponent_le hL1
      (neg_le_neg ((min_le_left _ _).trans (min_le_right _ _)))
    have hS0 : 0 ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, e.weight N t Z i * e.weight N t Z j *
        (‖e.gP N (tauLong β κ N) t (Z i) (Z j)‖ * X i) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (hw i).1 (hw j).1) (mul_nonneg (norm_nonneg _) (hX0 i))
    have hS : ∑ i, ∑ j ∈ Finset.univ.erase i, e.weight N t Z i * e.weight N t Z j *
        (‖e.gP N (tauLong β κ N) t (Z i) (Z j)‖ * X i) ≤ |CA3| * L ^ (-c₁) * p :=
      hRes.trans (mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self _) hc3'
        (Real.rpow_nonneg hL0.le _) (abs_nonneg _)) hp0)
    calc |Y| ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, e.weight N t Z i * e.weight N t Z j *
          (‖e.gP N (tauLong β κ N) t (Z i) (Z j)‖ * (|CAe| * X i)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
          rw [abs_mul, abs_of_nonneg (mul_nonneg (hw i).1 (hw j).1)]
          exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (hRstar i) (norm_nonneg _)))
            (mul_nonneg (hw i).1 (hw j).1)
      _ = |CAe| * ∑ i, ∑ j ∈ Finset.univ.erase i, e.weight N t Z i * e.weight N t Z j *
          (‖e.gP N (tauLong β κ N) t (Z i) (Z j)‖ * X i) := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ ≤ |CAe| * (|CA3| * L ^ (-c₁) * p) := mul_le_mul_of_nonneg_left hS (abs_nonneg _)
  -- splitting `e_i = ∑_k C_{ik} + R^*_i`
  have hsplit : ∑ i, ∑ j ∈ Finset.univ.erase i, e.weight N t Z i * e.weight N t Z j *
        inner ℝ (e.gP N (tauLong β κ N) t (Z i) (Z j)) (ev i) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, e.weight N t Z i * e.weight N t Z j *
        inner ℝ (e.gP N (tauLong β κ N) t (Z i) (Z j))
          (∑ k ∈ Finset.univ.erase i, e.Cik N t Z i k) + Y := by
    rw [hYd, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hev i, inner_add_right]
    ring
  rw [hsplit]
  -- numerics
  have hcard' : ((𝒢ᶜ.card : ℕ) : ℝ) ≤ |CAa| * L ^ σ * p :=
    hcard.trans (hle _ hp0)
  have hnum := cl_vel_numerics hβ hκ hN1 hσ8
  have hc₁ : L ^ (-(κ / 8)) ≤ L ^ (-c₁) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg (min_le_right _ _))
  have hc2' : L ^ (-c2) ≤ L ^ (-c₁) := Real.rpow_le_rpow_of_exponent_le hL1
    (neg_le_neg ((min_le_left _ _).trans (min_le_left _ _)))
  have hX : 2 * R * Q + R * Q = 3 * |CAa| ^ 2 *
      (L ^ σ * L ^ σ * ((D0Long κ N * tauLong β κ N * MLong β N) *
        (D0Long κ N * AStarLong β κ N))) := by
    rw [hRd, hQd]; ring
  have hY : ((𝒢ᶜ.card : ℕ) : ℝ) * (2 * R * Q + R * Q) ≤ 3 * |CAa| ^ 3 * L ^ (-c₁) * p := by
    rw [hX]
    calc ((𝒢ᶜ.card : ℕ) : ℝ) * (3 * |CAa| ^ 2 * (L ^ σ * L ^ σ *
          ((D0Long κ N * tauLong β κ N * MLong β N) * (D0Long κ N * AStarLong β κ N)))) ≤
        (|CAa| * L ^ σ * p) * (3 * |CAa| ^ 2 * (L ^ σ * L ^ σ *
          ((D0Long κ N * tauLong β κ N * MLong β N) * (D0Long κ N * AStarLong β κ N)))) :=
          mul_le_mul_of_nonneg_right hcard' (by positivity)
      _ = 3 * |CAa| ^ 3 * p * (L ^ σ * L ^ σ * L ^ σ *
          ((D0Long κ N * tauLong β κ N * MLong β N) * (D0Long κ N * AStarLong β κ N))) := by
          ring
      _ ≤ 3 * |CAa| ^ 3 * p * L ^ (-c₁) :=
          mul_le_mul_of_nonneg_left (hnum.trans hc₁) (by positivity)
      _ = _ := by ring
  have hZ2 : CA2 * L ^ (-c2) * p ≤ |CA2| * L ^ (-c₁) * p :=
    mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self _) hc2'
      (Real.rpow_nonneg hL0.le _) (abs_nonneg _)) hp0
  calc |∑ i, ∑ j ∈ Finset.univ.erase i, e.weight N t Z i * e.weight N t Z j *
          inner ℝ (e.gP N (tauLong β κ N) t (Z i) (Z j))
            (∑ k ∈ Finset.univ.erase i, e.Cik N t Z i k) + Y -
        tripleSum 𝒢 (fun i j k => inner ℝ (e.gP N (tauLong β κ N) t (Z i) (Z j))
          (e.Cik N t Z i k))| ≤
      |∑ i, ∑ j ∈ Finset.univ.erase i, e.weight N t Z i * e.weight N t Z j *
          inner ℝ (e.gP N (tauLong β κ N) t (Z i) (Z j))
            (∑ k ∈ Finset.univ.erase i, e.Cik N t Z i k) -
        tripleSum 𝒢 (fun i j k => inner ℝ (e.gP N (tauLong β κ N) t (Z i) (Z j))
          (e.Cik N t Z i k))| + |Y| := by
        rw [show ∀ a b c : ℝ, a + b - c = (a - c) + b from fun a b c => by ring]
        exact abs_add_le _ _
    _ ≤ (((𝒢ᶜ.card : ℕ) : ℝ) * (2 * R * Q + R * Q) + CA2 * L ^ (-c2) * p) +
        |CAe| * (|CA3| * L ^ (-c₁) * p) := add_le_add hgen hYle
    _ ≤ (3 * |CAa| ^ 3 * L ^ (-c₁) * p + |CA2| * L ^ (-c₁) * p) +
        |CAe| * (|CA3| * L ^ (-c₁) * p) := by gcongr
    _ = _ := by ring

end CoulombCutoff
