module

public import CoulombCutoff.Long.S7Fluct.Identity
public import CoulombCutoff.Long.S2Law.DeductionAux4
public import CoulombCutoff.Long.S3Shift.Defs
public import CoulombCutoff.Short.S4Average.Caps

/-!
# Repeating Proposition 5 for the linearised fluctuation: statement and deduction (rev3 §7)

Part of node B.7.3 (rev3 L2228-2248; plan `harness/notes/repeat_plan/PLAN.md`, Parts A-B).
The proof of Theorem 4 repeats the proof of Proposition 5 (`prop:log`) with
`-√N d/ds⟨𝒵_N(s), b_s⟩` in place of `𝓡` and then integrates "as in Section `sec:law`".

* `fluctRcalU`: `𝓡_b(t, Z) = -N⁻¹ ∑_{i<j} U^{K_ε}_t(z_i, z_j)` with `ψ_t = ∇_v b_t` and
  `μ_t = g_t dz` (rev3 L2216-2226: `-√N d/ds⟨𝒵_N(s), b_s⟩ = 𝓡_b + O(1)` by B.7.2);
* `FluctCorrectionBad`, `FluctCorrectionStatement`: the statement of Proposition 5
  (`LogCorrectionBad`, `LogCorrectionStatement`) with `𝓡` replaced by `fluctRcalU g b K_ε`,
  uniformly over solutions `b` of the adjoint equation with `C²_b` bound `Λ` (constants chosen
  after `Λ`, before `f, b, N, K_ε`);
* `adjointFamily_uniform_c2b` (B1): a representative of `b^{t,ζ}` with a `C²_b` bound uniform
  in `t, ζ` (`adjoint_bounds`, `adjoint_unique`);
* `fluct_pairing_sub_eq` (B2): `⟨𝒵_N(t) - 𝒴_N(t), ζ⟩ = N^{-1/2}(G(t) - G(0))`,
  `G(u) = √N ⟨𝒵_N(u), b_u⟩`;
* `fluctSum_traj_deriv` (B3): along a trajectory `G` has a derivative `d` with `|d + 𝓡_b| ≤ C`
  (B.7.2 and the group law of the flow);
* `fluctRcalU_poly_bound` (B4): `|𝓡_b| ≤ C N⁴`;
* `fluct_increment_core` (B5): integration off exceptional times, both directions;
* `zn_sub_yn_of_correction` (B6): the deduction of `Zn_sub_Yn_bound` from
  `FluctCorrectionStatement`, Proposition 5 and Proposition 6 (through `long_clause_one`).

Proof of B6 (rev3 L2242-2248, "using `eq:transfer` with fixed `A > B + 1` and integrating as in
Section `sec:law`"): Theorem 1 relative to `g` (`long_clause_one`, constant `C₁`) gives, outside
probability `C₁ N^{-D}`, closeness of the paths `≤ C₁ η` and `|λ| ≤ C₁ p ≤ B p` on `[0, T]`,
`B = |C₁| + 1`. With `A = B + 2`, `eq:transfer` bounds each fixed-time failure by
`e^{Bp} e^{-Ap} = e^{-2p}`: at the two times `0, t` (so `|P| ≤ L^{-c₁} p` there; no mesh is
needed since `t` is fixed) and, by Fubini and Markov, for all times outside a set of length
`≤ e^{-p}`. With `eq:occ` (persistence near the characteristics) and the `R`-clause up to `t`,
`G' = -𝓡_b + O(1)` and `eq:fixed` give `|G' + Q| ≤ C_d + C A p + R` off the exceptional times,
and `fluct_increment_core` gives `|G(t) - G(0)| ≲ p`.

Differs from the paper: `𝓡` is `-N⁻¹ ∑ U^{K_ε}` (the paper's `-√N d/ds⟨𝒵, b⟩`), the `O(1)` of
B.7.2 being handled in the deduction (B3); the constants of `FluctCorrectionStatement` depend on
`Λ` (paper: implicit, `Λ ≲ 1` for `‖φ‖_{C_b²} ≤ 1`); the polynomial bound is `N⁴` (any power
suffices); Proposition 5 and 6 enter only through Theorem 1 relative to `g`
(`long_clause_one`), as in the paper.

Main declarations: `fluctRcalU`, `FluctCorrectionBad`, `FluctCorrectionStatement`,
`zn_sub_yn_of_correction`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Filter Topology

/-! ## The fluctuation analogue of `𝓡` and of Proposition 5 -/

/-- `𝓡_b(t, Z) = -N⁻¹ ∑_{i<j} U^{K_ε}_t(z_i, z_j)`, `ψ_t = ∇_v b_t`, `μ_t = g_t dz` (rev3
L2216-2229: `-√N d/ds⟨𝒵_N(s), b_s⟩ = 𝓡_b + O(1)` by B.7.2; B.7.3). -/
noncomputable def fluctRcalU (g b : ℝ → Phase → ℝ) {N : ℕ} (Kε : Pos → Pos) (t : ℝ)
    (Z : Config N) : ℝ :=
  -((N : ℝ)⁻¹ * pairwiseSum (UQ (vlasovMeasure g t) (vGrad b t) Kε) Z)

/-- The exceptional set of the fluctuation analogue of `eq:fixed` at time `t` (as
`LogCorrectionBad`, with `𝓡 = fluctRcalU g b K_ε`; B.7.3). -/
def FluctCorrectionBad (g b : ℝ → Phase → ℝ) {N : ℕ} (Kε : Pos → Pos)
    (P Q R : ℝ → Config N → ℝ) (β κ C c₁ A C₁ C₂ t : ℝ) : Set (Config N) :=
  {Z | OccupationCondition β C₁ C₂ Z ∧
    (lScale N ^ (-c₁) * pLong β κ N < |P t Z| ∨
      C * A * pLong β κ N + R t Z < |fluctRcalU g b Kε t Z - Q t Z|)}

/-- **Proposition 5 repeated for `-√N d/ds⟨𝒵_N(s), b_s⟩`** (rev3 L2228-2242; B.7.3): the
statement of `LogCorrectionStatement` with `𝓡` replaced by `fluctRcalU g b K_ε`
(`g = referenceDensity`), uniformly over solutions `b` of the adjoint equation on the window with
`C²_b` bound `Λ`: the constants `C, c₁, k, N₀, cR, CR` are chosen after `Λ` and before
`f, b, N, K_ε`; `P, Q, R` after `b, N, K_ε`. The hypotheses of Proposition 5 are bundled in
`LongData` and `LongSolution`. -/
def FluctCorrectionStatement : Prop :=
  ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
  LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ Λ : ℝ,
  ∃ C c₁ k : ℝ, ∃ N₀ : ℝ → ℝ → ℝ → ℕ, ∃ cR CR : ℝ → ℝ → ℝ → ℝ,
    0 < c₁ ∧ (∀ B Cs D : ℝ, 0 < cR B Cs D) ∧
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ b : ℝ → Phase → ℝ, IsAdjointEquation ω f T b → AdjointC2b T Λ b →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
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
              FluctCorrectionBad (referenceDensity ϕ Cg W fin φ N) b Kε P Q R β κ C c₁ A C₁ C₂ t ⊆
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

/-! ## The deduction (rev3 L2242-2248) -/

/-- **B1**: a representative `b_t` of `b^{t,ζ}` with a `C²_b` bound `C_ad` uniform in `t ∈ [0,T]`
and `‖ζ‖_{C_b²} ≤ 1`, equal to `b^{t,ζ}` on the window (`adjoint_bounds`, `adjoint_unique`;
B.7.3). -/
theorem adjointFamily_uniform_c2b :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∃ Cad : ℝ, 0 < Cad ∧
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ, IsAdjointFamily ω f T b →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ ζ : Phase → ℝ, IsC2Bounded 1 ζ →
      ∃ bt : ℝ → Phase → ℝ, IsAdjointSolution ω f T t ζ bt ∧ AdjointC2b T Cad bt ∧
        ∀ s ∈ Set.Ioo (-1 : ℝ) (T + 1), b t ζ s = bt s := by
  intro ω T β c κ W n fin ϕ Cg hdata
  obtain ⟨C, hC0, hC⟩ := adjoint_bounds ω hdata.sign T hdata.time_pos W n fin hdata.datum
  refine ⟨C, hC0, fun f φ hsol b hb t ht ζ hζ => ?_⟩
  obtain ⟨bt, h1, h2, -⟩ := hC f hsol.solution hsol.initial t ht ζ ⟨1, hζ⟩
  have h2' : AdjointC2b T C bt := by simpa using h2 1 hζ
  obtain ⟨hb1, hb2⟩ := hb t ht ζ ⟨1, hζ⟩
  exact ⟨bt, h1, h2', adjoint_unique ω hdata.sign T hdata.time_pos W n fin hdata.datum f
    hsol.solution hsol.initial t ht ζ (b t ζ) bt hb1 hb2 h1 ⟨C, h2'⟩⟩

/-- **B2**: `⟨𝒵_N(t) - 𝒴_N(t), ζ⟩ = N^{-1/2} (G(t) - G(0))` with `G(u) = √N ⟨𝒵_N(u), b_u⟩
= fluctSum f b_t u (Φ_u Z₀)`, for a representative `b_t` of `b^{t,ζ}` (`b_t(t) = ζ`, `Φ_0 = id`;
B.7.3). -/
theorem fluct_pairing_sub_eq {ω T t : ℝ} {f : ℝ → Phase → ℝ} {ζ : Phase → ℝ}
    {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ} {bt : ℝ → Phase → ℝ}
    (hbt : IsAdjointSolution ω f T t ζ bt) (h0 : b t ζ 0 = bt 0)
    {N : ℕ} {Kε : Pos → Pos} {Φ : ℝ → Config N → Config N} (hΦ : IsParticleFlow Kε Φ)
    (Z₀ : Config N) :
    fluctPairing f ζ t (Φ t Z₀) - linFluctPairing f b t ζ Z₀ =
      (N : ℝ) ^ (-(1 / 2 : ℝ)) * (fluctSum f bt t (Φ t Z₀) - fluctSum f bt 0 (Φ 0 Z₀)) := by
  unfold linFluctPairing fluctPairing
  rw [hΦ.zero, h0, mul_sub]
  congr 2
  unfold fluctSum
  rw [hbt.terminal]

/-- **B3**: along a trajectory, `G(u) = fluctSum f b u (Φ_u Z₀)` has a derivative `d` at every
`s ∈ [0, T]` with `|d + 𝓡_b(s, Z(s))| ≤ C` (B.7.2 at `Φ_s Z₀` and the group law of the flow;
B.7.3). -/
theorem fluctSum_traj_deriv :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ Λ : ℝ, ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ b : ℝ → Phase → ℝ, IsAdjointEquation ω f T b → AdjointC2b T Λ b →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
    ∀ Z₀ : Config N, ∀ s ∈ Set.Icc (0 : ℝ) T, ∃ d : ℝ,
      HasDerivAt (fun u => fluctSum f b u (Φ u Z₀)) d s ∧
      |d + fluctRcalU (referenceDensity ϕ Cg W fin φ N) b Kε s (Φ s Z₀)| ≤ C := by
  intro ω T β c κ W n fin ϕ Cg hdata C₀ Λ
  obtain ⟨C, hC⟩ := fluct_derivative_identity_long ω T β c κ W n fin ϕ Cg hdata C₀ Λ
  refine ⟨C, fun f φ hsol b hb hbC N hN Kε hK Φ hΦ Z₀ s hs => ?_⟩
  obtain ⟨d, hd, hdC⟩ := hC f φ hsol b hb hbC N hN Kε hK Φ hΦ s hs (Φ s Z₀)
  refine ⟨d, ?_, ?_⟩
  · have hadd : ∀ r, Φ r (Φ s Z₀) = Φ (s + r) Z₀ := fun r => by
      rw [add_comm, flow_add (hK.particleField_lipschitz N) ((isParticleFlow_iff_isFlow _ Φ).1 hΦ)]
    unfold HasDNDerivAt at hd
    simp_rw [hadd] at hd
    have h1 := HasDerivAt.comp_sub_const (f := fun r => fluctSum f b (s + r) (Φ (s + r) Z₀)) s s
      (by rw [sub_self]; exact hd)
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
    simp
  · unfold fluctRcalU pairwiseSum
    rw [← sub_eq_add_neg]
    exact hdC

/-- `‖K_ε(x)‖ ≤ 4 max(1, |C₀|) ε^{-2}` for a kernel of the class `eq:core`, `|ω| ≤ 1` (B.7.3
helper; from `cutoffKernel_norm_le_s3`). -/
theorem cutoffKernel_norm_le_inv_sq_repeat {ω ε C₀ : ℝ} {Kε : Pos → Pos}
    (hK : IsCutoffKernel ω ε C₀ Kε) (hω : |ω| ≤ 1) (hε : 0 < ε) (x : Pos) :
    ‖Kε x‖ ≤ 4 * max 1 |C₀| * ε⁻¹ ^ 2 := by
  refine (cutoffKernel_norm_le_s3 hK hω hε x).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hx : ε ≤ ε + ‖x‖ := le_add_of_nonneg_right (norm_nonneg _)
  calc (ε + ‖x‖) ^ (-(2 : ℝ)) ≤ ε ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_nonpos hε hx (by norm_num)
    _ = ε⁻¹ ^ 2 := by rw [Real.rpow_neg hε.le, Real.rpow_two, inv_pow]

/-- **B4**: polynomial bound `|𝓡_b| ≤ C N⁴` on `[0, T]` (`|U^Q| ≤ 8 Λ sup|Q|`, `|K_ε| ≲ ε^{-2}`,
`N ε^{-2} ≤ N^{1 + 2β} ≤ N⁴`; B.7.3). -/
theorem fluctRcalU_poly_bound :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ Λ : ℝ, ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ b : ℝ → Phase → ℝ, AdjointC2b T Λ b →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N,
      |fluctRcalU (referenceDensity ϕ Cg W fin φ N) b Kε t Z| ≤ C * (N : ℝ) ^ (4 : ℝ) := by
  intro ω T β c κ W n fin ϕ Cg hdata C₀ Λ
  obtain ⟨Cr, Cσ', Csα, hRD⟩ := referenceDensity_bounds hdata.sign hdata.time_pos hdata.datum
    hdata.mollifier hdata.mollifierConstant
  refine ⟨|8 * Λ * (4 * max 1 |C₀|)|, fun f φ hsol b hbC N hN Kε hK t ht Z => ?_⟩
  obtain ⟨-, -, hRDt⟩ := hRD f hsol.solution hsol.initial φ hsol.characteristic N hN
  have htI : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨-, hpos, hint, -⟩ := hRDt t htI
  have := isProbabilityMeasure_vlasovMeasure_of_pos hpos hint
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hε : 0 < cutoffScale β N := by unfold cutoffScale; positivity
  have hω1 : |ω| ≤ 1 := by
    have := hdata.sign
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rcases this with rfl | rfl <;> simp
  set BK : ℝ := 4 * max 1 |C₀| * (cutoffScale β N)⁻¹ ^ 2 with hBK
  have hψ : ∀ z, ‖vGrad b t z‖ ≤ Λ := hbC.norm_vGrad_le_of_mem htI
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hψ 0)
  have hU : ∀ z z', |UQ (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) (vGrad b t) Kε z z'|
      ≤ 8 * Λ * BK :=
    UQ_abs_le _ hψ (cutoffKernel_norm_le_inv_sq_repeat hK hω1 hε)
  have hBK0 : 0 ≤ BK := by positivity
  have hM0 : 0 ≤ 8 * Λ * BK := by positivity
  have hsum : |pairwiseSum (UQ (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) (vGrad b t) Kε)
      Z| ≤ (N : ℝ) * ((N : ℝ) * (8 * Λ * BK)) := by
    unfold pairwiseSum
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |∑ j ∈ Finset.Ioi i, UQ (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
            (vGrad b t) Kε (Z i) (Z j)|
        ≤ ∑ _i : Fin N, (N : ℝ) * (8 * Λ * BK) := by
          refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ j ∈ Finset.Ioi i, |UQ (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
                (vGrad b t) Kε (Z i) (Z j)|
              ≤ ∑ _j ∈ Finset.Ioi i, 8 * Λ * BK := Finset.sum_le_sum fun j _ => hU _ _
            _ = (Finset.Ioi i).card * (8 * Λ * BK) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (N : ℝ) * (8 * Λ * BK) := by
                refine mul_le_mul_of_nonneg_right ?_ hM0
                have := Finset.card_le_univ (Finset.Ioi i)
                rw [Fintype.card_fin] at this
                exact_mod_cast this
      _ = (N : ℝ) * ((N : ℝ) * (8 * Λ * BK)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold fluctRcalU
  rw [abs_neg, abs_mul, abs_inv, abs_of_pos hNpos]
  have hN2 : (N : ℝ) ≤ (N : ℝ) ^ (1 + 1 : ℝ) := by
    rw [show (1 + 1 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    nlinarith
  calc (N : ℝ)⁻¹ * |pairwiseSum (UQ (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
          (vGrad b t) Kε) Z|
      ≤ (N : ℝ)⁻¹ * ((N : ℝ) * ((N : ℝ) * (8 * Λ * BK))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (8 * Λ * (4 * max 1 |C₀|)) * (N : ℝ) * (cutoffScale β N)⁻¹ ^ 2 := by
        rw [hBK]; field_simp
    _ ≤ (8 * Λ * (4 * max 1 |C₀|)) * (N : ℝ) ^ (1 + 1 : ℝ) * (cutoffScale β N)⁻¹ ^ 2 := by
        gcongr
    _ ≤ |8 * Λ * (4 * max 1 |C₀|)| * (N : ℝ) ^ (4 : ℝ) :=
        mul_rpow_cutoffScale_le (by linarith [hdata.beta_mem.2]) (by omega) _

/-- **B5**: integration off exceptional times in both directions (two applications of
`sub_le_of_exceptional_times`, with `q = ∓P`): if `G' = Ġ` on `[0, t]`, `P(t) - P(0) = ∫ Q`,
`|G' + Q| ≤ a + R` off a measurable set `E` of measure `≤ η`, `∫ R ≤ ρ`, `|P(0)|, |P(t)| ≤ δ`, then
`|G(t) - G(0)| ≤ 2δ + t a + ρ + (L + L_q) η` (B.7.3). -/
theorem fluct_increment_core {G G' pP Qt Rt : ℝ → ℝ} {E : Set ℝ}
    {t a δ ρ L Lq η : ℝ} (ht : 0 ≤ t)
    (hG : ∀ u ∈ Set.Icc (0 : ℝ) t, HasDerivAt G (G' u) u)
    (hGL : ∀ u ∈ Set.Icc (0 : ℝ) t, |G' u| ≤ L)
    (hQint : IntervalIntegrable Qt volume 0 t) (hP : pP t - pP 0 = ∫ r in (0 : ℝ)..t, Qt r)
    (hQL : ∀ u ∈ Set.Icc (0 : ℝ) t, |Qt u| ≤ Lq)
    (hRint : IntervalIntegrable Rt volume 0 t) (hR0 : ∀ u ∈ Set.Icc (0 : ℝ) t, 0 ≤ Rt u)
    (hRbd : ∫ r in (0 : ℝ)..t, Rt r ≤ ρ)
    (hE : MeasurableSet E) (hEη : volume E ≤ ENNReal.ofReal η) (hη : 0 ≤ η)
    (hgood : ∀ u ∈ Set.Icc (0 : ℝ) t, u ∉ E → |G' u + Qt u| ≤ a + Rt u) (ha : 0 ≤ a)
    (hP0 : |pP 0| ≤ δ) (hPt : |pP t| ≤ δ) :
    |G t - G 0| ≤ 2 * δ + t * a + ρ + (L + Lq) * η := by
  have hbint : IntervalIntegrable (fun u => a + Rt u) volume 0 t :=
    intervalIntegrable_const.add hRint
  have hb0 : ∀ u ∈ Set.Icc (0 : ℝ) t, 0 ≤ a + Rt u := fun u hu => add_nonneg ha (hR0 u hu)
  have hint : ∫ r in (0 : ℝ)..t, (a + Rt r) = t * a + ∫ r in (0 : ℝ)..t, Rt r := by
    rw [intervalIntegral.integral_add intervalIntegrable_const hRint, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
  have h1 := sub_le_of_exceptional_times (g := G) (g' := G') (q := fun u => -pP u)
    (Qt := fun u => -Qt u) (bnd := fun u => a + Rt u) ht hG hGL hQint.neg
    (by rw [intervalIntegral.integral_neg, ← hP]; ring)
    (fun u hu => by rw [abs_neg]; exact hQL u hu) hbint hE hEη hη
    (fun u hu huE => by rw [sub_neg_eq_add]; exact hgood u hu huE) hb0
  have h2 := sub_le_of_exceptional_times (g := fun u => -G u) (g' := fun u => -G' u) (q := pP)
    (Qt := Qt) (bnd := fun u => a + Rt u) ht (fun u hu => (hG u hu).neg)
    (fun u hu => by rw [abs_neg]; exact hGL u hu) hQint hP hQL hbint hE hEη hη
    (fun u hu huE => by rw [← neg_add', abs_neg]; exact hgood u hu huE) hb0
  rw [hint] at h1 h2
  rw [abs_le]
  constructor
  · have := neg_abs_le (pP 0); have := le_abs_self (pP t); linarith
  · have := le_abs_self (pP 0); have := neg_abs_le (pP t); linarith

/-- **B6**: the deduction of `Zn_sub_Yn_bound` (rev3 L2242-2248) from
`FluctCorrectionStatement`, Proposition 5 and Proposition 6 (the latter two through Theorem 1
relative to `g`, `long_clause_one`); see the module docstring. -/
theorem zn_sub_yn_of_correction (hfl : FluctCorrectionStatement) (hlog : LogCorrectionStatement)
    (hpaths : PathsStatement) :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ D : ℝ, 0 < D → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ, IsAdjointFamily ω f T b →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ ζ : Phase → ℝ, IsC2Bounded 1 ζ →
      initialLaw fin N {Z₀ |
        C * (pLong β κ N / Real.sqrt N) <
          |fluctPairing f ζ t (Φ t Z₀) - linFluctPairing f b t ζ Z₀|} ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (-D)) := by
  intro ω T β c κ W n fin ϕ Cg hdata C₀ D hD
  have hω := hdata.sign
  have hT := hdata.time_pos
  have hβ := hdata.beta_mem
  have hκ := hdata.kappa_mem
  obtain ⟨C₁, hC₁⟩ := long_clause_one hlog hpaths ω T β c κ W n fin ϕ Cg hdata C₀ D hD
  set B : ℝ := |C₁| + 1 with hBdef
  have hB0 : 0 < B := by positivity
  set A : ℝ := B + 2 with hAdef
  have hA1 : 1 ≤ A := by linarith
  obtain ⟨Cad, -, hCad⟩ := adjointFamily_uniform_c2b ω T β c κ W n fin ϕ Cg hdata
  obtain ⟨CF, c₁, kk, N₀, cR, CR, hc₁, hcR, hFl⟩ := hfl ω T β c κ W n fin ϕ Cg hdata C₀ Cad
  obtain ⟨Cd, hCd⟩ := fluctSum_traj_deriv ω T β c κ W n fin ϕ Cg hdata C₀ Cad
  obtain ⟨Cp, hCp⟩ := fluctRcalU_poly_bound ω T β c κ W n fin ϕ Cg hdata C₀ Cad
  obtain ⟨C₂, CD, hOcc⟩ := occupation_prob_le ω hω T hT β hβ W n fin hdata.datum (1 + |C₁|) D
    (by positivity) hD
  obtain ⟨N₁, C₂', hNear⟩ := occupation_of_near hβ 1 |C₁| C₂
  set CRc : ℝ := CR B B D with hCRc
  set cRc : ℝ := cR B B D with hcRc
  have hcRc0 : 0 < cRc := hcR B B D
  set KL : ℝ := |Cd| + |Cp| + 1 with hKL
  have hKL0 : 0 < KL := by positivity
  have hβ1 : 1 / 2 ≤ β := hβ.1
  have hκ0 : 0 ≤ κ := hκ.1.le
  have ev := fun (a b ε : ℝ) (hb : 0 < b) (hε : 0 < ε) =>
    (((tendsto_rpow_mul_exp_neg_pLong hβ1 hκ0 a b hb).eventually (gt_mem_nhds hε)).mono
      fun (N : ℕ) h => h.le)
  -- the conditions on `N`
  have hev : ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧ N₁ ≤ N ∧ N₀ A 1 C₂' ≤ N ∧
      (N : ℝ) ^ (4 : ℝ) * Real.exp (-(1 * pLong β κ N)) ≤ 1 / (2 * KL) ∧
      (N : ℝ) ^ kk * Real.exp (-(1 * pLong β κ N)) ≤ 1 / 2 ∧
      (N : ℝ) ^ D * Real.exp (-(1 * pLong β κ N)) ≤ 1 / (T + 1) ∧
      (N : ℝ) ^ D * Real.exp (-(2 * pLong β κ N)) ≤ 1 / 2 :=
    (eventually_ge_atTop 2).and ((eventually_ge_atTop N₁).and
      ((eventually_ge_atTop (N₀ A 1 C₂')).and
      ((ev 4 1 _ one_pos (by positivity)).and ((ev kk 1 _ one_pos (by positivity)).and
      ((ev D 1 _ one_pos (by positivity)).and (ev D 2 _ two_pos (by positivity)))))))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hev
  set K : ℝ := 2 + T * (|Cd| + |CF| * A) + max CRc 0 + 1 with hKdef
  set C : ℝ := max (max K (((N₂ : ℝ) + 1) ^ D)) (|C₁| + |CD| + |CRc| + 2) with hC
  refine ⟨C, ?_⟩
  intro f φ hsol b hb N hN Kε hK Φ hΦ t ht ζ hζ
  have hprob := isProbabilityMeasure_initialLaw_of_isLongDatum hdata.datum N
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hND0 : 0 < (N : ℝ) ^ (-D) := Real.rpow_pos_of_pos hNpos _
  by_cases hNN : N₂ ≤ N
  swap
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have hlt : (N : ℝ) ≤ (N₂ : ℝ) + 1 := by
      have : N < N₂ := not_le.1 hNN
      have : (N : ℝ) ≤ N₂ := by exact_mod_cast this.le
      linarith
    have hND : (N : ℝ) ^ D ≤ ((N₂ : ℝ) + 1) ^ D := Real.rpow_le_rpow hNpos.le hlt hD.le
    have hND' : 0 < (N : ℝ) ^ D := Real.rpow_pos_of_pos hNpos _
    rw [Real.rpow_neg hNpos.le, ← div_eq_mul_inv, le_div_iff₀ hND']
    calc 1 * (N : ℝ) ^ D ≤ ((N₂ : ℝ) + 1) ^ D := by linarith
      _ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨-, hN₁, hN₀, hE1, hE2, hE3, hE4⟩ := hN₂ N hNN
  obtain ⟨bt, hbt, hbtC, hbteq⟩ := hCad f φ hsol b hb t ht ζ hζ
  obtain ⟨P, Q, R, hRm, hQR, hPid, hG, hRcl⟩ :=
    hFl f φ hsol bt hbt.toIsAdjointEquation hbtC N hN Kε hK
  obtain ⟨G, hGm, hGb⟩ := hG A hA1 1 C₂' one_pos hN₀
  have hRcl' := hRcl B B D hB0 hB0 hD Φ hΦ
  have hOcc' := hOcc f hsol.solution hsol.initial φ hsol.characteristic N hN
  have hC₁' := hC₁ f φ hsol N hN Kε hK Φ hΦ
  have htr := transfer_g ω T β c κ W n fin ϕ Cg hdata C₀ f φ hsol N hN Kε hK Φ hΦ
  have hder := hCd f φ hsol bt hbt.toIsAdjointEquation hbtC N hN Kε hK Φ hΦ
  have hpoly := hCp f φ hsol bt hbtC N hN Kε hK
  obtain ⟨Cr, Cσ', Csα, hRD⟩ := referenceDensity_bounds hdata.sign hdata.time_pos hdata.datum
    hdata.mollifier hdata.mollifierConstant
  obtain ⟨hgC1, -, -⟩ := hRD f hsol.solution hsol.initial φ hsol.characteristic N hN
  set g := referenceDensity ϕ Cg W fin φ N with hg
  set p := pLong β κ N with hp
  set η := etaScale β N with hη
  set L₀ := lScale N with hL₀
  set X : ℝ := (N : ℝ) ^ (-D) with hX
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hp1 : 1 ≤ p := one_le_pLong hβ1 hκ0 hN1
  have hp0 : 0 < p := by linarith
  have hη0 : 0 ≤ η := by rw [hη]; unfold etaScale cutoffScale; positivity
  have hL₀1 : 1 ≤ L₀ := by rw [hL₀]; unfold lScale; exact Real.one_le_rpow hNr (by norm_num)
  have hfinm := (continuous_fin_of_isLongDatum hdata.datum).measurable
  have hΦc := continuous_particleFlow_of_isCutoffKernel hK hΦ
  have hgc : Continuous (fun q : ℝ × Phase => g q.1 q.2) := hgC1.continuous
  have hlm := measurable_logRatio_prod hΦc hgc.measurable hfinm
  have h0X := hND0.le
  -- the exceptional set in `[0, T] × Config N`
  set q : ℝ := Real.exp (-p) with hq
  have hq0 : 0 < q := Real.exp_pos _
  set Ex : Set (ℝ × Config N) :=
    {x : ℝ × Config N | (x.1, Φ x.1 x.2) ∈ G ∧ logRatio Φ g fin x.1 x.2 ≤ B * p} with hExdef
  have hExm : MeasurableSet Ex :=
    (hGm.preimage (measurable_fst.prodMk hΦc.measurable)).inter
      (measurableSet_le hlm measurable_const)
  have hslice : ∀ u ∈ Set.Icc (0 : ℝ) T,
      initialLaw fin N {x | (u, x) ∈ Ex} ≤ ENNReal.ofReal (q ^ 2) := by
    intro u hu
    calc initialLaw fin N {x | (u, x) ∈ Ex}
        = initialLaw fin N {Z₀ | Φ u Z₀ ∈ Prod.mk u ⁻¹' G ∧ logRatio Φ g fin u Z₀ ≤ B * p} := rfl
      _ ≤ ENNReal.ofReal (Real.exp (B * p)) *
            Measure.pi (fun _ : Fin N => vlasovMeasure g u) (Prod.mk u ⁻¹' G) := htr u hu B _
      _ ≤ ENNReal.ofReal (Real.exp (B * p)) * ENNReal.ofReal (Real.exp (-(A * p))) := by
          gcongr; exact (hGb u hu).2
      _ = ENNReal.ofReal (q ^ 2) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hq, sq, ← Real.exp_add]
          congr 2; rw [hAdef]; ring
  have hexc := exceptional_times_small (initialLaw fin N) hExm (a := 0) (b := T) hT.le hq0 hslice
  -- the conditions on `N`, in product form
  have hK3 : (0 : ℝ) < T + 1 := by linarith
  simp only [one_mul] at hE1 hE2 hE3
  have e3 : q * (T + 1) ≤ X := by
    have := rpow_mul_le_rpow_neg hNpos (a := 0) (D := D) (e := q * (T + 1))
      (by rw [zero_add, ← mul_assoc]; exact (le_div_iff₀ hK3).1 hE3)
    rwa [Real.rpow_zero, one_mul] at this
  have e4 : Real.exp (-(2 * p)) * 2 ≤ X := by
    have := rpow_mul_le_rpow_neg hNpos (a := 0) (D := D) (e := Real.exp (-(2 * p)) * 2)
      (by rw [zero_add, ← mul_assoc]; exact (le_div_iff₀ two_pos).1 hE4)
    rwa [Real.rpow_zero, one_mul] at this
  have hq2 : q ^ 2 = Real.exp (-(2 * p)) := by
    rw [hq, sq, ← Real.exp_add]; congr 1; ring
  -- the bad events
  set S1 : Set (Config N) := {Z₀ | ¬ ((∀ i, ∀ u ∈ Set.Icc (0 : ℝ) T,
      phaseDist (Φ u Z₀ i) (φ u 0 (Z₀ i)) ≤ C₁ * η) ∧
      ∀ u ∈ Set.Icc (0 : ℝ) T, |logRatio Φ g fin u Z₀| ≤ C₁ * p)} with hS1
  set Socc : Set (Config N) := {Z₀ | ∃ u ∈ Set.Icc (0 : ℝ) T,
      ¬ OccupationCondition β (1 + |C₁|) C₂ (fun i => φ u 0 (Z₀ i))} with hSocc
  set SR : Set (Config N) := {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T,
      (∀ u ∈ Set.Icc (0 : ℝ) ts, logRatio Φ g fin u Z₀ ≤ B * p ∧
        ∀ i, phaseDist (Φ u Z₀ i) (φ u 0 (Z₀ i)) ≤ B * η) ∧
      CRc * L₀ ^ (-cRc) * p < ∫ u in (0 : ℝ)..ts, R u (Φ u Z₀)} with hSR
  set SP : Set (Config N) := {x | ((0 : ℝ), x) ∈ Ex} ∪ {x | (t, x) ∈ Ex} with hSP
  set Sexc : Set (Config N) :=
    {x | ENNReal.ofReal q < volume {u | u ∈ Set.Icc (0 : ℝ) T ∧ (u, x) ∈ Ex}} with hSexc
  set Sae : Set (Config N) := {Z₀ | ¬ ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t' ∈ Set.Icc s T,
      IntervalIntegrable (fun r => Q r (Φ r Z₀)) volume s t' ∧
      P t' (Φ t' Z₀) - P s (Φ s Z₀) = ∫ r in s..t', Q r (Φ r Z₀)} with hSae
  have hS1b : initialLaw fin N S1 ≤ ENNReal.ofReal (|C₁| * X) :=
    (hC₁' : initialLaw fin N S1 ≤ ENNReal.ofReal (C₁ * X)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) h0X))
  have hOccb : initialLaw fin N Socc ≤ ENNReal.ofReal (|CD| * X) :=
    (hOcc' : initialLaw fin N Socc ≤ ENNReal.ofReal (CD * X)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) h0X))
  have hRb : initialLaw fin N SR ≤ ENNReal.ofReal (|CRc| * X) :=
    (hRcl' : initialLaw fin N SR ≤ ENNReal.ofReal (CRc * X)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) h0X))
  have hSPb : initialLaw fin N SP ≤ ENNReal.ofReal X := by
    refine (measure_union_le _ _).trans ?_
    refine (add_le_add (hslice 0 ⟨le_rfl, hT.le⟩) (hslice t ht)).trans ?_
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by rw [hq2]; linarith)
  have hexcb : initialLaw fin N Sexc ≤ ENNReal.ofReal X := by
    refine hexc.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [sub_zero]
    have : T * q ≤ q * (T + 1) := by rw [mul_add, mul_one, mul_comm]; linarith
    linarith
  have hPid' : ∀ᵐ Z₀ ∂(initialLaw fin N), ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t' ∈ Set.Icc s T,
      IntervalIntegrable (fun r => Q r (Φ r Z₀)) volume s t' ∧
      P t' (Φ t' Z₀) - P s (Φ s Z₀) = ∫ r in s..t', Q r (Φ r Z₀) := by
    rw [initialLaw_eq_withDensity hfinm]
    exact (withDensity_absolutelyContinuous _ _).ae_le (hPid Φ hΦ)
  have hSae0 : initialLaw fin N Sae = 0 := ae_iff.1 hPid'
  refine (measure_mono (μ := initialLaw fin N)
    (t := S1 ∪ Socc ∪ SR ∪ SP ∪ Sexc ∪ Sae) ?_).trans ?_
  swap
  · have ha : 0 ≤ |C₁| * X := mul_nonneg (abs_nonneg _) h0X
    have hb' : 0 ≤ |CD| * X := mul_nonneg (abs_nonneg _) h0X
    have hc' : 0 ≤ |CRc| * X := mul_nonneg (abs_nonneg _) h0X
    have hCbig : |C₁| + |CD| + |CRc| + 2 ≤ C := le_max_right _ _
    calc initialLaw fin N (S1 ∪ Socc ∪ SR ∪ SP ∪ Sexc ∪ Sae)
        ≤ ENNReal.ofReal (|C₁| * X) + ENNReal.ofReal (|CD| * X) + ENNReal.ofReal (|CRc| * X) +
          ENNReal.ofReal X + ENNReal.ofReal X + 0 := by
          refine (measure_union_le _ _).trans (add_le_add ?_ hSae0.le)
          refine (measure_union_le _ _).trans (add_le_add ?_ hexcb)
          refine (measure_union_le _ _).trans (add_le_add ?_ hSPb)
          refine (measure_union_le _ _).trans (add_le_add ?_ hRb)
          exact (measure_union_le _ _).trans (add_le_add hS1b hOccb)
      _ = ENNReal.ofReal ((|C₁| + |CD| + |CRc| + 2) * X) := by
          rw [add_zero, ← ENNReal.ofReal_add ha hb', ← ENNReal.ofReal_add (by linarith) hc',
            ← ENNReal.ofReal_add (by linarith) h0X, ← ENNReal.ofReal_add (by linarith) h0X]
          congr 1; ring
      _ ≤ ENNReal.ofReal (C * X) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCbig h0X)
  -- outside the bad events: the deterministic estimate
  intro Z₀ hZ₀
  by_contra hnot
  simp only [Set.mem_union, not_or] at hnot
  obtain ⟨⟨⟨⟨⟨h1, hoc⟩, hRZ⟩, hPZ'⟩, hex⟩, hae0⟩ := hnot
  rw [Set.mem_ofPred_eq] at hZ₀
  rw [hS1, Set.mem_ofPred_eq, not_not] at h1
  obtain ⟨hcl, hlam⟩ := h1
  rw [hSae, Set.mem_ofPred_eq, not_not] at hae0
  have hlamB : ∀ u ∈ Set.Icc (0 : ℝ) T, logRatio Φ g fin u Z₀ ≤ B * p := fun u hu => by
    have := hlam u hu
    have := le_abs_self (logRatio Φ g fin u Z₀)
    have := mul_le_mul_of_nonneg_right (show C₁ ≤ B by linarith [le_abs_self C₁]) hp0.le
    linarith
  have hclB : ∀ u ∈ Set.Icc (0 : ℝ) T, ∀ i, phaseDist (Φ u Z₀ i) (φ u 0 (Z₀ i)) ≤ B * η :=
    fun u hu i => (hcl i u hu).trans
      (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C₁]) hη0)
  have hoccZ : ∀ u ∈ Set.Icc (0 : ℝ) T, OccupationCondition β 1 C₂' (Φ u Z₀) := by
    intro u hu
    have hOb : OccupationCondition β (1 + |C₁|) C₂ (fun i => φ u 0 (Z₀ i)) := by
      by_contra hcon
      apply hoc
      rw [hSocc, Set.mem_ofPred_eq]
      exact ⟨u, hu, hcon⟩
    exact hNear N hN₁ (Φ u Z₀) _ hOb fun i =>
      (hcl i u hu).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hη0)
  -- off `Ex`, `eq:fixed` holds
  have hnotBad : ∀ u ∈ Set.Icc (0 : ℝ) T, (u, Z₀) ∉ Ex →
      |P u (Φ u Z₀)| ≤ L₀ ^ (-c₁) * p ∧
      |fluctRcalU g bt Kε u (Φ u Z₀) - Q u (Φ u Z₀)| ≤ CF * A * p + R u (Φ u Z₀) := by
    intro u hu hEx
    have hnb : Φ u Z₀ ∉ FluctCorrectionBad g bt Kε P Q R β κ CF c₁ A 1 C₂' u := by
      intro hbad
      exact hEx ⟨(hGb u hu).1 hbad, hlamB u hu⟩
    simp only [FluctCorrectionBad, Set.mem_ofPred_eq, not_and, not_or, not_lt] at hnb
    exact hnb (hoccZ u hu)
  have hP0 : |P 0 (Φ 0 Z₀)| ≤ L₀ ^ (-c₁) * p :=
    (hnotBad 0 ⟨le_rfl, hT.le⟩ fun h => hPZ' (Or.inl h)).1
  have hPt : |P t (Φ t Z₀)| ≤ L₀ ^ (-c₁) * p := (hnotBad t ht fun h => hPZ' (Or.inr h)).1
  -- the derivative of `G` along the trajectory
  have hder' : ∀ u, u ∈ Set.Icc (0 : ℝ) T → ∃ d : ℝ,
      HasDerivAt (fun r => fluctSum f bt r (Φ r Z₀)) d u ∧
        |d + fluctRcalU g bt Kε u (Φ u Z₀)| ≤ Cd := fun u hu => hder Z₀ u hu
  choose! G' hG' hG'C using hder'
  have htT : ∀ u ∈ Set.Icc (0 : ℝ) t, u ∈ Set.Icc (0 : ℝ) T := fun u hu => ⟨hu.1, hu.2.trans ht.2⟩
  have hN4 : (1 : ℝ) ≤ (N : ℝ) ^ (4 : ℝ) := Real.one_le_rpow hNr (by norm_num)
  have hGL : ∀ u ∈ Set.Icc (0 : ℝ) t, |G' u| ≤ KL * (N : ℝ) ^ (4 : ℝ) := by
    intro u hu
    have h1 := hG'C u (htT u hu)
    have h2 := hpoly u (htT u hu) (Φ u Z₀)
    have h3 := abs_sub_le (G' u) (G' u + fluctRcalU g bt Kε u (Φ u Z₀)) 0
    simp only [sub_zero] at h3
    rw [show G' u - (G' u + fluctRcalU g bt Kε u (Φ u Z₀)) =
      -fluctRcalU g bt Kε u (Φ u Z₀) by ring, abs_neg] at h3
    have h4 : Cp * (N : ℝ) ^ (4 : ℝ) ≤ |Cp| * (N : ℝ) ^ (4 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    have h5 : Cd ≤ |Cd| * (N : ℝ) ^ (4 : ℝ) :=
      (le_abs_self Cd).trans (le_mul_of_one_le_right (abs_nonneg _) hN4)
    have h7 : KL * (N : ℝ) ^ (4 : ℝ) =
        |Cd| * (N : ℝ) ^ (4 : ℝ) + |Cp| * (N : ℝ) ^ (4 : ℝ) + (N : ℝ) ^ (4 : ℝ) := by
      rw [hKL]; ring
    linarith
  have hQZ : ∀ u ∈ Set.Icc (0 : ℝ) t, |Q u (Φ u Z₀)| ≤ (N : ℝ) ^ kk := fun u hu => by
    have := hQR u (htT u hu) (Φ u Z₀); linarith [this.1, this.2]
  have hR0Z : ∀ u ∈ Set.Icc (0 : ℝ) t, 0 ≤ R u (Φ u Z₀) := fun u hu => (hQR u (htT u hu) (Φ u Z₀)).1
  have hRmeas : Measurable (fun u => R u (Φ u Z₀)) := by
    have : Measurable (fun u : ℝ => (u, Φ u Z₀)) :=
      measurable_id.prodMk (hΦc.comp (continuous_id.prodMk continuous_const)).measurable
    exact hRm.comp this
  have hRint : IntervalIntegrable (fun u => R u (Φ u Z₀)) volume 0 t := by
    refine IntegrableOn.intervalIntegrable ?_
    refine Measure.integrableOn_of_bounded (M := (N : ℝ) ^ kk) isCompact_uIcc.measure_lt_top.ne
      hRmeas.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_uIcc fun s hs => ?_
    rw [Set.uIcc_of_le ht.1] at hs
    have := hQR s (htT s hs) (Φ s Z₀)
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]
    linarith [abs_nonneg (Q s (Φ s Z₀))]
  set ρ : ℝ := max CRc 0 * L₀ ^ (-cRc) * p with hρ
  have hRbd : ∫ u in (0 : ℝ)..t, R u (Φ u Z₀) ≤ ρ := by
    by_contra hcon
    apply hRZ
    rw [hSR, Set.mem_ofPred_eq]
    refine ⟨t, ht, fun u hu => ⟨hlamB u (htT u hu), hclB u (htT u hu)⟩, ?_⟩
    have : CRc * L₀ ^ (-cRc) * p ≤ ρ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_pos_of_pos (by linarith) _).le) hp0.le
    linarith [not_le.1 hcon]
  set E : Set ℝ := {u | u ∈ Set.Icc (0 : ℝ) T ∧ (u, Z₀) ∈ Ex} with hE
  have hEm : MeasurableSet E := measurableSet_Icc.inter (measurable_prodMk_right hExm)
  have hEη : volume E ≤ ENNReal.ofReal q := by
    by_contra hcon
    apply hex
    rw [hSexc, Set.mem_ofPred_eq]
    exact not_le.1 hcon
  have hgood : ∀ u ∈ Set.Icc (0 : ℝ) t, u ∉ E →
      |G' u + Q u (Φ u Z₀)| ≤ (|Cd| + |CF| * A * p) + R u (Φ u Z₀) := by
    intro u hu huE
    have hEx : (u, Z₀) ∉ Ex := fun h => huE ⟨htT u hu, h⟩
    have h1 := (hnotBad u (htT u hu) hEx).2
    have h2 := hG'C u (htT u hu)
    have h3 : CF * A * p ≤ |CF| * A * p :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
        hp0.le
    have h4 := abs_add_le (G' u + fluctRcalU g bt Kε u (Φ u Z₀))
      (-(fluctRcalU g bt Kε u (Φ u Z₀) - Q u (Φ u Z₀)))
    rw [abs_neg, show G' u + fluctRcalU g bt Kε u (Φ u Z₀) +
      -(fluctRcalU g bt Kε u (Φ u Z₀) - Q u (Φ u Z₀)) = G' u + Q u (Φ u Z₀) by ring] at h4
    linarith [le_abs_self Cd]
  have hPeq := (hae0 0 ⟨le_rfl, hT.le⟩ t ⟨ht.1, ht.2⟩)
  have hcore := fluct_increment_core (G := fun r => fluctSum f bt r (Φ r Z₀)) (G' := G')
    (pP := fun u => P u (Φ u Z₀)) (Qt := fun u => Q u (Φ u Z₀)) (Rt := fun u => R u (Φ u Z₀))
    (E := E) (a := |Cd| + |CF| * A * p) (δ := L₀ ^ (-c₁) * p) (ρ := ρ)
    (L := KL * (N : ℝ) ^ (4 : ℝ)) (Lq := (N : ℝ) ^ kk) (η := q) ht.1
    (fun u hu => hG' u (htT u hu)) hGL hPeq.1 hPeq.2 hQZ hRint hR0Z hRbd hEm hEη hq0.le hgood
    (add_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg (abs_nonneg _) (by linarith)) hp0.le))
    hP0 hPt
  -- the final bound
  have hL1 : L₀ ^ (-c₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL₀1 (by linarith)
  have hLR : L₀ ^ (-cRc) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL₀1 (by linarith)
  have hb1 : 2 * (L₀ ^ (-c₁) * p) ≤ 2 * p := by
    have := mul_le_mul_of_nonneg_right hL1 hp0.le; linarith
  have hb2 : t * (|Cd| + |CF| * A * p) ≤ T * (|Cd| + |CF| * A) * p := by
    have h1 : |Cd| + |CF| * A * p ≤ (|Cd| + |CF| * A) * p := by
      have := mul_le_mul_of_nonneg_left hp1 (abs_nonneg Cd)
      rw [mul_one] at this
      rw [add_mul]; linarith
    calc t * (|Cd| + |CF| * A * p) ≤ T * (|Cd| + |CF| * A * p) :=
          mul_le_mul_of_nonneg_right ht.2
            (add_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg (abs_nonneg _) (by linarith)) hp0.le))
      _ ≤ T * ((|Cd| + |CF| * A) * p) := mul_le_mul_of_nonneg_left h1 hT.le
      _ = T * (|Cd| + |CF| * A) * p := by ring
  have hb3 : ρ ≤ max CRc 0 * p := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLR (le_max_right CRc 0)) hp0.le
    rw [mul_one] at this
    exact this
  have hb4 : (KL * (N : ℝ) ^ (4 : ℝ) + (N : ℝ) ^ kk) * q ≤ p := by
    have e1 : (N : ℝ) ^ (4 : ℝ) * q * (2 * KL) ≤ 1 := (le_div_iff₀ (by positivity)).1 hE1
    have e2 : (N : ℝ) ^ kk * q * 2 ≤ 1 := (le_div_iff₀ two_pos).1 hE2
    have : (KL * (N : ℝ) ^ (4 : ℝ) + (N : ℝ) ^ kk) * q =
        (N : ℝ) ^ (4 : ℝ) * q * (2 * KL) / 2 + (N : ℝ) ^ kk * q * 2 / 2 := by ring
    linarith
  have hGt : |fluctSum f bt t (Φ t Z₀) - fluctSum f bt 0 (Φ 0 Z₀)| ≤ K * p := by
    have : K * p = 2 * p + T * (|Cd| + |CF| * A) * p + max CRc 0 * p + p := by rw [hKdef]; ring
    linarith
  have h0 : b t ζ 0 = bt 0 := hbteq 0 ⟨by norm_num, by linarith⟩
  rw [fluct_pairing_sub_eq hbt h0 hΦ Z₀] at hZ₀
  have hsq : (N : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt N)⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hNpos.le]
  rw [hsq, abs_mul, abs_inv, abs_of_pos (Real.sqrt_pos.2 hNpos)] at hZ₀
  have hKC : K ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hs0 : 0 < Real.sqrt N := Real.sqrt_pos.2 hNpos
  have : (Real.sqrt N)⁻¹ * |fluctSum f bt t (Φ t Z₀) - fluctSum f bt 0 (Φ 0 Z₀)| ≤
      C * (p / Real.sqrt N) := by
    rw [div_eq_mul_inv, ← mul_assoc, mul_comm _ (Real.sqrt N)⁻¹]
    refine mul_le_mul_of_nonneg_left (hGt.trans ?_) (inv_nonneg.2 hs0.le)
    exact mul_le_mul_of_nonneg_right hKC hp0.le
  exact absurd hZ₀ (not_lt.2 this)

end CoulombCutoff
