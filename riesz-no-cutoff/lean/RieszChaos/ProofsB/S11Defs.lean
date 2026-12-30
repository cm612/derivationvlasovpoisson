module

public import RieszChaos.ProofsB.S10.S10Rows
public import RieszChaos.Proofs.RegKernelVelocity
public import RieszChaos.ProofsB.S4.S4Scales
public import RieszChaos.ProofsB.S10.S10RowWbp

/-!
# S11: the transcendence-cost estimate `eq:transcost` (TeX 1674--1692)

Definitions for job S11 of `harness/PLAN-MICRO.md`.

The objects formalised here are exactly the ones entering the left hand side
of `eq:transcost` (TeX 1695--1700):

* `transEta`: the smooth cutoff `η(u)`, equal to `0` until `20 m` and to `1`
  after `40 m` (TeX 1552--1553), implemented from the standing cutoff `χ`;
* `switchCij`: the product cutoff
  `C^{ij} = 1 - ∏_{k ≠ i, j} (1 - C_{ik})(1 - C_{jk})` (TeX 1554--1555);
* `truncKernel` and `derivFactor`: the truncated relative kernels
  `k_l(Y) = (a + |Y|)^{-l + d} 1_{|Y| ≤ 2 R_*}`, `l = 2, 3`, and the
  derivative factor `u k_3 + k_2` (TeX 1676--1678);
* `predictionPhi`, `predictionLT`: the phase function associated with
  `L_{ij} = (ψ_{i} - ψ_{j}) · q(X_i - X_j) (1 - χ(|V_i - V_j| / w))` and
  its transport variation `𝒯 L_{ij}` along the predicted paths.  In the
  paper `𝒯 = D_N - ∂_u` where `D_N` is the space-time Newton transport
  operator; because the explicit time `s + u` is annihilated (the `∂_u`
  contribution cancels the `∂_t` part of `D_N`), `𝒯 L_{ij}` is the chain
  rule derivative of `predictionPhi` in the two phase arguments along the
  predicted-path variations `𝒯 Z_i^*`, `𝒯 Z_j^*`;
* `transcostLHS`, `transcostBound`, `transcostHscale`: the two sides of
  `eq:transcost` and the scale `H` of TeX 953--954.

The final assembly is in `S11Assembly.lean`; the deterministic
decomposition and the `u ≤ 40 m` support restriction are in `S11Det.lean`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

/-! ## The cutoff `η` and the product cutoff `C^{ij}` -/

/-- The smooth cutoff `η` of TeX 1552--1553:
`η(u) = 1 - χ(u / (20 m))`.  It is `0` for `u ≤ 20 m` and `1` for
`u ≥ 40 m`. -/
noncomputable def transEta (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ) (u : ℝ) : ℝ :=
  1 - χ (u / (20 * signm row N))

/-- `C^{ij} = 1 - ∏_{k ≠ i, j}(1 - C_{ik})(1 - C_{jk})` of TeX 1554--1555. -/
noncomputable def switchCij (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ)
    (i j : Fin N) (Z : Config N) : ℝ :=
  1 - ∏ k ∈ predictionIndexSet i j,
    (1 - switchC χ row N (Z i) (Z k)) * (1 - switchC χ row N (Z j) (Z k))

/-! ## Truncated relative kernels -/

/-- The truncated relative kernel `k_l(Y) = (a + |Y|)^{-l + d} 1_{|Y| ≤ 2 R_*}`
of TeX 1676--1677. -/
noncomputable def truncKernel (row : ScalesRow) (N : ℕ) (l : ℝ) (Y : Pos) : ℝ :=
  (signA row N + ‖Y‖) ^ (-l + (row.d : ℝ)) *
    (if ‖Y‖ ≤ 2 * signRstar row N then (1 : ℝ) else 0)

/-- The derivative factor `u k_3 + k_2` of TeX 1678. -/
noncomputable def derivFactor (row : ScalesRow) (N : ℕ) (u : ℝ) (Y : Pos) : ℝ :=
  u * truncKernel row N 3 Y + truncKernel row N 2 Y

/-! ## The multiplier `L_{ij}` and its transport variation `𝒯 L_{ij}` -/

/-- The predicted relative position `Y^* = X_i^*(u) - X_j^*(u)` of TeX 1676. -/
noncomputable def predRelPos {α T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (N : ℕ) (i j : Fin N) (u : ℝ) (Z : Config N) : Pos :=
  position (predictedPath α χ row flow.Φ n s N i j i u Z) -
    position (predictedPath α χ row flow.Φ n s N i j j u Z)

/-- The phase function
`Φ(u, z_i, z_j) = (ψ_{s+u}(z_i) - ψ_{s+u}(z_j)) · q(x_i - x_j)
(1 - χ(|v_i - v_j| / w))` whose value at `(Z_i^*, Z_j^*)` is the
multiplier `L_{ij}(u)` of TeX 1541--1544. -/
noncomputable def predictionPhi (α : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (N : ℕ) (s u : ℝ) (p : Phase × Phase) : ℝ :=
  ⟪velocityScore f (s + u) p.1 - velocityScore f (s + u) p.2,
    predictionForce α χ row N (position p.1 - position p.2)⟫_ℝ *
    (1 - χ (‖velocity p.1 - velocity p.2‖ / signW row N))

/-- The transport variation `𝒯 L_{ij}(u)` of the multiplier along the
predicted paths: the derivative of `predictionPhi` in the two phase
arguments `(Z_i^*, Z_j^*)` in the directions
`(𝒯 Z_i^*, 𝒯 Z_j^*) = (testedVariation i, testedVariation j)`. -/
noncomputable def predictionLT (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (N : ℕ) (i j : Fin N) (u : ℝ) (Z : Config N) : ℝ :=
  fderiv ℝ (predictionPhi α f χ row N s u)
    (predictedPath α χ row flow.Φ n s N i j i u Z,
      predictedPath α χ row flow.Φ n s N i j j u Z)
    (testedVariation α χ row flow.Φ n s N i j i n u Z,
      testedVariation α χ row flow.Φ n s N i j j n u Z)

/-! ## The two sides of `eq:transcost` -/

/-- The left hand side of `eq:transcost` (TeX 1697--1698):
`N⁻¹ ∑_{i<j} ∫_0^h E[(1 - η(u) C^{ij}) |𝒯 L_{ij}(u)|] du`. -/
noncomputable def transcostLHS (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) *
    ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
      ∫ u in (0 : ℝ)..(signH row N),
        ∫ Z : Config N,
          (1 - transEta χ row N u * switchCij χ row N i j Z) *
            |predictionLT α T f χ row flow n s N i j u Z|
          ∂(productLaw f s N)

/-- The right hand side of `eq:transcost` (TeX 1698--1700):
`R_*^d [h^d + N m² b^{1+d} + N h²(h² (b')^{1+d} + h⁴ b^{1+d} + N⁻¹)]`. -/
noncomputable def transcostBound (row : ScalesRow) (N : ℕ) : ℝ :=
  signRstar row N ^ (row.d : ℝ) *
    (signH row N ^ (row.d : ℝ)
      + (N : ℝ) * signm row N ^ 2 * signB row N ^ (1 + (row.d : ℝ))
      + (N : ℝ) * signH row N ^ 2 *
          (signH row N ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ))
            + signH row N ^ 4 * signB row N ^ (1 + (row.d : ℝ))
            + (N : ℝ)⁻¹))

/-- The scale `H` of TeX 953--954: `H = 1` in the subcritical row and
`H = h^{-1/2} = N^ω` in the Coulomb row. -/
noncomputable def transcostHscale (row : ScalesRow) (N : ℕ) : ℝ :=
  if (row.d : ℝ) = 0 then (signH row N) ^ (-(1 / 2 : ℝ)) else 1

/-! ## Elementary facts -/

/-- `transEta` vanishes for `u ≤ 20 m`. -/
lemma transEta_eq_zero {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow)
    {N : ℕ} (hN : 1 ≤ N) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 20 * signm row N) :
    transEta χ row N u = 0 := by
  unfold transEta
  have hm : 0 < signm row N := signm_pos row hN
  have h20 : 0 < 20 * signm row N := by positivity
  have hu0' : 0 ≤ u / (20 * signm row N) := div_nonneg hu0 h20.le
  have hu1 : u / (20 * signm row N) ≤ 1 := by
    rw [div_le_one h20]
    linarith
  rw [hχ.eq_one _ hu0' hu1]
  ring

/-- `transEta` equals `1` for `u ≥ 40 m`. -/
lemma transEta_eq_one {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow)
    {N : ℕ} (hN : 1 ≤ N) {u : ℝ} (hu : 40 * signm row N ≤ u) :
    transEta χ row N u = 1 := by
  unfold transEta
  have hm : 0 < signm row N := signm_pos row hN
  have h2 : (2 : ℝ) ≤ u / (20 * signm row N) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [hχ.eq_zero _ h2]
  ring

/-- `0 ≤ transEta ≤ 1` on `[0, h]` when `h` is positive. -/
lemma transEta_mem_Icc {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow)
    {N : ℕ} (hN : 1 ≤ N) {u : ℝ} (hu0 : 0 ≤ u) :
    0 ≤ transEta χ row N u ∧ transEta χ row N u ≤ 1 := by
  unfold transEta
  have hm : 0 < signm row N := signm_pos row hN
  have hr : 0 ≤ u / (20 * signm row N) :=
    div_nonneg hu0 (by positivity)
  have h0 : 0 ≤ χ (u / (20 * signm row N)) := hχ.nonneg hr
  have h1 : χ (u / (20 * signm row N)) ≤ 1 := hχ.le_one hr
  constructor <;> linarith


/-- Explicit formula for `switchMinimum` obtained by expanding the quadratic
at its minimiser. -/
lemma switchMinimum_eq {row : ScalesRow} {N : ℕ} (hN : 1 ≤ N) (Y W : Pos) :
    switchMinimum row N Y W =
      ‖Y‖ ^ 2 / predictionRadius row N (signB row N) W ^ 2 -
        ⟪Y, W⟫_ℝ ^ 2 * signm row N ^ 2 /
          (predictionRadius row N (signB row N) W ^ 2 *
            (‖W‖ ^ 2 * signm row N ^ 2 + predictionRadius row N (signB row N) W ^ 2)) := by
  unfold switchMinimum switchQuadratic switchMinimizer
  have hB : 0 < predictionRadius row N (signB row N) W :=
    predictionRadius_pos row hN (signB_pos row hN) W
  have hm : 0 < signm row N := signm_pos row hN
  set B := predictionRadius row N (signB row N) W
  set m := signm row N
  set t := -⟪Y, W⟫_ℝ / (‖W‖ ^ 2 + B ^ 2 / m ^ 2)
  have hBne : B ≠ 0 := hB.ne'
  have hmne : m ≠ 0 := hm.ne'
  have hD : ‖W‖ ^ 2 + B ^ 2 / m ^ 2 ≠ 0 := by
    have : 0 < B ^ 2 / m ^ 2 := by positivity
    nlinarith [sq_nonneg ‖W‖]
  have hexp : ‖Y + t • W‖ ^ 2 = ‖Y‖ ^ 2 + 2 * t * ⟪Y, W⟫_ℝ + t ^ 2 * ‖W‖ ^ 2 := by
    rw [norm_add_sq_real]
    have h1 : ‖t • W‖ ^ 2 = t ^ 2 * ‖W‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [h1, inner_smul_right]
    ring
  rw [hexp]
  rw [show t = -⟪Y, W⟫_ℝ / (‖W‖ ^ 2 + B ^ 2 / m ^ 2) from rfl]
  field_simp [hBne, hmne, hD]
  ring

/-- `switchMinimum` is nonnegative. -/
lemma switchMinimum_nonneg' {row : ScalesRow} {N : ℕ} (hN : 1 ≤ N) (Y W : Pos) :
    0 ≤ switchMinimum row N Y W := by
  rw [switchMinimum_eq hN]
  have hB : 0 < predictionRadius row N (signB row N) W :=
    predictionRadius_pos row hN (signB_pos row hN) W
  have hm : 0 < signm row N := signm_pos row hN
  have hden : 0 < predictionRadius row N (signB row N) W ^ 2 *
      (‖W‖ ^ 2 * signm row N ^ 2 + predictionRadius row N (signB row N) W ^ 2) := by
    have : 0 < ‖W‖ ^ 2 * signm row N ^ 2 + predictionRadius row N (signB row N) W ^ 2 := by
      have : 0 < predictionRadius row N (signB row N) W ^ 2 := by positivity
      nlinarith [sq_nonneg ‖W‖]
    positivity
  have hcs : ⟪Y, W⟫_ℝ ^ 2 ≤ ‖Y‖ ^ 2 * ‖W‖ ^ 2 := by
    have h := abs_real_inner_le_norm Y W
    have hsq : |⟪Y, W⟫_ℝ| ^ 2 ≤ (‖Y‖ * ‖W‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hsq
    calc ⟪Y, W⟫_ℝ ^ 2 ≤ (‖Y‖ * ‖W‖) ^ 2 := hsq
      _ = ‖Y‖ ^ 2 * ‖W‖ ^ 2 := by ring
  have hle : ⟪Y, W⟫_ℝ ^ 2 * signm row N ^ 2 ≤
      ‖Y‖ ^ 2 * (‖W‖ ^ 2 * signm row N ^ 2 + predictionRadius row N (signB row N) W ^ 2) := by
    have h2 : ⟪Y, W⟫_ℝ ^ 2 * signm row N ^ 2 ≤ ‖Y‖ ^ 2 * ‖W‖ ^ 2 * signm row N ^ 2 := by
      have : 0 ≤ signm row N ^ 2 := sq_nonneg _
      nlinarith
    have h3 : 0 ≤ ‖Y‖ ^ 2 * predictionRadius row N (signB row N) W ^ 2 := by positivity
    have h4 := mul_add (‖Y‖ ^ 2) (‖W‖ ^ 2 * signm row N ^ 2)
      (predictionRadius row N (signB row N) W ^ 2)
    linarith
  have hB2 : 0 < predictionRadius row N (signB row N) W ^ 2 := by positivity
  rw [sub_nonneg]
  rw [div_le_div_iff₀ hden hB2]
  nlinarith

/-- `C_ik = 1` when `|Y| ≤ 2 B_b(W)` (TeX 1508). -/
lemma switchC_eq_one_of_norm_le {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow)
    {N : ℕ} (hN : 1 ≤ N) (zi zk : Phase)
    (h : ‖position zi - position zk‖ ≤
      2 * predictionRadius row N (signB row N) (velocity zi - velocity zk)) :
    switchC χ row N zi zk = 1 := by
  unfold switchC
  have hB : 0 < predictionRadius row N (signB row N) (velocity zi - velocity zk) :=
    predictionRadius_pos row hN (signB_pos row hN) _
  have hmin := switchMinimum_nonneg' (row := row) hN
    (position zi - position zk) (velocity zi - velocity zk)
  have hle4 : switchMinimum row N (position zi - position zk)
      (velocity zi - velocity zk) ≤ 4 := by
    rw [switchMinimum_eq hN]
    have hB2 : 0 < predictionRadius row N (signB row N) (velocity zi - velocity zk) ^ 2 :=
      by positivity
    have h1 : ‖position zi - position zk‖ ^ 2 /
        predictionRadius row N (signB row N) (velocity zi - velocity zk) ^ 2 ≤ 4 := by
      rw [div_le_iff₀ hB2]
      nlinarith [norm_nonneg (position zi - position zk)]
    have hden : 0 ≤ predictionRadius row N (signB row N) (velocity zi - velocity zk) ^ 2 *
        (‖velocity zi - velocity zk‖ ^ 2 * signm row N ^ 2 +
          predictionRadius row N (signB row N) (velocity zi - velocity zk) ^ 2) := by
      have : 0 < ‖velocity zi - velocity zk‖ ^ 2 * signm row N ^ 2 +
          predictionRadius row N (signB row N) (velocity zi - velocity zk) ^ 2 := by
        have : 0 < predictionRadius row N (signB row N) (velocity zi - velocity zk) ^ 2 := by
          positivity
        nlinarith [sq_nonneg ‖velocity zi - velocity zk‖]
      positivity
    have h2 : 0 ≤ ⟪position zi - position zk, velocity zi - velocity zk⟫_ℝ ^ 2 *
        signm row N ^ 2 /
        (predictionRadius row N (signB row N) (velocity zi - velocity zk) ^ 2 *
          (‖velocity zi - velocity zk‖ ^ 2 * signm row N ^ 2 +
            predictionRadius row N (signB row N) (velocity zi - velocity zk) ^ 2)) := by
      positivity
    linarith
  have harg0 : 0 ≤ (1 / 4 : ℝ) * switchMinimum row N (position zi - position zk)
      (velocity zi - velocity zk) := by positivity
  have harg1 : (1 / 4 : ℝ) * switchMinimum row N (position zi - position zk)
      (velocity zi - velocity zk) ≤ 1 := by linarith
  exact hχ.eq_one _ harg0 harg1

/-- `0 ≤ C_ik ≤ 1`. -/
lemma switchC_mem_Icc {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow)
    {N : ℕ} (hN : 1 ≤ N) (zi zk : Phase) :
    0 ≤ switchC χ row N zi zk ∧ switchC χ row N zi zk ≤ 1 := by
  unfold switchC
  have hmin : 0 ≤ switchMinimum row N (position zi - position zk)
      (velocity zi - velocity zk) := switchMinimum_nonneg' hN _ _
  have hr0 : 0 ≤ (1 / 4 : ℝ) * switchMinimum row N (position zi - position zk)
      (velocity zi - velocity zk) := by positivity
  have h1 := smoothCutoff_nonneg_le_one hχ hr0
  constructor
  · linarith [h1.1]
  · -- `χ(r) ≤ χ(0) = 1`
    have hm := hχ.antitoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr0) hr0
    rw [hχ.eq_one 0 le_rfl (by norm_num)] at hm
    exact hm

/-- Product of nonnegative reals is nonnegative. -/
lemma finset_prod_nonneg_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ k ∈ s, 0 ≤ f k) : 0 ≤ ∏ k ∈ s, f k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact mul_nonneg (h0 a (Finset.mem_insert_self a s))
        (ih (fun k hk => h0 k (Finset.mem_insert_of_mem hk)))

/-- Product of reals in `[0, 1]` is at most one. -/
lemma finset_prod_le_one_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ k ∈ s, 0 ≤ f k) (h1 : ∀ k ∈ s, f k ≤ 1) :
    ∏ k ∈ s, f k ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hfa0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
      have hfa1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
      have hs0 : 0 ≤ ∏ k ∈ s, f k :=
        finset_prod_nonneg_real s f (fun k hk => h0 k (Finset.mem_insert_of_mem hk))
      have ih' : ∏ k ∈ s, f k ≤ 1 :=
        ih (fun k hk => h0 k (Finset.mem_insert_of_mem hk))
           (fun k hk => h1 k (Finset.mem_insert_of_mem hk))
      calc f a * ∏ k ∈ s, f k ≤ 1 * 1 := mul_le_mul hfa1 ih' hs0 (by norm_num)
        _ = 1 := by norm_num

/-- `0 ≤ C^{ij} ≤ 1`. -/
lemma switchCij_mem_Icc {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow)
    {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) (Z : Config N) :
    0 ≤ switchCij χ row N i j Z ∧ switchCij χ row N i j Z ≤ 1 := by
  unfold switchCij
  have hprod0 : 0 ≤ ∏ k ∈ predictionIndexSet i j,
      (1 - switchC χ row N (Z i) (Z k)) * (1 - switchC χ row N (Z j) (Z k)) := by
    refine finset_prod_nonneg_real (predictionIndexSet i j) _ (fun k _ => ?_)
    have hi0 := (switchC_mem_Icc hχ row hN (Z i) (Z k)).2
    have hi1 := (switchC_mem_Icc hχ row hN (Z i) (Z k)).1
    have hj0 := (switchC_mem_Icc hχ row hN (Z j) (Z k)).2
    have hj1 := (switchC_mem_Icc hχ row hN (Z j) (Z k)).1
    nlinarith
  have hprod1 : ∏ k ∈ predictionIndexSet i j,
      (1 - switchC χ row N (Z i) (Z k)) * (1 - switchC χ row N (Z j) (Z k)) ≤ 1 := by
    refine finset_prod_le_one_real (predictionIndexSet i j) _ (fun k _ => ?_) (fun k _ => ?_)
    · have hi0 := (switchC_mem_Icc hχ row hN (Z i) (Z k)).2
      have hi1 := (switchC_mem_Icc hχ row hN (Z i) (Z k)).1
      have hj0 := (switchC_mem_Icc hχ row hN (Z j) (Z k)).2
      have hj1 := (switchC_mem_Icc hχ row hN (Z j) (Z k)).1
      nlinarith
    · have hi0 := (switchC_mem_Icc hχ row hN (Z i) (Z k)).2
      have hi1 := (switchC_mem_Icc hχ row hN (Z i) (Z k)).1
      have hj0 := (switchC_mem_Icc hχ row hN (Z j) (Z k)).2
      have hj1 := (switchC_mem_Icc hχ row hN (Z j) (Z k)).1
      nlinarith
  constructor <;> linarith

/-- If some factor `C_{ik}` or `C_{jk}` equals `1`, then `C^{ij} = 1`. -/
lemma switchCij_eq_one_of_left {χ : ℝ → ℝ} (row : ScalesRow) (N : ℕ)
    (i j k : Fin N) (Z : Config N) (hk : k ∈ predictionIndexSet i j)
    (hC : switchC χ row N (Z i) (Z k) = 1) :
    switchCij χ row N i j Z = 1 := by
  unfold switchCij
  have hzero : ∏ l ∈ predictionIndexSet i j,
      (1 - switchC χ row N (Z i) (Z l)) * (1 - switchC χ row N (Z j) (Z l)) = 0 := by
    exact Finset.prod_eq_zero hk (by rw [hC]; ring)
  rw [hzero]
  ring

/-- If some factor `C_{jk}` equals `1`, then `C^{ij} = 1`. -/
lemma switchCij_eq_one_of_right {χ : ℝ → ℝ} (row : ScalesRow) (N : ℕ)
    (i j k : Fin N) (Z : Config N) (hk : k ∈ predictionIndexSet i j)
    (hC : switchC χ row N (Z j) (Z k) = 1) :
    switchCij χ row N i j Z = 1 := by
  unfold switchCij
  have hzero : ∏ l ∈ predictionIndexSet i j,
      (1 - switchC χ row N (Z i) (Z l)) * (1 - switchC χ row N (Z j) (Z l)) = 0 := by
    exact Finset.prod_eq_zero hk (by rw [hC]; ring)
  rw [hzero]
  ring

/-- `truncKernel` is nonnegative. -/
lemma truncKernel_nonneg {row : ScalesRow} {N : ℕ} (hN : 1 ≤ N) (l : ℝ) (Y : Pos) :
    0 ≤ truncKernel row N l Y := by
  unfold truncKernel
  have ha : 0 < signA row N := signA_pos row hN
  have hbase : 0 < signA row N + ‖Y‖ := by positivity
  have hpow : 0 ≤ (signA row N + ‖Y‖) ^ (-l + (row.d : ℝ)) :=
    Real.rpow_nonneg hbase.le _
  have hind : 0 ≤ (if ‖Y‖ ≤ 2 * signRstar row N then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  exact mul_nonneg hpow hind

/-- `derivFactor` is nonnegative on `u ≥ 0`. -/
lemma derivFactor_nonneg {row : ScalesRow} {N : ℕ} (hN : 1 ≤ N) {u : ℝ} (hu : 0 ≤ u)
    (Y : Pos) : 0 ≤ derivFactor row N u Y := by
  unfold derivFactor
  exact add_nonneg (mul_nonneg hu (truncKernel_nonneg hN 3 Y))
    (truncKernel_nonneg hN 2 Y)

end RieszChaos.ProofsB.S11
