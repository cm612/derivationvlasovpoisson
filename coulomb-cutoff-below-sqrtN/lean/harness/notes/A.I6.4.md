# A.I6.4 `glz_decoupled_moment` — DECOMPOSE (lean-expert, 2026-12-16)

Old file kept for reference: `harness/notes/A.I6.4-old-GLZ.lean.txt` (contains the proved
`glz_conditional_rosenthal`, whose proof adapts to Step A below).

## 1. Check of attempt 2's open lemmas

Normalisation: `h = ‖H‖₂`, `o = ‖H‖_op`, `R = ‖H‖_row`, `A = ‖H‖_∞`.

* `rosenthal_pinelis_moment` (max form): TRUE, but its proof needs Hoffmann-Jørgensen-type
  sum/max conversions on top of a Rosenthal inequality. Replaced by the weaker sum form.
* `talagrand_moment`: TRUE ([GLZ] Prop. 3.1 = Talagrand–Massart + Hoffmann-Jørgensen), but needs
  the entropy method or Talagrand's induction. Its intended use (sup over a countable dense subset
  of the unit ball of `L²(μ)`) also needs `L²(μ)` separable, which fails for a general
  measurable space `α`. Not needed by the new route: deleted.
* `glz_phi_moment`: TRUE, and its constants are right. It is [GLZ] (3.8) for the `L²(μ)`-valued
  sum `∑_j H(·,y_j)`, with `E|S| ≤ √N h`, `σ ≤ √N o`, `max ≤ R`, divided by `N`. Its content is
  kept as `glz_Z_moment`, unnormalised (`colMoment = N·X`), and proved without Talagrand.
* `glz_max_term`: TRUE (the `N^{1/q}` loss comes from `max ≤ ℓ^q`).
* `glz_decoupled_moment_small_q`: TRUE, because the theorem is true, but it had no viable route.
  For `q < log N` the max-form term `q‖max_i |N⁻¹∑_j H(x_i,y_j)|‖_q` is genuinely of order
  `q √(log N / N) R`, which is too large. [GLZ] never meet this term: they use Rosenthal in
  *sum* form, (3.11) and (3.13), and convert sums to maxima only at the end, with their (2.6).
* Together they implied the theorem. The assembly (`glz_assembly_arith`, old) was correct.

Why attempts 1 and 2 failed:
* The max-form Rosenthal made the proof depend on a maximal term, which costs a factor `N^{1/q}`.
  It also forced the split at `q = log N`, with no route on the small side.
* The two deep inputs (Talagrand and the max-form Rosenthal) were left unproved, and they are the
  hard part.

## 2. Route chosen (no entropy method, no Talagrand)

The only deep input is the Rosenthal–Pinelis inequality in **sum form, for bounded summands**,
with an elementary leave-one-out proof (constant 3). The rest is Fubini, Minkowski,
interpolation and Young.

The cheaper route through the paper's parameters (`q = 2Ap`, `p = N^{7/50}`) was rejected.
The statement is fixed (all `q ≥ 2`, absolute constant), and the uses in §4.1 (eq:pairs) need
the sharp powers of `q` in each of the four terms, because `q` is polynomial in `N`.

Let `T = ∑_{i,j} H(x_i,y_j)` and `Z_J(y) = ‖∑_{k∈J} H(·,y_k)‖_{L²(μ)}`. Write
`colMoment J q = ‖Z_J‖_{L^q(μ^{⊗N})}`.

1. **Step A.** Rosenthal in `x` for fixed `y`, integrated in `y`:
   `‖T‖_q ≤ cA(√q√N ‖Z‖_q + q N^{1/q} ‖φ‖_{L^q(μ⊗μ^N)})`, where `φ(z,y) = ∑_j H(z,y_j)`.
2. **Step B.** Rosenthal in `y` for fixed `z`:
   `‖φ‖_q ≤ cB(√q√N (∫‖H(z,·)‖₂^q)^{1/q} + q N^{1/q} ‖H‖_{L^q})`.
3. **Interpolation.** `(∫‖H(z,·)‖₂^q)^{1/q} ≤ R^{1-2/q} h^{2/q}` and `‖H‖_q ≤ A^{1-2/q} h^{2/q}`.
   With **Young's inequality**, the products become
   `≤ 3(q^{3/2}√N R + √q N h)` and `≤ 4(q² A + √q N h)`.
   This replaces [GLZ] (2.6), and gives no `N^{1/q}` loss.
4. **Column moment** `‖Z_J‖_q ≤ C(√N h + √q√N o + q R)`, proved without Talagrand:
   * `Z_J² = ∑_k g(y_k,y_k) + ∑_{j≠k} g(y_j,y_k)`, where `g(y,y') = ∫H(z,y)H(z,y')dμ(z)`.
   * The diagonal term comes from the non-negative Rosenthal inequality.
   * The off-diagonal term goes through a random partition into rectangles `I × (J\I)`. Steps A
     and B are applied to `g` at `p = q/2`.
   * The key identity is `∑_{k∈J'} g(·,y_k) = H(∑_{k∈J'} H(·,y_k))`, so `‖·‖_{L²} ≤ o Z_{J'}`.
     This feeds `M = sup_J ‖Z_J‖_q` back into the bound. The result is
     `‖Z_J‖_q² ≤ K(a² + aM)` with `a = √N h + √q√N o + q R`, and absorption gives `M ≤ (K+1) a`.
   * The norms of `g` satisfy `‖g‖₂ ≤ o h`, `‖g‖_row ≤ o R`, `‖g‖_∞ ≤ R²`.
   * The case `q ∈ [2,4)` follows from `q = 4` by monotonicity of the moments.
5. **Assembly.** The bound is `T ≤ cA(cD + 7cB)(√q N h + q N o + q^{3/2}√N R + q² A)`.
   Dividing by `N` gives eq:glz.

DEVIATIONS from the paper and from [GLZ]: the paper quotes [GLZ, Thm 3.3]. Here [GLZ]'s
Prop. 3.1 (Talagrand) is replaced by step 4, and their max-form (3.1) plus (2.6) is replaced by
the sum-form Rosenthal plus interpolation and Young. The Rosenthal inequality is assumed only for
bounded summands. This is enough, because the case `supNorm H = ⊤` is trivial.
No statement of the paper changed.

## 3. Pieces (all `sorry` except where marked PROVED)

### MomentInequalities.lean (Rosenthal)

Throughout this section, `ξ_i` are measurable, `iIndepFun`, centred and `|ξ_i| ≤ B`;
`S = ∑ξ_i` and `f = signedPow q`, with `f(s) = s|s|^{q-2}`.

* `abs_rpow_eq_mul_signedPow`: `s·s|s|^{q-2} = |s|²|s|^{q-2} = |s|^q`.
  Use `Real.rpow_add` (for `|s| > 0`) and `Real.rpow_two` / `sq_abs`; the case `s = 0` is
  separate (`Real.zero_rpow`).
* `abs_signedPow_sub_le`: `f' = (q-1)|s|^{q-2}`, which is continuous for `q ≥ 2`. Apply the mean
  value theorem on `[b, a]` (`Convex.norm_image_sub_le_of_norm_deriv_le` on `Set.uIcc`), using
  `|u| ≤ |b| + |a-b|` on the segment. The derivative of `s|s|^{q-2}`: on `s > 0` it is `s^{q-1}`,
  on `s < 0` it is `-(-s)^{q-1}`, and at 0 it is 0 for `q > 2`. For `q = 2`, `f = id`. Possible
  shortcut: prove the bound directly for `0 ≤ b ≤ a` by monotonicity, then use oddness of `f`
  and the case `b < 0 < a`.
* `add_rpow_le_exp_split`: if `b ≤ a/q`, then `a+b ≤ (1+1/q)a`, and
  `(1+1/q)^{q-2} ≤ (1+1/q)^q ≤ e` (`Real.add_one_le_exp` gives `1+1/q ≤ e^{1/q}`, then
  `Real.exp_one_rpow`). Otherwise `a+b < (q+1)b`. Use `Real.rpow_le_rpow` (exponent `q-2 ≥ 0`).
* `mul_signedPow_sub_le`: `x(f(s+x)-f(s)) ≤ |x||f(s+x)-f(s)|`. Apply R3 with `a = s+x`, `b = s`,
  then R4, then `x²|x|^{q-2} = |x|^q`.
* `integral_mul_signedPow_erase`: `S - ξ_i = ∑_{k≠i} ξ_k`. Use `iIndepFun.indepFun_finset`
  (`{i}` versus `univ.erase i`), composed with measurable maps (`IndepFun.comp`); then
  `IndepFun.integral_comp_mul_comp` (or `IndepFun.integral_mul_eq_mul_integral`) and `hc i`.
  Integrability holds because everything is bounded (`Integrable.of_bound`).
* `integral_abs_rpow_eq_sum_increments`: R1 pointwise, `integral_finsetSum`, then subtract R2
  for each `i` (`integral_sub`, bounded).
* `integral_abs_rpow_erase_le`: independence gives
  `E|S_i + ξ_i|^q = ∫∫|s + x|^q dP_{S_i}(s) dP_{ξ_i}(x)` (`indepFun_iff_map_prod_eq_prod_map_map`
  and `integral_prod`). For fixed `s`, Jensen (`ConvexOn.map_integral_le` with
  `convexOn_rpow`/`|·|^q` and `∫x = 0`) gives `|s|^q ≤ ∫|s+x|^q`.
* `integral_sq_mul_rpow_erase_le`: independence gives `E[ξ_i²|S_i|^{q-2}] = Eξ_i² · E|S_i|^{q-2}`
  (`IndepFun.integral_comp_mul_comp`). Then Lyapunov,
  `E|S_i|^{q-2} ≤ (E|S_i|^q)^{(q-2)/q}`, either from `ConvexOn.map_integral_le` for
  `t ↦ t^{q/(q-2)}` or from `eLpNorm_le_eLpNorm_of_exponent_le`. Finish with R5 and
  `Real.rpow_le_rpow`. The case `q = 2` is separate (`rpow_zero`).
* `rosenthal_recursion`: R6a, then `integral_mono` of R6b with `s = S-ξ_i`, `x = ξ_i`
  (`sub_add_cancel`), then R6c, `integral_add` and `integral_const_mul`.
* `rpow_inv_le_of_le_mul_add`: split into two cases, `b ≤ a m^θ` and `b > a m^θ`, with
  `θ = (q-2)/q`. In the first case `m^{2/q} ≤ 2a` (divide by `m^θ > 0`; `Real.rpow_add`), then
  `Real.sqrt_le_sqrt`. In the second, `m ≤ 2b` and `Real.rpow_le_rpow`.
* `rosenthal_numeric`: `2(q-1)e ≤ 2e q` and `√(2e) ≤ 3`. Also `(2(q-1))^{1/q} ≤ 2`, because
  `2(q-1) ≤ 2^q`, and `(q+1)^{(q-2)/q} ≤ q+1`, so the second term is at most `2(q+1) ≤ 3q`
  (`Real.mul_rpow`, `Real.sqrt_eq_rpow`).
* `rosenthal_real`: PROVED from R6, R7 and R8n.
* `rosenthal_ennreal_of_real`:
  `eLpNorm_eq_lintegral_rpow_eNorm_toReal` with `ofReal_integral_eq_lintegral_ofReal`
  (bounded, hence integrable), and `ENNReal.ofReal_rpow_of_nonneg`, `ENNReal.ofReal_mul`,
  `ENNReal.ofReal_add`, `ENNReal.ofReal_sum_of_nonneg`.
* `rosenthal_sum_moment`: PROVED (`C = 3`) from R8 and R9.
* `nonneg_sum_moment`: For `r ≥ 2`, apply `rosenthal_sum_moment` to `Y_i - EY_i` (still
  independent: `iIndepFun.comp`). Then:
  * `Var ≤ EY² ≤ b EY`;
  * `E|Y-EY|^r ≤ b^{r-1}·2EY`;
  * Young: `√(r b ΣEY) ≤ (rb + ΣEY)/2` and `b^{1-1/r}(2ΣEY)^{1/r} ≤ b + 2ΣEY/r`;
  * `eLpNorm_add_le` for `ΣY = ΣEY + Σ(Y-EY)`.

  For `1 ≤ r < 2`, use `eLpNorm_le_eLpNorm_of_exponent_le` to go up to `r = 2`.

### GLZSteps.lean (generic steps)

* `glz_fiber_rosenthal`: PROVED (sum form).
* `glz_cond_rosenthal` (Step A): for each `w`, apply `rosenthal_sum_moment` with
  `ξ_i(x) = if i ∈ I then F(x_i,w) else 0`. These are independent by `iIndepFun_pi` with
  `X_i = if i ∈ I then F(·,w) else 0`. The sums satisfy `≤ n∫F(·,w)²` and `≤ n∫|F(·,w)|^q`.
  Then follow the old proof of `glz_conditional_rosenthal`: `eLpNorm_prod_le_of_fiber`,
  `lpn_const_mul`, `lintegral_prod_symm`, `Measurable.lintegral_prod_right'`. The last term is
  `(∫_w ∫_z |F|^q)^{1/q} = eLpNorm F (μ.prod P)` (`lintegral_prod_symm`).
* `glz_row_rosenthal` (Step B): Step A with `Ω = α`, `P = μ`, `F y z = G z y` (centred in `y`).
  Then transport by `Prod.swap`: `Measure.measurePreserving_swap` and
  `eLpNorm_comp_measurePreserving`.
* `glz_interp_row`: pointwise, `e_z^q = e_z^{q-2} e_z² ≤ R^{q-2} e_z²` with `e_z ≤ R`
  (`le_iSup`). Then `lintegral_const_mul'`, and Tonelli
  (`lintegral_prod`, `eLpNorm_two_eq`): `∫ e_z² = h²`. Finally take the `1/q` power
  (`ENNReal.mul_rpow_of_nonneg`, `ENNReal.rpow_mul`).
* `glz_interp_sup`: the same with `‖G(p)‖ₑ ≤ supNorm G` (`le_iSup₂`).
* `glz_young_row`, `glz_young_sup`: write the left side as `q^{c/q}·a^{1-θ}b^θ` with `θ = 2/q`
  and `c = 2` or `3`, exactly (`ENNReal.mul_rpow_of_nonneg`, `ENNReal.ofReal_rpow_of_nonneg`;
  exponent bookkeeping as in the docstrings).
  * Young: `a^{1-θ}b^θ ≤ (1-θ)a + θb ≤ a+b`. Use `Real.geom_mean_le_arith_mean2_weighted` on `toReal`, after handling `⊤` (`ENNReal.top_rpow_of_pos`).
  * `q^{2/q} ≤ 3` and `q^{3/q} ≤ 4`: from `q^{1/q} ≤ e^{1/e}`, i.e. `log q / q ≤ 1/e`
    (`Real.log_le_sub_one_of_pos` on `q/e`). Alternatively use `q^{1/q} ≤ 3/2` for `q ≥ 2`:
    then `(3/2)² ≤ 3` and `(3/2)³ ≤ 4`.
* `glz_assembly_arith`: distribute, use `glz_young_row` and `glz_young_sup` on the `Φ` part, and
  the identities `√q√N·√N = √q N`, `(√q√N)² = qN` and `√q√N·q = q^{3/2}√N` (`Real.sqrt_mul_self`,
  `Real.rpow_natCast`; see the old `glz_assembly_arith` proof for the `ofReal` bookkeeping).
* `glz_normalize`: `eLpNorm_const_smul` (`c * f x = c • f x`) gives `‖N⁻¹‖ₑ = ofReal N⁻¹`. Then
  `ENNReal.ofReal_mul` and `mul_add`. For the real identities: `field_simp`, `Real.sq_sqrt`.

### GLZGram.lean (column moment)

* `measurable_kerGram`: `StronglyMeasurable.integral_prod_right'` applied to
  `((y,y'),z) ↦ H z y * H z y'`.
* `kerGram_symm`: PROVED.
* `abs_kerGram_le`: `abs_integral_le_integral_abs`, then `norm_integral_le_of_norm_le_const`
  with `|H z y H z y'| ≤ B²`.
* `integral_kerGram_eq_zero`: `integral_integral_swap` (bounded, so integrable on the product),
  `integral_const_mul` and `hc`.
* `eLpNorm_sum_kerGram_le`: `∑_k g(z,y_k) = ∫_w H z w · v w` (`integral_finsetSum`,
  `Finset.mul_sum`, symmetry). If `c = eLpNorm v 2 μ = 0`, then `v = 0` a.e.
  (`eLpNorm_eq_zero_iff`), so the integral vanishes (`integral_congr_ae`). Otherwise apply
  `opNormL2`'s `le_iSup` at `v / c.toReal` (`integral_div`, `eLpNorm_const_smul`).
* `colMoment_kerGram_le`: pointwise G5, `lintegral_mono`, `ENNReal.mul_rpow_of_nonneg`,
  `lintegral_const_mul` (measurability of `y ↦ Z_J(y)` by `Measurable.lintegral_prod_right'`).
* `colMoment_mono`: `colMoment J p = eLpNorm (y ↦ (Z_J y).toReal) p` once `Z_J < ⊤`. Or directly apply
  `eLpNorm_le_eLpNorm_of_exponent_le` for the `ℝ≥0∞`-valued `Z_J` (`ε = ℝ≥0∞` is allowed).
* `iSup_colMoment_lt_top`: use `Z_J(y) ≤ N·supNorm H` (`eLpNorm_le_of_ae_bound`,
  `Finset.abs_sum_le_sum_abs`). This gives `colMoment ≤ N supNorm H`, and `iSup_lt_iff` over a
  `Fintype`.
* `HNorm2_kerGram_le`: `g(·,y') = H h_{y'}`. G5's argument with `v = H(·,y')` gives
  `∫_y g(y,y')² ≤ o²‖H(·,y')‖₂²`. Then integrate over `y'` (`lintegral_prod` twice, symmetric
  roles) and take square roots.
* `rowNorm_kerGram_le`: `g(y,·) = H h_y` with `h_y = H(·,y)`, and `‖h_y‖₂ = ‖H(y,·)‖₂ ≤ R`
  (symmetry).
* `supNorm_kerGram_le`: Cauchy–Schwarz (`integral_mul_le_Lp_mul_Lq_of_nonneg` with `p = q = 2`,
  or `ENNReal.lintegral_mul_le_Lp_mul_Lq`) and `‖H(·,y)‖₂ ≤ R`.
* `colMoment_sq_le`: `(eLpNorm v 2 μ)² = ofReal(∫ v²)` (`eLpNorm_two_eq`) and
  `∫(∑_k H(z,y_k))² = ∑_{j,k} g(y_j,y_k)` (`Finset.sum_mul_sum`, `integral_finsetSum`). Split off
  the diagonal (`Finset.sum_erase_add` style). Then `colMoment² = (∫⁻(Z²)^{q/2})^{2/q}`
  (`ENNReal.rpow_mul`), use `ofReal(D+O) ≤ ‖D‖ₑ+‖O‖ₑ`, and apply Minkowski
  (`ENNReal.lintegral_Lp_add_le`, `q/2 ≥ 1`).
* `glz_diag_moment`: apply `nonneg_sum_moment` with `r = q/2`, `Y_k(y) = if k∈J then g(y_k,y_k)
  else 0` (`iIndepFun_pi`) and `b = (R²).toReal`. Use `R < ⊤` (`R ≤ supNorm H`), and
  `ΣE Y_k ≤ N h²` (Tonelli).
* `offdiag_eq_partition`: double counting, with `Finset.sum_comm` over `I ∈ J.powerset`.
  For `j ≠ k` in `J`, `#{I ⊆ J : j ∈ I, k ∉ I} = 2^{|J|-2}`
  (`Finset.card_powerset` on `J \ {j,k}`). For `|J| ≤ 1` both sides are 0.
* `eLpNorm_offdiag_le_partition`: D3a, then `eLpNorm_const_smul` and `eLpNorm_sum_le`. Bound
  the sum by `card powerset · max` (`Finset.exists_max_image`, `Finset.card_powerset`):
  `4/2^{|J|} · 2^{|J|} · max = 4 max`.
* `eLpNorm_disjoint_decouple`: the map `(x,w) ↦ (i ↦ if i ∈ I then x i else w i)` equals
  `Measure.pi`-coordinatewise `Prod.fst`/`Prod.snd` after `MeasurableEquiv.arrowProdEquivProdArrow`
  (`measurePreserving_arrowProdEquivProdArrow`, `Measure.pi_map_pi`, `measurePreserving_fst/snd`
  of `μ.prod μ`). On disjoint `I, J` the integrand composed with this map is the right-hand
  integrand. Conclude with `eLpNorm_comp_measurePreserving`.
* `glz_Z_step_arith`: pure `ℝ≥0∞` algebra. Apply `glz_young_row` and `glz_young_sup` at `p = q/2`
  (`2 ≤ p`). Then use `p ≤ q`, `1 ≤ q` and `x·y ≤ a·a` for `x, y ≤ a`. The constant is
  `K = 2c2 + 4cA + 56cAcB`: the `a²` coefficient is `2c2 + 4cA·14cB` and the `aM` coefficient
  is `4cA`.
* `glz_Z_sq_step` (assembly): the chain is in its docstring. Two facts are needed for `F` in
  Step A: it is centred because `∫_z g(z,w_k) = ∫_z g(w_k,z) = 0` (G2, G4), and it is bounded
  by `N B²` (G3).
* `glz_absorb_arith`: `ENNReal.iSup_pow` gives `M² ≤ K(a²+aM)`. If `a = ⊤`, the claim is
  trivial. Otherwise, assume `M > (K+1)a`; then `M² > (K+1)aM ≥ KaM + Ka²`, a contradiction
  (`M < ⊤` by hypothesis, `ENNReal.toReal` and `nlinarith`).
* `glz_Z_moment_ge4`, `glz_Z_moment`: PROVED from the above.
* `glz_Z_small_arith`: `√4 = 2 ≤ 2√q` and `4 ≤ 2q`; termwise `ENNReal.ofReal_le_ofReal`.

### GLZ.lean

* `glz_decoupled_moment`: PROVED from `glz_cond_rosenthal`, `glz_row_rosenthal`,
  `glz_interp_row`, `glz_interp_sup`, `glz_Z_moment`, `glz_assembly_arith` and `glz_normalize`.
