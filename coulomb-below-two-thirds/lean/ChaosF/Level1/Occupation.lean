module

public import ChaosF.Level1.Proofs.LineOccupation
public import ChaosF.MathlibImports
public import RepulsiveChaos.Blocks.Impulse
public import RepulsiveChaos.Infra.Product
public import RepulsiveChaos.Step.Exterior.Cover
public import RepulsiveChaos.Step.Exterior.Bernstein
public import RepulsiveChaos.Infra.Convex.DeterminantIntegrability
public import RepulsiveChaos.Blocks.MixedBounds

@[expose] public section

/-!
# Part F, Level1: 1.14-1.16: negative scalar test, integrated occupation, moderate count

Statements and docstrings VERBATIM from `harness/blueprint/lean/Level1.lean` (library split by topic).
Every theorem of this file is proved, with no `sorry` in the library: the proofs are in
this file or reduce to lemmas of the modules imported above.  8 theorems.
-/

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal

namespace PartF.Level1

open RepulsiveChaos

universe u v

/-! ## 1.14  F119: negative scalar test at small speeds (L10520-10602) -/

/-- **1.14a `rlog_opnorm_le`** (S2, eigenvalues of `DG`, UPPER bound with the factor `L`): `G = radialLog ε` of Part D (`G(x) = (x/|x|) log(1+|x|/ε)`, checked equal: `radialLog ε x = log(1+‖x‖/ε)/‖x‖ • x`).
`‖DG(x)‖ ≤ 4 (1 + log(1+‖x‖/ε))/(ε+‖x‖)`, hence `≤ C L/(ε+r)` on the polynomial box.  The paper has `2(1+log(1+t))/(ε+r)` for the eigenvalues; the constant `4` here is what D's `fderiv_rlog_opNorm_le` (`‖DG‖ ≤ 2 rlogCoef`) and `rlogCoef_mul_add_le`
(`rlogCoef (ε+a) ≤ 2 + 2 log(1+a/ε)`) give, so it is a (harmless) factor-2 deviation.  The LOWER bound `⟨w,DG w⟩ ≥ ‖w‖²/(ε+‖x‖)` is D's `rlog_hessian_ne`/`radialLog_facts`, not restated.
Edges: `x = 0` (`DG(0) = ε⁻¹ I`: `‖·‖ = 1/ε ≤ 4/ε`); `fderiv` junk where `radialLog` is not differentiable: it is differentiable everywhere for `ε > 0` (D). **proved** -/
theorem rlog_opnorm_le (ε : ℝ) (hε : 0 < ε) (x : Pos) :
    ‖fderiv ℝ (radialLog ε) x‖ ≤ 4 * (1 + Real.log (1 + ‖x‖ / ε)) / (ε + ‖x‖) := by
  have h1 := fderiv_rlog_opNorm_le ε hε x
  have h2 := rlogCoef_mul_add_le ε ‖x‖ hε (norm_nonneg x)
  have h3 : 0 < ε + ‖x‖ := by linarith [norm_nonneg x]
  rw [le_div_iff₀ h3]
  nlinarith

/-- **1.14b `speed_ratio_lower`** (S2): for `U > 0` and `U/2 ≤ ‖v‖ ≤ 2U`, `1/5 ≤ ‖v‖²/(U² + ‖v‖²)` (the paper's `|v|² c_U(v) ≥ 1/5`).  **proved** -/
theorem speed_ratio_lower {U s : ℝ} (hU : 0 < U) (hs1 : U / 2 ≤ s) (hs2 : s ≤ 2 * U) : 1 / 5 ≤ s ^ 2 / (U ^ 2 + s ^ 2) := by
  have h0 : 0 < U ^ 2 + s ^ 2 := by positivity
  rw [div_le_div_iff₀ (by norm_num) h0]
  nlinarith

/-- **1.14c `bounded_overlap_sum`** (S3, `Σ_c β_c ≤ 36`): weights `0 ≤ β_c ≤ 1` supported in sets `S_c`, any point in at most `36` of them: `Σ_c β_c x ≤ 36`.  (The count `6² = 36` of fivefold boxes of side `1/100` containing a point of the plane of transported coordinates
is Level 2.)  **proved** -/
theorem bounded_overlap_sum {X κ : Type*} [Fintype κ] [DecidableEq κ] (β : κ → X → ℝ) (S : κ → Set X) (hβ : ∀ c x, 0 ≤ β c x ∧ β c x ≤ 1)
    (hsupp : ∀ c x, x ∉ S c → β c x = 0) (x : X) [∀ c, Decidable (x ∈ S c)]
    (hcount : (Finset.univ.filter (fun c => x ∈ S c)).card ≤ 36) : ∑ c, β c x ≤ 36 := by
  have h1 : ∑ c, β c x = ∑ c ∈ Finset.univ.filter (fun c => x ∈ S c), β c x := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl (fun c _ => by by_cases h : x ∈ S c <;> simp [h, hsupp c x])
  rw [h1]
  calc ∑ c ∈ Finset.univ.filter (fun c => x ∈ S c), β c x ≤ ∑ c ∈ Finset.univ.filter (fun c => x ∈ S c), (1 : ℝ) :=
        Finset.sum_le_sum (fun c _ => (hβ c x).2)
    _ = (Finset.univ.filter (fun c => x ∈ S c)).card := by simp
    _ ≤ 36 := by exact_mod_cast hcount

/-- **1.14d `occupation_from_test`** (S5, "integrated bound from the negative test"): `g` the test, `Q` the occupation density, `c > 0`.  If the free-transport derivative gives `g(b) - g(a) ≥ c ∫_a^b Q - η (b - a) - Jmp`
(`Jmp` = total jump of the additions, `≤ C_L k s²/U`; `η` the negligible `C L d_s/U`) and `-A₀ ≤ g(a)`, `g(b) ≤ A₁` (`|g| ≤ C L k s²/U` at both ends), then `c ∫ Q ≤ A₀ + A₁ + Jmp + η (b-a)`.
ABSTRACTED: the test `g` and its jumps are Level 2 (they need the piecewise-smooth path structure of Part D, PLAN G5); this is the integrated inequality with the jump term as a hypothesis.  Edges: `a > b` is harmless (all terms are signed: stated for `a ≤ b`). **proved** -/
theorem occupation_from_test {gA gB c intQ η Jmp A₀ A₁ a b : ℝ} (hab : a ≤ b)
    (hg : c * intQ - η * (b - a) - Jmp ≤ gB - gA) (hA : -A₀ ≤ gA) (hB : gB ≤ A₁) :
    c * intQ ≤ A₀ + A₁ + Jmp + η * (b - a) := by linarith

/-! ## 1.15  F116: integrated occupation (L10082-10256) -/

/-- **1.15a `line_occupation_integral`** (E1, Claim A): for a straight relative path `a + s w` (`w ≠ 0`) and `ε > 0`, over any interval `I`: `∫_I (1 + ‖a + s w‖/ε)^{-2} ds ≤ 2ε/‖w‖`.
Route: `‖a + s w‖ ≥ ‖w‖ |s - s*|`, `s* = -⟨a,w⟩/‖w‖²` (orthogonal projection), then `∫_ℝ (1 + ‖w‖|s-s*|/ε)^{-2} ds = 2ε/‖w‖` (`integral_comp_abs`/`integral_rpow`-type).  About 50 lines.
Edges: `w = 0` excluded (then the integrand is constant and the bound false for long `I`); `I` unbounded: the integrand is integrable, the bound holds; Bochner integral junk avoided by integrability (`Integrable` is automatic here, stated by the proof). [no risk] -/
theorem line_occupation_integral (ε : ℝ) (hε : 0 < ε) (a w : Pos) (hw : w ≠ 0) (lo hi : ℝ) :
    ∫ s in Icc lo hi, (1 + ‖a + s • w‖ / ε) ^ (-(2 : ℝ)) ≤ 2 * ε / ‖w‖ :=
  ChaosF.Proofs.line_occupation_integral_proof ε hε a w hw lo hi

/-- **1.15b `occupation_sum`** (Claim A, assembly: fast pairs by E1, slow pairs by the trivial bound): the sources `j ∈ J` are split into fast `F` (relative speed `≥ w_j`, integral `≤ 2ε/w_j`) and slow `S` (integrand `≤ 1`).  Then
`∫_I Σ_j f_j ≤ 2ε Σ_{F} 1/w_j + |S| |I|`.  ABSTRACTED: the integrands `f_j` and the split are given; the number `|S|` and the sum `Σ 1/w_j` are bounded by the counting hypotheses (G2), (G3) of the standing good event, which is Level 2
(setting of F-S1: reference marks, balls, groups): `Σ_F 1/w_j ≤ C_L(…)` gives the terms `ε/W_r` and `M ε/V°`; the slow count gives the `|I|` term (the paper's `|I|` term has the factor `Σ_{slow} 1` bounded by `C_L`).  Route: `integral_finset_sum`, `integral_mono`.  **proved** -/
theorem occupation_sum {J : Type*} [Fintype J] [DecidableEq J] (f : J → ℝ → ℝ) (F : Finset J) (w : J → ℝ) {lo hi ε : ℝ} (hlohi : lo ≤ hi) (hε : 0 < ε)
    (hf0 : ∀ j u, 0 ≤ f j u) (hfi : ∀ j, IntegrableOn (f j) (Icc lo hi))
    (hfast : ∀ j ∈ F, ∫ u in Icc lo hi, f j u ≤ 2 * ε / w j)
    (hslow : ∀ j ∉ F, ∀ u, f j u ≤ 1) :
    ∫ u in Icc lo hi, ∑ j, f j u ≤ 2 * ε * ∑ j ∈ F, 1 / w j + ((Finset.univ \ F).card : ℝ) * (hi - lo) := by
  have hsum : ∫ u in Icc lo hi, ∑ j, f j u = ∑ j, ∫ u in Icc lo hi, f j u :=
    MeasureTheory.integral_finsetSum _ (fun j _ => hfi j)
  rw [hsum, ← Finset.sum_sdiff (Finset.subset_univ F)]
  have h1 : ∑ j ∈ F, ∫ u in Icc lo hi, f j u ≤ 2 * ε * ∑ j ∈ F, 1 / w j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j hj => by rw [mul_one_div]; exact hfast j hj)
  have h2 : ∑ j ∈ Finset.univ \ F, ∫ u in Icc lo hi, f j u ≤ ((Finset.univ \ F).card : ℝ) * (hi - lo) := by
    calc ∑ j ∈ Finset.univ \ F, ∫ u in Icc lo hi, f j u ≤ ∑ j ∈ Finset.univ \ F, (hi - lo) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjF : j ∉ F := (Finset.mem_sdiff.1 hj).2
          calc ∫ u in Icc lo hi, f j u ≤ ∫ u in Icc lo hi, (1 : ℝ) :=
                integral_mono_of_nonneg (Filter.Eventually.of_forall (hf0 j)) (integrableOn_const (by simp))
                  (Filter.Eventually.of_forall (hslow j hjF))
            _ = hi - lo := by simp [hlohi]
      _ = _ := by simp; ring
  linarith

/-- **1.15c `tent_scaling`** (Claim B, the scaling `θ = ε/W`, `ℓ = λ = s²/W²`; the algebra of the inequality, NOT the insertion into `negative_from_occupation`, which needs G5/G4).  Claim A in the dimensionless variable (`u~ = u/θ`, interval of half-width `h`, length `2h`) reads
`Jint ≤ C (2h + W/W_r + M W/V°)`.  With `ℓ h² ≤ κ²` (`κ = L^{-4}`, i.e. `h ≤ κ W/s`), `ℓ = s²/W²` and `tent ≤ h`:
`ℓ h Jint ≤ 2 C κ² + C κ s (1/W_r + M/V°)`.  (The paper: `C_L L^{-8} + C_L L^{-4}(s/W_r + M s/V°)`.)  Edges: `s, W > 0`, `h ≥ 0`, `κ ≥ 0`, `C ≥ 0`, `W_r, V° > 0`. **proved** -/
theorem tent_scaling {s W h κ C Wr V0 M Jint : ℝ} (hs : 0 < s) (hW : 0 < W) (hh : 0 ≤ h) (hκ : 0 ≤ κ) (hC : 0 ≤ C)
    (hWr : 0 < Wr) (hV0 : 0 < V0) (hM : 0 ≤ M) (hℓ : (s ^ 2 / W ^ 2) * h ^ 2 ≤ κ ^ 2)
    (hJ : Jint ≤ C * (2 * h + W / Wr + M * W / V0)) :
    (s ^ 2 / W ^ 2) * h * Jint ≤ 2 * C * κ ^ 2 + C * κ * s * (1 / Wr + M / V0) := by
  have hsh : s * h / W ≤ κ := by
    have : (s * h / W) ^ 2 ≤ κ ^ 2 := by
      calc (s * h / W) ^ 2 = (s ^ 2 / W ^ 2) * h ^ 2 := by field_simp
        _ ≤ κ ^ 2 := hℓ
    exact (pow_le_pow_iff_left₀ (by positivity) hκ (by norm_num)).1 this
  have hℓ0 : 0 ≤ (s ^ 2 / W ^ 2) * h := by positivity
  have h1 : (s ^ 2 / W ^ 2) * h * Jint ≤ (s ^ 2 / W ^ 2) * h * (C * (2 * h + W / Wr + M * W / V0)) :=
    mul_le_mul_of_nonneg_left hJ hℓ0
  have e1 : (s ^ 2 / W ^ 2) * h * (C * (2 * h)) = 2 * C * ((s ^ 2 / W ^ 2) * h ^ 2) := by ring
  have e2 : (s ^ 2 / W ^ 2) * h * (C * (W / Wr + M * W / V0)) = C * (s * (s * h / W)) * (1 / Wr + M / V0) := by
    field_simp
  have h3 : 2 * C * ((s ^ 2 / W ^ 2) * h ^ 2) ≤ 2 * C * κ ^ 2 := mul_le_mul_of_nonneg_left hℓ (by positivity)
  have h4 : C * (s * (s * h / W)) * (1 / Wr + M / V0) ≤ C * (s * κ) * (1 / Wr + M / V0) := by
    have hp : 0 ≤ C * s := by positivity
    have : C * (s * (s * h / W)) ≤ C * (s * κ) := by
      have := mul_le_mul_of_nonneg_left hsh hp
      linarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  nlinarith [h1, e1, e2, h3, h4]

/-! ## 1.16  M10: `macro:moderate` count (L11015-11130) -/

/-- **1.16 `moderate_levels_union`** (M10 steps 1-3 and the closing union).  The count `#{i : I_i ≥ D'} ≤ C p R'` is T2 per dyadic `D'` and per catalogue-like family with `b = ⌈C p R'⌉`: statement through `catalogue_family_tail` (1.13b) with `Fam` = the family of lists and
`ι` = the tuples (launch groups); here the final numerical step: if `b ≥ A + a log N` and `|F| ≤ e^A` then the failure probability of one level is `≤ N^{-a}`, and over `J + 1 ≤ C log N` dyadic levels `≤ (J+1) N^{-a}`.
Level 0 `moderate_charge_sum` converts the count `cnt_j ≤ C p 2^j` into the charge `Σ_j 2 (D/2^j) cnt_j ≤ 2 C p D (J+1)`.  Together: the moderate impulse count of the paper.  The non-numerical content (the list `macro:list`, the trigger/regular split, the entry-count template L10603-11010) is **Level 2**
(needs F-S1/F-S2 and G5).  **proved** (levels union) -/
theorem moderate_levels_union (J : ℕ) (a N : ℝ) (pfail : ℕ → ℝ) (hN : 0 < N) (hpf : ∀ j ≤ J, pfail j ≤ N ^ (-a)) :
    ∑ j ∈ Finset.range (J + 1), pfail j ≤ (J + 1) * N ^ (-a) := by
  calc ∑ j ∈ Finset.range (J + 1), pfail j ≤ ∑ j ∈ Finset.range (J + 1), N ^ (-a) :=
        Finset.sum_le_sum (fun j hj => hpf j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
    _ = (J + 1) * N ^ (-a) := by simp

end PartF.Level1
