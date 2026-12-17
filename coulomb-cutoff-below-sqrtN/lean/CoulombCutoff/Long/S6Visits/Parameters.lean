module

public import CoulombCutoff.Long.S1Intro.Defs

/-!
# The scales `d_*` and `H` of the proof of Theorem 3 (rev3 §6.1)

Realises the parameters of rev3 §6.1 (L2040-2045; node B.6.2, R3.6.2): `d_* = (p η / (N² ε³))^{1/3}`,
`H = d_* ε / η`, and the printed claims "`η ≪ d_* ≪ 1`, `p d_* ≪ 1`, `H ≤ η`" together with the
identification `d_* = N^{-δ_β + 10κ/126}` of L2133 (R3.6.6). Here `p = pLong β κ N`, `η = etaScale β N`,
`ε = cutoffScale β N`, `L = N^{1/42}` (B.1.12).

`A ≪ B` is read as in `largecost_inequalities`: `A ≤ L^{-c} B` for some `c > 0` depending on
`β, κ` (the quantities are pure powers of `N`, so the implicit constant is `1` and the claim holds
for every `N ≥ 1`). `κ ∈ (0, 10^{-5})` as in rev3 §2.2 (L610).

Main declarations: `dStar`, `visitStep`, `visit_parameters`, `dStar_eq_rpow`.
-/

@[expose] public section

namespace CoulombCutoff

/-- rev3 §6.1 (L2040-2041): `d_* = (p η / (N² ε³))^{1/3}` (B.6.2). -/
noncomputable def dStar (β κ : ℝ) (N : ℕ) : ℝ :=
  (pLong β κ N * etaScale β N / ((N : ℝ) ^ 2 * cutoffScale β N ^ 3)) ^ (1 / 3 : ℝ)

/-- rev3 §6.1 (L2042): the step `H = d_* ε / η` into which the interval is divided (B.6.2). -/
noncomputable def visitStep (β κ : ℝ) (N : ℕ) : ℝ :=
  dStar β κ N * cutoffScale β N / etaScale β N

/-- `a_0 = 42 α_β` (the claim `a_0/42 = α_β` of rev3 L610, reproved locally). -/
theorem visitPar_aZero (β : ℝ) : aZero β = 42 * alphaBeta β := by
  unfold aZero aStar yExp alphaBeta
  rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 42)]
  congr 1 <;> ring

/-- `ε = N^{-β}` is the power form of the cutoff. -/
theorem visitPar_eps (β : ℝ) (N : ℕ) : cutoffScale β N = (N : ℝ) ^ (-β) := rfl

/-- `η = N^{-(1-β)/2}` for `N ≥ 1`. -/
theorem visitPar_eta (β : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    etaScale β N = (N : ℝ) ^ (-((1 - β) / 2)) := by
  have hn : (0 : ℝ) ≤ N := by positivity
  unfold etaScale cutoffScale
  have : (N : ℝ) * (N : ℝ) ^ (-β) = (N : ℝ) ^ (1 - β) := by
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    rw [sub_eq_add_neg, Real.rpow_add hN0, Real.rpow_one]
  rw [this, ← Real.rpow_mul hn]
  congr 1; ring

/-- `L = N^{1/42}`, so `L^x = N^{x/42}`. -/
theorem visitPar_L (N : ℕ) (x : ℝ) : lScale N ^ x = (N : ℝ) ^ (x / 42) := by
  have hn : (0 : ℝ) ≤ N := by positivity
  unfold lScale
  rw [← Real.rpow_mul hn]
  congr 1; ring

/-- `d_*` as a power of `N`, with the exponent written through `a/42`. -/
theorem visitPar_dStar (β κ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    dStar β κ N = (N : ℝ) ^ ((aExp β κ / 42 - (1 - β) / 2 - 2 + 3 * β) / 3) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) ≤ N := hn.le
  unfold dStar
  have hp : pLong β κ N = (N : ℝ) ^ (aExp β κ / 42) := visitPar_L N _
  have h2 : (N : ℝ) ^ 2 = (N : ℝ) ^ (2 : ℝ) := by norm_cast
  have h3 : cutoffScale β N ^ 3 = (N : ℝ) ^ (-3 * β) := by
    rw [visitPar_eps, ← Real.rpow_natCast, ← Real.rpow_mul hn0]; push_cast; congr 1; ring
  have hin : pLong β κ N * etaScale β N / ((N : ℝ) ^ 2 * cutoffScale β N ^ 3) =
      (N : ℝ) ^ (aExp β κ / 42 - (1 - β) / 2 - 2 + 3 * β) := by
    rw [hp, visitPar_eta β hN, h2, h3, ← Real.rpow_add hn, ← Real.rpow_add hn,
      ← Real.rpow_sub hn]
    congr 1; ring
  rw [hin, ← Real.rpow_mul hn0]
  congr 1; ring

/-- rev3 L2133 (R3.6.6, Q14; B.6.2): `d_* = N^{-δ_β + 10κ/126}` for `N ≥ 1`. -/
theorem dStar_eq_rpow (β κ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    dStar β κ N = (N : ℝ) ^ (-deltaBeta β + 10 * κ / 126) := by
  rw [visitPar_dStar β κ hN]
  congr 1
  unfold aExp deltaBeta
  rw [visitPar_aZero]
  ring

/-- `N⁻¹ ≤ d_*` (used to absorb the `1/N` mollification error into `d_*`; B.6.4). -/
theorem visitPar_inv_le_dStar {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : 0 < κ) {N : ℕ} (hN : 1 ≤ N) : (N : ℝ)⁻¹ ≤ dStar β κ N := by
  obtain ⟨hβ1, hβ2⟩ := hβ
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hα1 : (4 * β - 1) / 11 ≤ alphaBeta β := le_max_left _ _
  rw [dStar_eq_rpow β κ hN, ← Real.rpow_neg_one]
  apply Real.rpow_le_rpow_of_exponent_le hn
  unfold deltaBeta
  linarith

/-- `ε² N ≤ 1` for `β ≥ 1/2` and `N ≥ 1` (`N ε² = N^{1-2β}`; used for `N ε² ≤ 1` of rev3 L2123). -/
theorem visitPar_N_eps_sq_le {β : ℝ} (hβ : 1 / 2 ≤ β) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * cutoffScale β N ^ 2 ≤ 1 := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < N := by linarith
  have h2 : cutoffScale β N ^ 2 = (N : ℝ) ^ (-2 * β) := by
    rw [visitPar_eps, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; push_cast; congr 1; ring
  rw [h2]
  calc (N : ℝ) * (N : ℝ) ^ (-2 * β) = (N : ℝ) ^ (1 + -2 * β) := by
        rw [Real.rpow_add hn0, Real.rpow_one]
    _ ≤ (N : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
    _ = 1 := Real.rpow_zero _

/-- `ε ≤ 1` for `β ≥ 0`, `N ≥ 1`. -/
theorem visitPar_eps_le_one {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 1 ≤ N) :
    cutoffScale β N ≤ 1 := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  unfold cutoffScale
  exact Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith)

/-- `η ≤ 1` for `β ≤ 1`, `N ≥ 1`. -/
theorem visitPar_eta_le_one {β : ℝ} (hβ : β ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    etaScale β N ≤ 1 := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [visitPar_eta β hN]
  exact Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith)

/-- `1 ≤ p` and `p ≤ N` for `p = L^a` (`a = a_0 + 10κ ∈ (0, 5.21 + 10κ]`; B.6.5). -/
theorem visitPar_p_bounds {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ pLong β κ N ∧ pLong β κ N ≤ N := by
  obtain ⟨hβ1, hβ2⟩ := hβ
  obtain ⟨hκ1, hκ2⟩ := hκ
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hα1 : (4 * β - 1) / 11 ≤ alphaBeta β := le_max_left _ _
  have hα2 : alphaBeta β ≤ 124 / 1000 := by
    unfold alphaBeta; apply max_le <;> linarith
  have hp : pLong β κ N = (N : ℝ) ^ (alphaBeta β + 10 * κ / 42) := by
    unfold pLong aExp
    rw [visitPar_L, visitPar_aZero]; congr 1; ring
  rw [hp]
  constructor
  · calc (1 : ℝ) = (N : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  · calc (N : ℝ) ^ (alphaBeta β + 10 * κ / 42) ≤ (N : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn (by linarith)
      _ = N := Real.rpow_one _

/-- **The ordering of the scales** (rev3 L2043-2045, R3.6.2; B.6.2): for `β ∈ [1/2, 14/25]`,
`κ ∈ (0, 10^{-5})` there is `c > 0` with `η ≤ L^{-c} d_*`, `d_* ≤ L^{-c}`, `p d_* ≤ L^{-c}` and
`H ≤ η`, for all `N ≥ 1`. -/
theorem visit_parameters {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
      etaScale β N ≤ lScale N ^ (-c) * dStar β κ N ∧
      dStar β κ N ≤ lScale N ^ (-c) ∧
      pLong β κ N * dStar β κ N ≤ lScale N ^ (-c) ∧
      visitStep β κ N ≤ etaScale β N := by
  obtain ⟨hβ1, hβ2⟩ := hβ
  obtain ⟨hκ1, hκ2⟩ := hκ
  have hα1 : (4 * β - 1) / 11 ≤ alphaBeta β := le_max_left _ _
  have hα2 : alphaBeta β ≤ 124 / 1000 := by
    unfold alphaBeta; apply max_le <;> linarith
  refine ⟨1 / 10, by norm_num, fun N hN => ?_⟩
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < N := by linarith
  have hD := visitPar_dStar β κ hN
  have hae : aExp β κ / 42 = alphaBeta β + 10 * κ / 42 := by
    unfold aExp; rw [visitPar_aZero]; ring
  have hL : lScale N ^ (-(1 / 10 : ℝ)) = (N : ℝ) ^ (-(1 / 10 : ℝ) / 42) := visitPar_L N _
  have hp : pLong β κ N = (N : ℝ) ^ (aExp β κ / 42) := visitPar_L N _
  rw [hae] at hD hp
  have hle : ∀ x y : ℝ, x ≤ y → (N : ℝ) ^ x ≤ (N : ℝ) ^ y :=
    fun x y h => Real.rpow_le_rpow_of_exponent_le hn h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hL, hD, visitPar_eta β hN, ← Real.rpow_add hn0]
    apply hle; linarith
  · rw [hL, hD]
    apply hle; linarith
  · rw [hL, hD, hp, ← Real.rpow_add hn0]
    apply hle; linarith
  · unfold visitStep
    rw [hD, visitPar_eta β hN, visitPar_eps, ← Real.rpow_add hn0, ← Real.rpow_sub hn0]
    apply hle; linarith

end CoulombCutoff
