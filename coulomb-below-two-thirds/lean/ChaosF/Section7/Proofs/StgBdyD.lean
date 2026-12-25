module

public import ChaosF.Section7.Proofs.StgBdyC
public import ChaosF.Section7.Proofs.StgBdyZ
public import ChaosF.Section7.Proofs.StgProbeFixed
public import ChaosF.Section7.Proofs.TasmScale
public import ChaosF.Section7.Proofs.PthCompareCard

/-! # Point B4 (K1): the case `z ≤ y` of the boundary probe, one class family (Job STG, bdybrief B4)

Helpers: dyadic indices of `y`, `u`, the shell index of `z`, the cardinality of the index set, and
`scH ≤ sch1` for the inner level.
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set Classical

/-- `R_∂ 2^{78393 η} = R` (the dyadic range of `y`). -/
theorem stg_rdir_mul (N : ℕ) (hN : 1 ≤ N) : scRdir N * (N : ℝ) ^ (78393 * eta) = scRf N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold scRdir powScale
  rw [mul_assoc, ← Real.rpow_add hN0]
  have e : ((-78393 : ℤ) : ℝ) * eta + 78393 * eta = 0 := by push_cast; ring
  rw [e, Real.rpow_zero, mul_one]

/-- The dyadic index of `y ∈ [R_∂, R]`. -/
theorem stg_dy_index_y (N : ℕ) (h3 : 3 ≤ N) (y : ℝ) (hy : y ∈ Icc (scRdir N) (scRf N)) :
    ∃ m < ⌈2 * (78393 * eta) * Real.log N⌉₊ + 1, scRdir N * 2 ^ m ≤ y ∧ y ≤ scRdir N * 2 ^ (m + 1) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlo : 0 < scRdir N := by
    unfold scRdir scRf powScale
    exact mul_pos (Real.rpow_pos_of_pos hN0 _) (Real.rpow_pos_of_pos hN0 _)
  have h2 : y ≤ scRdir N * (N : ℝ) ^ (78393 * eta) := by
    rw [stg_rdir_mul N (by omega)]; exact hy.2
  exact tasm_dyadic N h3 (78393 * eta) (scRdir N) y hlo hy.1 h2

/-- The lower end of the `u`-range. -/
theorem stg_bfu_mul (N : ℕ) (hN : 1 ≤ N) : scBf N / 4 * (N : ℝ) ^ (3 + 90000 * eta) = (N : ℝ) ^ 3 / 4 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold scBf powScale
  rw [show ∀ a b : ℝ, a / 4 * b = (a * b) / 4 from fun a b => by ring, ← Real.rpow_add hN0]
  congr 1
  have e : ((-90000 : ℤ) : ℝ) * eta + (3 + 90000 * eta) = (3 : ℕ) := by push_cast; ring
  rw [e, Real.rpow_natCast]

/-- The dyadic index of `u ∈ [B/4, 4 log² N]` (for `N ≥ 16`). -/
theorem stg_dy_index_u (N : ℕ) (h16 : 16 ≤ N) (u : ℝ) (hu : u ∈ Icc (scBf N / 4) (4 * Real.log N ^ 2)) :
    ∃ m < ⌈2 * (3 + 90000 * eta) * Real.log N⌉₊ + 1, scBf N / 4 * 2 ^ m ≤ u ∧
      u ≤ scBf N / 4 * 2 ^ (m + 1) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN16 : (16 : ℝ) ≤ N := by exact_mod_cast h16
  have hlo : 0 < scBf N / 4 := by
    unfold scBf powScale; exact div_pos (Real.rpow_pos_of_pos hN0 _) (by norm_num)
  have hlog : Real.log N ≤ N := (Real.log_le_sub_one_of_pos hN0).trans (by linarith)
  have hl0 : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have h2 : u ≤ scBf N / 4 * (N : ℝ) ^ (3 + 90000 * eta) := by
    rw [stg_bfu_mul N (by omega)]
    have hsq : Real.log N ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ hl0 hlog 2
    nlinarith [hu.2]
  exact tasm_dyadic N (by omega) (3 + 90000 * eta) (scBf N / 4) u hlo hu.1 h2

/-- The shells are at least `ε`. -/
theorem stg_shell_ge (E : Env) (N : ℕ) (z' : ℝ) (hz' : z' ∈ shells E N) : E.ε N ≤ z' := by
  unfold shells at hz'
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hz'
  exact le_max_left _ _

/-- The inner level has height at most `sch1`. -/
theorem stg_h_le {F : Pred} {N : ℕ} (L : Restart N) (Λ : ℝ) (hL : L.Ok F Λ) (hN : 1 ≤ N) :
    L.I.h ≤ sch1 N := by
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rcases hL.level with h | h
  · exact le_of_eq h.1
  · rw [h.1]
    unfold scH sch1 powScale
    apply Real.rpow_le_rpow_of_exponent_le hN0
    have : (0 : ℝ) ≤ eta := by unfold eta; norm_num
    push_cast; nlinarith

/-- **Probability of one K1 class** (point B4, `z ≤ y`): the fine visits of one dyadic class `(y₀,u₀,z₀)` in the
short window `[b, b + σ]`, `σ = min (C₀ y₀/u₀) (T' - b)`, have probability `≤ (M y₀ z₀² u₀³ N²)^k / k!`. -/
theorem stg_k1_prob (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ C0 : ℝ) (hκ : 0 < κ) (hC0 : 0 ≤ C0) :
    ∃ Mc : ℝ, 0 < Mc ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool), N₀ ≤ N →
      F.Setup (L.I.from' back) P Bs T pad Cf cf N → L.I.a ∈ Icc F.α F.θ → L.I.a ≤ L.I.b → L.I.b ≤ L.T' →
      L.T' ≤ F.θ → ∀ y0 u0 z0 : ℝ, 0 < y0 → 0 < u0 → 0 < z0 → scBf N / 4 ≤ u0 → y0 ≤ 2 * scRf N →
      z0 ∈ Icc (F.E.ε N) (scRho N) → z0 ≤ 2 * y0 → ∀ k : ℕ,
      productLaw F.E.f (L.I.from' back) N
        (stg_zbad (n := 0) (fun (τ : Fin (0 + 2) → Fin N) (Z : Config N) =>
          Fine F L back Z (ypos F L back Z) κ z0 (Icc L.I.b (L.I.b + min (C0 * y0 / u0) (L.T' - L.I.b))) (τ 0) (τ 1) ∧
            spd F L back Z (τ 0) (τ 1) ≤ 2 * u0) k) ≤
        ENNReal.ofReal ((Mc * (N : ℝ) ^ 2 * y0 * z0 ^ 2 * u0 ^ 3) ^ k / (k.factorial : ℝ)) := by
  obtain ⟨Cp, hCp, Np, hp⟩ := stg_probe_fixed P hP Bs T pad Cf cf κ hκ 0
  obtain ⟨Cfx, hCfx, Nf, hfx⟩ := stg_fix_mass_K P hP Bs T pad Cf cf (8 * C0) (by linarith)
  refine ⟨Cp * Cfx * (2 + C0), mul_pos (mul_pos hCp hCfx) (by linarith), max (max Np Nf) 1, ?_⟩
  intro F N L back hN hS ha1 hab hbT hTθ y0 u0 z0 hy0 hu0 hz0 hlo hy2 hz hz2 k
  have hNp : Np ≤ N := le_trans (le_trans (le_max_left Np Nf) (le_max_left _ 1)) hN
  have hNf : Nf ≤ N := le_trans (le_trans (le_max_right Np Nf) (le_max_left _ 1)) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ 1) hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hR : 0 < scRf N := by
    unfold scRf powScale; exact Real.rpow_pos_of_pos hN0 _
  have hσ0 : 0 ≤ min (C0 * y0 / u0) (L.T' - L.I.b) :=
    le_min (div_nonneg (mul_nonneg hC0 hy0.le) hu0.le) (by linarith)
  have hσu : min (C0 * y0 / u0) (L.T' - L.I.b) * u0 ≤ C0 * y0 := by
    have h := mul_le_mul_of_nonneg_right (min_le_left (C0 * y0 / u0) (L.T' - L.I.b)) hu0.le
    rwa [div_mul_cancel₀ _ hu0.ne'] at h
  have hbσ : L.I.b + min (C0 * y0 / u0) (L.T' - L.I.b) ≤ L.T' := by
    have := min_le_right (C0 * y0 / u0) (L.T' - L.I.b); linarith
  have hmeas : MeasurableSet {w : Fin (0 + 2) → Phase | True} := MeasurableSet.univ
  have h4 : 4 * min (C0 * y0 / u0) (L.T' - L.I.b) * u0 ≤ 8 * C0 * scRf N := by
    have := mul_le_mul_of_nonneg_left hy2 hC0
    nlinarith
  have hmass := hfx F N (L.I.from' back) L.I.b (min (C0 * y0 / u0) (L.T' - L.I.b)) u0 hNf hS
    (ha1.1.trans hab) (hbT.trans hTθ) hσ0 hlo h4
  have hprobe := hp F N L back hNp hS ha1 hab hbT hTθ (min (C0 * y0 / u0) (L.T' - L.I.b)) u0 hσ0 hbσ hlo
    (fun _ => True) (fun _ => True) hmeas (fun _ _ _ _ => trivial) _ (by positivity) hmass z0 hz k
  generalize min (C0 * y0 / u0) (L.T' - L.I.b) = σ at *
  have hX : (1 + σ * u0 / z0) * z0 ^ 3 ≤ (2 + C0) * y0 * z0 ^ 2 := by
    have e1 : (1 + σ * u0 / z0) * z0 ^ 3 = z0 ^ 3 + σ * u0 * z0 ^ 2 := by
      field_simp
    have e2 := mul_le_mul_of_nonneg_right hσu (sq_nonneg z0)
    have e3 : z0 ^ 3 ≤ 2 * y0 * z0 ^ 2 := by
      have := mul_le_mul_of_nonneg_right hz2 (sq_nonneg z0)
      linarith [show z0 ^ 3 = z0 * z0 ^ 2 by ring]
    nlinarith
  have hbase : Cp * (1 + σ * u0 / z0) * (z0 / scRf N) ^ 3 * (Cfx * (N : ℝ) ^ 2 * scRf N ^ 3 * u0 ^ 3) ≤
      Cp * Cfx * (2 + C0) * (N : ℝ) ^ 2 * y0 * z0 ^ 2 * u0 ^ 3 := by
    have e : Cp * (1 + σ * u0 / z0) * (z0 / scRf N) ^ 3 * (Cfx * (N : ℝ) ^ 2 * scRf N ^ 3 * u0 ^ 3) =
        Cp * Cfx * (N : ℝ) ^ 2 * u0 ^ 3 * ((1 + σ * u0 / z0) * z0 ^ 3) := by
      field_simp
    rw [e]
    have hnn : 0 ≤ Cp * Cfx * (N : ℝ) ^ 2 * u0 ^ 3 := by positivity
    calc _ ≤ Cp * Cfx * (N : ℝ) ^ 2 * u0 ^ 3 * ((2 + C0) * y0 * z0 ^ 2) :=
          mul_le_mul_of_nonneg_left hX hnn
      _ = _ := by ring
  have hbn : 0 ≤ Cp * (1 + σ * u0 / z0) * (z0 / scRf N) ^ 3 * (Cfx * (N : ℝ) ^ 2 * scRf N ^ 3 * u0 ^ 3) := by
    positivity
  refine (MeasureTheory.measure_mono ?_).trans (hprobe.trans ?_)
  · rintro Z ⟨Mm, hinj, hW⟩
    exact ⟨Mm, hinj, fun j => ⟨(hW j).1, (hW j).2, trivial⟩⟩
  · apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact pow_le_pow_left₀ hbn hbase k

end ChaosF.Proofs
