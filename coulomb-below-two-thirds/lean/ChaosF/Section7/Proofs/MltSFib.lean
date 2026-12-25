module

public import ChaosF.Section7.Proofs.MltSVel
public import ChaosF.Section7.Proofs.MltSCls
public import ChaosF.Section7.Proofs.MltSBudget
public import ChaosF.Section7.Proofs.TclFibre

/-! # Job C2 (`mlt_chg_fibre`): a measurable superset of the changing-factor event `E_Λ`.

`E_Λ` is the set of pairs `(w, w')` for which some `t ∈ [α, θ]` has `y := max R |Δx(t)|`, `u := max (y/τ) |Δv(α)|`
with `y u ≤ Λ R GG` and `u ≤ Λ GG` (this is `Chg`, with `R = scRf N`, `τ = scTau N`, `GG = GG N`).

Proof: dyadic classes `(a, b)` with tubes `{∃ t ∈ [α, α+τ], |Δx(t)| ≤ R 2^a ∧ |Δv(t)| ≤ 4 (R/τ) 2^b}`, restricted to
the classes meeting the bounds `r U ≤ 4 Λ R GG`, `U ≤ 2 Λ GG`, `r ≤ 4 τ U`. Each class has fibre mass
`≤ C τ r² U⁴ ≤ C' Λ⁴ τ R² GG⁴` (`tcl_fibre'`), and there are `≤ (5/log 2)² (log N)²` classes.
-/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory
open scoped ENNReal

/-- The changing-factor condition `Chg` of a pair `(w₀, w₁)` (scales `R = scRf N`, `τ = scTau N`, `GG N`, launch `s`). -/
def mlt_chgE (F : Pred) (N : ℕ) (s Λ : ℝ) (w₀ w₁ : Phase) : Prop :=
  ∃ t ∈ Icc F.α F.θ,
    let y := max (scRf N) ‖(F.E.φ t s w₀ - F.E.φ t s w₁).1‖
    let u := max (y / scTau N) ‖(F.E.φ F.α s w₀ - F.E.φ F.α s w₁).2‖
    y * u ≤ Λ * scRf N * GG N ∧ u ≤ Λ * GG N

/-- The ratio `τ GG / R` is at most `N` (the exponent is `≈ 0.31`). -/
theorem mlt_fib_ratio (N : ℕ) (hN : 1 ≤ N) : scTau N * GG N / scRf N ≤ N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [mlt_scTau_eq, mlt_GG_eq N hN0, mlt_scRf_eq, ← Real.rpow_add hN0, ← Real.rpow_sub hN0]
  calc _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by unfold eta; norm_num)
    _ = N := Real.rpow_one _

/-- The number of dyadic indices is `O(log N)`. -/
theorem mlt_fib_K (N : ℕ) (hN : 2 ≤ N) :
    ((⌈Real.logb 2 (2 * (N : ℝ) ^ 2)⌉₊ + 1 : ℕ) : ℝ) ≤ 5 / Real.log 2 * Real.log N := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlN : Real.log 2 ≤ Real.log N := Real.log_le_log two_pos hN2
  have hxe : Real.logb 2 (2 * (N : ℝ) ^ 2) * Real.log 2 = Real.log 2 + 2 * Real.log N := by
    rw [Real.logb, div_mul_cancel₀ _ hl2.ne', Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast; ring
  have hx0 : 0 ≤ Real.logb 2 (2 * (N : ℝ) ^ 2) :=
    Real.logb_nonneg one_lt_two (by nlinarith)
  have hfl := Nat.ceil_lt_add_one hx0
  push_cast
  rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
  have h3 := mul_lt_mul_of_pos_right hfl hl2
  nlinarith

/-- Dyadic cover of a pair `(y, u)` of the changing-factor condition by two classes `(a, b)`. -/
theorem mlt_fib_cover (N : ℕ) (R τ G Λ y u : ℝ) (hR : 0 < R) (hτ : 0 < τ)
    (hQ : τ * (Λ * G) / R ≤ (N : ℝ) ^ 2) (hyR : R ≤ y) (hyu : y / τ ≤ u) (huG : u ≤ Λ * G) :
    ∃ a < ⌈Real.logb 2 (2 * (N : ℝ) ^ 2)⌉₊ + 1, ∃ b < ⌈Real.logb 2 (2 * (N : ℝ) ^ 2)⌉₊ + 1,
      y ≤ R * 2 ^ a ∧ R * 2 ^ a < 2 * y ∧ u ≤ R / τ * 2 ^ b ∧ R / τ * 2 ^ b < 2 * u := by
  have hyτ : y ≤ u * τ := (div_le_iff₀ hτ).1 hyu
  have hRτ : 0 < R / τ := div_pos hR hτ
  have hRu : R / τ ≤ u := le_trans ((div_le_div_iff_of_pos_right hτ).2 hyR) hyu
  have hup : 0 < u := lt_of_lt_of_le hRτ hRu
  have hΛG : 0 < Λ * G := lt_of_lt_of_le hup huG
  have hyX : y ≤ τ * (Λ * G) := by nlinarith
  have h2Q : 2 * (τ * (Λ * G)) / R ≤ 2 * (N : ℝ) ^ 2 := by rw [mul_div_assoc]; linarith
  have hbase2 : 2 * (Λ * G) / (R / τ) ≤ 2 * (N : ℝ) ^ 2 := by
    have e : 2 * (Λ * G) / (R / τ) = 2 * (τ * (Λ * G) / R) := by
      rw [div_div_eq_mul_div]; ring
    rw [e]; linarith
  have hpos1 : 0 < 2 * (τ * (Λ * G)) / R := div_pos (mul_pos two_pos (mul_pos hτ hΛG)) hR
  have hpos2 : 0 < 2 * (Λ * G) / (R / τ) := div_pos (mul_pos two_pos hΛG) hRτ
  have hA : Real.logb 2 (2 * (τ * (Λ * G)) / R) ≤ Real.logb 2 (2 * (N : ℝ) ^ 2) :=
    Real.logb_le_logb_of_le (by norm_num) hpos1 h2Q
  have hB : Real.logb 2 (2 * (Λ * G) / (R / τ)) ≤ Real.logb 2 (2 * (N : ℝ) ^ 2) :=
    Real.logb_le_logb_of_le (by norm_num) hpos2 hbase2
  obtain ⟨a, ha, ha1, ha2⟩ := mlt_dyadic_cover R y (τ * (Λ * G)) hR hyR hyX
  obtain ⟨b, hb, hb1, hb2⟩ := mlt_dyadic_cover (R / τ) u (Λ * G) hRτ hRu huG
  exact ⟨a, lt_of_lt_of_le (Finset.mem_range.1 ha) (Nat.add_le_add_right (Nat.ceil_mono hA) 1),
    b, lt_of_lt_of_le (Finset.mem_range.1 hb) (Nat.add_le_add_right (Nat.ceil_mono hB) 1),
    ha1, ha2, hb1, hb2⟩

/-- Pure arithmetic of one class: `C τ r² (4V)⁴ ≤ C' Λ⁴ τ R² G⁴` for `r V ≤ 4 Λ R G`, `V ≤ 2 Λ G`. -/
theorem mlt_fib_class (C₃ τ r V Λ R G : ℝ) (hC : 0 ≤ C₃) (hτ : 0 ≤ τ) (hr : 0 ≤ r) (hV : 0 < V)
    (hΛ : 0 ≤ Λ) (hR : 0 ≤ R) (hG : 0 ≤ G) (hrV : r * V ≤ 4 * Λ * R * G) (hV2 : V ≤ 2 * Λ * G) :
    C₃ * τ * r ^ 2 * (4 * V * min 1 ((4 * V) ^ 3)) ≤ 16384 * C₃ * τ * (Λ ^ 4 * R ^ 2 * G ^ 4) := by
  have h0 : 0 ≤ 4 * V := by linarith
  have hU : 4 * V * min 1 ((4 * V) ^ 3) ≤ 256 * V ^ 4 := by
    calc 4 * V * min 1 ((4 * V) ^ 3) ≤ 4 * V * (4 * V) ^ 3 :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) h0
      _ = 256 * V ^ 4 := by ring
  have hsq : (r * V) ^ 2 ≤ (4 * Λ * R * G) ^ 2 := pow_le_pow_left₀ (mul_nonneg hr hV.le) hrV 2
  have hsq2 : V ^ 2 ≤ (2 * Λ * G) ^ 2 := pow_le_pow_left₀ hV.le hV2 2
  have hprod : (r * V) ^ 2 * V ^ 2 ≤ (4 * Λ * R * G) ^ 2 * (2 * Λ * G) ^ 2 :=
    mul_le_mul hsq hsq2 (sq_nonneg _) (sq_nonneg _)
  have hnn : 0 ≤ C₃ * τ * r ^ 2 := mul_nonneg (mul_nonneg hC hτ) (sq_nonneg _)
  calc C₃ * τ * r ^ 2 * (4 * V * min 1 ((4 * V) ^ 3)) ≤ C₃ * τ * r ^ 2 * (256 * V ^ 4) :=
        mul_le_mul_of_nonneg_left hU hnn
    _ = 256 * ((r * V) ^ 2 * V ^ 2) * (C₃ * τ) := by ring
    _ ≤ 256 * ((4 * Λ * R * G) ^ 2 * (2 * Λ * G) ^ 2) * (C₃ * τ) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hC hτ)
        exact mul_le_mul_of_nonneg_left hprod (by norm_num)
    _ = 16384 * C₃ * τ * (Λ ^ 4 * R ^ 2 * G ^ 4) := by ring

/-- **Job C2 `mlt_chg_fibre`**: a measurable superset of the changing-factor pairs with small fibres. -/
theorem mlt_chg_fibre (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s Λ : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
      1 ≤ Λ → Λ ≤ N →
      ∃ E : Set (Phase × Phase), MeasurableSet E ∧
        (∀ w₀ w₁ : Phase, mlt_chgE F N s Λ w₀ w₁ → (w₀, w₁) ∈ E) ∧
        ∀ w : Phase, RepulsiveChaos.markLaw F.E.f s {w' | (w, w') ∈ E} ≤
          ENNReal.ofReal (C * Real.log (N : ℝ) ^ 2 * Λ ^ 4 * scTau N * scRf N ^ 2 * GG N ^ 4) := by
  classical
  obtain ⟨C₃, hC₃, M₃, hfib⟩ := tcl_fibre' P hP Bs T pad Cf cf
  obtain ⟨N₂, hvel⟩ := mlt_vel P Bs T pad Cf cf 0
  obtain ⟨N₁, hwin⟩ := arr_probe_window P Bs T pad Cf cf
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨16384 * C₃ * (5 / Real.log 2) ^ 2,
    mul_pos (mul_pos (by norm_num) hC₃) (pow_pos (div_pos (by norm_num) hl2) 2),
    max M₃ (max N₂ N₁), ?_⟩
  intro F N s Λ hN hF hΛ1 hΛN
  have hMN : M₃ ≤ N := le_trans (le_max_left _ _) hN
  have hN₂ : N₂ ≤ N := le_trans (le_max_left N₂ N₁) (le_trans (le_max_right M₃ _) hN)
  have hN₁ : N₁ ≤ N := le_trans (le_max_right N₂ N₁) (le_trans (le_max_right M₃ _) hN)
  have h2 : 2 ≤ N := hF.two
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hτ : 0 < scTau N := by rw [mlt_scTau_eq]; exact Real.rpow_pos_of_pos hN0 _
  have hR : 0 < scRf N := by rw [mlt_scRf_eq]; exact Real.rpow_pos_of_pos hN0 _
  have hG : 0 < GG N := by rw [mlt_GG_eq N hN0]; exact Real.rpow_pos_of_pos hN0 _
  have hΛ0 : 0 ≤ Λ := by linarith
  have hratio := mlt_fib_ratio N (by omega)
  have hratio0 : 0 ≤ scTau N * GG N / scRf N := div_nonneg (mul_nonneg hτ.le hG.le) hR.le
  have hQ : scTau N * (Λ * GG N) / scRf N ≤ (N : ℝ) ^ 2 := by
    have e : scTau N * (Λ * GG N) / scRf N = Λ * (scTau N * GG N / scRf N) := by ring
    rw [e, sq]
    exact mul_le_mul hΛN hratio hratio0 hN0.le
  have hp := hF.env.data.pad_pos
  have hcpad : scTau N ≤ pad / 2 := (hwin F N s hN₁ hF).1
  have hwinI : Icc F.α (F.α + scTau N) ⊆ paddedWindow F.E.T pad := fun j hj =>
    ⟨by linarith [hF.ok.start, hj.1], by linarith [hF.ok.order, hF.ok.stop, hj.2]⟩
  have hsW : s ∈ paddedWindow F.E.T pad := hwinI ⟨hF.mem.1, by linarith [hF.mem.2, hF.ok.length]⟩
  have hflow := hF.env.flow
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈Real.logb 2 (2 * (N : ℝ) ^ 2)⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨Tb, hTb⟩ : ∃ Tb : ℕ → ℕ → Set (Phase × Phase), ∀ a b : ℕ, Tb a b =
      {q : Phase × Phase | ∃ t ∈ Icc F.α (F.α + scTau N),
        ‖(F.E.φ t s q.1).1 - (F.E.φ t s q.2).1‖ ≤ scRf N * 2 ^ a ∧
        ‖(F.E.φ t s q.1).2 - (F.E.φ t s q.2).2‖ ≤ 4 * (scRf N / scTau N * 2 ^ b)} :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset (ℕ × ℕ), ∀ a b : ℕ, (a, b) ∈ S ↔
      a < K ∧ b < K ∧ scRf N * 2 ^ a * (scRf N / scTau N * 2 ^ b) ≤ 4 * Λ * scRf N * GG N ∧
        scRf N / scTau N * 2 ^ b ≤ 2 * Λ * GG N ∧
        scRf N * 2 ^ a ≤ (F.α + scTau N - F.α) * (4 * (scRf N / scTau N * 2 ^ b)) :=
    ⟨(Finset.range K ×ˢ Finset.range K).filter (fun p : ℕ × ℕ => scRf N * 2 ^ p.1 *
        (scRf N / scTau N * 2 ^ p.2) ≤ 4 * Λ * scRf N * GG N ∧
        scRf N / scTau N * 2 ^ p.2 ≤ 2 * Λ * GG N ∧
        scRf N * 2 ^ p.1 ≤ (F.α + scTau N - F.α) * (4 * (scRf N / scTau N * 2 ^ p.2))),
      fun a b => by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; tauto⟩
  obtain ⟨E, hE⟩ : ∃ E : Set (Phase × Phase), E = ⋃ p ∈ S, Tb p.1 p.2 := ⟨_, rfl⟩
  refine ⟨E, ?_, ?_, ?_⟩
  · rw [hE]
    exact Finset.measurableSet_biUnion S (fun p _ => by
      rw [hTb]
      exact tcl_visit_meas hflow hsW _ _ _ _ hwinI)
  · intro w₀ w₁ hc
    obtain ⟨t, ht, hyu, hu⟩ := hc
    set y := max (scRf N) ‖(F.E.φ t s w₀ - F.E.φ t s w₁).1‖ with hy
    set u := max (y / scTau N) ‖(F.E.φ F.α s w₀ - F.E.φ F.α s w₁).2‖ with hu_def
    have hyR : scRf N ≤ y := le_max_left _ _
    have hyu' : y / scTau N ≤ u := le_max_left _ _
    have hy0 : 0 ≤ y := le_trans hR.le hyR
    have hyτ' : y ≤ u * scTau N := (div_le_iff₀ hτ).1 hyu'
    have hvt := hvel F s N hF hN₂ w₀ w₁ t ht (max 0 ‖(F.E.φ t s w₀ - F.E.φ t s w₁).1‖)
      (max (max 0 ‖(F.E.φ t s w₀ - F.E.φ t s w₁).1‖ / scTau N) ‖(F.E.φ F.α s w₀ - F.E.φ F.α s w₁).2‖) rfl rfl
    have hu0 : max (max 0 ‖(F.E.φ t s w₀ - F.E.φ t s w₁).1‖ / scTau N)
        ‖(F.E.φ F.α s w₀ - F.E.φ F.α s w₁).2‖ ≤ u := by
      rw [hu_def]
      refine max_le ?_ (le_max_right _ _)
      have h1 : max 0 ‖(F.E.φ t s w₀ - F.E.φ t s w₁).1‖ ≤ y :=
        max_le hy0 (le_max_right _ _)
      exact le_trans ((div_le_div_iff_of_pos_right hτ).2 h1) hyu'
    have hΔvt : ‖(F.E.φ t s w₀).2 - (F.E.φ t s w₁).2‖ ≤ 2 * u := by
      rw [← Prod.snd_sub]; linarith [hvt, hu0]
    obtain ⟨a, ha, b, hb, ha1, ha2, hb1, hb2⟩ :=
      mlt_fib_cover N (scRf N) (scTau N) (GG N) Λ y u hR hτ hQ hyR hyu' hu
    rw [← hK] at ha hb
    have hV0 : 0 ≤ scRf N / scTau N * 2 ^ b :=
      mul_nonneg (div_nonneg hR.le hτ.le) (pow_nonneg two_pos.le _)
    have hr0 : 0 ≤ scRf N * 2 ^ a := mul_nonneg hR.le (pow_nonneg two_pos.le _)
    have c1 : scRf N * 2 ^ a * (scRf N / scTau N * 2 ^ b) ≤ 4 * Λ * scRf N * GG N := by
      calc scRf N * 2 ^ a * (scRf N / scTau N * 2 ^ b) ≤ (2 * y) * (scRf N / scTau N * 2 ^ b) :=
            mul_le_mul_of_nonneg_right ha2.le hV0
        _ ≤ (2 * y) * (2 * u) := mul_le_mul_of_nonneg_left hb2.le (by linarith)
        _ = 4 * (y * u) := by ring
        _ ≤ 4 * (Λ * scRf N * GG N) := mul_le_mul_of_nonneg_left hyu (by norm_num)
        _ = 4 * Λ * scRf N * GG N := by ring
    have c2 : scRf N / scTau N * 2 ^ b ≤ 2 * Λ * GG N := by linarith
    have c3 : scRf N * 2 ^ a ≤ (F.α + scTau N - F.α) * (4 * (scRf N / scTau N * 2 ^ b)) := by
      have e : F.α + scTau N - F.α = scTau N := by ring
      rw [e]
      nlinarith [mul_nonneg hV0 hτ.le]
    have hmem : (w₀, w₁) ∈ E := by
      rw [hE]
      refine Set.mem_iUnion₂.2 ⟨(a, b), (hS a b).2 ⟨ha, hb, c1, c2, c3⟩, ?_⟩
      rw [hTb]
      refine ⟨t, ⟨ht.1, by linarith [ht.2, hF.ok.length]⟩, ?_, ?_⟩
      · have h1 : ‖(F.E.φ t s w₀).1 - (F.E.φ t s w₁).1‖ ≤ y := by
          rw [← Prod.fst_sub]; exact le_max_right _ _
        exact le_trans h1 ha1
      · have h2 : ‖(F.E.φ t s w₀).2 - (F.E.φ t s w₁).2‖ ≤ 2 * u := hΔvt
        linarith [hb1]
    exact hmem
  · intro w
    have hset : {w' | (w, w') ∈ E} = ⋃ p ∈ S, {w' | (w, w') ∈ Tb p.1 p.2} := by
      ext w'; simp only [hE, Set.mem_setOf_eq, Set.mem_iUnion]
    have hB0 : 0 ≤ 16384 * C₃ * scTau N * (Λ ^ 4 * scRf N ^ 2 * GG N ^ 4) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC₃.le) hτ.le)
        (mul_nonneg (mul_nonneg (pow_nonneg hΛ0 4) (sq_nonneg _)) (pow_nonneg hG.le 4))
    have hterm : ∀ p ∈ S, RepulsiveChaos.markLaw F.E.f s {w' | (w, w') ∈ Tb p.1 p.2} ≤
        ENNReal.ofReal (16384 * C₃ * scTau N * (Λ ^ 4 * scRf N ^ 2 * GG N ^ 4)) := by
      intro p hp
      obtain ⟨_, _, hc1, hc2, hc3⟩ := (hS p.1 p.2).1 hp
      have hT := hfib F N s F.α (F.α + scTau N) (scRf N * 2 ^ p.1)
        (4 * (scRf N / scTau N * 2 ^ p.2)) w hMN hF le_rfl (by linarith) le_rfl
        (mul_pos hR (pow_pos two_pos _))
        (mul_pos (by norm_num) (mul_pos (div_pos hR hτ) (pow_pos two_pos _))) hc3
      have e : {w' | (w, w') ∈ Tb p.1 p.2} = {w' : Phase | ∃ t ∈ Icc F.α (F.α + scTau N),
          ‖(F.E.φ t s w).1 - (F.E.φ t s w').1‖ ≤ scRf N * 2 ^ p.1 ∧
          ‖(F.E.φ t s w).2 - (F.E.φ t s w').2‖ ≤ 4 * (scRf N / scTau N * 2 ^ p.2)} := by
        ext w'; simp only [Set.mem_setOf_eq, hTb]
      rw [e]
      refine hT.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [add_sub_cancel_left]
      exact mlt_fib_class C₃ (scTau N) (scRf N * 2 ^ p.1) (scRf N / scTau N * 2 ^ p.2) Λ (scRf N)
        (GG N) hC₃.le hτ.le (mul_nonneg hR.le (pow_nonneg two_pos.le _))
        (mul_pos (div_pos hR hτ) (pow_pos two_pos _)) hΛ0 hR.le hG.le hc1 hc2
    have hcard : S.card ≤ K * K := by
      calc S.card ≤ (Finset.range K ×ˢ Finset.range K).card := by
            apply Finset.card_le_card
            intro p hp
            obtain ⟨h1, h2', _⟩ := (hS p.1 p.2).1 hp
            simp only [Finset.mem_product, Finset.mem_range]
            exact ⟨h1, h2'⟩
        _ = K * K := by rw [Finset.card_product, Finset.card_range]
    have hKr : (K : ℝ) ≤ 5 / Real.log 2 * Real.log N := by rw [hK]; exact mlt_fib_K N h2
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have hcardR : (S.card : ℝ) ≤ (5 / Real.log 2 * Real.log N) ^ 2 := by
      calc (S.card : ℝ) ≤ (K : ℝ) * K := by exact_mod_cast hcard
        _ ≤ (5 / Real.log 2 * Real.log N) * (5 / Real.log 2 * Real.log N) :=
            mul_le_mul hKr hKr hK0 (le_trans hK0 hKr)
        _ = (5 / Real.log 2 * Real.log N) ^ 2 := by ring
    have hfinal : (S.card : ℝ) * (16384 * C₃ * scTau N * (Λ ^ 4 * scRf N ^ 2 * GG N ^ 4)) ≤
        16384 * C₃ * (5 / Real.log 2) ^ 2 * Real.log N ^ 2 * Λ ^ 4 * scTau N * scRf N ^ 2 * GG N ^ 4 := by
      calc (S.card : ℝ) * (16384 * C₃ * scTau N * (Λ ^ 4 * scRf N ^ 2 * GG N ^ 4))
          ≤ (5 / Real.log 2 * Real.log N) ^ 2 * (16384 * C₃ * scTau N * (Λ ^ 4 * scRf N ^ 2 * GG N ^ 4)) :=
            mul_le_mul_of_nonneg_right hcardR hB0
        _ = 16384 * C₃ * (5 / Real.log 2) ^ 2 * Real.log N ^ 2 * Λ ^ 4 * scTau N * scRf N ^ 2 * GG N ^ 4 := by
            ring
    rw [hset]
    refine (measure_biUnion_finset_le S _).trans ?_
    calc ∑ p ∈ S, RepulsiveChaos.markLaw F.E.f s {w' | (w, w') ∈ Tb p.1 p.2}
        ≤ ∑ _p ∈ S, ENNReal.ofReal (16384 * C₃ * scTau N * (Λ ^ 4 * scRf N ^ 2 * GG N ^ 4)) :=
          Finset.sum_le_sum hterm
      _ = (S.card : ℝ≥0∞) * ENNReal.ofReal (16384 * C₃ * scTau N * (Λ ^ 4 * scRf N ^ 2 * GG N ^ 4)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((S.card : ℝ) * (16384 * C₃ * scTau N * (Λ ^ 4 * scRf N ^ 2 * GG N ^ 4))) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (16384 * C₃ * (5 / Real.log 2) ^ 2 * Real.log N ^ 2 * Λ ^ 4 * scTau N *
            scRf N ^ 2 * GG N ^ 4) := ENNReal.ofReal_le_ofReal hfinal

end ChaosF.Proofs
