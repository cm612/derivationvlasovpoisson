module

public import ChaosF.Section3.Proofs.MxDefs
public import ChaosF.Section3.Proofs.RegSystemVirial

/-! # Part F, Section 3: `mixed_impulse`, internal forces in the additional test, the pointwise pair bound (FILE MxAddB1, prefix `mxe_`)

The test of one source is kept abstract here: `mxe_TestStmt M G` lists the facts on `G` which are used (smoothness, the bound of the
velocity gradient, the difference of two velocity gradients, the spatial difference against a force pointing along the separation).
They are the lemmas `mx_ge_contDiff`, `mx_ge_b1`, `mx_ge_b5`, `mx_ge_b2` of the additional test. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical

variable {N : ℕ}

/-- The bracket of the spatial difference (`mx_Tq2`). -/
noncomputable def mxe_Tq (hh A0 bb W Wr ε : ℝ) (x x' v : Pos) : ℝ :=
  ‖v‖ ^ 2 * mx_c Wr v ^ 2 / (ε + ‖x‖) * (if ‖x‖ ≤ mx_pw hh A0 bb W v then 1 else 0) +
    mx_c Wr v / mx_pw hh A0 bb W v * (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0) +
    mx_c Wr v / mx_pw hh A0 bb W v *
      ∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)

/-- The type of a test of one source, with its parameters. -/
abbrev mxe_Fun := (vs W Wr hh A0 bb ε s2 : ℝ) → Pos → Pos → ℝ

/-- The facts on the test of one source which the internal forces use. -/
def mxe_TestStmt (M : ℕ) (G : mxe_Fun) : Prop :=
  ∃ C1 C5 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C5 ∧ 0 ≤ C2 ∧ ∀ vs W Wr hh A0 bb ε s2 : ℝ,
    0 < W → W ≤ 1 → 0 < Wr → Wr ≤ W → 0 ≤ vs → 0 ≤ A0 → 0 < bb → 0 < hh → 0 < ε → 0 ≤ s2 →
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Pos × Pos => G vs W Wr hh A0 bb ε s2 p.1 p.2) ∧
    (∀ x v : Pos, ‖fderiv ℝ (fun u => G vs W Wr hh A0 bb ε s2 x u) v‖ ≤
      C1 * (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v * √(mx_c Wr v) ^ 2 *
        (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v ∧ ‖v‖ ≤ 2 * W then 1 else 0)) ∧
    (∀ (κ : ℝ) (x v v' : Pos), (∀ θ : ℝ, θ ∈ Icc (0 : ℝ) 1 → √(mx_c Wr (v + θ • (v' - v))) ≤ κ) →
      ‖fderiv ℝ (fun u => G vs W Wr hh A0 bb ε s2 x u) v - fderiv ℝ (fun u => G vs W Wr hh A0 bb ε s2 x u) v'‖ ≤
        C5 * (1 + Real.log (1 + 8 * hh / ε)) * s2 * κ ^ 3 * ‖v - v'‖) ∧
    (∀ (κ₀ φ : ℝ) (x x' v : Pos), 0 ≤ κ₀ → 0 ≤ φ → φ * ‖x - x'‖ ^ 2 ≤ κ₀ →
      -(C2 * (1 + Real.log (1 + 8 * hh / ε)) * s2 * κ₀ * mx_Gam vs W M v * (if ‖v‖ ≤ 2 * W then 1 else 0)) *
          mxe_Tq hh A0 bb W Wr ε x x' v ≤
        fderiv ℝ (fun u => G vs W Wr hh A0 bb ε s2 x u) v (φ • (x - x')) -
          fderiv ℝ (fun u => G vs W Wr hh A0 bb ε s2 x' u) v (φ • (x - x')))

/-- The force between two particles points along their separation, with `φ |d|² ≤ 8 s²` (`mx_force_dir`). -/
lemma mxe_force_dir {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (N : ℕ) (d : Pos) :
    ∃ φ : ℝ, 0 ≤ φ ∧ charge N • coreForce ζ ε d = φ • d ∧ φ * ‖d‖ ^ 2 ≤ 8 * (charge N / ε) := by
  have hq : 0 ≤ charge N := sv_charge_nonneg N
  refine ⟨charge N * ‖coreForce ζ ε d‖ / ‖d‖, by positivity, (sv_force_id hζ hε _ d).symm, ?_⟩
  have h8 := coreForce_le_softened_proof ζ hζ hε d
  by_cases hd : d = 0
  · subst hd; simp only [norm_zero, div_zero, zero_mul]; positivity
  have hr : 0 < ‖d‖ := norm_pos_iff.2 hd
  have e : charge N * ‖coreForce ζ ε d‖ / ‖d‖ * ‖d‖ ^ 2 = charge N * (‖coreForce ζ ε d‖ * ‖d‖) := by
    field_simp
  rw [e]
  have h1 : ‖coreForce ζ ε d‖ * ‖d‖ ≤ 8 / ε := by
    refine le_trans (mul_le_mul_of_nonneg_right h8 hr.le) ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hε]
    nlinarith [sq_nonneg (ε - ‖d‖), mul_pos hε hr]
  calc charge N * (‖coreForce ζ ε d‖ * ‖d‖) ≤ charge N * (8 / ε) := mul_le_mul_of_nonneg_left h1 hq
    _ = 8 * (charge N / ε) := by ring

/-- The splitting of one source's pair difference: `a`, `b` the two terms, `m1`, `m2` the two mixed terms. -/
lemma mxe_split {a b m1 m2 base base' sp sp' vel vel' : ℝ} {act act' near near' : Prop}
    [Decidable act] [Decidable act'] [Decidable near] [Decidable near']
    (h0 : ¬act → a = 0) (h0' : ¬act' → b = 0) (h1 : act → |a| ≤ base) (h1' : act' → |b| ≤ base')
    (h2 : act → near → -(a - m1) ≤ sp ∧ |m1 - b| ≤ vel)
    (h2' : act' → near' → -(m2 - b) ≤ sp' ∧ |a - m2| ≤ vel')
    (hb : 0 ≤ base) (hb' : 0 ≤ base') (hs : 0 ≤ sp) (hs' : 0 ≤ sp') (hv : 0 ≤ vel) (hv' : 0 ≤ vel') :
    -(a - b) ≤ (if act then (if near then sp + vel else base) else 0) +
      (if act' then (if near' then sp' + vel' else base') else 0) := by
  have hT : 0 ≤ (if act then (if near then sp + vel else base) else 0) := by
    split_ifs <;> linarith
  have hT' : 0 ≤ (if act' then (if near' then sp' + vel' else base') else 0) := by
    split_ifs <;> linarith
  by_cases hA : act ∧ near
  · have h := h2 hA.1 hA.2
    rw [if_pos hA.1, if_pos hA.2] at hT ⊢
    have := neg_le_abs (m1 - b)
    linarith [h.1, h.2]
  by_cases hA' : act' ∧ near'
  · have h := h2' hA'.1 hA'.2
    rw [if_pos hA'.1, if_pos hA'.2] at hT' ⊢
    have := neg_le_abs (a - m2)
    linarith [h.1, h.2]
  have ha : |a| ≤ (if act then (if near then sp + vel else base) else 0) := by
    by_cases h : act
    · have hn : ¬near := fun hn => hA ⟨h, hn⟩
      rw [if_pos h, if_neg hn]; exact h1 h
    · rw [if_neg h, h0 h, abs_zero]
  have hb2 : |b| ≤ (if act' then (if near' then sp' + vel' else base') else 0) := by
    by_cases h : act'
    · have hn : ¬near' := fun hn => hA' ⟨h, hn⟩
      rw [if_pos h, if_neg hn]; exact h1' h
    · rw [if_neg h, h0' h, abs_zero]
  have := neg_le_abs a
  have := le_abs_self b
  linarith

/-- The two ways in which `U⁻²` and `u/U³` are paid by the sparse integrand `min(u,K)/K²`. -/
lemma mxe_K {Wr U K u C0 : ℝ} (hWr : 0 < Wr) (hU : Wr ≤ U) (hC0 : 1 ≤ C0) (hK : Wr ≤ K) (hKU : K ≤ C0 * U)
    (hu : 0 ≤ u) :
    (U / 100 ≤ u → 1 / U ^ 2 ≤ 100 * C0 ^ 2 / Wr * (min u K / K ^ 2)) ∧
      (u < U / 100 → u / U ^ 3 ≤ 100 * C0 ^ 2 / Wr * (min u K / K ^ 2)) := by
  have hU0 : 0 < U := hWr.trans_le hU
  have hK0 : 0 < K := hWr.trans_le hK
  have hC00 : 0 < C0 := lt_of_lt_of_le one_pos hC0
  have hK2 : K ^ 2 ≤ C0 ^ 2 * U ^ 2 := by
    have := pow_le_pow_left₀ hK0.le hKU 2
    rwa [mul_pow] at this
  have hC2 : C0 ≤ C0 ^ 2 := by nlinarith
  have hWK : Wr * K ≤ C0 * U ^ 2 := by
    calc Wr * K ≤ U * (C0 * U) := mul_le_mul hU hKU hK0.le hU0.le
      _ = C0 * U ^ 2 := by ring
  have e : ∀ m : ℝ, 100 * C0 ^ 2 / Wr * (m / K ^ 2) = (100 * C0 ^ 2 * m) / (Wr * K ^ 2) := by
    intro m; field_simp
  rw [e]
  have hWK2 : 0 < Wr * K ^ 2 := by positivity
  constructor
  · intro h
    rw [div_le_div_iff₀ (by positivity) hWK2, one_mul]
    rcases le_total u K with h' | h'
    · rw [min_eq_left h']
      calc Wr * K ^ 2 ≤ U * (C0 ^ 2 * U ^ 2) := mul_le_mul hU hK2 (by positivity) hU0.le
        _ = C0 ^ 2 * U ^ 2 * U := by ring
        _ ≤ C0 ^ 2 * U ^ 2 * (100 * u) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by ring
    · rw [min_eq_right h']
      calc Wr * K ^ 2 = (Wr * K) * K := by ring
        _ ≤ (C0 * U ^ 2) * K := mul_le_mul_of_nonneg_right hWK hK0.le
        _ ≤ (100 * C0 ^ 2 * U ^ 2) * K :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)) hK0.le
        _ = _ := by ring
  · intro h
    rw [div_le_div_iff₀ (by positivity) hWK2]
    rcases le_total u K with h' | h'
    · rw [min_eq_left h']
      have h1 : Wr * K ^ 2 ≤ 100 * C0 ^ 2 * U ^ 3 := by
        calc Wr * K ^ 2 ≤ U * (C0 ^ 2 * U ^ 2) := mul_le_mul hU hK2 (by positivity) hU0.le
          _ = C0 ^ 2 * U ^ 3 := by ring
          _ ≤ 100 * C0 ^ 2 * U ^ 3 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      have := mul_le_mul_of_nonneg_left h1 hu
      linarith
    · rw [min_eq_right h']
      have h1 : u * (Wr * K) ≤ 100 * C0 ^ 2 * U ^ 3 := by
        calc u * (Wr * K) ≤ U * (C0 * U ^ 2) := mul_le_mul (by linarith) hWK (by positivity) hU0.le
          _ = C0 * U ^ 3 := by ring
          _ ≤ 100 * C0 ^ 2 * U ^ 3 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      have := mul_le_mul_of_nonneg_right h1 hK0.le
      nlinarith [this]

/-- The crowding number against `U²`: `s² n(U)/U² ≤ N^{3ν} s² √p / W²` for `W_r ≤ U ≤ R₁`. -/
lemma mxe_crowd (P : Sparse.Params) (N : ℕ) (hN : (0 : ℝ) < N) (hp : 0 < P.p) (hk : P.p ≤ P.k) (hW : 0 < P.W)
    (hWr : 0 < P.Wr) {U : ℝ} (hU : P.Wr ≤ U) (hUR : U ≤ P.R1 N) :
    P.crowd N U / U ^ 2 ≤ (N : ℝ) ^ (3 * P.ν) * Real.sqrt P.p / P.W ^ 2 := by
  have hU0 : 0 < U := hWr.trans_le hU
  have hk0 : 0 < P.k := hp.trans_le hk
  have hsp : 0 < Real.sqrt P.p := Real.sqrt_pos.2 hp
  set a : ℝ := (N : ℝ) ^ P.ν with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hN _
  have hneg : (N : ℝ) ^ (-P.ν) = a⁻¹ := Real.rpow_neg hN.le _
  have h3 : (N : ℝ) ^ (3 * P.ν) = a ^ 3 := by
    rw [mul_comm, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_mul_natCast hN.le]
  have hsq : Real.sqrt P.p ^ 2 = P.p := Real.sq_sqrt hp.le
  have hR1 : P.R1 N = a * P.W := rfl
  have e : P.crowd N U / U ^ 2 = a ^ 3 * Real.sqrt P.p / P.W ^ 2 * ((P.p / P.k) * (P.Wr / U)) := by
    unfold Sparse.Params.crowd Sparse.Params.R0 Sparse.Params.sup
    rw [max_eq_right hUR, hR1, hneg, ← ha]
    field_simp
    rw [hsq]
  rw [e, h3]
  refine mul_le_of_le_one_right (by positivity) ?_
  exact mul_le_one₀ ((div_le_one hk0).2 hk) (by positivity) ((div_le_one hU0).2 hU)

/-- The two weights of the tests together control the finer weight on `|v| ≤ 2W` (`b3'`). -/
lemma mxe_sum_lower (vs W Wr : ℝ) (M : ℕ) (v : Pos) (hW : 0 < W) (hWr : 0 < Wr) (hWrW : Wr ≤ W) (hvs : 0 ≤ vs) :
    mx_c Wr v * mx_Gam vs W M v ≤ 2 * (mx_c W v * mx_Gam vs W M v +
      mx_h (‖v‖ ^ 2 / W ^ 2) * mx_Gam vs W M v * (mx_c Wr v - mx_c W v)) := by
  have hΓ0 : 0 ≤ mx_Gam vs W M v := (mx_Gam_pos hW hvs M v).le
  have hcW : 0 < mx_c W v := by unfold mx_c; positivity
  have hcc : mx_c W v ≤ mx_c Wr v := by
    unfold mx_c
    refine inv_anti₀ (by positivity) ?_
    nlinarith [pow_le_pow_left₀ hWr.le hWrW 2]
  have h0 : 0 ≤ mx_h (‖v‖ ^ 2 / W ^ 2) := Real.smoothTransition.nonneg _
  rcases le_or_gt ‖v‖ W with h | h
  · have h1 : mx_h (‖v‖ ^ 2 / W ^ 2) = 1 := by
      unfold mx_h
      refine Real.smoothTransition.one_of_one_le ?_
      have : ‖v‖ ^ 2 / W ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; exact pow_le_pow_left₀ (norm_nonneg _) h 2
      linarith
    rw [h1]
    nlinarith [mul_nonneg hcW.le hΓ0, mul_nonneg (hcW.le.trans hcc) hΓ0]
  · have hv0 : 0 < ‖v‖ := hW.trans h
    have h2 : mx_c Wr v ≤ 2 * mx_c W v := by
      unfold mx_c
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have := pow_le_pow_left₀ hW.le h.le 2
      nlinarith [sq_nonneg Wr]
    have h3 : 0 ≤ mx_h (‖v‖ ^ 2 / W ^ 2) * mx_Gam vs W M v * (mx_c Wr v - mx_c W v) :=
      mul_nonneg (mul_nonneg h0 hΓ0) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right h2 hΓ0]

/-- The weight on `|v| ≤ 2W` is bounded below if `vs W ≤ 1`. -/
lemma mxe_Gam_ge (vs W : ℝ) (M : ℕ) (v : Pos) (hW : 0 ≤ W) (hvs : 0 ≤ vs) (h1 : vs * W ≤ 1) (h2 : ‖v‖ ≤ 2 * W) :
    ((6 : ℝ) ^ M)⁻¹ ≤ mx_Gam vs W M v := by
  unfold mx_Gam
  have a : (vs * W) ^ 2 ≤ 1 := pow_le_one₀ (mul_nonneg hvs hW) h1
  have b : ‖v‖ ^ 2 ≤ 4 * W ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg v) h2 2
    nlinarith
  have hb : 1 + vs ^ 2 * (W ^ 2 + ‖v‖ ^ 2) ≤ 6 := by
    nlinarith [mul_le_mul_of_nonneg_left b (sq_nonneg vs)]
  have h0 : 0 < 1 + vs ^ 2 * (W ^ 2 + ‖v‖ ^ 2) := by positivity
  exact inv_anti₀ (pow_pos h0 M) (pow_le_pow_left₀ h0.le hb M)

/-- The bracket at an active point, with `U = max(W_r, |v|)`. -/
lemma mxe_Tq_le (hh A0 bb W Wr ε U : ℝ) (x x' v : Pos) (hWr : 0 < Wr) (hh0 : 0 < hh)
    (hcr : mx_c Wr v ≤ 1 / U ^ 2) (hU : 0 < U) (hpw : 2 * hh ≤ mx_pw hh A0 bb W v) :
    mxe_Tq hh A0 bb W Wr ε x x' v ≤
      ‖v‖ ^ 2 * mx_c Wr v ^ 2 / (ε + ‖x‖) * (if ‖x‖ ≤ mx_pw hh A0 bb W v then 1 else 0) + 1 / (U ^ 2 * hh) := by
  have hcr0 : 0 ≤ mx_c Wr v := by unfold mx_c; positivity
  have hp : 0 < mx_pw hh A0 bb W v := lt_of_lt_of_le (by positivity) hpw
  have hq : mx_c Wr v / mx_pw hh A0 bb W v ≤ 1 / (U ^ 2 * (2 * hh)) := by
    calc mx_c Wr v / mx_pw hh A0 bb W v ≤ (1 / U ^ 2) / (2 * hh) :=
          div_le_div₀ (by positivity) hcr (by positivity) hpw
      _ = _ := by rw [div_div]
  have hq0 : 0 ≤ mx_c Wr v / mx_pw hh A0 bb W v := div_nonneg hcr0 hp.le
  have hI : (∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) ≤ 1 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1) (C := 1)
      (f := fun s : ℝ => if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)
      (fun s _ => by split_ifs <;> simp)
    rw [sub_zero, abs_one, mul_one] at h
    exact (le_abs_self _).trans h
  have hA : mx_c Wr v / mx_pw hh A0 bb W v * (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0) ≤
      mx_c Wr v / mx_pw hh A0 bb W v :=
    mul_le_of_le_one_right hq0 (by split_ifs <;> norm_num)
  have hB := mul_le_of_le_one_right hq0 hI
  have e : 1 / (U ^ 2 * hh) = 2 * (1 / (U ^ 2 * (2 * hh))) := by field_simp
  unfold mxe_Tq
  rw [e]
  linarith

end ChaosF.Proofs
