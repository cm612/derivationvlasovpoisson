module

public import ChaosF.Section3.Proofs.RbInit
public import ChaosF.Section3.Proofs.RbNum
public import ChaosF.Section3.Proofs.RbDyad
public import ChaosF.Section3.Proofs.ForestGridDom
public import ChaosF.Section3.SamplingDefs

/-! # Part F, Section 3: arithmetic and per-test facts for `rch_faster` (prefix `rch_`, `rf_`)

Exponents of the second list (`rf_Jexp`, `rf_Wexp`, `rf_Bexp`), their numerical facts from `RbNum`,
the bound of the mean sharp sum by the lengths and speeds, the logarithmic absorption, and the test
`Ok` for the straight tubes of `rch_list`.
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset
open Entries VisitTest

variable {N : ℕ}

/-- The exponent of `J_r`: `0` for `r = 1`, `T₂/3 - 1/1000` times `P` for `r = 2`. -/
noncomputable def rf_Jexp (r : Bool) (g : ℝ) : ℝ := if r then 0 else rch_J2e g
/-- The exponent `v_r` of `U_{c,r}(g) = N^{-v_r P}`. -/
noncomputable def rf_vr (r : Bool) (g : ℝ) : ℝ := if r then v1 g else v2 g
/-- The exponent of `θ_r`. -/
noncomputable def rf_theta (r : Bool) (g : ℝ) : ℝ := eH - Tr r g * eP
/-- The exponent of `W / J_r`. -/
noncomputable def rf_Wexp (r : Bool) (g : ℝ) : ℝ := eW - rf_Jexp r g
/-- The exponent of `B_r = θ_r W / J_r`. -/
noncomputable def rf_Bexp (r : Bool) (g : ℝ) : ℝ := rf_theta r g + rf_Wexp r g

lemma rf_Uc_eq (N : ℕ) (r : Bool) (g : ℝ) : Uc N r g = sc (-(rf_vr r g) * eP) N := by
  cases r <;> simp [Uc, rf_vr]

lemma rf_Jr_eq (N : ℕ) (r : Bool) (g : ℝ) : Jr N r g = sc (rf_Jexp r g) N := by
  cases r
  · simp [Jr, rf_Jexp, J2, rch_J2e]
  · simp [Jr, rf_Jexp, sc]

lemma rf_BW (N : ℕ) (hN : 2 ≤ N) (r : Bool) (g : ℝ) :
    thetaR N r g * sc eW N / Jr N r g = sc (rf_Bexp r g) N := by
  rw [rf_Jr_eq N r g]
  unfold thetaR
  rw [rch_sc_mul N hN, rch_sc_div N hN]
  congr 1
  simp only [rf_Bexp, rf_theta, rf_Wexp]
  ring

/-- The numerical facts on the exponents of the second list. -/
lemma rf_exp (r : Bool) (g : ℝ) (hg : cStar ≤ g ∧ g ≤ EStar) :
    rf_Bexp r g + 2 * rf_vr r g * eP ≤ -rch_delta ∧
    rf_Wexp r g + rf_vr r g * eP ≤ -rch_delta ∧
    rf_Bexp r g + rf_vr r g * eP ≤ eH + (cStar - g) * eP - rch_delta ∧
    -1 ≤ rf_Bexp r g := by
  obtain ⟨hg1, hg2⟩ := hg
  have hg1' := hg1
  have hg2' := hg2
  cases r
  · have h1 := rch_n5a_two g ⟨hg1, hg2⟩
    have h2 := rch_n5b_two g ⟨hg1, hg2⟩
    have h3 := rch_n5c_two g ⟨hg1, hg2⟩
    have hb : -1 ≤ rf_Bexp false g := by
      simp only [rf_Bexp, rf_theta, rf_Wexp, rf_Jexp, Tr, rch_J2e, S3.T2]
      simp only [eH, eW, eP, eta, affineLevel, cStar, EStar] at hg1' hg2' ⊢
      norm_num at hg1' hg2' ⊢
      linarith
    simp [rf_Bexp, rf_theta, rf_Wexp, rf_Jexp, rf_vr, Tr] at h1 h2 h3 hb ⊢
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · have h1 := rch_n5a_one g ⟨hg1, hg2⟩
    have h2 := rch_n7b g ⟨hg1, hg2⟩
    have h3 := rch_n5c_one g ⟨hg1, hg2⟩
    have hb : -1 ≤ rf_Bexp true g := by
      simp only [rf_Bexp, rf_theta, rf_Wexp, rf_Jexp, Tr, S3.T1]
      simp only [eH, eW, eP, eta, affineLevel, cStar, EStar] at hg1' hg2' ⊢
      norm_num at hg1' hg2' ⊢
      linarith
    simp [rf_Bexp, rf_theta, rf_Wexp, rf_Jexp, rf_vr, Tr] at h1 h2 h3 hb ⊢
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- `mean sharp` is bounded by the lengths, the speeds and the widths. -/
lemma rf_meanSharp_le (D' : ℝ) (hD : 0 < D') (τ τ' : VisitTest) (hτ : 0 ≤ τ.len)
    (hτ' : 0 ≤ τ'.len) (hU : 0 ≤ τ.U) (hU' : 0 ≤ τ'.U) :
    τ.meanSharp D' τ' ≤ (τ.U * τ.len) * (τ'.U * τ'.len) * (8 / D' ^ 3) * (τ.B ^ 2 * τ'.B ^ 2) := by
  unfold VisitTest.meanSharp
  have hfb : ∀ u u' : ℝ, ‖(if D' / 2 ≤ |u - u'| then (|u - u'| ^ 3)⁻¹ else 0)‖ ≤ 8 / D' ^ 3 := by
    intro u u'
    split_ifs with h
    · have h0 : 0 < D' / 2 := by linarith
      have hp : (D' / 2) ^ 3 ≤ |u - u'| ^ 3 := pow_le_pow_left₀ h0.le h 3
      have hq : 0 < (D' / 2) ^ 3 := by positivity
      rw [Real.norm_of_nonneg (by positivity)]
      calc (|u - u'| ^ 3)⁻¹ ≤ ((D' / 2) ^ 3)⁻¹ := inv_anti₀ hq hp
        _ = 8 / D' ^ 3 := by field_simp; norm_num
    · rw [norm_zero]
      exact div_nonneg (by norm_num) (pow_nonneg hD.le 3)
  have hin : ∀ u : ℝ, ‖∫ u' in τ'.start..(τ'.start + τ'.len),
      (if D' / 2 ≤ |u - u'| then (|u - u'| ^ 3)⁻¹ else 0)‖ ≤ 8 / D' ^ 3 * τ'.len := by
    intro u
    have := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := τ'.start) (b := τ'.start + τ'.len) (C := 8 / D' ^ 3)
      (f := fun u' => if D' / 2 ≤ |u - u'| then (|u - u'| ^ 3)⁻¹ else 0) (fun x _ => hfb u x)
    simpa [abs_of_nonneg hτ'] using this
  have hout : ‖∫ u in τ.start..(τ.start + τ.len), ∫ u' in τ'.start..(τ'.start + τ'.len),
      (if D' / 2 ≤ |u - u'| then (|u - u'| ^ 3)⁻¹ else 0)‖ ≤ 8 / D' ^ 3 * τ'.len * τ.len := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := τ.start) (b := τ.start + τ.len) (C := 8 / D' ^ 3 * τ'.len)
      (f := fun u => ∫ u' in τ'.start..(τ'.start + τ'.len),
        (if D' / 2 ≤ |u - u'| then (|u - u'| ^ 3)⁻¹ else 0)) (fun x _ => hin x)
    simpa [abs_of_nonneg hτ] using this
  have hX : (∫ u in τ.start..(τ.start + τ.len), ∫ u' in τ'.start..(τ'.start + τ'.len),
      (if D' / 2 ≤ |u - u'| then (|u - u'| ^ 3)⁻¹ else 0)) ≤ 8 / D' ^ 3 * τ'.len * τ.len := by
    refine le_trans (le_abs_self _) ?_
    rw [← Real.norm_eq_abs]
    exact hout
  have hP : 0 ≤ τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hU hU') (sq_nonneg _)) (sq_nonneg _)
  calc τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2 * ∫ u in τ.start..(τ.start + τ.len),
        ∫ u' in τ'.start..(τ'.start + τ'.len),
          (if D' / 2 ≤ |u - u'| then (|u - u'| ^ 3)⁻¹ else 0)
      ≤ (τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) * (8 / D' ^ 3 * τ'.len * τ.len) :=
        mul_le_mul_of_nonneg_left hX hP
    _ = (τ.U * τ.len) * (τ'.U * τ'.len) * (8 / D' ^ 3) * (τ.B ^ 2 * τ'.B ^ 2) := by ring

/-- `(θ / max(1,U)) U = θ min(1,U)`. -/
lemma rf_U_len (U θ : ℝ) (hU : 0 ≤ U) : θ / max 1 U * U = θ * min 1 U := by
  rcases le_total U 1 with h | h
  · rw [max_eq_left h, min_eq_right h]; ring
  · rw [max_eq_right h, min_eq_left h]
    have : U ≠ 0 := by linarith
    field_simp

/-- A logarithmic power is absorbed by a small power. -/
lemma rf_log_pow (a : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → logScale N ^ a ≤ C * (N : ℝ) ^ η := by
  have ha : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  set ε := η / ((a : ℝ) + 1) with hε
  have hεpos : 0 < ε := div_pos hη0 ha
  have ha1 : (1 : ℝ) ≤ (a : ℝ) + 1 := by
    have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    linarith
  have hεη : ε ≤ η := div_le_self hη0.le ha1
  have hεa : ε * a ≤ η := by
    rw [hε, div_mul_eq_mul_div, div_le_iff₀ ha]
    nlinarith
  have hε1 : ε ≤ 1 := hεη.trans hη1
  refine ⟨(2 / ε) ^ a, pow_nonneg (div_nonneg (by norm_num) hεpos.le) a, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : logScale N = Real.log (2 * (N : ℝ)) := rfl
  have hL0 : 0 ≤ logScale N := by
    rw [hlog]; exact Real.log_nonneg (by linarith)
  have h2e : (2 : ℝ) ^ ε ≤ 2 := by
    calc (2 : ℝ) ^ ε ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hε1
      _ = 2 := Real.rpow_one 2
  have hL : logScale N ≤ 2 * (N : ℝ) ^ ε / ε := by
    rw [hlog]
    have h1 := Real.log_le_rpow_div (x := 2 * (N : ℝ)) (by positivity) hεpos
    have h2 : (2 * (N : ℝ)) ^ ε ≤ 2 * (N : ℝ) ^ ε := by
      rw [Real.mul_rpow (by norm_num) hN0.le]
      exact mul_le_mul_of_nonneg_right h2e (by positivity)
    calc Real.log (2 * (N : ℝ)) ≤ (2 * (N : ℝ)) ^ ε / ε := h1
      _ ≤ 2 * (N : ℝ) ^ ε / ε := div_le_div_of_nonneg_right h2 hεpos.le
  have hNη : ((N : ℝ) ^ ε) ^ a ≤ (N : ℝ) ^ η := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    exact Real.rpow_le_rpow_of_exponent_le hN1 hεa
  calc logScale N ^ a ≤ (2 * (N : ℝ) ^ ε / ε) ^ a := pow_le_pow_left₀ hL0 hL a
    _ = (2 / ε) ^ a * ((N : ℝ) ^ ε) ^ a := by rw [← mul_pow]; congr 1; ring
    _ ≤ (2 / ε) ^ a * (N : ℝ) ^ η :=
        mul_le_mul_of_nonneg_left hNη (pow_nonneg (div_nonneg (by norm_num) hεpos.le) a)

/-- The charge over the core radius is `N^{2 es β}`. -/
lemma rf_charge (β : ℝ) (N : ℕ) (hN : 2 ≤ N) :
    charge N / coreRadius β N = sc (2 * es β) N := by
  have hq : charge N = (N : ℝ)⁻¹ := rfl
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  unfold coreRadius sc
  rw [hq, ← Real.rpow_neg_one, ← Real.rpow_sub hN0]
  congr 1
  unfold es
  ring

/-- The sizes of one list: the product with the minimum `min(1,U)` is absorbed. -/
lemma rf_size_alg (card Cl L k Q X A M C1 Ey : ℝ) (ml : ℕ) (hM : 0 < M) (hA : A = Ey / (C1 * L))
    (hEy : 0 < Ey) (hC1 : 0 < C1) (hL : 0 < L)
    (hcard : card ≤ Cl * L ^ ml * (k * Q * X / (A * M))) :
    card * M ≤ Cl * C1 * L ^ (ml + 1) * k * (Q * X / Ey) := by
  have hApos : 0 < A := by rw [hA]; positivity
  have hAne : A ≠ 0 := hApos.ne'
  have e1 : k * Q * X / (A * M) * M = k * Q * X / A := by
    field_simp
  have e2 : card * M ≤ Cl * L ^ ml * (k * Q * X / A) := by
    calc card * M ≤ (Cl * L ^ ml * (k * Q * X / (A * M))) * M :=
          mul_le_mul_of_nonneg_right hcard hM.le
      _ = Cl * L ^ ml * (k * Q * X / A) := by rw [mul_assoc, e1]
  have e3 : k * Q * X / A = C1 * L * (k * (Q * X / Ey)) := by
    rw [hA]
    have : C1 ≠ 0 := hC1.ne'
    have : L ≠ 0 := hL.ne'
    have : Ey ≠ 0 := hEy.ne'
    field_simp
  calc card * M ≤ Cl * L ^ ml * (C1 * L * (k * (Q * X / Ey))) := by rw [← e3]; exact e2
    _ = Cl * C1 * L ^ (ml + 1) * k * (Q * X / Ey) := by ring

/-- The straight tubes of `rch_list` are `Ok`, and their mesh condition holds at `D'/8`. -/
lemma rf_tau (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N m ml : ℕ) (hN : 2 ≤ N) (K' : ℝ) (hK' : 0 < K')
    (hNa : 1 / K' ≤ (N : ℝ)) (hNb : 16 * K' ≤ sc rch_delta N) (hmlm : ml ≤ m) (hm10 : 10 ≤ m)
    (r : Bool) (g : ℝ) (hg : cStar ≤ g ∧ g ≤ EStar) (l : ℕ)
    (hUl : (2 : ℝ) ^ l * (Uc N r g / 2) ≤ (N : ℝ) ^ 5) (τ : VisitTest)
    (hz : ∃ z : Phase, ‖z‖ ≤ (N : ℝ) ^ ml ∧ τ.path = fun u => (z.1 + u • z.2, z.2))
    (hs : 0 ≤ τ.start) (he : τ.start + τ.len ≤ 3 * sc eH N)
    (hlen : τ.len = thetaR N r g / max 1 ((2 : ℝ) ^ l * (Uc N r g / 2)))
    (hB : τ.B = K' * (thetaR N r g * sc eW N / Jr N r g))
    (hU : τ.U = (2 : ℝ) ^ l * (Uc N r g / 2)) :
    τ.Ok φ t₀ N m ∧ τ.B / τ.U ≤ sc (eH + (cStar - g) * eP) N / 8 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨hE1, hE2, hE3, hE4⟩ := rf_exp r g hg
  obtain ⟨hUcl, hUcu⟩ := rch_Uc_bounds N (by omega) r g hg.1 hg.2
  have hX : Uc N r g = sc (-(rf_vr r g) * eP) N := rf_Uc_eq N r g
  have hXpos : 0 < Uc N r g := by rw [hX]; exact rch_sc_pos N hN _
  have hXinv : Uc N r g * sc (rf_vr r g * eP) N = 1 := by
    rw [hX, rch_sc_mul N hN, show -(rf_vr r g) * eP + rf_vr r g * eP = 0 by ring]
    simp [sc]
  have h2l : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
  have hU2 : Uc N r g / 2 ≤ τ.U := by
    rw [hU]
    calc Uc N r g / 2 = 1 * (Uc N r g / 2) := by ring
      _ ≤ 2 ^ l * (Uc N r g / 2) := mul_le_mul_of_nonneg_right h2l (div_nonneg hXpos.le (by norm_num))
  have hUpos : 0 < τ.U := lt_of_lt_of_le (half_pos hXpos) hU2
  have hUle : τ.U ≤ (N : ℝ) ^ 5 := by rw [hU]; exact hUl
  have hBexp : τ.B = K' * sc (rf_Bexp r g) N := by rw [hB, rf_BW N hN]
  have hsB : 0 < sc (rf_Bexp r g) N := rch_sc_pos N hN _
  have hsD : 0 < sc (eH + (cStar - g) * eP) N := rch_sc_pos N hN _
  -- `B ≤ U²`
  have hBU2 : τ.B ≤ τ.U ^ 2 := by
    have hsq : (Uc N r g / 2) ^ 2 ≤ τ.U ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hXpos.le (by norm_num)) hU2 2
    have hUUs : Uc N r g * Uc N r g = sc (-(rf_vr r g) * eP + -(rf_vr r g) * eP) N := by
      rw [hX]; exact rch_sc_mul N hN _ _
    have hUc2 : (Uc N r g / 2) ^ 2 = sc (-(rf_vr r g) * eP + -(rf_vr r g) * eP) N / 4 := by
      rw [← hUUs]; ring
    have hgap : rch_delta ≤ (-(rf_vr r g) * eP + -(rf_vr r g) * eP) - rf_Bexp r g := by linarith
    have hδ : sc rch_delta N ≤ sc ((-(rf_vr r g) * eP + -(rf_vr r g) * eP) - rf_Bexp r g) N :=
      rch_sc_mono N (by omega) hgap
    have hsplit : sc (-(rf_vr r g) * eP + -(rf_vr r g) * eP) N =
        sc (rf_Bexp r g) N * sc ((-(rf_vr r g) * eP + -(rf_vr r g) * eP) - rf_Bexp r g) N := by
      rw [rch_sc_mul N hN]; congr 1; ring
    have hkey : K' * sc (rf_Bexp r g) N ≤ (Uc N r g / 2) ^ 2 := by
      rw [hUc2, hsplit]
      have h1 : sc (rf_Bexp r g) N * (16 * K') ≤
          sc (rf_Bexp r g) N * sc ((-(rf_vr r g) * eP + -(rf_vr r g) * eP) - rf_Bexp r g) N :=
        mul_le_mul_of_nonneg_left (hNb.trans hδ) hsB.le
      nlinarith
    rw [hBexp]
    exact hkey.trans hsq
  -- `K' sc(W) ≤ min(1,U)`
  have hWle : K' * sc (rf_Wexp r g) N ≤ min 1 τ.U := by
    have hwx : sc (rf_Wexp r g) N * sc (rf_vr r g * eP) N * sc rch_delta N ≤ 1 := by
      rw [rch_sc_mul N hN, rch_sc_mul N hN]
      unfold sc
      exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
    have hwx0 : 0 ≤ sc (rf_Wexp r g) N * sc (rf_vr r g * eP) N :=
      (mul_pos (rch_sc_pos N hN _) (rch_sc_pos N hN _)).le
    have h16 : 16 * K' * (sc (rf_Wexp r g) N * sc (rf_vr r g * eP) N) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hNb hwx0
      nlinarith
    have e : Uc N r g * (16 * K' * (sc (rf_Wexp r g) N * sc (rf_vr r g * eP) N)) =
        16 * K' * sc (rf_Wexp r g) N := by
      linear_combination (16 * K' * sc (rf_Wexp r g) N) * hXinv
    have hKw : K' * sc (rf_Wexp r g) N ≤ Uc N r g / 16 := by
      have := mul_le_mul_of_nonneg_left h16 hXpos.le
      linarith
    apply le_min
    · linarith [hUcu]
    · linarith
  -- the mesh condition `B/U ≤ len`
  have hmesh : τ.B / τ.U ≤ τ.len := by
    rw [div_le_iff₀ hUpos]
    have hsBs : sc (rf_Bexp r g) N = thetaR N r g * sc (rf_Wexp r g) N := by
      show sc ((eH - Tr r g * eP) + (eW - rf_Jexp r g)) N =
        sc (eH - Tr r g * eP) N * sc (eW - rf_Jexp r g) N
      exact (rch_sc_mul N hN _ _).symm
    have hθ0 : 0 ≤ thetaR N r g := (rch_sc_pos N hN _).le
    calc τ.B = thetaR N r g * (K' * sc (rf_Wexp r g) N) := by rw [hBexp, hsBs]; ring
      _ ≤ thetaR N r g * min 1 τ.U := mul_le_mul_of_nonneg_left hWle hθ0
      _ = τ.len * τ.U := by
        rw [hlen, hU]
        exact (rf_U_len _ _ (by rw [← hU]; exact hUpos.le)).symm
  -- the mesh condition at `D'/8`
  have hD8 : τ.B / τ.U ≤ sc (eH + (cStar - g) * eP) N / 8 := by
    rw [div_le_iff₀ hUpos]
    have hsplitD : sc (eH + (cStar - g) * eP) N * Uc N r g =
        sc (rf_Bexp r g) N * sc ((eH + (cStar - g) * eP) + (-(rf_vr r g) * eP) - rf_Bexp r g) N := by
      rw [hX, rch_sc_mul N hN, rch_sc_mul N hN]
      congr 1
      ring
    have hgap : rch_delta ≤ (eH + (cStar - g) * eP) + (-(rf_vr r g) * eP) - rf_Bexp r g := by
      linarith
    have hgap' : 16 * K' ≤ sc ((eH + (cStar - g) * eP) + (-(rf_vr r g) * eP) - rf_Bexp r g) N :=
      hNb.trans (rch_sc_mono N (by omega) hgap)
    have h1 : sc (rf_Bexp r g) N * (16 * K') ≤
        sc (rf_Bexp r g) N * sc ((eH + (cStar - g) * eP) + (-(rf_vr r g) * eP) - rf_Bexp r g) N :=
      mul_le_mul_of_nonneg_left hgap' hsB.le
    have h3 : sc (eH + (cStar - g) * eP) N * (Uc N r g / 2) ≤ sc (eH + (cStar - g) * eP) N * τ.U :=
      mul_le_mul_of_nonneg_left hU2 hsD.le
    rw [hBexp]
    nlinarith
  -- the bounds of the polynomial class
  have hinv : (N : ℝ) ^ (-1 : ℝ) = (N : ℝ)⁻¹ := Real.rpow_neg_one _
  have hinvK : (N : ℝ)⁻¹ ≤ K' := by
    rw [one_div] at hNa
    exact inv_le_of_inv_le₀ hK' hNa
  have hinvhalf : (N : ℝ)⁻¹ ≤ 1 / 2 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 2) hN2
    norm_num at this ⊢
    linarith
  have hs2 : (N : ℝ) ^ (-(2 : ℝ)) = (N : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hN0]; norm_num
  have hmm : (N : ℝ) ^ (-(m : ℝ)) ≤ (N : ℝ) ^ (-(2 : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le hN1
    have : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
    linarith
  have hlowC : (N : ℝ) ^ (-1 : ℝ) ≤ sc (rf_Bexp r g) N := by
    have := rch_sc_mono N (by omega) hE4
    exact this
  have hlowU : (N : ℝ) ^ (-1 : ℝ) ≤ Uc N r g := by
    have h4 : sc (-(4 * eP)) N ≤ Uc N r g := hUcl
    have h5 : sc (-1) N ≤ sc (-(4 * eP)) N := by
      apply rch_sc_mono N (by omega)
      unfold eP eta; norm_num
    exact h5.trans h4
  have hBlo : (N : ℝ) ^ (-(m : ℝ)) ≤ τ.B := by
    rw [hBexp]
    have hsq : (N : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ (-1 : ℝ) ≤ K' * (N : ℝ) ^ (-1 : ℝ) := by
      rw [hinv] at *
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact hinvK
    have hpos1 : (0 : ℝ) < (N : ℝ) ^ (-1 : ℝ) := Real.rpow_pos_of_pos hN0 _
    calc (N : ℝ) ^ (-(m : ℝ)) ≤ (N : ℝ) ^ (-(2 : ℝ)) := hmm
      _ = (N : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ (-1 : ℝ) := hs2
      _ ≤ K' * (N : ℝ) ^ (-1 : ℝ) := hsq
      _ ≤ K' * sc (rf_Bexp r g) N := mul_le_mul_of_nonneg_left hlowC hK'.le
  have hBhi : τ.B ≤ (N : ℝ) ^ m := by
    have h10 : (N : ℝ) ^ 10 ≤ (N : ℝ) ^ m := pow_le_pow_right₀ hN1 hm10
    calc τ.B ≤ τ.U ^ 2 := hBU2
      _ ≤ ((N : ℝ) ^ 5) ^ 2 := pow_le_pow_left₀ hUpos.le hUle 2
      _ = (N : ℝ) ^ 10 := by ring
      _ ≤ (N : ℝ) ^ m := h10
  have hUlo : (N : ℝ) ^ (-(m : ℝ)) ≤ τ.U := by
    have hhalf : (N : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ (-1 : ℝ) ≤ (N : ℝ) ^ (-1 : ℝ) / 2 := by
      have hp : (0 : ℝ) < (N : ℝ) ^ (-1 : ℝ) := Real.rpow_pos_of_pos hN0 _
      have : (N : ℝ) ^ (-1 : ℝ) ≤ 1 / 2 := by rw [hinv]; exact hinvhalf
      nlinarith
    calc (N : ℝ) ^ (-(m : ℝ)) ≤ (N : ℝ) ^ (-(2 : ℝ)) := hmm
      _ = (N : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ (-1 : ℝ) := hs2
      _ ≤ (N : ℝ) ^ (-1 : ℝ) / 2 := hhalf
      _ ≤ Uc N r g / 2 := by linarith
      _ ≤ τ.U := hU2
  have hUhi : τ.U ≤ (N : ℝ) ^ m := hUle.trans (pow_le_pow_right₀ hN1 (by omega))
  obtain ⟨z, hzN, hzp⟩ := hz
  refine ⟨⟨⟨z, hzN.trans (pow_le_pow_right₀ hN1 hmlm), Or.inr ⟨hzp, hBU2⟩⟩, ⟨hs, he⟩, hmesh, ?_⟩,
    hD8⟩
  intro x hx
  rcases hx with h | h
  · rw [h]; exact ⟨hBlo, hBhi⟩
  · rw [h]; exact ⟨hUlo, hUhi⟩

end ChaosF.Proofs
