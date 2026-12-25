module

public import ChaosF.Section3.Proofs.RfFam
public import ChaosF.Section3.Proofs.MkGivenFinal

/-! # Part F, Section 3: `weighted_tubes` from `capacity` and the refined estimate (FILE CpTubes, prefix `rf_`)

`rf_slabStmt` (one slab from `capacity`), `rf_boxStmt` (boxes and tubes of the central slabs) and `rf_qStmt` (the estimate of
`∫ΣQ'`) are hypotheses; `r = 1` and the extreme slabs of `r = 2` are chains of slabs. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 S3.Entries MeasureTheory Set Classical Filter Topology

/-- The exponents `T_r` on `[c_*, E_*]`. -/
lemma rf_T_range {g : ℝ} (h1 : cStar ≤ g) (h2 : g ≤ EStar) :
    (30 / 10000 ≤ ChaosF.S3.T1 g ∧ ChaosF.S3.T1 g ≤ 3425 / 10000) ∧ (25397 / 10000 ≤ ChaosF.S3.T2 g ∧ ChaosF.S3.T2 g ≤ 29216 / 10000) := by
  have hd : (0:ℝ) < EStar - cStar := by unfold EStar cStar; norm_num
  have l0 : 0 ≤ (g - cStar) / (EStar - cStar) := div_nonneg (by linarith) hd.le
  have l1 : (g - cStar) / (EStar - cStar) ≤ 1 := (div_le_one hd).2 (by linarith)
  unfold ChaosF.S3.T1 ChaosF.S3.T2 affineLevel
  refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

/-- The numerical facts on the scales of the slabs. -/
lemma rf_scales {N : ℕ} (hN : 2 ≤ N) {g β : ℝ} (h1 : cStar ≤ g) (h2 : g ≤ EStar) (hβ : 7 / 10 ≤ β) (r : Bool) :
    1 ≤ Jr N r g ∧ Jr N r g ≤ sc (Tr r g * eP) N ∧ 0 < thetaR N r g ∧ thetaR N r g ≤ sc eH N ∧
    (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ thetaR N r g ∧ Jr N r g ≤ (N : ℝ) ^ (1 / 10 : ℝ) ∧ 1 ≤ sc (Tr r g * eP) N ∧
    rf_Jc N g * (coreRadius β N / sc eW N) ≤ thetaR N false g ∧ sc eH N = thetaR N r g * sc (Tr r g * eP) N := by
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hx : (0 : ℝ) < N := by linarith
  obtain ⟨⟨t1, t1'⟩, ⟨t2, t2'⟩⟩ := rf_T_range h1 h2
  have hP : (0:ℝ) < eP := by unfold eP eta; norm_num
  have hTr0 : 0 ≤ Tr r g * eP := by
    refine mul_nonneg ?_ hP.le
    unfold Tr; cases r <;> simp <;> linarith
  have hTr1 : Tr r g * eP ≤ 29216 / 10000 * eP := by
    refine mul_le_mul_of_nonneg_right ?_ hP.le
    unfold Tr; cases r <;> simp <;> linarith
  have hsc : ∀ e : ℝ, sc e N = (N : ℝ) ^ e := fun _ => rfl
  have hJ2e : 0 ≤ (ChaosF.S3.T2 g / 3 - 1 / 1000) * eP := mul_nonneg (by linarith) hP.le
  have hJ2e' : (ChaosF.S3.T2 g / 3 - 1 / 1000) * eP ≤ (29216 / 30000 - 1 / 1000) * eP :=
    mul_le_mul_of_nonneg_right (by linarith) hP.le
  have hJ1 : 1 ≤ Jr N r g := by
    unfold Jr; cases r
    · exact Real.one_le_rpow hx1 hJ2e
    · exact le_rfl
  have hJle : Jr N r g ≤ sc (Tr r g * eP) N := by
    unfold Jr Tr; cases r
    · refine Real.rpow_le_rpow_of_exponent_le hx1 (mul_le_mul_of_nonneg_right ?_ hP.le)
      simp; linarith
    · refine Real.one_le_rpow hx1 (mul_nonneg ?_ hP.le)
      simp; linarith
  have hθ : thetaR N r g = (N : ℝ) ^ (eH - Tr r g * eP) := rfl
  refine ⟨hJ1, hJle, by rw [hθ]; exact Real.rpow_pos_of_pos hx _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hθ, hsc]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  · rw [hθ]; refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
    have : -(1 / 2 : ℝ) ≤ eH - 29216 / 10000 * eP := by unfold eH eP eta; norm_num
    linarith
  · unfold Jr; cases r
    · refine Real.rpow_le_rpow_of_exponent_le hx1 (hJ2e'.trans ?_)
      unfold eP eta; norm_num
    · exact Real.one_le_rpow hx1 (by norm_num)
  · exact Real.one_le_rpow hx1 hTr0
  · have e : thetaR N false g = (N : ℝ) ^ (eH - ChaosF.S3.T2 g * eP) := rfl
    rw [e]
    unfold rf_Jc J2 coreRadius
    rw [hsc, hsc, ← Real.rpow_sub hx, ← Real.rpow_add hx, ← Real.rpow_add hx]
    refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
    have hT : ChaosF.S3.T2 g * eP ≤ 29216 / 10000 * eP := mul_le_mul_of_nonneg_right t2' hP.le
    have key : 1 / 100000 + (29216 / 30000 - 1 / 1000) * eP + (-(7 / 10)) - eW ≤ eH - 29216 / 10000 * eP := by
      unfold eP eW eH eta; norm_num
    linarith
  · rw [hθ, hsc, hsc, ← Real.rpow_add hx]; congr 1; ring

theorem weighted_tubes_of (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ)
    (hcap : rf_CapStmt ζ T pad Cf cf m₀ m₁ 10) (hrow : rf_rowStmt) (hS : Work.SignedUnif) (hF : Work.FixedUnif)
    (hslab : rf_slabStmt) (hbox : rf_boxStmt) (hvel : rf_velStmt)
    (hq : rf_rowStmt → rf_velStmt → Work.SignedUnif → Work.FixedUnif → rf_qStmt) :
    rf_TubesStmt ζ T pad Cf cf m₀ m₁ := by
  obtain ⟨m₁', hs⟩ := hslab ζ hζ T pad Cf cf m₀ m₁ hcap
  obtain ⟨m₂, hb⟩ := hbox ζ hζ T pad Cf cf m₀ m₁
  obtain ⟨p, hq'⟩ := hq hrow hvel hS hF ζ hζ T pad Cf cf m₀ m₁
  set m := max (max m₁' m₂) p with hm
  refine ⟨m, fun K CR hK hCR => ?_⟩
  obtain ⟨C₁, K₁, hC₁, hK₁, N₁, h₁⟩ := hs K CR hK hCR
  obtain ⟨C₂, K₂, hC₂, hK₂, N₂, h₂⟩ := hb K CR hK hCR
  obtain ⟨C₃, hC₃, N₃, h₃⟩ := hq' K CR hK hCR
  obtain ⟨N₄, h₄⟩ := mk_pad' pad
  obtain ⟨N₅, h₅⟩ := mk_absorb 4 1 one_pos
  refine ⟨28 * C₁ + C₂ * C₃, max K₁ K₂, by positivity, lt_max_of_lt_left hK₁,
    max (max (max N₁ N₂) (max N₃ N₄)) (max N₅ 3), ?_⟩
  intro f N hN hN2 D hDζ hR H hH n t hP r g hg hcg l U hU5
  have hN₁ : N₁ ≤ N := by omega
  have hN₂ : N₂ ≤ N := by omega
  have hN₃ : N₃ ≤ N := by omega
  have hN3 : 3 ≤ N := by omega
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hx : (0 : ℝ) < N := by linarith
  have h4N : (4:ℝ) ≤ N := by simpa using h₅ N (by omega)
  have hD := hR.physical
  have hpad : D.tf < pad := lt_of_le_of_lt hD.range.2 (h₄ N (by omega) hN2 hR.data.pad_pos)
  have ht0 : 0 ≤ t := hP.1.2.1
  have htf : t ≤ D.tf := hP.1.2.2.1
  have htH : t ≤ 2 * sc eH N := htf.trans hD.range.2
  have hgE : g ≤ EStar := hg.1.2
  have hUc : 0 < Uc N r g := Real.rpow_pos_of_pos hx _
  have hU0 : 0 < U := mul_pos (pow_pos two_pos l) (half_pos hUc)
  have hk0 : 0 ≤ D.k := le_trans (Real.rpow_nonneg hx.le _) hR.k_low
  have hε : 0 < D.ε := block_eps_pos D hN2
  have hs2 : 0 ≤ charge N / D.ε := div_nonneg (by unfold charge; positivity) hε.le
  have hL1 : 1 ≤ logScale N := by
    change 1 ≤ Real.log (2 * (N:ℝ))
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h3 : (3:ℝ) ≤ N := by exact_mod_cast hN3
    linarith [Real.exp_one_lt_d9]
  have hLm : ∀ a : ℕ, a ≤ m → logScale N ^ a ≤ logScale N ^ m := fun a ha => pow_le_pow_right₀ hL1 ha
  have hL0 : 0 ≤ logScale N := le_trans zero_le_one hL1
  obtain ⟨hJ1, hJT, hθ0, hθH, hθlo, hJup, hT1, hJθ, hHθ⟩ := rf_scales hN2 hcg hgE hD.beta.1 r
  set P := sc (Tr r g * eP) N with hPdef
  set θ := thetaR N r g with hθdef
  set J := Jr N r g with hJdef
  set M := max 1 U with hMdef
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 < M := lt_of_lt_of_le one_pos hM1
  have hM5 : M ≤ (N:ℝ) ^ 5 := max_le (one_le_pow₀ hx1) hU5
  set a := θ / M with hadef
  have ha0 : 0 < a := div_pos hθ0 hM0
  set X := θ * sc eW N / J with hXdef
  have hX0 : 0 ≤ X := div_nonneg (mul_nonneg hθ0.le (Real.rpow_nonneg hx.le _)) (le_trans zero_le_one hJ1)
  set Z := D.k * (charge N / D.ε) / U with hZdef
  have hZ0 : 0 ≤ Z := div_nonneg (mul_nonneg hk0 hs2) hU0.le
  set b := C₁ * logScale N ^ m * Z with hbdef
  have hb0 : 0 ≤ b := mul_nonneg (mul_nonneg hC₁.le (pow_nonneg hL0 _)) hZ0
  have hMmin : max 1 U * min 1 U = U := by rw [max_mul_min, one_mul]
  have hfinal : (28 * C₁ + C₂ * C₃) * logScale N ^ m * (D.k * (charge N / D.ε) * P / min 1 U) =
      (28 * C₁ + C₂ * C₃) * logScale N ^ m * (Z * P * M) := by
    congr 1
    have hmin : 0 < min 1 U := lt_min one_pos hU0
    rw [hZdef]
    field_simp
    rw [mul_assoc (D.k * charge N), mul_comm (min 1 U), hMmin]
  have hPM : 0 ≤ P * M := mul_nonneg (le_trans zero_le_one hT1) hM0.le
  have hNm : ∀ a' : ℕ, a' ≤ m → (N:ℝ) ^ a' ≤ (N:ℝ) ^ m := fun a' ha' => pow_le_pow_right₀ hx1 ha'
  -- the slab length of the chains
  set c : ℕ := ⌈J⌉₊ with hcdef
  have hcJ : J ≤ (c:ℝ) := Nat.le_ceil J
  have hc0 : (0:ℝ) < c := lt_of_lt_of_le one_pos (hJ1.trans hcJ)
  have hc2 : (c:ℝ) ≤ 2 * J := by
    have := Nat.ceil_lt_add_one (le_trans zero_le_one hJ1); rw [← hcdef] at this; linarith
  set h := a / c with hhdef
  have hh0 : 0 < h := div_pos ha0 hc0
  have hhJ : h * J ≤ a := by
    rw [hhdef, div_mul_eq_mul_div, div_le_iff₀ hc0]
    exact mul_le_mul_of_nonneg_left hcJ ha0.le
  have hhlo : (N:ℝ) ^ (-(10:ℝ)) ≤ h := by
    rw [hhdef, le_div_iff₀ hc0, hadef, le_div_iff₀ hM0]
    have h2N : (2:ℝ) ≤ N := by linarith
    have hc3 : (c:ℝ) ≤ (N:ℝ) ^ (2:ℝ) := by
      refine hc2.trans ?_
      have h2 : J ≤ (N:ℝ) := hJup.trans (by
        calc (N:ℝ) ^ (1/10:ℝ) ≤ (N:ℝ) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
          _ = N := Real.rpow_one _)
      rw [Real.rpow_two, sq]
      exact mul_le_mul h2N h2 (le_trans zero_le_one hJ1) hx.le
    have hM5' : M ≤ (N:ℝ) ^ (5:ℝ) := by
      have : (N:ℝ) ^ (5:ℝ) = (N:ℝ) ^ (5:ℕ) := by rw [← Real.rpow_natCast]; norm_num
      rw [this]; exact hM5
    calc (N:ℝ) ^ (-(10:ℝ)) * c * M ≤ (N:ℝ) ^ (-(10:ℝ)) * (N:ℝ) ^ (2:ℝ) * (N:ℝ) ^ (5:ℝ) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hc3 (Real.rpow_nonneg hx.le _)) hM5' hM0.le
            (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hx.le _))
      _ = (N:ℝ) ^ (-(3:ℝ)) := by rw [← Real.rpow_add hx, ← Real.rpow_add hx]; norm_num
      _ ≤ (N:ℝ) ^ (-(1/2:ℝ)) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ ≤ θ := hθlo
  have hslabs : ∀ σ ∈ Icc 0 t, rf_Fam D H K₁ U a (K₁ * X) ((N:ℝ) ^ m₁') b σ (min t (σ + h)) := by
    intro σ hσ
    have H1 := h₁ f N hN₁ hN2 D hDζ hR H hH n t hP r g hg hcg l hU5 σ hσ h hhlo hhJ
    refine rf_Fam_mono H1 le_rfl hX0 hU0.le le_rfl ?_ le_rfl le_rfl
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hLm m₁' (by omega)) hC₁.le) hZ0
  have chain := fun (x : ℝ) (hx' : x ∈ Icc 0 t) (nn : ℕ) =>
    rf_Fam_chain (x := x) hD hN2 hpad htf hh0.le hb0 hx' hslabs nn
  -- it suffices to find one family on [0,t]
  suffices G : rf_Fam D H (max K₁ K₂) U a (max K₁ K₂ * X) ((N:ℝ) ^ m)
      ((28 * C₁ + C₂ * C₃) * logScale N ^ m * (Z * P * M)) 0 t by
    rw [hfinal]
    exact G
  have hK₁' : K₁ ≤ max K₁ K₂ := le_max_left _ _
  have hchainb : ∀ nn : ℕ, (nn:ℝ) ≤ 14 * (P * M) →
      (nn:ℝ) * b ≤ 14 * C₁ * logScale N ^ m * (Z * P * M) := by
    intro nn hnn
    refine (mul_le_mul_of_nonneg_right hnn hb0).trans (le_of_eq ?_)
    rw [hbdef]; ring
  have hE0 : 0 ≤ logScale N ^ m * (Z * P * M) :=
    mul_nonneg (pow_nonneg hL0 _) (mul_nonneg (mul_nonneg hZ0 (le_trans zero_le_one hT1)) hM0.le)
  have h14 : 14 * C₁ * logScale N ^ m * (Z * P * M) ≤
      (28 * C₁ + C₂ * C₃) * logScale N ^ m * (Z * P * M) := by
    have h23 := mul_nonneg (mul_nonneg hC₂.le hC₃.le) hE0
    nlinarith [mul_nonneg hC₁.le hE0]
  cases r with
  | true =>
    have hJe : J = 1 := by rw [hJdef]; rfl
    have hc1 : c = 1 := by rw [hcdef, hJe]; exact Nat.ceil_one
    have hha : h = a := by rw [hhdef, hc1, Nat.cast_one, div_one]
    set nn : ℕ := ⌈t / a⌉₊ with hnn
    have hcov : t ≤ 0 + nn * h := by
      rw [zero_add, hha]
      have := Nat.le_ceil (t / a)
      rw [← hnn, div_le_iff₀ ha0] at this
      exact this
    have hnn' : (nn:ℝ) ≤ 14 * (P * M) := by
      have h0 := Nat.ceil_lt_add_one (div_nonneg ht0 ha0.le)
      rw [← hnn] at h0
      have h2 : t / a ≤ 2 * (P * M) := by
        rw [div_le_iff₀ ha0]
        refine htH.trans (le_of_eq ?_)
        rw [hHθ, hadef]; field_simp
      have h3 : 1 ≤ P * M := one_le_mul_of_one_le_of_one_le hT1 hM1
      linarith
    have G := chain 0 ⟨le_rfl, ht0⟩ nn
    rw [min_eq_left hcov] at G
    exact rf_Fam_mono G hK₁' hX0 hU0.le (hNm m₁' (by omega)) ((hchainb nn hnn').trans h14) le_rfl le_rfl
  | false =>
    set τ0 := (rf_par D g).τ0 with hτ0
    have hτ0e : τ0 = coreRadius D.β N / sc eW N := rfl
    have hτ00 : 0 < τ0 := div_pos hε (Real.rpow_pos_of_pos hx _)
    set Jc := rf_Jc N g with hJc
    have hJc0 : 0 < Jc := mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hx _)
    have hJτ : Jc * τ0 ≤ θ := by rw [hτ0e]; exact hJθ
    set nn : ℕ := ⌈6 * Jc * τ0 / h⌉₊ with hnn
    have hcov : 6 * Jc * τ0 ≤ nn * h := by
      have := Nat.le_ceil (6 * Jc * τ0 / h)
      rwa [← hnn, div_le_iff₀ hh0] at this
    have hJτ0 : 0 ≤ Jc * τ0 := (mul_pos hJc0 hτ00).le
    have hnn' : (nn:ℝ) ≤ 14 * (P * M) := by
      have h0 := Nat.ceil_lt_add_one (show 0 ≤ 6 * Jc * τ0 / h from
        div_nonneg (by rw [mul_assoc]; linarith) hh0.le)
      rw [← hnn] at h0
      have h2 : 6 * Jc * τ0 / h ≤ 12 * (J * M) := by
        rw [div_le_iff₀ hh0]
        have e : h * (c:ℝ) * M = θ := by
          rw [hhdef, hadef]; field_simp
        have h3 : θ * 1 ≤ h * (2 * J) * M := by
          rw [mul_one, ← e]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc2 hh0.le) hM0.le
        have e6 : 12 * (J * M) * h = 6 * (h * (2 * J) * M) := by ring
        have e7 : 6 * Jc * τ0 = 6 * (Jc * τ0) := by ring
        rw [e6, e7]
        rw [mul_one] at h3
        exact mul_le_mul_of_nonneg_left (hJτ.trans h3) (by norm_num)
      have h3 : J * M ≤ P * M := mul_le_mul_of_nonneg_right hJT hM0.le
      have h4 : 1 ≤ P * M := one_le_mul_of_one_le_of_one_le hT1 hM1
      linarith
    by_cases hc3 : 3 * Jc * τ0 ≤ t - 3 * Jc * τ0
    · have hc3' : 3 * rf_Jc N g * (rf_par D g).τ0 ≤ t - 3 * rf_Jc N g * (rf_par D g).τ0 := by
        rw [← hτ0, ← hJc]; exact hc3
      have hU5' : 2 ^ l * (Uc N false g / 2) ≤ (N : ℝ) ^ 5 := hU5
      have hbx := h₂ f N hN₂ hN2 D hDζ hR H hH n t hP g hg hcg l
      dsimp only at hbx
      obtain ⟨B, Vb, hBU, hBw, hBs, hBa, hBα, hBβ, hOK, hfam⟩ := hbx hU5' hc3'
      have hQ := h₃ f N hN₃ hN2 D hDζ hR H hH n t hP g hg hcg l hU5 B Vb hBU hBw hBs hBa hOK
      have h3J : 0 ≤ 3 * Jc * τ0 := by rw [mul_assoc]; linarith
      have hα : 3 * Jc * τ0 ≤ t := by linarith
      have G1 := chain 0 ⟨le_rfl, ht0⟩ nn
      have G1' : rf_Fam D H (max K₁ K₂) U a (max K₁ K₂ * X) ((N:ℝ) ^ m)
          (14 * C₁ * logScale N ^ m * (Z * P * M)) 0 (3 * Jc * τ0) := by
        refine rf_Fam_mono G1 hK₁' hX0 hU0.le (hNm m₁' (by omega)) (hchainb nn hnn') le_rfl ?_
        refine le_min hα ?_
        rw [mul_assoc] at hcov h3J ⊢
        linarith
      have G3 := chain (t - 3 * Jc * τ0) ⟨by linarith, by linarith⟩ nn
      have e3 : min t (t - 3 * Jc * τ0 + nn * h) = t := by
        refine min_eq_left ?_
        rw [mul_assoc] at hcov ⊢
        linarith
      rw [e3] at G3
      have G3' := rf_Fam_mono (K₂ := max K₁ K₂) (M' := (N:ℝ) ^ m)
        (bound' := 14 * C₁ * logScale N ^ m * (Z * P * M)) G3 hK₁' hX0 hU0.le (hNm m₁' (by omega))
        (hchainb nn hnn') le_rfl le_rfl
      have G2 : rf_Fam D H (max K₁ K₂) U a (max K₁ K₂ * X) ((N:ℝ) ^ m)
          (C₂ * C₃ * logScale N ^ m * (Z * P * M)) (3 * Jc * τ0) (t - 3 * Jc * τ0) := by
        rw [hBα, hBβ, hBa] at hfam
        refine rf_Fam_mono hfam (le_max_right _ _) hX0 hU0.le (hNm m₂ (by omega)) ?_ le_rfl le_rfl
        refine (mul_le_mul_of_nonneg_left hQ hC₂.le).trans ?_
        have e : C₂ * (C₃ * logScale N ^ p * (D.k * (charge N / D.ε) / U) * sc (Tr false g * eP) N * max 1 U) =
            C₂ * C₃ * logScale N ^ p * (Z * P * M) := by
          rw [← hZdef, ← hPdef, ← hMdef]; ring
        rw [e]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hLm p (by omega)) (mul_nonneg hC₂.le hC₃.le))
          (mul_nonneg (mul_nonneg hZ0 (le_trans zero_le_one hT1)) hM0.le)
      have G12 := rf_Fam_append hD hN2 hpad G1' G2 le_rfl h3J hc3 (by linarith)
      have G123 := rf_Fam_append hD hN2 hpad G12 G3' le_rfl (h3J.trans hc3) (by linarith) htf
      have e : (28 * C₁ + C₂ * C₃) * logScale N ^ m * (Z * P * M) =
          14 * C₁ * logScale N ^ m * (Z * P * M) + C₂ * C₃ * logScale N ^ m * (Z * P * M) +
            14 * C₁ * logScale N ^ m * (Z * P * M) := by ring
      rw [e]
      exact G123
    · have G := chain 0 ⟨le_rfl, ht0⟩ nn
      have e : min t (0 + nn * h) = t := by
        refine min_eq_left ?_
        rw [zero_add]
        refine le_trans ?_ hcov
        rw [mul_assoc] at hc3 ⊢
        linarith [not_le.1 hc3]
      rw [e] at G
      exact rf_Fam_mono G hK₁' hX0 hU0.le (hNm m₁' (by omega)) ((hchainb nn hnn').trans h14) le_rfl le_rfl

end ChaosF.Proofs
