module

public import ChaosF.Section3.Proofs.MxDefs
public import ChaosF.Section3.Proofs.MkDataB
public import ChaosF.Section3.Proofs.MkFree
public import ChaosF.Section3.Proofs.RegBasic
public import ChaosF.Section3.Proofs.RegBasicRef
public import ChaosF.Section3.Proofs.RegBasicSum
public import ChaosF.Section3.Proofs.VisitCounts

/-! # Part F, Section 3: the assembly of `mixed_impulse` (FILE MxFinal, prefix `mxf_`)

`mixed_impulse_of`: the statement of `S3.mixed_impulse` from the four analytic statements of `MxDefs` (permanent test, additional test, annular term,
integrability).  Here: the construction of the application (`mx_Hyp`) from a prefix, the comparison `F_ij ≤ C (q_* + q_e)` before the stop, and the
absorption. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

/-- The entry time is not negative. -/
lemma mxf_entry_nonneg {N : ℕ} (D : Block N) (H : Entries N) (hH : H.IsHistory D) (htf : 0 ≤ D.tf) (j : Fin N) :
    0 ≤ H.entry D j := by
  unfold Entries.entry
  split
  · exact le_rfl
  · refine le_csInf ⟨D.tf + 1, Or.inl rfl⟩ (fun b hb => ?_)
    rcases hb with hb | ⟨i, hi, -, rfl⟩
    · rw [mem_singleton_iff] at hb; linarith
    · exact (hH.range i hi).1

/-- Monotonicity of the work data in the constant. -/
lemma mxf_data_mono {N : ℕ} {ζ : ℝ → ℝ} {P : Work.Pars} {Δ C C' : ℝ} {Dd : ℕ} {A : Finset (Fin N)} {entry : Fin N → ℝ}
    {γ : ℝ → Config N} {tf : ℝ} (h : Work.Data ζ P Δ C Dd A entry γ tf) (hC : 0 ≤ C) (hCC : C ≤ C') (hN : 1 ≤ logScale N) :
    Work.Data ζ P Δ C' Dd A entry γ tf := by
  have hk : 0 ≤ P.k * P.U := mul_nonneg (zero_le_one.trans h.pos.2.2.1) h.pos.1.le
  have hm : C * P.k * P.U ≤ C' * P.k * P.U := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right hCC hk
  refine { h with exterior := h.exterior.trans hm, exteriorB := h.exteriorB.trans hm, outside := fun i hi t₁ ht₁ t₂ ht₂ => ?_ }
  refine (h.outside i hi t₁ ht₁ t₂ ht₂).trans (mul_le_mul_of_nonneg_right hCC ?_)
  have h1 : 0 ≤ logScale N ^ 4 * (t₂ - t₁) := mul_nonneg (pow_nonneg (zero_le_one.trans hN) 4) (sub_nonneg.2 ht₂.1)
  have h2 : 0 ≤ P.κ * (P.ε / P.U) := mul_nonneg h.pos.2.2.2 (div_nonneg h.pos.2.1.le h.pos.1.le)
  linarith

/-- The weight is bounded below at speeds up to `1/vs`. -/
lemma mxf_Gam_ge (vs W : ℝ) (M : ℕ) (v : Pos) (hW : 0 ≤ W) (hvs : 0 ≤ vs) (h1 : vs * W ≤ 1) (h2 : vs * ‖v‖ ≤ 1) :
    ((3 : ℝ) ^ M)⁻¹ ≤ mx_Gam vs W M v := by
  unfold mx_Gam
  have a : (vs * W) ^ 2 ≤ 1 := pow_le_one₀ (mul_nonneg hvs hW) h1
  have b : (vs * ‖v‖) ^ 2 ≤ 1 := pow_le_one₀ (mul_nonneg hvs (norm_nonneg _)) h2
  have hb : 1 + vs ^ 2 * (W ^ 2 + ‖v‖ ^ 2) ≤ 3 := by nlinarith
  have h0 : 0 < 1 + vs ^ 2 * (W ^ 2 + ‖v‖ ^ 2) := by positivity
  exact inv_anti₀ (pow_pos h0 M) (pow_le_pow_left₀ h0.le hb M)

/-- The weight function of the test is at least `min hh (A0 + bb)`. -/
lemma mxf_pw_ge (hh A0 bb W : ℝ) (v : Pos) (hh0 : 0 < hh) (hA : 0 ≤ A0) (hb : 0 < bb) (hW : 0 < W) (hW1 : W ≤ 1) :
    min hh (A0 + bb) ≤ mx_pw hh A0 bb W v := by
  rw [mx_pw_form hh A0 bb W hA hb hW hh0 v]
  set Y := (1 + ‖v‖ ^ 2) / (W ^ 2 + ‖v‖ ^ 2) with hY
  have hden : 0 < W ^ 2 + ‖v‖ ^ 2 := by positivity
  have hY1 : 1 ≤ Y := by
    rw [hY, le_div_iff₀ hden]; nlinarith [pow_le_one₀ (n := 2) hW.le hW1]
  have hYp : 1 ≤ Y ^ ((3 : ℝ) / 4) := Real.one_le_rpow hY1 (by norm_num)
  set X := A0 + bb * Y ^ ((3 : ℝ) / 4) with hX
  have hXb : A0 + bb ≤ X := by
    rw [hX]; exact add_le_add le_rfl (le_mul_of_one_le_right hb.le hYp)
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hXb
  set m := min hh (A0 + bb) with hm
  have hm0 : 0 < m := lt_min hh0 (by positivity)
  have h1 : hh⁻¹ ≤ m⁻¹ := inv_anti₀ hm0 (min_le_left _ _)
  have h2 : X⁻¹ ≤ m⁻¹ := inv_anti₀ hm0 ((min_le_right _ _).trans hXb)
  have hS : √(hh⁻¹ ^ 2 + X⁻¹ ^ 2) ≤ 2 * m⁻¹ := by
    rw [Real.sqrt_le_left (by positivity)]
    have p1 := pow_le_pow_left₀ (inv_nonneg.2 hh0.le) h1 2
    have p2 := pow_le_pow_left₀ (inv_nonneg.2 hX0.le) h2 2
    nlinarith [sq_nonneg (m⁻¹)]
  have hS0 : 0 < √(hh⁻¹ ^ 2 + X⁻¹ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h3 : (2 * m⁻¹)⁻¹ ≤ (√(hh⁻¹ ^ 2 + X⁻¹ ^ 2))⁻¹ := inv_anti₀ hS0 hS
  rw [mul_inv, inv_inv] at h3
  linarith

/-- The velocity factor of the sum of the two tests is bounded below at speeds at least `Wr/2`. -/
lemma mxf_vel (W Wr : ℝ) (v : Pos) (G : ℝ) (hW : 0 < W) (hWr : 0 < Wr) (hWrW : Wr ≤ W) (hG : 0 ≤ G) (hv : Wr / 2 ≤ ‖v‖) :
    G / 10 ≤ ‖v‖ ^ 2 * (G * mx_c W v + mx_h (‖v‖ ^ 2 / W ^ 2) * G * (mx_c Wr v - mx_c W v)) := by
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg _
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
        rw [div_le_one (by positivity)]; exact pow_le_pow_left₀ hv0 h 2
      linarith
    rw [h1]
    have e : G * mx_c W v + 1 * G * (mx_c Wr v - mx_c W v) = G * mx_c Wr v := by ring
    rw [e]
    have h2 : 1 / 10 ≤ ‖v‖ ^ 2 * mx_c Wr v := by
      unfold mx_c
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      nlinarith [pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ Wr / 2) hv 2]
    nlinarith [mul_le_mul_of_nonneg_left h2 hG]
  · have h2 : 1 / 10 ≤ ‖v‖ ^ 2 * mx_c W v := by
      unfold mx_c
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      nlinarith [pow_le_pow_left₀ hW.le h.le 2]
    have h3 : 0 ≤ mx_h (‖v‖ ^ 2 / W ^ 2) * G * (mx_c Wr v - mx_c W v) :=
      mul_nonneg (mul_nonneg h0 hG) (sub_nonneg.2 hcc)
    nlinarith [mul_le_mul_of_nonneg_left h2 hG, mul_nonneg (sq_nonneg ‖v‖) h3]

/-- The absorption of the two small multiples. -/
lemma mxf_absorb2 {Qs Qe Ann Z Cs Ce Ca e₁ e₂ : ℝ} (hQs : 0 ≤ Qs) (hQe : 0 ≤ Qe) (hZ : 0 ≤ Z) (hCs : 0 ≤ Cs) (hCa : 0 ≤ Ca)
    (hCe : 0 ≤ Ce) (h₁ : e₁ ≤ 1 / 4) (h₂ : e₂ ≤ 1 / 4) (h1 : Qs ≤ Cs * (Z + Ann) + e₁ * Qs) (h2 : Qe ≤ Ce * Z + e₂ * (Qs + Qe))
    (h3 : Ann ≤ Ca * Z) : Qs + Qe ≤ (3 * Cs * (1 + Ca) + 2 * Ce) * Z := by
  have a1 : e₁ * Qs ≤ 1 / 4 * Qs := mul_le_mul_of_nonneg_right h₁ hQs
  have a2 : e₂ * (Qs + Qe) ≤ 1 / 4 * (Qs + Qe) := mul_le_mul_of_nonneg_right h₂ (add_nonneg hQs hQe)
  have a3 : Cs * (Z + Ann) ≤ Cs * ((1 + Ca) * Z) := mul_le_mul_of_nonneg_left (by linarith) hCs
  have a4 : 0 ≤ Cs * (1 + Ca) * Z := mul_nonneg (mul_nonneg hCs (by linarith)) hZ
  have a5 : Cs * ((1 + Ca) * Z) = Cs * (1 + Ca) * Z := by ring
  have b1 : Qs ≤ 4 / 3 * (Cs * (1 + Ca) * Z) := by linarith
  have a6 : 0 ≤ Ce * Z := mul_nonneg hCe hZ
  nlinarith

lemma mxf_sc_le {a b : ℝ} {N : ℕ} (hN : 1 ≤ N) (h : a ≤ b) : sc a N ≤ sc b N :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) h

/-- The numerical facts used by the assembly. -/
lemma mxf_num : ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N → ∀ κ : Cls,
    sc (ebCls κ) N ≤ mx_hh N κ ∧ sc (ebCls κ) N ≤ mx_A0 N κ + mx_bcl N κ ∧ sc (ebCls κ) N ≤ 10 * sc ehe N ∧
      guard N κ ≤ sc eWr N / 2 := by
  obtain ⟨N1, h1⟩ := mx_absorb 8 (eD EStar) eWr (by norm_num [eD, ed0, eP, eta, EStar, eWr])
  obtain ⟨N2, h2⟩ := mx_absorb 8 (eD aStar) eWr (by norm_num [eD, ed0, eP, eta, aStar, eWr])
  obtain ⟨N3, h3⟩ := mx_absorb 2 eds eWr (by norm_num [eds, eta, eWr])
  refine ⟨max (max (max N1 N2) N3) 1, fun N hN κ => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN1
  have he : sc ehe N ≤ 10 * sc ehe N := by linarith [mx_sc_nonneg ehe N]
  cases κ
  · refine ⟨mxf_sc_le hN1 (by norm_num [ebCls, eb, eh0, eP, cStar, eta]), ?_,
      (mxf_sc_le hN1 (by norm_num [ebCls, eb, ehe, eh0, eP, aStar, eta])).trans he, ?_⟩
    · show sc eb N ≤ 0 + sc (eb + cStar * eP) N
      rw [zero_add]; exact mxf_sc_le hN1 (by norm_num [eb, eP, cStar, eta])
    · show 4 * sc (eD EStar) N ≤ sc eWr N / 2
      linarith [h1 N (by omega)]
  · refine ⟨mxf_sc_le hN1 (by norm_num [ebCls, eB, eb, eh0, eP, aStar, eta]), ?_,
      (mxf_sc_le hN1 (by norm_num [ebCls, eB, eb, ehe, eh0, eP, aStar, eta])).trans he, ?_⟩
    · show sc (eB aStar) N ≤ sc (eB aStar) N + sc (eb + aStar / 2 * eP) N
      linarith [mx_sc_nonneg (eb + aStar / 2 * eP) N]
    · show 4 * sc (eD aStar) N ≤ sc eWr N / 2
      linarith [h2 N (by omega)]
  · refine ⟨mxf_sc_le hN1 (by norm_num [ebCls, ebs, eh0, eP, aStar, eta]), ?_,
      (mxf_sc_le hN1 (by norm_num [ebCls, ebs, ehe, eh0, eP, aStar, eta])).trans he, ?_⟩
    · show sc ebs N ≤ 0 + sc ebs N
      rw [zero_add]
    · show sc eds N ≤ sc eWr N / 2
      linarith [h3 N (by omega)]

/-- The position error of the primary sources against the width of the test (`ay:pos`), from the hypothesis `|X - X̄| ≤ N^{-c₁} B_g`. -/
lemma mxf_pos (c₁ : ℝ) (hc₁ : 0 < c₁) : ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N → ∀ g : ℝ, cStar ≤ g → g ≤ EStar → ∀ (res : Bool) (U : ℝ), 0 < U →
    (res = false → g = cStar) → (res = true → U ≤ 8 * (N : ℝ) ^ (1 / 100000 : ℝ) * Entries.Uc N false g) →
    (N : ℝ) ^ (-c₁) * sc (eB g) N ≤ mx_width N .primary U := by
  obtain ⟨N1, h1⟩ := mkf_absorb 64 c₁ hc₁
  refine ⟨max N1 1, fun N hN g hg hgE res U hU hres0 hres => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0:ℝ) < N := by linarith
  have h64 : (64:ℝ) ≤ (N : ℝ) ^ c₁ := h1 N (by omega)
  have hdec : (N : ℝ) ^ (-c₁) ≤ 1 / 64 := by
    rw [Real.rpow_neg hN0.le, one_div]
    exact inv_anti₀ (by norm_num) h64
  have hdec0 : 0 ≤ (N : ℝ) ^ (-c₁) := Real.rpow_nonneg hN0.le _
  have hBg : 0 ≤ sc (eB g) N := mx_sc_nonneg _ N
  have hle : (N : ℝ) ^ (-c₁) * sc (eB g) N ≤ sc (eB g) N := by
    have := mul_le_mul_of_nonneg_right (hdec.trans (by norm_num : (1:ℝ)/64 ≤ 1)) hBg
    rwa [one_mul] at this
  have heP : 0 ≤ eP := by norm_num [eP, eta]
  have hhh : sc (eB g) N ≤ mx_hh N .primary := by
    refine mxf_sc_le hN1 ?_
    have : g * eP ≤ EStar * eP := mul_le_mul_of_nonneg_right hgE heP
    have h2 : eb + EStar * eP ≤ eh0 - 2 * cStar * eP := by norm_num [eb, EStar, eP, eh0, cStar, eta]
    unfold eB; linarith
  have hmin : 0 < min 1 (U ^ (3 / 2 : ℝ)) := lt_min one_pos (Real.rpow_pos_of_pos hU _)
  refine le_min (hle.trans hhh) ?_
  show (N : ℝ) ^ (-c₁) * sc (eB g) N ≤ 0 + sc (eb + cStar * eP) N / min 1 (U ^ (3 / 2 : ℝ))
  rw [zero_add]
  cases res with
  | false =>
    rw [hres0 rfl] at hle ⊢
    exact hle.trans (mx_div_ge (mx_sc_nonneg _ N) hmin (min_le_left _ _))
  | true =>
    have hU8 := hres rfl
    rw [le_div_iff₀ hmin]
    set d : ℝ := 1 / 100000 with hd
    have hUc : Entries.Uc N false g = sc (-(v2 g) * eP) N := rfl
    have hU' : U ≤ 8 * sc (d + -(v2 g) * eP) N := by
      rw [← mx_sc_add _ _ N hN0]
      rw [hUc, mul_assoc] at hU8
      exact hU8
    have hpow : U ^ (3 / 2 : ℝ) ≤ 64 * sc ((d + -(v2 g) * eP) * (3 / 2)) N := by
      calc U ^ (3 / 2 : ℝ) ≤ (8 * sc (d + -(v2 g) * eP) N) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow hU.le hU' (by norm_num)
        _ = 8 ^ (3 / 2 : ℝ) * sc ((d + -(v2 g) * eP) * (3 / 2)) N := by
          rw [Real.mul_rpow (by norm_num) (mx_sc_nonneg _ N), mx_pow_sc]
        _ ≤ 64 * sc ((d + -(v2 g) * eP) * (3 / 2)) N := by
          refine mul_le_mul_of_nonneg_right ?_ (mx_sc_nonneg _ N)
          calc (8:ℝ) ^ (3 / 2 : ℝ) ≤ (8:ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 64 := by rw [Real.rpow_two]; norm_num
    have hexp : eB g + (d + -(v2 g) * eP) * (3 / 2) ≤ eb + cStar * eP := by
      have e : v2 g = 30 / 10000 + (g - cStar) / (EStar - cStar) * (7188 / 10000 - 30 / 10000) := rfl
      have hE : EStar - cStar = 10751 / 10000 := by norm_num [EStar, cStar]
      rw [e, hE]
      unfold eB
      rw [hd]
      simp only [EStar, cStar] at hg hgE ⊢
      unfold eb eP eta
      nlinarith
    have hmul : sc (eB g) N * sc ((d + -(v2 g) * eP) * (3 / 2)) N ≤ sc (eb + cStar * eP) N := by
      rw [mx_sc_add _ _ N hN0]; exact mxf_sc_le hN1 hexp
    calc (N : ℝ) ^ (-c₁) * sc (eB g) N * min 1 (U ^ (3 / 2 : ℝ))
        ≤ 1 / 64 * sc (eB g) N * (64 * sc ((d + -(v2 g) * eP) * (3 / 2)) N) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hdec hBg) ((min_le_right _ _).trans hpow) hmin.le ?_
          exact mul_nonneg (by norm_num) hBg
      _ = sc (eB g) N * sc ((d + -(v2 g) * eP) * (3 / 2)) N := by ring
      _ ≤ sc (eb + cStar * eP) N := hmul

/-- **One application**: the comparison of the force with the two tests and the absorption. -/
lemma mxf_apply (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR CE C₀ : ℝ) (M : ℕ)
    {N : ℕ} (hN2 : 2 ≤ N) (f : ℝ → Phase → ℝ) (x : mx_Par N) (hx : mx_Hyp ζ T pad Cf cf m₀ m₁ K CR CE C₀ f x)
    (hnum : sc (ebCls x.κ) N ≤ mx_hh N x.κ ∧ sc (ebCls x.κ) N ≤ mx_A0 N x.κ + mx_bcl N x.κ ∧
      sc (ebCls x.κ) N ≤ 10 * sc ehe N ∧ guard N x.κ ≤ sc eWr N / 2)
    (S : ℝ → Fin N → Fin N → Prop)
    (hS : x.res = true → ∀ u ∈ Ioo 0 x.t, ∀ i j, S u i j → ‖(x.D.γ u i).2 - (x.D.bar u j).2‖ ≤ Entries.Uc N false x.g)
    (hint : ∀ j ∈ x.J, IntervalIntegrable (fun u => ∑ i ∈ x.B u, x.qs M u i j) volume 0 x.t ∧
      IntervalIntegrable (fun u => ∑ i ∈ x.B u, x.qe M u i j) volume 0 x.t ∧
      IntervalIntegrable (fun u => ∑ i ∈ x.B u, x.qa M u i j) volume 0 x.t)
    (stop : Fin N → ℝ) (hstop : ∀ j, x.σ j = min x.t (stop j)) (hstop0 : ∀ j, 0 ≤ stop j ∧ stop j ≤ x.H.entry x.D j) :
    x.H.mixed x.D x.κ stop S x.t ≤ 80 * 3 ^ M * (x.Qs M + x.Qe M) ∧ 0 ≤ x.Qs M ∧ 0 ≤ x.Qe M := by
  have hN1 : 1 ≤ N := by omega
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0:ℝ) < N := by linarith
  have hε : 0 < x.D.ε := block_eps_pos x.D hN2
  have hW : 0 < sc eW N := mx_sc_pos _ N hN0
  have hWr : 0 < sc eWr N := mx_sc_pos _ N hN0
  have hW1 : sc eW N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hNr (by norm_num [eW, eta])
  have hWrW : sc eWr N ≤ sc eW N := mxf_sc_le hN1 (by norm_num [eWr, eW, eta])
  have hs2 : 0 ≤ x.s2 := div_nonneg (rg_charge_nonneg N) hε.le
  have hhh : 0 < x.hh := by
    show 0 < mx_hh N x.κ
    cases x.κ <;> exact mx_sc_pos _ N hN0
  have hbb : 0 < x.bb := by
    show 0 < mx_bcl N x.κ
    cases x.κ <;> exact mx_sc_pos _ N hN0
  have hA0 : 0 ≤ x.A0 := by
    show 0 ≤ mx_A0 N x.κ
    cases x.κ
    · exact le_rfl
    · exact mx_sc_nonneg _ N
    · exact le_rfl
  have hvs : 0 ≤ x.vs := by
    unfold mx_Par.vs
    split
    · exact inv_nonneg.2 (mx_sc_nonneg _ N)
    · exact le_rfl
  have hGam : ∀ v, 0 < x.Gam M v := by
    intro v
    unfold mx_Par.Gam mx_Gam
    exact inv_pos.2 (pow_pos (by positivity) M)
  have hpw : ∀ v, sc (ebCls x.κ) N ≤ x.pwv v := by
    intro v
    exact le_trans (le_min hnum.1 hnum.2.1) (mxf_pw_ge _ _ _ _ v hhh hA0 hbb hW hW1)
  -- signs
  have hc : ∀ (a : ℝ) (v : Pos), 0 ≤ mx_c a v := fun a v => by unfold mx_c; positivity
  have hF2 : ∀ v, 0 ≤ x.F2 M v := by
    intro v
    unfold mx_Par.F2
    refine mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (hGam v).le) (sub_nonneg.2 ?_)
    unfold mx_c
    rcases eq_or_lt_of_le (show 0 ≤ sc eWr N ^ 2 + ‖v‖ ^ 2 by positivity) with h | h
    · exfalso; nlinarith [pow_pos hWr 2, sq_nonneg ‖v‖]
    · exact inv_anti₀ h (by nlinarith [pow_le_pow_left₀ hWr.le hWrW 2])
  have hqs : ∀ u i j, 0 ≤ x.qs M u i j := by
    intro u i j
    unfold mx_Par.qs
    refine mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hs2 (hGam _).le) (sq_nonneg _)) (hc _ _))
      (add_nonneg hε.le (norm_nonneg _))) ?_
    split <;> norm_num
  have hqe : ∀ u i j, 0 ≤ x.qe M u i j := by
    intro u i j
    unfold mx_Par.qe
    split
    · refine mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hs2 (hF2 _)) (sq_nonneg _))
        (add_nonneg hε.le (norm_nonneg _))) ?_
      split <;> norm_num
    · exact le_rfl
  have hSm : ∀ q : ℝ → Fin N → Fin N → ℝ, (∀ u i j, 0 ≤ q u i j) → 0 ≤ ∫ u in (0 : ℝ)..x.t, x.Sm q u := fun q hq =>
    intervalIntegral.integral_nonneg hx.tpos.le fun u _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hq _ _ _
  refine ⟨?_, hSm _ hqs, hSm _ hqe⟩
  set C : ℝ := 80 * 3 ^ M with hC
  have hC0 : 0 ≤ C := by positivity
  set h : Fin N → ℝ → ℝ := fun j u => C * ((∑ i ∈ x.B u, x.qs M u i j) + ∑ i ∈ x.B u, x.qe M u i j) with hh_def
  have hh0 : ∀ j u, 0 ≤ h j u := fun j u =>
    mul_nonneg hC0 (add_nonneg (Finset.sum_nonneg fun i _ => hqs _ _ _) (Finset.sum_nonneg fun i _ => hqe _ _ _))
  have hhI : ∀ j ∈ x.J, IntervalIntegrable (h j) volume 0 x.t := fun j hj => ((hint j hj).1.add (hint j hj).2.1).const_mul C
  -- one source
  have hone : ∀ j, x.D.kind j = x.κ →
      (∫ u in (0 : ℝ)..(min x.t (stop j)), ∑ i ∈ (x.H.cur x.D u).filter (fun i => x.D.r u i j ≤ x.D.bj j ∧ S u i j), x.D.F u i j) ≤
        (if j ∈ x.J then ∫ u in (0 : ℝ)..x.t, h j u else 0) := by
    intro j hj
    rw [← hstop j]
    by_cases hjO : j ∈ x.D.O
    · have hσ0 : x.σ j = 0 := by
        have h1 := hx.sig_entry j
        have h2 : x.H.entry x.D j = 0 := by unfold Entries.entry; rw [ite_eq_left hjO]
        exact le_antisymm (h2 ▸ h1) (hx.sig j).1
      rw [hσ0, intervalIntegral.integral_same]
      split
      · exact intervalIntegral.integral_nonneg hx.tpos.le fun u _ => hh0 _ _
      · exact le_rfl
    have hjJ : j ∈ x.J := Finset.mem_filter.2 ⟨Finset.mem_univ _, hj, hjO⟩
    rw [ite_eq_left hjJ]
    have hσ := hx.sig j
    have hIσ : IntervalIntegrable (h j) volume 0 (x.σ j) := by
      refine (hhI j hjJ).mono_set ?_
      rw [uIcc_of_le hσ.1, uIcc_of_le hx.tpos.le]
      exact Icc_subset_Icc_right hσ.2
    have hext : (∫ u in (0 : ℝ)..(x.σ j), h j u) ≤ ∫ u in (0 : ℝ)..x.t, h j u :=
      intervalIntegral.integral_mono_interval le_rfl hσ.1 hσ.2 (ae_of_all _ fun u => hh0 j u) (hhI j hjJ)
    refine le_trans ?_ hext
    by_cases hg : IntervalIntegrable
        (fun u => ∑ i ∈ (x.H.cur x.D u).filter (fun i => x.D.r u i j ≤ x.D.bj j ∧ S u i j), x.D.F u i j) volume 0 (x.σ j)
    swap
    · rw [intervalIntegral.integral_undef hg]
      exact intervalIntegral.integral_nonneg hσ.1 fun u _ => hh0 _ _
    refine intervalIntegral.integral_mono_on_of_le_Ioo hσ.1 hg hIσ (fun u hu => ?_)
    have hut : u < x.t := lt_of_lt_of_le hu.2 hσ.2
    have huI : u ∈ Icc 0 x.t := ⟨hu.1.le, hut.le⟩
    have hcur : x.B u = x.H.cur x.D u := hx.cur u ⟨hu.1.le, hut⟩
    have hb : h j u = C * ∑ i ∈ x.B u, (x.qs M u i j + x.qe M u i j) := by
      simp only [hh_def]; rw [Finset.sum_add_distrib]
    rw [hb, hcur, Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun i hi => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun i => x.D.r u i j ≤ x.D.bj j ∧ S u i j) _)
        (fun i _ _ => mul_nonneg hC0 (add_nonneg (hqs _ _ _) (hqe _ _ _))))
    obtain ⟨hicur, hr, hSi⟩ := Finset.mem_filter.1 hi
    -- the positions and velocities before the stop
    have hXe : x.X j u = (x.D.γ u j).1 := by
      unfold mx_Par.X
      rw [max_eq_left hu.1.le, mx_X_before x.D (x.σ j) j hu.2.le]
    have hVe : x.V j u = (x.D.bar u j).2 := by
      unfold mx_Par.V; rw [max_eq_left hu.1.le]
    have hxr : ‖x.xr u i j‖ = x.D.r u i j := by
      unfold mx_Par.xr Block.r; rw [hXe]
    have hbj : x.D.bj j = sc (ebCls x.κ) N := by unfold Block.bj; rw [hj]
    have hrb : ‖x.xr u i j‖ ≤ sc (ebCls x.κ) N := by rw [hxr, ← hbj]; exact hr
    have hrpw : ‖x.xr u i j‖ ≤ x.pwv (x.vr u i j) := hrb.trans (hpw _)
    have hv : sc eWr N / 2 ≤ ‖x.vr u i j‖ := by
      have h1 := hx.enc j hjJ u huI hu.2 i hicur (le_trans (by rw [← hbj]; exact hr) hnum.2.2.1)
      have h2 := hx.vel j hjJ u huI hu.2.le
      have h3 : ‖(x.D.γ u i).2 - (x.D.γ u j).2‖ ≤ ‖x.vr u i j‖ + ‖(x.D.γ u j).2 - (x.D.bar u j).2‖ := by
        unfold mx_Par.vr
        rw [hVe]
        have := norm_sub_le_norm_sub_add_norm_sub (x.D.γ u i).2 (x.D.bar u j).2 (x.D.γ u j).2
        rw [norm_sub_rev (x.D.bar u j).2] at this
        exact this
      linarith [hnum.2.2.2]
    have hG : ((3 : ℝ) ^ M)⁻¹ ≤ x.Gam M (x.vr u i j) := by
      unfold mx_Par.Gam
      unfold mx_Par.vs
      by_cases hres : x.res = true
      · rw [ite_eq_left hres]
        have hUc : 0 < Entries.Uc N false x.g := mx_sc_pos _ N hN0
        have hWU : sc eW N ≤ Entries.Uc N false x.g := by
          refine mxf_sc_le hN1 ?_
          have hg1 := hx.level.1.1.2
          have hg2 := hx.level.2
          have e : v2 x.g = 30 / 10000 + (x.g - cStar) / (EStar - cStar) * (7188 / 10000 - 30 / 10000) := rfl
          have hE : EStar - cStar = 10751 / 10000 := by norm_num [EStar, cStar]
          show eW ≤ -(v2 x.g) * eP
          rw [e, hE]
          simp only [EStar, cStar] at hg1 hg2 ⊢
          unfold eW eP eta
          nlinarith
        refine mxf_Gam_ge _ _ M _ hW.le (inv_nonneg.2 hUc.le) ?_ ?_
        · rw [inv_mul_le_iff₀ hUc, mul_one]; exact hWU
        · rw [inv_mul_le_iff₀ hUc, mul_one]
          have := hS hres u ⟨hu.1, hut⟩ i j hSi
          unfold mx_Par.vr; rw [hVe]; exact this
      · rw [ite_eq_right hres]
        refine mxf_Gam_ge _ _ M _ hW.le le_rfl ?_ ?_ <;> simp
    have hτ : u < x.tau j := lt_of_lt_of_le hu.2 (hx.sig_mark j)
    set X := ‖x.xr u i j‖ with hXX
    set v := x.vr u i j with hvv
    have hX0 : 0 ≤ X := norm_nonneg _
    have hsum : x.qs M u i j + x.qe M u i j = x.s2 / (x.D.ε + X) *
        (‖v‖ ^ 2 * (x.Gam M v * mx_c (sc eW N) v + x.F2 M v)) := by
      unfold mx_Par.qs mx_Par.qe
      rw [ite_eq_left hτ, ← hvv, ← hXX, ite_eq_left hrpw]
      ring
    have hvel : x.Gam M v / 10 ≤ ‖v‖ ^ 2 * (x.Gam M v * mx_c (sc eW N) v + x.F2 M v) :=
      mxf_vel (sc eW N) (sc eWr N) v (x.Gam M v) hW hWr hWrW (hGam v).le hv
    have hF : x.D.F u i j ≤ 8 * (x.s2 / (x.D.ε + X)) := by
      have h1 := coreForce_le_softened_proof x.D.ζ (by rw [hx.zeta]; exact hζ) hε ((x.D.γ u i).1 - (x.D.γ u j).1)
      have h2 : ‖(x.D.γ u i).1 - (x.D.γ u j).1‖ = X := by rw [hxr]; rfl
      rw [h2] at h1
      have h3 : 8 / (x.D.ε + X) ^ 2 ≤ 8 / (x.D.ε * (x.D.ε + X)) := by
        refine div_le_div_of_nonneg_left (by norm_num) (mul_pos hε (by positivity)) ?_
        rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h4 := mul_le_mul_of_nonneg_left (h1.trans h3) (rg_charge_nonneg N)
      have e : charge N * (8 / (x.D.ε * (x.D.ε + X))) = 8 * (x.s2 / (x.D.ε + X)) := by
        unfold mx_Par.s2
        field_simp
      rw [e] at h4
      exact h4
    have hq : 0 ≤ x.s2 / (x.D.ε + X) := div_nonneg hs2 (by positivity)
    have h5 : ((3 : ℝ) ^ M)⁻¹ / 10 ≤ ‖v‖ ^ 2 * (x.Gam M v * mx_c (sc eW N) v + x.F2 M v) :=
      le_trans (div_le_div_of_nonneg_right hG (by norm_num)) hvel
    have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hq) hC0
    rw [hsum]
    refine le_trans hF (le_trans (le_of_eq ?_) h6)
    have h3M : ((3 : ℝ) ^ M) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hC]; field_simp; ring
  -- sum over the sources
  have hsum : x.H.mixed x.D x.κ stop S x.t ≤ ∑ j ∈ x.J, ∫ u in (0 : ℝ)..x.t, h j u := by
    unfold Entries.mixed
    refine le_trans (Finset.sum_le_sum fun j hj => hone j (Finset.mem_filter.1 hj).2) ?_
    rw [Finset.sum_ite_mem]
    have hsub : (Finset.univ.filter fun j => x.D.kind j = x.κ) ∩ x.J = x.J := by
      refine Finset.inter_eq_right.2 (fun j hj => ?_)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2.1⟩
    rw [hsub]
  refine hsum.trans (le_of_eq ?_)
  rw [← intervalIntegral.integral_finsetSum hhI]
  have e : (fun u => ∑ j ∈ x.J, h j u) = fun u => C * (x.Sm (x.qs M) u + x.Sm (x.qe M) u) := by
    funext u
    simp only [hh_def, mx_Par.Sm]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_comm (s := x.J), Finset.sum_comm (s := x.J)]
  have hIs : IntervalIntegrable (x.Sm (x.qs M)) volume 0 x.t := by
    have e1 : x.Sm (x.qs M) = fun u => ∑ j ∈ x.J, ∑ i ∈ x.B u, x.qs M u i j := by
      funext u; exact Finset.sum_comm
    rw [e1]
    have := IntervalIntegrable.sum x.J (f := fun j u => ∑ i ∈ x.B u, x.qs M u i j) (μ := volume) (a := 0) (b := x.t)
      (fun j hj => (hint j hj).1)
    simpa only [Finset.sum_fn] using this
  have hIe : IntervalIntegrable (x.Sm (x.qe M)) volume 0 x.t := by
    have e1 : x.Sm (x.qe M) = fun u => ∑ j ∈ x.J, ∑ i ∈ x.B u, x.qe M u i j := by
      funext u; exact Finset.sum_comm
    rw [e1]
    have := IntervalIntegrable.sum x.J (f := fun j u => ∑ i ∈ x.B u, x.qe M u i j) (μ := volume) (a := 0) (b := x.t)
      (fun j hj => (hint j hj).2.1)
    simpa only [Finset.sum_fn] using this
  rw [e, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hIs hIe]
  rfl

/-- The facts of one application, from a prefix.  `σ j = min t (stop j)`. -/
lemma mxf_hyp (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR c₁ : ℝ) (hK : RegK T pad Cf cf K) (hCR : 1 ≤ CR)
    (hc₁ : 0 < c₁) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ →
      D.Ready T pad Cf cf m₀ m₁ K CR f → ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t → 0 < t →
        ∀ (κ : Cls) (g : ℝ) (res : Bool) (stop : Fin N → ℝ), IsLevel N g → cStar ≤ g → (res = true → κ = .primary) →
          (∀ j, 0 ≤ stop j ∧ stop j ≤ H.entry D j) →
          (κ = .primary → (res = false → g = cStar) ∧
            ∀ j, D.kind j = .primary → ∀ u ∈ Icc 0 (min t (stop j)), ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ (N : ℝ) ^ (-c₁) * sc (eB g) N) →
          mx_Hyp ζ T pad Cf cf m₀ m₁ K CR (max Cf 1) C₀ f
            ⟨D, H, n, t, κ, fun j => min t (stop j), g, res⟩ := by
  obtain ⟨Cd, hCd, Nd, hdata⟩ := mk_data ζ hζ T pad Cf cf m₀ m₁ K CR hK hCR
  obtain ⟨Cr, cr, hCr, -, mr, Nr, hreg⟩ := hK m₀ m₁ CR (by linarith)
  obtain ⟨Npad, hpad⟩ : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → 0 < pad → 2 * sc eH N < pad := by
    by_cases h : 0 < pad
    · obtain ⟨N₀, hN₀⟩ := mk_pad pad h
      exact ⟨N₀, fun N hN hN2 _ => hN₀ N hN hN2⟩
    · exact ⟨0, fun _ _ _ h' => absurd h' h⟩
  obtain ⟨Nc4, hc4⟩ := mx_c4
  obtain ⟨Nnum, hnum⟩ := mxf_num
  obtain ⟨Npos, hposp⟩ := mxf_pos c₁ hc₁
  refine ⟨max Cd (2 * Cr), lt_of_lt_of_le hCd (le_max_left _ _),
    max (max (max Nd Nr) (max Npad Nc4)) (max Nnum Npos), ?_⟩
  intro f N hN hN2 D hζD hR H hH n t hP ht κ g res stop hg hcg hresp hstop hprim
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hNd, hNr⟩, ⟨hNpad, hNc4⟩⟩, hNnum, hNpos⟩ := hN
  have hcur := hP.1
  have htf : t ≤ D.tf := hcur.2.2.1
  have hD := hR.physical
  have htf0 : 0 ≤ D.tf := ht.le.trans htf
  have hpadpos : 0 < pad := by
    have h1 := hD.start
    have h2 := hR.data
    exact h2.pad_pos
  have hpad2 : 2 * sc eH N < pad := hpad N hNpad hN2 hpadpos
  have hRB := hreg f hR.data N hNr hN2 D hD hR.m₀_eq hR.k_low hR.k_up hR.ref hR.force H hH
  have hL : 1 ≤ logScale N := vc_L_ge_one hN2
  have hk : 0 ≤ D.k := by
    have : 0 < likelihoodScale N := by
      unfold likelihoodScale; exact Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) _
    linarith [hR.k_low]
  have huD : ∀ u ∈ Icc 0 t, u ∈ Icc 0 D.tf := fun u hu => ⟨hu.1, hu.2.trans htf⟩
  have hσ : ∀ j, 0 ≤ min t (stop j) ∧ min t (stop j) ≤ t := fun j => ⟨le_min ht.le (hstop j).1, min_le_left _ _⟩
  have hσe : ∀ j, min t (stop j) ≤ H.entry D j := fun j => (min_le_right _ _).trans (hstop j).2
  refine
    { ready := hR, zeta := hζD, hist := hH, pref := hP, tpos := ht, level := ⟨hg, hcg⟩, res_prim := hresp, sig := hσ, sig_entry := hσe,
      sig_mark := ?_, pos := ?_, vel := ?_, posg := ?_, enc := ?_, cur := ?_, acc_ref := ?_, data := ?_, ext := ?_ }
  · intro j
    refine le_csInf ⟨t, Or.inl rfl⟩ (fun b hb => ?_)
    rcases hb with hb | ⟨hb0, hbt, hbm⟩
    · rw [mem_singleton_iff] at hb; rw [hb]; exact min_le_left _ _
    · by_contra hlt
      push Not at hlt
      have hbe : b < H.entry D j := lt_of_lt_of_le hlt (hσe j)
      have hjO : j ∉ D.O := by
        intro h
        have : H.entry D j = 0 := by unfold Entries.entry; rw [ite_eq_left h]
        linarith
      have hbD : b ≤ D.tf := hbt.trans htf
      have hnc : j ∉ H.cur D b := (rg_notmem_cur_iff D H j hbD).2 ⟨hjO, hbe⟩
      refine (hH.complete b ⟨hb0, hbD⟩ j hnc).1 ?_
      obtain ⟨n', hn', u', hu', hrest⟩ := hbm
      exact ⟨n', hn'.trans hcur.1, u', hu', hrest⟩
  · intro j hj u hu U hU hvs
    have hjk : D.kind j = κ := (Finset.mem_filter.1 hj).2.1
    have hu' : min u (min t (stop j)) ∈ Icc 0 (min t (stop j)) := ⟨le_min hu.1 (hσ j).1, min_le_right _ _⟩
    have hu'D : min u (min t (stop j)) ∈ Icc 0 D.tf := huD _ ⟨hu'.1, hu'.2.trans (hσ j).2⟩
    have hbound := hRB.position _ hu'D j (hu'.2.trans (hσe j))
    rw [hjk] at hbound
    change ‖(D.γ (min u (min t (stop j))) j).1 - (D.bar (min u (min t (stop j))) j).1‖ ≤ mx_width N κ U
    cases κ with
    | medium => exact hbound.trans ((hc4 N hNc4).1 U hU)
    | secondary => exact hbound.trans ((hc4 N hNc4).2.1 U hU)
    | primary =>
      obtain ⟨hres0, hdev⟩ := hprim rfl
      refine (hdev j hjk _ hu').trans (hposp N hNpos g hcg hg.1.2 res U hU hres0 (fun hres => ?_))
      have hUc : 0 < Entries.Uc N false g := mx_sc_pos _ N (by exact_mod_cast (by omega : 0 < N))
      change (if res = true then (Entries.Uc N false g)⁻¹ else 0) * U ≤ 8 * (N : ℝ) ^ (1 / 100000 : ℝ) at hvs
      rw [ite_eq_left hres, inv_mul_le_iff₀ hUc] at hvs
      linarith
  · intro j hj u hu hus
    have h := hRB.velocity u (huD u hu) j (hus.trans (hσe j))
    rwa [show D.kind j = κ from (Finset.mem_filter.1 hj).2.1] at h
  · intro j hj u hu hus
    have h := hRB.position u (huD u hu) j (hus.trans (hσe j))
    rwa [show D.kind j = κ from (Finset.mem_filter.1 hj).2.1] at h
  · intro j hj u hu hus i hi hr
    by_contra hcon
    push Not at hcon
    have hjO : j ∉ D.O := (Finset.mem_filter.1 hj).2.2
    have hnc : j ∉ H.cur D u := (rg_notmem_cur_iff D H j (huD u hu).2).2 ⟨hjO, lt_of_lt_of_le hus (hσe j)⟩
    exact (hH.complete u (huD u hu) j hnc).2.2.1 ⟨i, hi, hr, hcon⟩
  · intro u hu
    exact mk_cur D H hH hcur hu.1 hu.2 htf
  · intro j u hu
    have hmem : D.t₀ + u ∈ paddedWindow T pad := by
      have h1 := hD.start
      have h2 := hD.range.2
      exact ⟨by linarith [h1.1, hu.1], by linarith [h1.2, hu.2, htf]⟩
    exact (rg_E_bound hR.data hmem (D.bar u j)).trans (le_max_left _ _)
  · have h := hdata f N hNd hN2 D hζD hR H hH n t hP
    exact mxf_data_mono h hCd.le (le_max_left _ _) hL
  · have h1 := mk_extB_int D hD hN2 H hH n hcur ht.le htf
    have h2 := hRB.exterior n t hcur hP.2.1
    have h3 : 0 ≤ H.extU D n t := by
      unfold Entries.extU
      exact intervalIntegral.integral_nonneg ht.le fun u _ =>
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => rg_F_nonneg D u i j
    have h4 : H.extB D t ≤ Cr * (D.k * sc eH N + D.k * sc eH N) := by
      have h5 := hP.2.2
      exact le_trans (by linarith) (le_trans h2 (mul_le_mul_of_nonneg_left (by linarith) hCr.le))
    have h6 : Cr * (D.k * sc eH N + D.k * sc eH N) ≤ max Cd (2 * Cr) * D.k * sc eH N := by
      have h7 : 0 ≤ D.k * sc eH N := mul_nonneg hk (mx_sc_nonneg _ N)
      have h8 := mul_le_mul_of_nonneg_right (le_max_right Cd (2 * Cr)) h7
      have e : max Cd (2 * Cr) * D.k * sc eH N = max Cd (2 * Cr) * (D.k * sc eH N) := by ring
      rw [e]
      linarith
    change ∫ u in (0 : ℝ)..t, ∑ i ∈ Sparse.members (H.before D n) (H.entry D) u,
      ‖Work.acc ζ D.ε (Sparse.members (H.before D n) (H.entry D) u) (D.γ u) i‖ ≤ max Cd (2 * Cr) * D.k * sc eH N
    rw [← hζD]
    exact h1.trans (h4.trans h6)

/-- **`mixed_impulse`** from the four analytic statements. -/
theorem mixed_impulse_of (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR c₁ : ℝ) (hK : RegK T pad Cf cf K)
    (hCR : 1 ≤ CR) (hc₁ : 0 < c₁) (hPerm : mxd_PermStmt ζ T pad Cf cf m₀ m₁ K CR) (hAdd : mxd_AddStmt ζ T pad Cf cf m₀ m₁ K CR)
    (hAnn : mxd_AnnStmt ζ T pad Cf cf m₀ m₁ K CR) (hInt : mxd_IntStmt ζ T pad Cf cf m₀ m₁ K CR) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
        let M := fun α : ℝ => C * logScale N ^ m * (D.k * sc eH N * (charge N / D.ε) * sc (α * eP) N / sc eh0 N)
        H.mixed D .medium (H.entry D) (fun _ _ _ => True) t ≤ M aStar ∧ H.mixed D .secondary (H.entry D) (fun _ _ _ => True) t ≤ M aStar ∧
        ∀ (g : ℝ) (stop : Fin N → ℝ), IsLevel N g → cStar ≤ g → (∀ j, 0 ≤ stop j ∧ stop j ≤ H.entry D j) →
          (∀ j, D.kind j = .primary → ∀ u ∈ Icc 0 (min t (stop j)), ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ (N : ℝ) ^ (-c₁) * sc (eB g) N) →
          (g = cStar → H.mixed D .primary stop (fun _ _ _ => True) t ≤ M (2 * cStar)) ∧
          H.mixed D .primary stop (fun u i j => ‖(D.γ u i).2 - (D.bar u j).2‖ ≤ Entries.Uc N false g) t ≤ M (2 * cStar) := by
  obtain ⟨C₀, hC₀, N₀, hhyp⟩ := mxf_hyp ζ hζ T pad Cf cf m₀ m₁ K CR c₁ hK hCR hc₁
  have hCE : (0:ℝ) < max Cf 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 10 ^ 7 ≤ M := ⟨_, le_rfl⟩
  obtain ⟨Cs, cs, hCs, hcs, ps, Ns, hs⟩ := hPerm _ _ hCE hC₀ M hM
  obtain ⟨Ce, ce, hCe, hce, pe, Ne, he⟩ := hAdd _ _ hCE hC₀ M hM
  obtain ⟨Ca, ca, hCa, -, pa, Na, ha⟩ := hAnn _ _ hCE hC₀ M hM
  obtain ⟨Ci, ci, -, -, pi, Ni, hi⟩ := hInt _ _ hCE hC₀ M hM
  obtain ⟨Nnum, hnum⟩ := mxf_num
  obtain ⟨Nes, hes⟩ := mkf_absorb 4 cs hcs
  obtain ⟨Nee, hee⟩ := mkf_absorb 4 ce hce
  set Cfin : ℝ := 80 * 3 ^ M * (3 * Cs * (1 + Ca) + 2 * Ce) with hCfin
  have hCfin0 : 0 < Cfin := by
    have : 0 < 3 * Cs * (1 + Ca) + 2 * Ce := by positivity
    positivity
  refine ⟨Cfin, hCfin0, ps + pa + pe,
    max (max (max N₀ Ns) (max Ne Na)) (max (max Ni Nnum) (max Nes Nee)), ?_⟩
  intro f N hN hN2 D hζD hR H hH n t hP
  dsimp only
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hN₀, hNs⟩, ⟨hNe, hNa⟩⟩, ⟨hNi, hNnum⟩, hNes, hNee⟩ := hN
  have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL : 1 ≤ logScale N := vc_L_ge_one hN2
  have hk : 0 ≤ D.k := by
    have : 0 < likelihoodScale N := by
      unfold likelihoodScale; exact Real.rpow_pos_of_pos hN0 _
    linarith [hR.k_low]
  have hs2 : 0 ≤ charge N / D.ε := div_nonneg (rg_charge_nonneg N) (block_eps_pos D hN2).le
  have ht0 : 0 ≤ t := hP.1.2.1
  have htf : t ≤ D.tf := hP.1.2.2.1
  have hZ0 : ∀ α : ℝ, 0 ≤ D.k * sc eH N * (charge N / D.ε) * sc (α * eP) N / sc eh0 N := fun α =>
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hk (mx_sc_nonneg _ N)) hs2) (mx_sc_nonneg _ N)) (mx_sc_nonneg _ N)
  -- the common statement
  have main : ∀ (κ : Cls) (g : ℝ) (res : Bool) (stop : Fin N → ℝ) (S : ℝ → Fin N → Fin N → Prop) (α : ℝ),
      mx_hh N κ = sc (eh0 - α * eP) N → IsLevel N g → cStar ≤ g → (res = true → κ = .primary) →
      (∀ j, 0 ≤ stop j ∧ stop j ≤ H.entry D j) →
      (κ = .primary → (res = false → g = cStar) ∧
        ∀ j, D.kind j = .primary → ∀ u ∈ Icc 0 (min t (stop j)), ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ (N : ℝ) ^ (-c₁) * sc (eB g) N) →
      (res = true → ∀ u ∈ Ioo 0 t, ∀ i j, S u i j → ‖(D.γ u i).2 - (D.bar u j).2‖ ≤ Entries.Uc N false g) →
      H.mixed D κ stop S t ≤
        Cfin * logScale N ^ (ps + pa + pe) * (D.k * sc eH N * (charge N / D.ε) * sc (α * eP) N / sc eh0 N) := by
    intro κ g res stop S α hα hg hcg hresp hstop hprim hS
    have hrhs : 0 ≤ Cfin * logScale N ^ (ps + pa + pe) * (D.k * sc eH N * (charge N / D.ε) * sc (α * eP) N / sc eh0 N) :=
      mul_nonneg (mul_nonneg hCfin0.le (pow_nonneg (zero_le_one.trans hL) _)) (hZ0 α)
    rcases eq_or_lt_of_le ht0 with ht | ht
    · refine le_trans (le_of_eq ?_) hrhs
      unfold Entries.mixed
      refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [← ht, min_eq_left (hstop j).1, intervalIntegral.integral_same]
    set x : mx_Par N := ⟨D, H, n, t, κ, fun j => min t (stop j), g, res⟩ with hxdef
    have hx : mx_Hyp ζ T pad Cf cf m₀ m₁ K CR (max Cf 1) C₀ f x :=
      hhyp f N hN₀ hN2 D hζD hR H hH n t hP ht κ g res stop hg hcg hresp hstop hprim
    obtain ⟨hmix, hQs, hQe⟩ := mxf_apply ζ hζ T pad Cf cf m₀ m₁ K CR (max Cf 1) C₀ M hN2 f x hx (hnum N hNnum κ) S hS
      (hi f N hNi hN2 x hx) stop (fun j => rfl) hstop
    have h1 := hs f N hNs hN2 x hx
    have h2 := he f N hNe hN2 x hx
    have h3 := ha f N hNa hN2 x hx
    have hZ : x.Zz = D.k * sc eH N * (charge N / D.ε) * sc (α * eP) N / sc eh0 N := by
      show D.k * sc eH N * (charge N / D.ε) / mx_hh N κ = _
      rw [hα, mx_sc_sub _ _ N hN0]
      have h4 : sc (α * eP) N ≠ 0 := (mx_sc_pos _ N hN0).ne'
      have h5 : sc eh0 N ≠ 0 := (mx_sc_pos _ N hN0).ne'
      field_simp
    have hZz : 0 ≤ x.Zz := hZ ▸ hZ0 α
    have hsmall : ∀ c : ℝ, (4:ℝ) ≤ (N:ℝ) ^ c → (N:ℝ) ^ (-c) ≤ 1 / 4 := by
      intro c hc
      rw [Real.rpow_neg hN0.le, one_div]
      exact inv_anti₀ (by norm_num) hc
    set L := logScale N with hLdef
    have hL0 : 0 ≤ L := zero_le_one.trans hL
    have key : x.Qs M + x.Qe M ≤ (3 * (Cs * L ^ ps) * (1 + Ca * L ^ pa) + 2 * (Ce * L ^ pe)) * x.Zz :=
      mxf_absorb2 hQs hQe hZz (by positivity) (by positivity) (by positivity)
        (hsmall cs (hes N hNes)) (hsmall ce (hee N hNee)) h1 h2 h3
    have hpow : (3 * (Cs * L ^ ps) * (1 + Ca * L ^ pa) + 2 * (Ce * L ^ pe)) ≤
        (3 * Cs * (1 + Ca) + 2 * Ce) * L ^ (ps + pa + pe) := by
      have a1 : L ^ ps ≤ L ^ (ps + pa + pe) := pow_le_pow_right₀ hL (by omega)
      have a2 : L ^ (ps + pa) ≤ L ^ (ps + pa + pe) := pow_le_pow_right₀ hL (by omega)
      have a3 : L ^ pe ≤ L ^ (ps + pa + pe) := pow_le_pow_right₀ hL (by omega)
      have e : 3 * (Cs * L ^ ps) * (1 + Ca * L ^ pa) + 2 * (Ce * L ^ pe) =
          3 * Cs * L ^ ps + 3 * Cs * Ca * L ^ (ps + pa) + 2 * Ce * L ^ pe := by rw [pow_add]; ring
      rw [e]
      have b1 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ 3 * Cs by positivity)
      have b2 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ 3 * Cs * Ca by positivity)
      have b3 := mul_le_mul_of_nonneg_left a3 (show 0 ≤ 2 * Ce by positivity)
      linarith
    have hfin := mul_le_mul_of_nonneg_left (key.trans (mul_le_mul_of_nonneg_right hpow hZz))
      (show (0:ℝ) ≤ 80 * 3 ^ M by positivity)
    refine le_trans hmix (le_trans hfin (le_of_eq ?_))
    rw [hZ, hCfin]; ring
  have hc0 : IsLevel N cStar := ⟨⟨by norm_num [cStar], by norm_num [cStar, EStar]⟩, Or.inl (by simp)⟩
  have he0 : ∀ j, 0 ≤ H.entry D j ∧ H.entry D j ≤ H.entry D j := fun j =>
    ⟨mxf_entry_nonneg D H hH (ht0.trans htf) j, le_rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · exact main .medium cStar false _ _ aStar rfl hc0 le_rfl (by simp) he0 (by simp) (by simp)
  · exact main .secondary cStar false _ _ aStar rfl hc0 le_rfl (by simp) he0 (by simp) (by simp)
  · intro g stop hg hcg hstop hdev
    have hα : mx_hh N .primary = sc (eh0 - 2 * cStar * eP) N := rfl
    refine ⟨fun hgc => ?_, ?_⟩
    · exact main .primary g false stop _ (2 * cStar) hα hg hcg (by simp) hstop (fun _ => ⟨fun _ => hgc, hdev⟩) (by simp)
    · exact main .primary g true stop _ (2 * cStar) hα hg hcg (fun _ => rfl) hstop (fun _ => ⟨by simp, hdev⟩)
        (fun _ u _ i j h => h)

end ChaosF.Proofs
