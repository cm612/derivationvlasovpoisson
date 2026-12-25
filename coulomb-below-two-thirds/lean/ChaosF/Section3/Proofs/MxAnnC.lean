module

public import ChaosF.Section3.Proofs.MxAnnC2

/-! # Part F, Section 3: the annular term `mxd_AnnStmt` from its dyadic levels (prefix `mxq_`, `mxd_ann`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

set_option maxHeartbeats 700000 in
/-- **The annular term** (`mxd_AnnStmt`), from the sum, integrability and level statements. -/
theorem mxd_ann (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ) (hζ : Cutoff ζ)
    (hsum : mxd_SumStmt ζ T pad Cf cf m₀ m₁ K CR) (hint : mxd_IntStmt ζ T pad Cf cf m₀ m₁ K CR)
    (hlev : mxd_AnnLevelStmt ζ T pad Cf cf m₀ m₁ K CR) : mxd_AnnStmt ζ T pad Cf cf m₀ m₁ K CR := by
  intro CE C₀ hCE hC₀ M hM
  obtain ⟨Cs, cs, hCs, -, ps, Ns, hS⟩ := hsum CE C₀ hCE hC₀ M hM
  obtain ⟨CI, cI, hCI, -, pI, NI, hI⟩ := hint CE C₀ hCE hC₀ M hM
  obtain ⟨CL, cL, hCL, -, pL, NL, hL⟩ := hlev CE C₀ hCE hC₀ M hM
  obtain ⟨cA, hcA, hcAb⟩ := mx_pw_mul_ge
  obtain ⟨Nc, hc3⟩ := mx_c3
  obtain ⟨Nsp, hsp⟩ := mxa_speed ζ T pad Cf cf m₀ m₁ K CR CE C₀
  obtain ⟨Npad, hpad⟩ := mxa_pad ζ T pad Cf cf m₀ m₁ K CR CE C₀
  have hCn0 : 0 < (4 - eWr) / Real.log 2 :=
    div_pos (by unfold eWr eta; norm_num) (Real.log_pos (by norm_num))
  refine ⟨4 / cA + 40000 * Cs + 6 * ((4 - eWr) / Real.log 2 + 2) * CL + 1, 1, ?_, one_pos,
    ps + pL + 1, max (max (max Ns NL) (max NI Nc)) (max (max Nsp Npad) 2), ?_⟩
  · have h1 := div_pos (by norm_num : (0 : ℝ) < 4) hcA
    have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 6 * ((4 - eWr) / Real.log 2 + 2)) hCL.le
    linarith
  intro f N hN hN2 x hx
  have hNs : Ns ≤ N := by omega
  have hNL : NL ≤ N := by omega
  have hNI : NI ≤ N := by omega
  have hNc : Nc ≤ N := by omega
  have hNsp : Nsp ≤ N := by omega
  have hNpad : Npad ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hL1 : 1 ≤ logScale N := mxa_L1 N hN2
  have hL0 : 0 ≤ logScale N := by linarith
  obtain ⟨hh0, hA0, hb0⟩ := mxi_hh_facts N hN0 x.κ
  have hh0' : 0 < x.hh := hh0
  have hA0' : 0 ≤ x.A0 := hA0
  have hb0' : 0 < x.bb := hb0
  have hε : 0 < x.D.ε := hx.data.pos.2.1
  have hs2 : 0 ≤ x.s2 := div_nonneg (by unfold charge; positivity) hε.le
  have hk0 : (0 : ℝ) ≤ x.D.k := by linarith [hx.data.pos.2.2.1]
  have hsc0 : 0 ≤ sc eH N := mx_sc_nonneg _ N
  have hWp : 0 < sc eW N := mx_sc_pos _ N hN0
  have hW1 : sc eW N ≤ 1 := by
    unfold sc; exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by unfold eW eta; norm_num)
  have hWlow : (N : ℝ)⁻¹ ≤ sc eW N := by
    have h := Real.rpow_le_rpow_of_exponent_le hN1 (show (-1 : ℝ) ≤ eW by unfold eW eta; norm_num)
    rw [Real.rpow_neg_one] at h
    exact h
  have h1 : 100 * x.hh * (sc eW N) ^ ((3 : ℝ) / 2) ≤ x.bb := (hc3 N hNc x.κ).1
  have hcAb' : ∀ v : Pos, cA * x.hh * (sc eW N) ^ 2 ≤
      mx_pw x.hh x.A0 x.bb (sc eW N) v * ((sc eW N) ^ 2 + ‖v‖ ^ 2) :=
    fun v => hcAb x.hh x.A0 x.bb (sc eW N) v hh0' hA0' hb0' hWp hW1 h1
  have hvs : 0 ≤ x.vs := by
    unfold mx_Par.vs
    split_ifs
    · exact inv_nonneg.2 (by unfold Entries.Uc; exact (mx_sc_pos _ N hN0).le)
    · exact le_rfl
  have hspd := hsp f N hNsp hN2 x hx
  have hpadx := hpad f N hNpad hN2 x hx
  have hSx := hS f N hNs hN2 x hx
  have hIx := hI f N hNI hN2 x hx
  have hLx := hL f N hNL hN2 x hx
  have htH : x.t ≤ 2 * sc eH N := hpadx.2.trans hx.ready.physical.range.2
  have hcard : (x.A.card : ℝ) ≤ x.D.k := hx.data.card
  have hZz0 : 0 ≤ x.Zz := by
    unfold mx_Par.Zz
    exact div_nonneg (mul_nonneg (mul_nonneg hk0 hsc0) hs2) hh0'.le
  have hdev : ∀ j ∈ x.J, ∀ u ∈ Icc 0 x.t, ∀ U : ℝ, 0 < U → x.vs * U ≤ 8 * (N : ℝ) ^ (1 / 100000 : ℝ) →
      ‖x.X j u - x.Xb j u‖ ≤ mx_width N x.κ U := by
    intro j hj u hu U hU hvsU
    have h1' := mx_X_dev x.D (x.σ j) j (max u 0)
    rw [max_eq_left hu.1] at h1'
    have h2 := hx.pos j hj u hu U hU hvsU
    show ‖mx_X x.D (x.σ j) j (max u 0) - (x.D.bar (max u 0) j).1‖ ≤ _
    rw [max_eq_left hu.1, h1']
    exact h2
  have hVb : ∀ j ∈ x.J, ∀ u ∈ Icc 0 x.t, ‖x.V j u‖ ≤ (N : ℝ) ^ 4 / 2 := by
    intro j hj u hu
    show ‖(x.D.bar (max u 0) j).2‖ ≤ _
    rw [max_eq_left hu.1]
    exact hspd j hj u hu
  have hbox : ∀ i : Fin N, ∀ u ∈ Icc 0 x.t, ‖x.D.γ u i‖ ≤ (N : ℝ) ^ 3 := by
    intro i u hu
    have h := hx.data.box i u hu
    have e : (N : ℝ) ^ (((3 : ℕ) : ℝ)) = (N : ℝ) ^ (3 : ℕ) := by rw [Real.rpow_natCast]
    rw [e] at h
    exact h
  -- the pointwise bound
  have hpt : ∀ u ∈ Icc 0 x.t, x.Sm (x.qa M) u ≤ (x.D.k * N * (2 * x.s2 / (cA * x.hh * (sc eW N) ^ 2) *
      ((N : ℝ) ^ 192)⁻¹) + 20000 * x.s2 / x.hh * (x.D.k * (Cs * logScale N ^ ps))) +
      6 * ∑ l ∈ Finset.range (mxq_Lm N), (if mxq_cond x l then x.Sm (mxn_ql x ((2 : ℝ) ^ l * sc eWr N)) u else 0) := by
    intro u hu
    have hA1 : ∀ i ∈ x.B u, ∀ j ∈ x.J, x.qa M u i j ≤ (if (N : ℝ) ^ (1 / 100000 : ℝ) < x.vs * ‖x.vr u i j‖ then
        2 * x.s2 / (cA * x.hh * (sc eW N) ^ 2) * ((N : ℝ) ^ 192)⁻¹ else 0)
      + 20000 * x.s2 / x.hh * (if ‖x.xr u i j‖ ≤ 2 * x.pwv (x.vr u i j) then x.Gam M (x.vr u i j) else 0)
      + 6 * ∑ l ∈ Finset.range (mxq_Lm N), (if mxq_cond x l then mxn_ql x ((2 : ℝ) ^ l * sc eWr N) u i j else 0) :=
      fun i _ j hj => mxq_pt hx hN2 cA hcA hcAb' h1 hvs M hM u hu i j (hbox i u hu) hj (hVb j hj u hu)
        (fun U hU hvsU => hdev j hj u hu U hU hvsU)
    have hKA0 : 0 ≤ 2 * x.s2 / (cA * x.hh * (sc eW N) ^ 2) * ((N : ℝ) ^ 192)⁻¹ :=
      mul_nonneg (div_nonneg (by linarith) (mul_pos (mul_pos hcA hh0') (pow_pos hWp 2)).le)
        (inv_nonneg.2 (pow_nonneg hN0.le _))
    have hcardB : ∀ u' ∈ Icc 0 x.t, ((x.B u').card : ℝ) ≤ x.D.k := fun u' _ =>
      le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hcard
    have hcardJ : (x.J.card : ℝ) ≤ N := by
      exact_mod_cast (Finset.card_le_univ x.J).trans (by simp)
    have bA : ∑ i ∈ x.B u, ∑ j ∈ x.J, (if (N : ℝ) ^ (1 / 100000 : ℝ) < x.vs * ‖x.vr u i j‖ then
        2 * x.s2 / (cA * x.hh * (sc eW N) ^ 2) * ((N : ℝ) ^ 192)⁻¹ else 0) ≤
        x.D.k * N * (2 * x.s2 / (cA * x.hh * (sc eW N) ^ 2) * ((N : ℝ) ^ 192)⁻¹) := by
      calc _ ≤ ∑ i ∈ x.B u, ∑ j ∈ x.J, (2 * x.s2 / (cA * x.hh * (sc eW N) ^ 2) * ((N : ℝ) ^ 192)⁻¹) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
              split_ifs <;> linarith [hKA0]
        _ = ((x.B u).card : ℝ) * (x.J.card : ℝ) * (2 * x.s2 / (cA * x.hh * (sc eW N) ^ 2) * ((N : ℝ) ^ 192)⁻¹) := by
              simp only [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ x.D.k * N * (2 * x.s2 / (cA * x.hh * (sc eW N) ^ 2) * ((N : ℝ) ^ 192)⁻¹) := by
              apply mul_le_mul_of_nonneg_right _ hKA0
              exact mul_le_mul (hcardB u hu) hcardJ (by positivity) (by linarith)
    have bB : ∑ i ∈ x.B u, ∑ j ∈ x.J, 20000 * x.s2 / x.hh * (if ‖x.xr u i j‖ ≤ 2 * x.pwv (x.vr u i j) then
        x.Gam M (x.vr u i j) else 0) ≤ 20000 * x.s2 / x.hh * (x.D.k * (Cs * logScale N ^ ps)) := by
      have hc0 : 0 ≤ 20000 * x.s2 / x.hh := div_nonneg (by linarith) hh0'.le
      have hnear : ∀ i ∈ x.B u, ∑ j ∈ x.J, (if ‖x.xr u i j‖ ≤ 2 * x.pwv (x.vr u i j) then
          x.Gam M (x.vr u i j) else 0) ≤ Cs * logScale N ^ ps := fun i hi =>
        mxa_near x M Cs ps hN2 hspd hSx u hu (x.D.γ u i) (hbox i u hu)
      calc _ = ∑ i ∈ x.B u, 20000 * x.s2 / x.hh * ∑ j ∈ x.J, (if ‖x.xr u i j‖ ≤ 2 * x.pwv (x.vr u i j) then
            x.Gam M (x.vr u i j) else 0) := Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
        _ ≤ ∑ i ∈ x.B u, 20000 * x.s2 / x.hh * (Cs * logScale N ^ ps) :=
            Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hnear i hi) hc0
        _ = ((x.B u).card : ℝ) * (20000 * x.s2 / x.hh * (Cs * logScale N ^ ps)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ x.D.k * (20000 * x.s2 / x.hh * (Cs * logScale N ^ ps)) := by
            apply mul_le_mul_of_nonneg_right (hcardB u hu)
            exact mul_nonneg hc0 (mul_nonneg hCs.le (pow_nonneg hL0 _))
        _ = 20000 * x.s2 / x.hh * (x.D.k * (Cs * logScale N ^ ps)) := by ring
    have bC : ∑ i ∈ x.B u, ∑ j ∈ x.J, 6 * ∑ l ∈ Finset.range (mxq_Lm N), (if mxq_cond x l then
        mxn_ql x ((2 : ℝ) ^ l * sc eWr N) u i j else 0) =
        6 * ∑ l ∈ Finset.range (mxq_Lm N), (if mxq_cond x l then x.Sm (mxn_ql x ((2 : ℝ) ^ l * sc eWr N)) u else 0) := by
      calc _ = 6 * ∑ i ∈ x.B u, ∑ j ∈ x.J, ∑ l ∈ Finset.range (mxq_Lm N), (if mxq_cond x l then
            mxn_ql x ((2 : ℝ) ^ l * sc eWr N) u i j else 0) := by simp only [Finset.mul_sum]
        _ = 6 * ∑ l ∈ Finset.range (mxq_Lm N), ∑ i ∈ x.B u, ∑ j ∈ x.J, (if mxq_cond x l then
            mxn_ql x ((2 : ℝ) ^ l * sc eWr N) u i j else 0) := by
            rw [mxq_swap3 (x.B u) x.J (Finset.range (mxq_Lm N))
              (fun i j l => if mxq_cond x l then mxn_ql x ((2 : ℝ) ^ l * sc eWr N) u i j else 0)]
        _ = _ := by
            congr 1
            refine Finset.sum_congr rfl fun l _ => ?_
            by_cases hc : mxq_cond x l <;> simp [hc, mx_Par.Sm]
    have hsplit := Finset.sum_le_sum fun i (hi : i ∈ x.B u) => Finset.sum_le_sum fun j (hj : j ∈ x.J) => hA1 i hi j hj
    simp only [Finset.sum_add_distrib] at hsplit
    unfold mx_Par.Sm at bC ⊢
    linarith [hsplit, bA, bB, bC]
  -- final assembly
  have ht0 : 0 ≤ x.t := hx.tpos.le
  have htH : x.t ≤ 2 * sc eH N := hpadx.2.trans hx.ready.physical.range.2
  have hL1' : (1 : ℝ) ≤ logScale N := hL1
  have hIsm : IntervalIntegrable (fun u => x.Sm (x.qa M) u) volume 0 x.t := by
    have e : (fun u => x.Sm (x.qa M) u) = fun u => ∑ j ∈ x.J, ∑ i ∈ x.B u, x.qa M u i j := by
      funext u; unfold mx_Par.Sm; exact Finset.sum_comm
    rw [e]
    have h := IntervalIntegrable.sum (μ := volume) (a := 0) (b := x.t) x.J (fun j hj => (hIx j hj).2.2)
    simpa only [Finset.sum_fn] using h
  have hGint : ∀ l ∈ Finset.range (mxq_Lm N), IntervalIntegrable (fun u => if mxq_cond x l then
      x.Sm (mxn_ql x ((2 : ℝ) ^ l * sc eWr N)) u else 0) volume 0 x.t := by
    intro l _
    by_cases hc : mxq_cond x l
    · simp only [if_pos hc]; exact mxq_ql_int hx hpadx.1 _
    · simp only [if_neg hc]; exact intervalIntegrable_const
  have hlev_l : ∀ l ∈ Finset.range (mxq_Lm N), (∫ u in (0 : ℝ)..x.t, (if mxq_cond x l then
      x.Sm (mxn_ql x ((2 : ℝ) ^ l * sc eWr N)) u else 0)) ≤ CL * logScale N ^ pL * x.Zz := by
    intro l _
    by_cases hc : mxq_cond x l
    · simp only [if_pos hc]
      exact hLx l hc.1 hc.2.1 hc.2.2
    · simp only [if_neg hc, intervalIntegral.integral_zero]
      exact mul_nonneg (mul_nonneg hCL.le (pow_nonneg hL0 _)) hZz0
  have hQP : logScale N ^ ps ≤ logScale N ^ (ps + pL + 1) :=
    pow_le_pow_right₀ hL1' (by omega)
  have hRP : logScale N ^ pL * logScale N ≤ logScale N ^ (ps + pL + 1) := by
    rw [← pow_succ]; exact pow_le_pow_right₀ hL1' (by omega)
  have hP1 : 1 ≤ logScale N ^ (ps + pL + 1) := one_le_pow₀ hL1'
  have hCn0 : 0 < (4 - eWr) / Real.log 2 := div_pos (by unfold eWr eta; norm_num) (Real.log_pos (by norm_num))
  have hLm : ((mxq_Lm N : ℕ) : ℝ) ≤ ((4 - eWr) / Real.log 2 + 2) * logScale N := by
    unfold mxq_Lm
    push_cast
    have hnn : 0 ≤ (4 - eWr) / Real.log 2 * logScale N := mul_nonneg hCn0.le hL0
    have := Nat.floor_le hnn
    nlinarith
  have hGsum : IntervalIntegrable (fun u => ∑ l ∈ Finset.range (mxq_Lm N), (if mxq_cond x l then
      x.Sm (mxn_ql x ((2 : ℝ) ^ l * sc eWr N)) u else 0)) volume 0 x.t := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum _ hGint
  have hmono : ∫ u in (0 : ℝ)..x.t, x.Sm (x.qa M) u ≤ ∫ u in (0 : ℝ)..x.t,
      (x.D.k * N * (2 * x.s2 / (cA * x.hh * (sc eW N) ^ 2) * ((N : ℝ) ^ 192)⁻¹) +
        20000 * x.s2 / x.hh * (x.D.k * (Cs * logScale N ^ ps)) +
        6 * ∑ l ∈ Finset.range (mxq_Lm N), (if mxq_cond x l then
          x.Sm (mxn_ql x ((2 : ℝ) ^ l * sc eWr N)) u else 0)) := by
    apply intervalIntegral.integral_mono_on ht0 hIsm
    · exact (intervalIntegrable_const.add (hGsum.const_mul 6))
    · intro u hu; exact hpt u hu
  have hsumI : ∫ u in (0 : ℝ)..x.t, (∑ l ∈ Finset.range (mxq_Lm N), (if mxq_cond x l then
      x.Sm (mxn_ql x ((2 : ℝ) ^ l * sc eWr N)) u else 0)) =
      ∑ l ∈ Finset.range (mxq_Lm N), ∫ u in (0 : ℝ)..x.t, (if mxq_cond x l then
      x.Sm (mxn_ql x ((2 : ℝ) ^ l * sc eWr N)) u else 0) := by
    exact intervalIntegral.integral_finsetSum hGint
  have hsplit_int : ∫ u in (0 : ℝ)..x.t,
      (x.D.k * N * (2 * x.s2 / (cA * x.hh * (sc eW N) ^ 2) * ((N : ℝ) ^ 192)⁻¹) +
        20000 * x.s2 / x.hh * (x.D.k * (Cs * logScale N ^ ps)) +
        6 * ∑ l ∈ Finset.range (mxq_Lm N), (if mxq_cond x l then
          x.Sm (mxn_ql x ((2 : ℝ) ^ l * sc eWr N)) u else 0))
      = (x.D.k * N * (2 * x.s2 / (cA * x.hh * (sc eW N) ^ 2) * ((N : ℝ) ^ 192)⁻¹) +
        20000 * x.s2 / x.hh * (x.D.k * (Cs * logScale N ^ ps))) * x.t +
        6 * ∑ l ∈ Finset.range (mxq_Lm N), ∫ u in (0 : ℝ)..x.t, (if mxq_cond x l then
          x.Sm (mxn_ql x ((2 : ℝ) ^ l * sc eWr N)) u else 0) := by
    rw [intervalIntegral.integral_add intervalIntegrable_const (hGsum.const_mul 6),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hsumI]
    simp only [smul_eq_mul, sub_zero]
    ring
  have hsum_le : ∑ l ∈ Finset.range (mxq_Lm N), ∫ u in (0 : ℝ)..x.t, (if mxq_cond x l then
      x.Sm (mxn_ql x ((2 : ℝ) ^ l * sc eWr N)) u else 0) ≤
      (mxq_Lm N : ℝ) * (CL * logScale N ^ pL * x.Zz) := by
    calc _ ≤ ∑ l ∈ Finset.range (mxq_Lm N), (CL * logScale N ^ pL * x.Zz) :=
          Finset.sum_le_sum hlev_l
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hKA0 : 0 ≤ x.D.k * N * (2 * x.s2 / (cA * x.hh * (sc eW N) ^ 2) * ((N : ℝ) ^ 192)⁻¹) :=
    mul_nonneg (mul_nonneg hk0 hN0.le) (mul_nonneg (div_nonneg (by linarith)
      (mul_pos (mul_pos hcA hh0') (pow_pos hWp 2)).le) (inv_nonneg.2 (pow_nonneg hN0.le _)))
  have hT := mxq_term1 hN1 hWlow hcA hh0' hs2 hk0 hsc0 hWp
  have hA1 : x.D.k * N * (2 * x.s2 / (cA * x.hh * (sc eW N) ^ 2) * ((N : ℝ) ^ 192)⁻¹) * x.t ≤
      4 / cA * x.Zz := by
    have h1 := mul_le_mul_of_nonneg_left htH hKA0
    have e : x.Zz = x.D.k * sc eH N * x.s2 / x.hh := rfl
    rw [e]
    nlinarith [hT, h1]
  have hB0 : 0 ≤ 20000 * x.s2 / x.hh * (x.D.k * (Cs * logScale N ^ ps)) :=
    mul_nonneg (div_nonneg (by linarith) hh0'.le) (mul_nonneg hk0 (mul_nonneg hCs.le (pow_nonneg hL0 _)))
  have hB1 : 20000 * x.s2 / x.hh * (x.D.k * (Cs * logScale N ^ ps)) * x.t ≤
      40000 * Cs * logScale N ^ ps * x.Zz := by
    have h1 := mul_le_mul_of_nonneg_left htH hB0
    have e : x.Zz = x.D.k * sc eH N * x.s2 / x.hh := rfl
    rw [e]
    calc 20000 * x.s2 / x.hh * (x.D.k * (Cs * logScale N ^ ps)) * x.t
        ≤ 20000 * x.s2 / x.hh * (x.D.k * (Cs * logScale N ^ ps)) * (2 * sc eH N) := h1
      _ = 40000 * Cs * logScale N ^ ps * (x.D.k * sc eH N * x.s2 / x.hh) := by ring
  have hB2 : 40000 * Cs * logScale N ^ ps * x.Zz ≤ 40000 * Cs * logScale N ^ (ps + pL + 1) * x.Zz := by
    have hc : 0 ≤ 40000 * Cs * x.Zz := mul_nonneg (by positivity) hZz0
    nlinarith [mul_le_mul_of_nonneg_left hQP hc]
  have hC1 : (mxq_Lm N : ℝ) * (CL * logScale N ^ pL * x.Zz) ≤
      ((4 - eWr) / Real.log 2 + 2) * CL * logScale N ^ (ps + pL + 1) * x.Zz := by
    have hnn : 0 ≤ CL * logScale N ^ pL * x.Zz :=
      mul_nonneg (mul_nonneg hCL.le (pow_nonneg hL0 _)) hZz0
    have h1 := mul_le_mul_of_nonneg_right hLm hnn
    have hc : 0 ≤ ((4 - eWr) / Real.log 2 + 2) * CL * x.Zz := mul_nonneg (mul_nonneg (by linarith) hCL.le) hZz0
    have h2 := mul_le_mul_of_nonneg_left hRP hc
    nlinarith [h1, h2]
  have hA2 : 4 / cA * x.Zz ≤ 4 / cA * logScale N ^ (ps + pL + 1) * x.Zz := by
    have hc : 0 ≤ 4 / cA * x.Zz := mul_nonneg (by positivity) hZz0
    have h := mul_le_mul_of_nonneg_left hP1 hc
    linarith [h]
  have hZP : 0 ≤ logScale N ^ (ps + pL + 1) * x.Zz := mul_nonneg (pow_nonneg hL0 _) hZz0
  have h6 : 6 * ∑ l ∈ Finset.range (mxq_Lm N), ∫ u in (0 : ℝ)..x.t, (if mxq_cond x l then
      x.Sm (mxn_ql x ((2 : ℝ) ^ l * sc eWr N)) u else 0) ≤
      6 * ((mxq_Lm N : ℝ) * (CL * logScale N ^ pL * x.Zz)) :=
    mul_le_mul_of_nonneg_left hsum_le (by norm_num)
  have hfin := hmono.trans_eq hsplit_int
  unfold mx_Par.Ann
  linarith [hfin, h6, hA1, hA2, hB1, hB2, hC1, hZP, hP1]

end ChaosF.Proofs
