module

public import ChaosF.Section3.Proofs.MxAnnC1

/-! # Part F, Section 3: pointwise bound of the annular summand `qa` (prefix `mxq_`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

lemma mxq_gam_small {Nr vs W : ℝ} {M : ℕ} {v : Pos} (hM : 10 ^ 7 ≤ M) (hN1 : 1 ≤ Nr) (hvs : 0 ≤ vs)
    (hbig : Nr ^ (1 / 100000 : ℝ) < vs * ‖v‖) : mx_Gam vs W M v ≤ (Nr ^ 200)⁻¹ := by
  have hN0 : 0 < Nr := by linarith
  have hM' : (10 : ℝ) ^ 7 ≤ (M : ℝ) := by exact_mod_cast hM
  have hB2 : Nr ^ (200 : ℕ) ≤ (Nr ^ (1 / 100000 : ℝ)) ^ (2 * M) := by
    calc Nr ^ (200 : ℕ) = Nr ^ ((200 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ Nr ^ ((1 / 100000 : ℝ) * ((2 * M : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith)
      _ = (Nr ^ (1 / 100000 : ℝ)) ^ (2 * M) := by
          rw [← Real.rpow_natCast (Nr ^ (1 / 100000 : ℝ)), ← Real.rpow_mul hN0.le]
  have hB1 : (Nr ^ (1 / 100000 : ℝ)) ^ (2 * M) ≤ (vs * ‖v‖) ^ (2 * M) :=
    pow_le_pow_left₀ (Real.rpow_nonneg hN0.le _) hbig.le _
  have hG : (vs * ‖v‖) ^ (2 * M) ≤ (1 + vs ^ 2 * (W ^ 2 + ‖v‖ ^ 2)) ^ M := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity)
      (by nlinarith [mul_nonneg (sq_nonneg vs) (sq_nonneg W)]) M
  unfold mx_Gam
  exact inv_anti₀ (pow_pos hN0 200) ((hB2.trans hB1).trans hG)

lemma mxq_ql_nonneg {N : ℕ} (x : mx_Par N) (U u : ℝ) (i j : Fin N) (hs2 : 0 ≤ x.s2)
    (hw : 0 ≤ mx_width N x.κ U) : 0 ≤ mxn_ql x U u i j := by
  unfold mxn_ql
  refine mul_nonneg (div_nonneg hs2 (by linarith)) ?_
  split_ifs <;> norm_num

lemma mxq_width_nonneg {hh A0 bb U : ℝ} (hh0 : 0 ≤ hh) (hA : 0 ≤ A0) (hb : 0 ≤ bb) (hU : 0 ≤ U) :
    0 ≤ min hh (A0 + bb / min 1 (U ^ ((3 : ℝ) / 2))) :=
  le_min hh0 (add_nonneg hA (div_nonneg hb (le_min zero_le_one (Real.rpow_nonneg hU _))))

lemma mxq_swap3 {N : ℕ} (B J : Finset (Fin N)) (L : Finset ℕ) (g : Fin N → Fin N → ℕ → ℝ) :
    ∑ i ∈ B, ∑ j ∈ J, ∑ l ∈ L, g i j l = ∑ l ∈ L, ∑ i ∈ B, ∑ j ∈ J, g i j l := by
  calc ∑ i ∈ B, ∑ j ∈ J, ∑ l ∈ L, g i j l = ∑ i ∈ B, ∑ l ∈ L, ∑ j ∈ J, g i j l :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ l ∈ L, ∑ i ∈ B, ∑ j ∈ J, g i j l := Finset.sum_comm

/-- The number of dyadic levels used. -/
noncomputable def mxq_Lm (N : ℕ) : ℕ := ⌊(4 - eWr) / Real.log 2 * logScale N⌋₊ + 1

/-- The level conditions of `mxd_AnnLevelStmt`. -/
def mxq_cond {N : ℕ} (x : mx_Par N) (l : ℕ) : Prop :=
  (2 : ℝ) ^ l * sc eWr N ≤ (N : ℝ) ^ 5 ∧ x.vs * ((2 : ℝ) ^ l * sc eWr N) ≤ 8 * (N : ℝ) ^ (1 / 100000 : ℝ) ∧
    2000 * mx_width N x.κ ((2 : ℝ) ^ l * sc eWr N) < x.hh

set_option maxHeartbeats 700000 in
/-- **The pointwise bound** of the summand `qa` (one source `j`, one current particle `i`, one time `u`). -/
lemma mxq_pt {ζ : ℝ → ℝ} {T pad Cf cf : ℝ} {m₀ m₁ : ℕ} {K CR CE C₀ : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ}
    {x : mx_Par N} (hx : mx_Hyp ζ T pad Cf cf m₀ m₁ K CR CE C₀ f x) (hN2 : 2 ≤ N)
    (cA : ℝ) (hcA : 0 < cA)
    (hcAb : ∀ v : Pos, cA * x.hh * (sc eW N) ^ 2 ≤ mx_pw x.hh x.A0 x.bb (sc eW N) v * ((sc eW N) ^ 2 + ‖v‖ ^ 2))
    (h1 : 100 * x.hh * (sc eW N) ^ ((3 : ℝ) / 2) ≤ x.bb) (hvs : 0 ≤ x.vs)
    (M : ℕ) (hM : 10 ^ 7 ≤ M) (u : ℝ) (hu : u ∈ Icc 0 x.t) (i j : Fin N)
    (hi : ‖x.D.γ u i‖ ≤ (N : ℝ) ^ 3) (hj : j ∈ x.J) (hV : ‖x.V j u‖ ≤ (N : ℝ) ^ 4 / 2)
    (hdev : ∀ U : ℝ, 0 < U → x.vs * U ≤ 8 * (N : ℝ) ^ (1 / 100000 : ℝ) →
      ‖x.X j u - x.Xb j u‖ ≤ mx_width N x.κ U) :
    x.qa M u i j ≤ (if (N : ℝ) ^ (1 / 100000 : ℝ) < x.vs * ‖x.vr u i j‖ then
        2 * x.s2 / (cA * x.hh * (sc eW N) ^ 2) * ((N : ℝ) ^ 192)⁻¹ else 0)
      + 20000 * x.s2 / x.hh * (if ‖x.xr u i j‖ ≤ 2 * x.pwv (x.vr u i j) then x.Gam M (x.vr u i j) else 0)
      + 6 * ∑ l ∈ Finset.range (mxq_Lm N), (if mxq_cond x l then mxn_ql x ((2 : ℝ) ^ l * sc eWr N) u i j else 0) := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hWp : 0 < sc eW N := mx_sc_pos _ N hN0
  have hWrp : 0 < sc eWr N := mx_sc_pos _ N hN0
  have hW1 : sc eW N ≤ 1 := by
    unfold sc; exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by unfold eW eta; norm_num)
  have hWrW : sc eWr N ≤ sc eW N := by
    unfold sc; exact Real.rpow_le_rpow_of_exponent_le hN1 (by unfold eWr eW eta; norm_num)
  obtain ⟨hh0, hA0, hb0⟩ := mxi_hh_facts N hN0 x.κ
  have hh0' : 0 < x.hh := hh0
  have hA0' : 0 ≤ x.A0 := hA0
  have hb0' : 0 < x.bb := hb0
  have hε : 0 < x.D.ε := hx.data.pos.2.1
  have hs2 : 0 ≤ x.s2 := div_nonneg (by unfold charge; positivity) hε.le
  have hk : (1 : ℝ) ≤ x.D.k := hx.data.pos.2.2.1
  have hΓ0 : 0 ≤ x.Gam M (x.vr u i j) := (mx_Gam_pos hWp hvs M _).le
  have hpwpos : 0 < x.pwv (x.vr u i j) := mx_pw_pos _ _ _ _ hh0' hA0' hb0' hWp _
  have hg2 : ‖(x.D.γ u i).2‖ ≤ (N : ℝ) ^ 3 := (norm_snd_le _).trans hi
  have hpN : ‖x.vr u i j‖ ≤ (N : ℝ) ^ 4 := by
    have h := norm_sub_le (x.D.γ u i).2 (x.V j u)
    have h3 : (N : ℝ) ^ 3 + (N : ℝ) ^ 4 / 2 ≤ (N : ℝ) ^ 4 := by nlinarith [pow_pos hN0 3]
    show ‖(x.D.γ u i).2 - x.V j u‖ ≤ _
    linarith
  -- the three values
  have hTA0 : 0 ≤ (if (N : ℝ) ^ (1 / 100000 : ℝ) < x.vs * ‖x.vr u i j‖ then
        2 * x.s2 / (cA * x.hh * (sc eW N) ^ 2) * ((N : ℝ) ^ 192)⁻¹ else 0) := by
    split_ifs
    · have : 0 < cA * x.hh * (sc eW N) ^ 2 := by positivity
      exact mul_nonneg (div_nonneg (by linarith) this.le) (by positivity)
    · exact le_rfl
  have hTB0 : 0 ≤ 20000 * x.s2 / x.hh * (if ‖x.xr u i j‖ ≤ 2 * x.pwv (x.vr u i j) then
        x.Gam M (x.vr u i j) else 0) :=
    mul_nonneg (div_nonneg (by linarith) hh0'.le) (by split_ifs <;> linarith)
  have hTC0 : 0 ≤ 6 * ∑ l ∈ Finset.range (mxq_Lm N), (if mxq_cond x l then
        mxn_ql x ((2 : ℝ) ^ l * sc eWr N) u i j else 0) := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun l _ => ?_)
    split_ifs
    · exact mxq_ql_nonneg x ((2 : ℝ) ^ l * sc eWr N) u i j hs2
        (mxq_width_nonneg (U := (2 : ℝ) ^ l * sc eWr N) hh0'.le hA0' hb0'.le
          (mul_nonneg (by positivity) hWrp.le))
    · exact le_rfl
  -- the summand as the product of the weight and the indicator
  have hqa : x.qa M u i j = x.s2 * x.Gam M (x.vr u i j) / x.pwv (x.vr u i j) *
      (if x.pwv (x.vr u i j) ≤ ‖x.xr u i j‖ ∧ ‖x.xr u i j‖ ≤ 2 * x.pwv (x.vr u i j) then 1 else 0) := rfl
  have hcpos : 0 < cA * x.hh * (sc eW N) ^ 2 := mul_pos (mul_pos hcA hh0') (pow_pos hWp 2)
  have hnn : ∀ l : ℕ, 0 ≤ (if mxq_cond x l then mxn_ql x ((2 : ℝ) ^ l * sc eWr N) u i j else 0) := by
    intro l
    split_ifs
    · exact mxq_ql_nonneg x _ u i j hs2 (mxq_width_nonneg (U := (2 : ℝ) ^ l * sc eWr N) hh0'.le hA0'
        hb0'.le (mul_nonneg (by positivity) hWrp.le))
    · exact le_rfl
  have hTC0' : 0 ≤ 6 * ∑ l ∈ Finset.range (mxq_Lm N), (if mxq_cond x l then
      mxn_ql x ((2 : ℝ) ^ l * sc eWr N) u i j else 0) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun l _ => hnn l)
  have hlb : cA * x.hh * (sc eW N) ^ 2 ≤ x.pwv (x.vr u i j) * ((sc eW N) ^ 2 + ‖x.vr u i j‖ ^ 2) :=
    hcAb (x.vr u i j)
  have hpwlb : min x.hh (x.A0 + x.bb / min 1 ((max (sc eWr N) ‖x.vr u i j‖) ^ ((3 : ℝ) / 2))) ≤
      x.pwv (x.vr u i j) := mxq_pw_lb (x.vr u i j) hh0' hA0' hb0' hWp hW1 hWrp hWrW h1
  have hΓ1 : x.Gam M (x.vr u i j) ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀
    (by nlinarith [mul_nonneg (sq_nonneg x.vs) (add_nonneg (sq_nonneg (sc eW N)) (sq_nonneg ‖x.vr u i j‖))]))
  have hpN' : ‖x.vr u i j‖ ≤ (N : ℝ) ^ 4 := hpN
  set p := ‖x.vr u i j‖ with hp
  set ξ := ‖x.xr u i j‖ with hξ
  set pw := x.pwv (x.vr u i j) with hpw
  set Γ := x.Gam M (x.vr u i j) with hΓ
  have hξdef : ξ = ‖(x.D.γ u i).1 - x.X j u‖ := rfl
  rw [hqa]
  by_cases hA : (N : ℝ) ^ (1 / 100000 : ℝ) < x.vs * p
  · rw [if_pos hA]
    have hΓsm : Γ ≤ ((N : ℝ) ^ 200)⁻¹ := mxq_gam_small hM hN1 hvs hA
    have hinv : 1 / pw ≤ ((sc eW N) ^ 2 + p ^ 2) / (cA * x.hh * (sc eW N) ^ 2) := by
      rw [div_le_div_iff₀ hpwpos hcpos]; nlinarith [hlb]
    have hsq : (sc eW N) ^ 2 + p ^ 2 ≤ 2 * (N : ℝ) ^ 8 := by
      have hp2 : p ^ 2 ≤ ((N : ℝ) ^ 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hpN' 2
      have hW2 : (sc eW N) ^ 2 ≤ 1 := by nlinarith
      have h8 : (1 : ℝ) ≤ (N : ℝ) ^ 8 := one_le_pow₀ hN1
      nlinarith
    have hKA : x.s2 * Γ / pw ≤ 2 * x.s2 / (cA * x.hh * (sc eW N) ^ 2) * ((N : ℝ) ^ 192)⁻¹ := by
      calc x.s2 * Γ / pw = (x.s2 * Γ) * (1 / pw) := by ring
        _ ≤ (x.s2 * ((N : ℝ) ^ 200)⁻¹) * (((sc eW N) ^ 2 + p ^ 2) / (cA * x.hh * (sc eW N) ^ 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hΓsm hs2) hinv (one_div_pos.2 hpwpos).le
              (mul_nonneg hs2 (by positivity))
        _ ≤ (x.s2 * ((N : ℝ) ^ 200)⁻¹) * ((2 * (N : ℝ) ^ 8) / (cA * x.hh * (sc eW N) ^ 2)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq hcpos.le) (mul_nonneg hs2 (by positivity))
        _ = 2 * x.s2 / (cA * x.hh * (sc eW N) ^ 2) * ((N : ℝ) ^ 192)⁻¹ := by
            field_simp
    have hqa' : x.s2 * Γ / pw * (if pw ≤ ξ ∧ ξ ≤ 2 * pw then 1 else 0) ≤ x.s2 * Γ / pw := by
      split_ifs <;> simp [div_nonneg (mul_nonneg hs2 hΓ0) hpwpos.le]
    linarith [hqa', hKA, hTB0, hTC0']
  · rw [if_neg hA, zero_add]
    by_cases hB : x.hh ≤ 20000 * min x.hh (x.A0 + x.bb / min 1 ((max (sc eWr N) p) ^ ((3 : ℝ) / 2)))
    · have hinvB : 1 / pw ≤ 20000 / x.hh := by
        rw [div_le_div_iff₀ hpwpos hh0']; nlinarith [hpwlb, hB]
      have hqB : x.s2 * Γ / pw * (if pw ≤ ξ ∧ ξ ≤ 2 * pw then 1 else 0) ≤
          20000 * x.s2 / x.hh * (if ξ ≤ 2 * pw then Γ else 0) := by
        by_cases hc : pw ≤ ξ ∧ ξ ≤ 2 * pw
        · rw [if_pos hc, if_pos hc.2, mul_one]
          calc x.s2 * Γ / pw = (x.s2 * Γ) * (1 / pw) := by ring
            _ ≤ (x.s2 * Γ) * (20000 / x.hh) := mul_le_mul_of_nonneg_left hinvB (mul_nonneg hs2 hΓ0)
            _ = 20000 * x.s2 / x.hh * Γ := by ring
        · rw [if_neg hc, mul_zero]
          exact mul_nonneg (div_nonneg (by linarith) hh0'.le) (by split_ifs <;> linarith)
      linarith [hqB, hTC0']
    · have hBn : 20000 * min x.hh (x.A0 + x.bb / min 1 ((max (sc eWr N) p) ^ ((3 : ℝ) / 2))) < x.hh :=
        not_le.1 hB
      have hpW : sc eWr N ≤ p := by
        by_contra hlt
        rw [not_le] at hlt
        apply hB
        have hm : max (sc eWr N) p = sc eWr N := max_eq_left hlt.le
        rw [hm]
        have := mxq_wid_Wr hh0' hWrp hWrW hA0' hb0' h1 hWp
        linarith
      have hWDp : min x.hh (x.A0 + x.bb / min 1 ((max (sc eWr N) p) ^ ((3 : ℝ) / 2))) =
          min x.hh (x.A0 + x.bb / min 1 (p ^ ((3 : ℝ) / 2))) := by rw [max_eq_right hpW]
      rw [hWDp] at hBn hpwlb
      obtain ⟨n, hn1, hn2⟩ := mxq_levels hWrp hpW
      have hU0 : 0 < (2 : ℝ) ^ n * sc eWr N := mul_pos (by positivity) hWrp
      have hUp : (2 : ℝ) ^ n * sc eWr N ≤ p := hn1
      have hp2U : p < 2 * ((2 : ℝ) ^ n * sc eWr N) := by
        have e : (2 : ℝ) ^ (n + 1) * sc eWr N = 2 * ((2 : ℝ) ^ n * sc eWr N) := by ring
        linarith [hn2, e]
      have hcmp := mxq_wid_cmp (hh := x.hh) (A0 := x.A0) (bb := x.bb) hh0'.le hA0' hb0' hU0 hUp hp2U
      have hwU_le : mx_width N x.κ ((2 : ℝ) ^ n * sc eWr N) ≤
          3 * min x.hh (x.A0 + x.bb / min 1 (p ^ ((3 : ℝ) / 2))) := hcmp
      have hwU0 : 0 < mx_width N x.κ ((2 : ℝ) ^ n * sc eWr N) :=
        lt_min hh0' (add_pos_of_nonneg_of_pos hA0' (div_pos hb0' (lt_min one_pos
          (Real.rpow_pos_of_pos hU0 _))))
      have hcond : mxq_cond x n := by
        refine ⟨le_trans hn1 (le_trans hpN' (pow_le_pow_right₀ hN1 (by norm_num))), ?_, ?_⟩
        · have := mul_le_mul_of_nonneg_left hn1 hvs
          linarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ N) (1 / 100000 : ℝ)]
        · linarith
      have hmem : n ∈ Finset.range (mxq_Lm N) := Finset.mem_range.2 (by
        unfold mxq_Lm
        exact Nat.lt_succ_of_le (Nat.le_floor (mxq_levcount hN2 n (hn1.trans hpN'))))
      have hsing : (if mxq_cond x n then mxn_ql x ((2 : ℝ) ^ n * sc eWr N) u i j else 0) ≤
          ∑ l ∈ Finset.range (mxq_Lm N), (if mxq_cond x l then mxn_ql x ((2 : ℝ) ^ l * sc eWr N) u i j else 0) :=
        Finset.single_le_sum (f := fun l => if mxq_cond x l then mxn_ql x ((2 : ℝ) ^ l * sc eWr N) u i j else 0)
          (fun l _ => hnn l) hmem
      rw [if_pos hcond] at hsing
      have hqC : x.s2 * Γ / pw * (if pw ≤ ξ ∧ ξ ≤ 2 * pw then 1 else 0) ≤
          6 * mxn_ql x ((2 : ℝ) ^ n * sc eWr N) u i j := by
        by_cases hc : pw ≤ ξ ∧ ξ ≤ 2 * pw
        · rw [if_pos hc, mul_one]
          have hpw40 : pw ≤ 40 * mx_width N x.κ ((2 : ℝ) ^ n * sc eWr N) :=
            mx_pw_upper40 x.hh x.A0 x.bb (sc eW N) ((2 : ℝ) ^ n * sc eWr N) (x.vr u i j) hh0' hA0' hb0' hWp
              hU0 (by linarith) (by linarith)
          have hdevU := hdev ((2 : ℝ) ^ n * sc eWr N) hU0 hcond.2.1
          have hsplit : (x.D.γ u i).1 - x.Xb j u = ((x.D.γ u i).1 - x.X j u) + (x.X j u - x.Xb j u) := by abel
          have hnorm := norm_add_le ((x.D.γ u i).1 - x.X j u) (x.X j u - x.Xb j u)
          have hlev : ‖(x.D.γ u i).1 - x.Xb j u‖ ≤ 96 * mx_width N x.κ ((2 : ℝ) ^ n * sc eWr N) := by
            rw [hsplit]; linarith [hnorm, hξdef, hdevU, hc.2, hpw40]
          have h13 : 1 / pw ≤ 3 / mx_width N x.κ ((2 : ℝ) ^ n * sc eWr N) := by
            rw [div_le_div_iff₀ hpwpos hwU0]; linarith [hwU_le, hpwlb]
          have hw3 : x.s2 * Γ / pw ≤ 3 * x.s2 / mx_width N x.κ ((2 : ℝ) ^ n * sc eWr N) := by
            calc x.s2 * Γ / pw = (x.s2 * Γ) * (1 / pw) := by ring
              _ ≤ (x.s2 * Γ) * (3 / mx_width N x.κ ((2 : ℝ) ^ n * sc eWr N)) :=
                  mul_le_mul_of_nonneg_left h13 (mul_nonneg hs2 hΓ0)
              _ ≤ (x.s2 * 1) * (3 / mx_width N x.κ ((2 : ℝ) ^ n * sc eWr N)) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΓ1 hs2) (by positivity)
              _ = 3 * x.s2 / mx_width N x.κ ((2 : ℝ) ^ n * sc eWr N) := by ring
          have hmx : mxn_ql x ((2 : ℝ) ^ n * sc eWr N) u i j =
              x.s2 / (2 * mx_width N x.κ ((2 : ℝ) ^ n * sc eWr N)) := by
            unfold mxn_ql
            rw [if_pos ⟨hlev, by linarith, hp2U.le⟩, mul_one]
          rw [hmx]
          calc x.s2 * Γ / pw ≤ 3 * x.s2 / mx_width N x.κ ((2 : ℝ) ^ n * sc eWr N) := hw3
            _ = 6 * (x.s2 / (2 * mx_width N x.κ ((2 : ℝ) ^ n * sc eWr N))) := by field_simp; ring
        · rw [if_neg hc, mul_zero]
          exact mul_nonneg (by norm_num) (mxq_ql_nonneg x _ u i j hs2
            (mxq_width_nonneg (U := (2 : ℝ) ^ n * sc eWr N) hh0'.le hA0' hb0'.le (mul_nonneg (by positivity) hWrp.le)))
      linarith [hqC, hsing, hTB0]


/-- The constant bookkeeping: `2 sH k N KA ≤ (4/cA) Zz` with `Zz = k sH s2/hh`. -/
lemma mxq_term1 {N : ℝ} {W cA hh s2 k sH : ℝ} (hN1 : 1 ≤ N) (hW : N⁻¹ ≤ W) (hcA : 0 < cA) (hh0 : 0 < hh)
    (hs2 : 0 ≤ s2) (hk : 0 ≤ k) (hsH : 0 ≤ sH) (hWp : 0 < W) :
    2 * sH * (k * N * (2 * s2 / (cA * hh * W ^ 2) * (N ^ 192)⁻¹)) ≤ 4 / cA * (k * sH * s2 / hh) := by
  have hN0 : 0 < N := by linarith
  have hsq : N ≤ N ^ 192 * W ^ 2 := by
    have h1 : N⁻¹ ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (by positivity) hW 2
    have h2 : N ^ 192 * N⁻¹ ^ 2 = N ^ 190 := by field_simp
    have h3 : N ≤ N ^ 190 := by
      calc N = N ^ 1 := (pow_one N).symm
        _ ≤ N ^ 190 := pow_le_pow_right₀ hN1 (by norm_num)
    nlinarith [pow_pos hN0 192]
  have hq : N / (N ^ 192 * W ^ 2) ≤ 1 := div_le_one_of_le₀ hsq (by positivity)
  have e : 2 * sH * (k * N * (2 * s2 / (cA * hh * W ^ 2) * (N ^ 192)⁻¹)) =
      4 / cA * (k * sH * s2 / hh) * (N / (N ^ 192 * W ^ 2)) := by
    field_simp
    ring
  rw [e]
  have hpos : 0 ≤ 4 / cA * (k * sH * s2 / hh) := by
    apply mul_nonneg (div_nonneg (by norm_num) hcA.le)
    exact div_nonneg (mul_nonneg (mul_nonneg hk hsH) hs2) hh0.le
  nlinarith

