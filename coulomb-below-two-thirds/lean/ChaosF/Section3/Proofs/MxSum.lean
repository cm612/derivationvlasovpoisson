module

public import ChaosF.Section3.Proofs.MxDefs
public import ChaosF.Section3.Proofs.MxCntB
public import ChaosF.Section3.Proofs.MxNum
public import ChaosF.Section3.Proofs.VisitCounts

/-! # Part F, Section 3: the count of the sources at a point (`mxd_sum`, FILE MxSum, prefix `mxs_`)

The sum over the sources `j` of the speed weight `Γ(v_j)`, over the sources whose position is within the
pair width of `q.1` and whose speed is at most `N⁴`, is bounded by a power of the logarithm: fast sources
(`vs ‖v_j‖ > N^δ`) give at most `N^{-2}` each, the others are counted by `mx_c2`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

lemma mxs_sc_mono (N : ℕ) (hN : 1 ≤ N) {a b : ℝ} (h : a ≤ b) : sc a N ≤ sc b N := by
  unfold sc
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) h

lemma mxs_width_nonneg (N : ℕ) (κ : Cls) {U : ℝ} (hU : 0 < U) : 0 ≤ mx_width N κ U := by
  obtain ⟨h1, h2, h3⟩ := mx_w_data N κ
  unfold mx_width
  exact le_min h1 (add_nonneg h2 (div_nonneg h3 (le_min zero_le_one (Real.rpow_nonneg hU.le _))))

lemma mxs_vs_nonneg {N : ℕ} (hN : 2 ≤ N) (x : mx_Par N) : 0 ≤ x.vs := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  unfold mx_Par.vs
  split_ifs with hr
  · exact inv_nonneg.2 (le_of_lt (mx_sc_pos _ N hNp))
  · exact le_rfl

lemma mxs_vs_Wr (N : ℕ) (hN : 2 ≤ N) (x : mx_Par N) (hg1 : cStar ≤ x.g) (hg2 : x.g ≤ EStar) :
    x.vs * sc eWr N ≤ 1 := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  unfold mx_Par.vs
  split_ifs with hr
  · have hpos : 0 < Entries.Uc N false x.g := mx_sc_pos _ N hNp
    rw [inv_mul_le_iff₀ hpos, mul_one]
    obtain ⟨_, _, _, h4⟩ := mx_exps_res x.g hg1 hg2
    have hUc : Entries.Uc N false x.g = sc (-(v2 x.g) * eP) N := rfl
    rw [hUc]
    have h5 : eWr ≤ eW := by
      unfold eWr eW
      have : 0 ≤ eta := by unfold eta; norm_num
      linarith
    exact le_trans (mxs_sc_mono N (by omega) h5) (mxs_sc_mono N (by omega) h4.le)
  · rw [zero_mul]
    exact zero_le_one

lemma mxs_gam_le_one (vs W : ℝ) (M : ℕ) (v : Pos) (_hvs : 0 ≤ vs) : mx_Gam vs W M v ≤ 1 := by
  unfold mx_Gam
  have h1 : 1 ≤ 1 + vs ^ 2 * (W ^ 2 + ‖v‖ ^ 2) := by
    have := mul_nonneg (sq_nonneg vs) (add_nonneg (sq_nonneg W) (sq_nonneg ‖v‖))
    linarith
  exact inv_le_one_of_one_le₀ (one_le_pow₀ h1)

/-- A fast source contributes at most `N^{-2}`. -/
lemma mxs_big (N : ℕ) (hN : 2 ≤ N) (M : ℕ) (hM : 10 ^ 7 ≤ M) (a : ℝ)
    (ha : (N : ℝ) ^ (1 / 100000 : ℝ) < a) : ((a ^ 2) ^ M)⁻¹ ≤ 1 / (N : ℝ) ^ 2 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hd1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 100000 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hM' : (10 : ℝ) ^ 7 ≤ (M : ℝ) := by exact_mod_cast hM
  have h1 : (N : ℝ) ^ (2 : ℝ) ≤ (N : ℝ) ^ ((1 / 100000 : ℝ) * ((2 * M : ℕ) : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le hN1
    push_cast
    linarith
  have h2 : (N : ℝ) ^ ((1 / 100000 : ℝ) * ((2 * M : ℕ) : ℝ))
      = ((N : ℝ) ^ (1 / 100000 : ℝ)) ^ (2 * M) := by
    rw [Real.rpow_mul (Nat.cast_nonneg N), Real.rpow_natCast]
  have h3 : ((N : ℝ) ^ (1 / 100000 : ℝ)) ^ (2 * M) ≤ a ^ (2 * M) :=
    pow_le_pow_left₀ (by linarith) ha.le _
  rw [h2] at h1
  have h4 : (N : ℝ) ^ (2 : ℝ) ≤ a ^ (2 * M) := h1.trans h3
  rw [Real.rpow_two] at h4
  rw [← pow_mul, one_div]
  exact inv_anti₀ (by positivity) h4

theorem mxd_sum (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ) :
    mxd_SumStmt ζ T pad Cf cf m₀ m₁ K CR := by
  obtain ⟨C2, N2, hc2⟩ := mx_c2 T pad Cf cf m₀ m₁ K CR
  obtain ⟨N3, h3⟩ := mx_c3
  unfold mxd_SumStmt mxd_Forall
  intro CE C₀ _ _ M hM
  refine ⟨|C2| + 1, 1, by positivity, one_pos, 2, max (max N2 N3) 2, ?_⟩
  intro f N hN hN2 x hx
  intro u hu q hq
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNp : (0 : ℝ) < N := by linarith
  have hL : 1 ≤ logScale N := vc_L_ge_one hN2
  have htf : u ≤ x.D.tf := hu.2.trans hx.pref.1.2.2.1
  have hutf : u ∈ Icc 0 x.D.tf := ⟨hu.1, htf⟩
  have hNa : N2 ≤ N := le_trans (le_trans (le_max_left N2 N3) (le_max_left _ 2)) hN
  have hNb : N3 ≤ N := le_trans (le_trans (le_max_right N2 N3) (le_max_left _ 2)) hN
  have hc3 := (h3 N hNb x.κ).2
  have hδ1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 100000 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hWpos : 0 < sc eW N := mx_sc_pos _ N hNp
  have hvs0 := mxs_vs_nonneg hN2 x
  have hvsW := mxs_vs_Wr N hN2 x hx.level.2 hx.level.1.1.2
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin N), S = Finset.univ.filter (fun j : Fin N =>
      x.D.kind j = x.κ ∧ j ∉ x.D.O ∧ ‖q.2 - (x.D.bar u j).2‖ ≤ (N : ℝ) ^ 4 ∧
        ‖(fun j => x.X j u) j - (x.D.bar u j).1‖ ≤ 1000 * mx_width N x.κ (max (sc eWr N) ‖q.2 - (x.D.bar u j).2‖) ∧
        ‖q.1 - (fun j => x.X j u) j‖ ≤ 1000 * mx_width N x.κ (max (sc eWr N) ‖q.2 - (x.D.bar u j).2‖)) :=
    ⟨_, rfl⟩
  have hcount : (S.card : ℝ) ≤ C2 * logScale N ^ 2 := by
    rw [hS]
    exact hc2 f N hNa x.D hx.ready x.κ u hutf (fun j => x.X j u) q hq
  have hJc : (x.J.card : ℝ) ≤ N := by
    have := Finset.card_le_univ x.J
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hkey : ∀ j ∈ x.J, (if ‖q.1 - x.X j u‖ ≤ 2 * x.pwv (q.2 - x.V j u) ∧ ‖q.2 - x.V j u‖ ≤ (N : ℝ) ^ 4
        then x.Gam M (q.2 - x.V j u) else 0)
      ≤ (if j ∈ S then (1 : ℝ) else 0)
        + (if (N : ℝ) ^ (1 / 100000 : ℝ) < x.vs * ‖q.2 - x.V j u‖ then 1 / (N : ℝ) ^ 2 else 0) := by
    intro j hj
    have hV : x.V j u = (x.D.bar u j).2 := by
      unfold mx_Par.V
      rw [max_eq_left hu.1]
    rw [hV]
    have hJ : x.D.kind j = x.κ ∧ j ∉ x.D.O := by
      unfold mx_Par.J at hj
      exact (Finset.mem_filter.1 hj).2
    by_cases hc : ‖q.1 - x.X j u‖ ≤ 2 * x.pwv (q.2 - (x.D.bar u j).2) ∧ ‖q.2 - (x.D.bar u j).2‖ ≤ (N : ℝ) ^ 4
    · rw [if_pos hc]
      by_cases hL : (N : ℝ) ^ (1 / 100000 : ℝ) < x.vs * ‖q.2 - (x.D.bar u j).2‖
      · rw [if_pos hL]
        have hG := mx_Gam_decay (vs := x.vs) (W := sc eW N) (M := M) hWpos hvs0 (q.2 - (x.D.bar u j).2)
          (lt_of_le_of_lt (Real.rpow_nonneg (Nat.cast_nonneg N) _) hL)
        have hG' : x.Gam M (q.2 - (x.D.bar u j).2) ≤ 1 / (N : ℝ) ^ 2 := le_trans hG (mxs_big N hN2 M hM _ hL)
        have hS0 : (0 : ℝ) ≤ (if j ∈ S then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        linarith
      · rw [if_neg hL, add_zero]
        have hU : 0 < max (sc eWr N) ‖q.2 - (x.D.bar u j).2‖ :=
          lt_of_lt_of_le (mx_sc_pos _ N hNp) (le_max_left _ _)
        have hvsU : x.vs * max (sc eWr N) ‖q.2 - (x.D.bar u j).2‖ ≤ 8 * (N : ℝ) ^ (1 / 100000 : ℝ) := by
          rw [mul_max_of_nonneg _ _ hvs0]
          have hle : x.vs * ‖q.2 - (x.D.bar u j).2‖ ≤ (N : ℝ) ^ (1 / 100000 : ℝ) := not_lt.1 hL
          exact max_le (by linarith) (by linarith)
        have hpos := hx.pos j hj u hu _ hU hvsU
        have hXe : ‖x.X j u - (x.D.bar u j).1‖
            = ‖(x.D.γ (min u (x.σ j)) j).1 - (x.D.bar (min u (x.σ j)) j).1‖ := by
          have := mx_X_dev x.D (x.σ j) j u
          unfold mx_Par.X
          rw [max_eq_left hu.1]
          exact this
        have hw := mxs_width_nonneg N x.κ hU
        have hpw : x.pwv (q.2 - (x.D.bar u j).2)
            ≤ 50 * mx_width N x.κ (max (sc eWr N) ‖q.2 - (x.D.bar u j).2‖) := by
          have := hc3 (q.2 - (x.D.bar u j).2)
          unfold mx_Par.pwv mx_Par.hh mx_Par.A0 mx_Par.bb
          linarith
        have hjS : j ∈ S := by
          rw [hS]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hJ.1, hJ.2, hc.2, ?_, ?_⟩
          · rw [hXe]
            linarith
          · linarith [hc.1]
        rw [if_pos hjS]
        exact mxs_gam_le_one _ _ _ _ hvs0
    · rw [if_neg hc]
      split_ifs <;> positivity
  have hsum := Finset.sum_le_sum hkey
  rw [Finset.sum_add_distrib, Finset.sum_boole] at hsum
  have hfirst : ((x.J.filter (fun j => j ∈ S)).card : ℝ) ≤ S.card := by
    exact_mod_cast Finset.card_le_card (fun j hj => (Finset.mem_filter.1 hj).2)
  have hsecond : ∑ j ∈ x.J, (if (N : ℝ) ^ (1 / 100000 : ℝ) < x.vs * ‖q.2 - x.V j u‖ then 1 / (N : ℝ) ^ 2 else 0)
      ≤ 1 := by
    calc _ ≤ ∑ j ∈ x.J, (1 / (N : ℝ) ^ 2) :=
          Finset.sum_le_sum (fun j _ => by
            split_ifs
            · exact le_rfl
            · positivity)
      _ = (x.J.card : ℝ) * (1 / (N : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (1 / (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hJc (by positivity)
      _ ≤ 1 := by
          rw [mul_one_div, div_le_one (by positivity)]
          nlinarith
  have hL2 : 1 ≤ logScale N ^ 2 := one_le_pow₀ hL
  have hCabs : C2 * logScale N ^ 2 ≤ |C2| * logScale N ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self C2) (by positivity)
  have hT : (|C2| + 1) * logScale N ^ 2 = |C2| * logScale N ^ 2 + logScale N ^ 2 := by ring
  rw [hT]
  linarith [hsum, hfirst, hsecond, hcount, hCabs, hL2]

end ChaosF.Proofs
