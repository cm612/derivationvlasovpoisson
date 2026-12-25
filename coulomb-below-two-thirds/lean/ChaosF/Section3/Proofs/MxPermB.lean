module

public import ChaosF.Section3.Proofs.MxPermB2
public import ChaosF.Section3.Proofs.MxPermA1
public import ChaosF.Section3.Proofs.MxPermS
public import ChaosF.Section3.Proofs.MxBalA2
public import ChaosF.Section3.Proofs.MxFinal

/-! # Part F, Section 3: the spatial part of the permanent test (FILE MxPermB, prefix `mxb_`)

`mxd_PermB`: the spatial part of the internal forces is integrable and its integral is bounded by `N^{-c}(Qs + Zz)`.
Pointwise bound `mxb_point` of `-spaceDiff` (pairs of current particles), then the time integral and the exponents. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The counting bound along the sources at a point with the speed cut of `mxd_SumStmt` removed. -/
lemma mxb_count (x : mx_Par N) (M : ℕ) (Cs : ℝ) (ps : ℕ) (hN2 : 2 ≤ N)
    (hspd : ∀ j ∈ x.J, ∀ u ∈ Icc 0 x.t, ‖(x.D.bar u j).2‖ ≤ (N : ℝ) ^ 4 / 2)
    (hs : ∀ u ∈ Icc 0 x.t, ∀ q : Phase, ‖q‖ ≤ (N : ℝ) ^ 6 →
      ∑ j ∈ x.J, (if ‖q.1 - x.X j u‖ ≤ 2 * x.pwv (q.2 - x.V j u) ∧ ‖q.2 - x.V j u‖ ≤ (N : ℝ) ^ 4
        then x.Gam M (q.2 - x.V j u) else 0) ≤ Cs * logScale N ^ ps) :
    ∀ u ∈ Icc 0 x.t, ∀ q : Phase, ‖q.1‖ ≤ (N : ℝ) ^ 3 → ‖q.2‖ ≤ (N : ℝ) ^ 3 →
      ∑ j ∈ x.J, (if ‖q.1 - x.X j u‖ ≤ 2 * x.pwv (q.2 - x.V j u) then x.Gam M (q.2 - x.V j u) else 0)
        ≤ Cs * logScale N ^ ps := by
  intro u hu q h1 h2
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hq6 : ‖q‖ ≤ (N : ℝ) ^ 6 := by
    rw [Prod.norm_def]
    have : (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact max_le (h1.trans this) (h2.trans this)
  refine le_trans (le_of_eq ?_) (hs u hu q hq6)
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hV := hspd j hj u hu
  have hsp : ‖q.2 - x.V j u‖ ≤ (N : ℝ) ^ 4 := by
    have hmax : max u 0 = u := max_eq_left hu.1
    have hV' : ‖x.V j u‖ ≤ (N : ℝ) ^ 4 / 2 := by
      unfold mx_Par.V; rw [hmax]; exact hV
    have hd := norm_sub_le q.2 (x.V j u)
    have h3 : (N : ℝ) ^ 3 + (N : ℝ) ^ 4 / 2 ≤ (N : ℝ) ^ 4 := by
      have : (N : ℝ) ^ 3 * 2 ≤ (N : ℝ) ^ 4 := by nlinarith [pow_pos (by linarith : (0 : ℝ) < N) 3]
      linarith
    linarith
  simp only [hsp, and_true]

lemma mxb_logS {N : ℕ} (hN2 : 2 ≤ N) : 1 ≤ logScale N := by
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hs : logScale N = Real.log (2 * (N : ℝ)) := rfl
  rw [hs]
  have he : Real.exp 1 ≤ 2 * (N : ℝ) := by linarith [Real.exp_one_lt_d9]
  exact (Real.le_log_iff_exp_le (by linarith)).2 he

lemma mxb_hh_le (κ : Cls) (N : ℕ) (hN2 : 2 ≤ N) : mx_hh N κ ≤ 1 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  rw [mx_hh_eq]
  have h1 := (mx_exps κ).2.1
  have h2 : eWr < 0 := by norm_num [eWr, eta]
  exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)

/-- The exponent inequality `100 hh W^{3/2} ≤ bb`, for all large `N`, for one class. -/
lemma mxb_hbb (κ : Cls) : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 100 * mx_hh N κ * (sc eW N) ^ ((3 : ℝ) / 2) ≤ mx_bcl N κ := by
  obtain ⟨N₁, hN₁⟩ := mx_absorb 100 (mx_ehh κ + 3 / 2 * eW) (mx_ebb κ)
    (by have := (mx_exps κ).2.2.2.2.2.2.1; linarith)
  refine ⟨max N₁ 2, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have e : (sc eW N) ^ ((3 : ℝ) / 2) = sc (3 / 2 * eW) N := by
    unfold sc; rw [← Real.rpow_mul hN0.le]; ring_nf
  have e2 : sc (mx_ehh κ) N * sc (3 / 2 * eW) N = sc (mx_ehh κ + 3 / 2 * eW) N := by
    unfold sc; rw [Real.rpow_add hN0]
  rw [mx_hh_eq, mx_bcl_eq, e]
  calc 100 * sc (mx_ehh κ) N * sc (3 / 2 * eW) N = 100 * (sc (mx_ehh κ) N * sc (3 / 2 * eW) N) := by ring
    _ = 100 * sc (mx_ehh κ + 3 / 2 * eW) N := by rw [e2]
    _ ≤ sc (mx_ebb κ) N := hN₁ N (le_trans (le_max_left _ _) hN)

lemma mxb_hbb_all : ∃ N₁ : ℕ, ∀ κ : Cls, ∀ N : ℕ, N₁ ≤ N →
    100 * mx_hh N κ * (sc eW N) ^ ((3 : ℝ) / 2) ≤ mx_bcl N κ := by
  obtain ⟨A1, h1⟩ := mxb_hbb .primary
  obtain ⟨A2, h2⟩ := mxb_hbb .medium
  obtain ⟨A3, h3⟩ := mxb_hbb .secondary
  refine ⟨max A1 (max A2 A3), fun κ N hN => ?_⟩
  cases κ
  · exact h1 N (le_trans (le_max_left _ _) hN)
  · exact h2 N (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
  · exact h3 N (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)

lemma mxb_qs_nonneg (x : mx_Par N) (M : ℕ) (u : ℝ) (i j : Fin N) (hs2 : 0 ≤ x.s2) (hε : 0 < x.D.ε)
    (hW : 0 < sc eW N) (hvs : 0 ≤ x.vs) : 0 ≤ x.qs M u i j := by
  have hG : 0 ≤ x.Gam M (x.vr u i j) := (mx_Gam_pos hW hvs M _).le
  have hc : 0 ≤ mx_c (sc eW N) (x.vr u i j) := by unfold mx_c; positivity
  have hpos : 0 ≤ x.D.ε + ‖x.xr u i j‖ := by linarith [norm_nonneg (x.xr u i j)]
  have hI : 0 ≤ (if ‖x.xr u i j‖ ≤ x.pwv (x.vr u i j) then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  unfold mx_Par.qs
  exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hs2 hG) (sq_nonneg _)) hc) hpos) hI

/-- The pointwise bound of `-spaceDiff` at one time, for the pairs of current particles. -/
lemma mxb_point (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (M : ℕ) (x : mx_Par N) (u : ℝ) (hu : u ∈ Icc 0 x.t)
    (hζx : Cutoff x.D.ζ) (hε : 0 < x.D.ε) (hW : 0 < sc eW N) (hW1 : sc eW N ≤ 1) (hvs : 0 ≤ x.vs)
    (hA0 : 0 ≤ x.A0) (hb : 0 < x.bb) (hh0 : 0 < x.hh)
    (hbb : 100 * x.hh * (sc eW N) ^ ((3 : ℝ) / 2) ≤ x.bb)
    (hc : 0 ≤ charge N) (hs2 : 0 ≤ x.s2) (Cg : ℝ) (hCg0 : 0 ≤ Cg) (hCg : mxb_GsBound N M Cg)
    (K : ℝ) (hK0 : 0 ≤ K) (hbox : ∀ i, ‖x.D.γ u i‖ ≤ (N : ℝ) ^ 3) (hcard : ((x.B u).card : ℝ) ≤ x.D.k)
    (hcnt : ∀ q : Phase, ‖q.1‖ ≤ (N : ℝ) ^ 3 → ‖q.2‖ ≤ (N : ℝ) ^ 3 →
      ∑ j ∈ x.J, (if ‖q.1 - x.X j u‖ ≤ 2 * x.pwv (q.2 - x.V j u) then x.Gam M (q.2 - x.V j u) else 0) ≤ K) :
    -(x.spaceDiff (x.gP M) u) ≤ Cg * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * 8 *
      (x.s2 / (sc eW N) ^ 2 * (x.D.k * x.Sm (x.qs M) u) +
        2 * x.s2 ^ 2 * (x.D.k * x.D.k) * K / (x.hh * (sc eW N) ^ 2)) := by
  have hN1 : (0 : ℝ) < sc eW N := hW
  have hL : 0 ≤ 1 + Real.log (1 + 8 * x.hh / x.D.ε) := by
    have := mx_log_nonneg hε (ρ := 8 * x.hh) (by linarith); linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin N → ℝ, ∀ i, Q i = ∑ j ∈ x.J.filter (fun j => u < x.t), x.qs M u i j :=
    ⟨_, fun i => rfl⟩
  have hQnn : ∀ i, 0 ≤ Q i := fun i => by
    rw [hQ]; exact Finset.sum_nonneg (fun j _ => mxb_qs_nonneg x M u i j hs2 hε hW hvs)
  obtain ⟨P0, hP0⟩ : ∃ P0 : Fin N → ℝ, ∀ i, P0 i = Cg * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * 8 *
      (x.s2 / (sc eW N) ^ 2 * Q i + 2 * x.s2 ^ 2 * K / (x.hh * (sc eW N) ^ 2)) := ⟨_, fun i => rfl⟩
  have hP0nn : ∀ i, 0 ≤ P0 i := fun i => by
    rw [hP0]
    refine mul_nonneg (mul_nonneg (mul_nonneg hCg0 hL) (by norm_num)) (add_nonneg ?_ ?_)
    · exact mul_nonneg (div_nonneg hs2 (sq_nonneg _)) (hQnn i)
    · exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hK0)
        (mul_nonneg hh0.le (sq_nonneg _))
  have hpair : ∀ i ∈ x.B u, ∀ l ∈ (x.B u).filter (fun l => i < l),
      -((Work.Ag (x.gP M) u (x.D.γ u i).1 (x.D.γ u i).2
          - Work.Ag (x.gP M) u (x.D.γ u l).1 (x.D.γ u i).2)
        (charge N • coreForce x.D.ζ x.D.ε ((x.D.γ u i).1 - (x.D.γ u l).1))) ≤ P0 i := by
    intro i _ l _
    obtain ⟨hK1, hK2⟩ := mxb_K12 M x.vs (sc eW N) x.hh x.A0 x.bb x.D.ε hW hh0 hε hvs hA0 hb hbb
      x.J (x.J.filter (fun j => u < x.t)) (Finset.filter_subset _ _) (fun j => x.X j u) (fun j => x.V j u)
      K ((N : ℝ) ^ 3) (by positivity) (fun q h1 h2 => hcnt q h1 h2)
      ((x.D.γ u i).1) ((x.D.γ u l).1) ((x.D.γ u i).2)
      ((norm_fst_le _).trans (hbox i)) ((norm_fst_le _).trans (hbox l)) ((norm_snd_le _).trans (hbox i))
    have hp := mxb_pair x.D.ζ hζx M Cg hCg0 hCg x.vs (sc eW N) x.hh x.A0 x.bb x.D.ε x.s2 K hW hW1 hvs hA0
      hb hh0 hε hs2 hK0 hbb hc rfl (fun _ => x.t) x.J x.X x.V u ((x.D.γ u i).1) ((x.D.γ u l).1)
      ((x.D.γ u i).2) hK1 hK2
    refine le_trans hp (le_of_eq ?_)
    rw [hP0, hQ]
    rfl
  have hcardF : ∀ i : Fin N, (((x.B u).filter (fun l => i < l)).card : ℝ) ≤ x.D.k := fun i =>
    (Nat.cast_le.2 (Finset.card_filter_le _ _)).trans hcard
  have step1 : -(x.spaceDiff (x.gP M) u) ≤ ∑ i ∈ x.B u, x.D.k * P0 i := by
    unfold mx_Par.spaceDiff
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i hi
    rw [← Finset.sum_neg_distrib]
    refine le_trans (Finset.sum_le_sum (g := fun _ => P0 i) (fun l hl => hpair i hi l hl)) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hcardF i) (hP0nn i)
  have hQsum : ∑ i ∈ x.B u, Q i ≤ x.Sm (x.qs M) u := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [hQ]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun j _ _ => mxb_qs_nonneg x M u i j hs2 hε hW hvs)
  have hk0 : 0 ≤ x.D.k := (Nat.cast_nonneg _).trans hcard
  have hA : 0 ≤ x.D.k * (Cg * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * 8 * (x.s2 / (sc eW N) ^ 2)) :=
    mul_nonneg hk0 (mul_nonneg (mul_nonneg (mul_nonneg hCg0 hL) (by norm_num))
      (div_nonneg hs2 (sq_nonneg _)))
  have hBc : 0 ≤ x.D.k * (Cg * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * 8 *
      (2 * x.s2 ^ 2 * K / (x.hh * (sc eW N) ^ 2))) :=
    mul_nonneg hk0 (mul_nonneg (mul_nonneg (mul_nonneg hCg0 hL) (by norm_num))
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hK0)
        (mul_nonneg hh0.le (sq_nonneg _))))
  have step2 : ∑ i ∈ x.B u, x.D.k * P0 i ≤ Cg * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * 8 *
      (x.s2 / (sc eW N) ^ 2 * (x.D.k * x.Sm (x.qs M) u) +
        2 * x.s2 ^ 2 * (x.D.k * x.D.k) * K / (x.hh * (sc eW N) ^ 2)) := by
    have e1 : ∀ i, x.D.k * P0 i = (x.D.k * (Cg * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * 8 *
        (x.s2 / (sc eW N) ^ 2))) * Q i + x.D.k * (Cg * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * 8 *
        (2 * x.s2 ^ 2 * K / (x.hh * (sc eW N) ^ 2))) := by
      intro i; rw [hP0]; ring
    rw [Finset.sum_congr rfl (fun i _ => e1 i), Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul]
    have hc2 : ((x.B u).card : ℝ) ≤ x.D.k := hcard
    have hcalc1 := mul_le_mul_of_nonneg_left hQsum hA
    have hcalc2 := mul_le_mul_of_nonneg_right hc2 hBc
    have hfin : x.D.k * (Cg * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * 8 *
        (x.s2 / (sc eW N) ^ 2)) * x.Sm (x.qs M) u +
        x.D.k * (Cg * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * 8 *
        (2 * x.s2 ^ 2 * K / (x.hh * (sc eW N) ^ 2))) * x.D.k
        = Cg * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * 8 *
          (x.s2 / (sc eW N) ^ 2 * (x.D.k * x.Sm (x.qs M) u) +
            2 * x.s2 ^ 2 * (x.D.k * x.D.k) * K / (x.hh * (sc eW N) ^ 2)) := by ring
    rw [← hfin]
    have : ((x.B u).card : ℝ) * (x.D.k * (Cg * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * 8 *
        (2 * x.s2 ^ 2 * K / (x.hh * (sc eW N) ^ 2)))) ≤ x.D.k * (Cg * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * 8 *
        (2 * x.s2 ^ 2 * K / (x.hh * (sc eW N) ^ 2))) * x.D.k := by
      have := hcalc2; linarith [mul_comm x.D.k (x.D.k * (Cg * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * 8 *
        (2 * x.s2 ^ 2 * K / (x.hh * (sc eW N) ^ 2))))]
    linarith [hcalc1, this]
  exact step1.trans step2

/-- **The spatial part of the permanent test** (`mxd_PermBStmt`). -/
theorem mxd_PermB (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ)
    (hsum : mxd_SumStmt ζ T pad Cf cf m₀ m₁ K CR) (hint : mxd_IntStmt ζ T pad Cf cf m₀ m₁ K CR) :
    mxd_PermBStmt ζ T pad Cf cf m₀ m₁ K CR := by
  unfold mxd_PermBStmt mxd_Forall
  intro CE C₀ hCE hC₀ M hM
  obtain ⟨Cs, _, _, _, ps, Ns, hsumN⟩ := hsum CE C₀ hCE hC₀ M hM
  obtain ⟨_, _, _, _, _, Ni, hintN⟩ := hint CE C₀ hCE hC₀ M hM
  obtain ⟨Ns1, hspeed⟩ := mxa_speed ζ T pad Cf cf m₀ m₁ K CR CE C₀
  obtain ⟨Npad, hpad⟩ := mxa_pad ζ T pad Cf cf m₀ m₁ K CR CE C₀
  obtain ⟨Cg, hCg0, hCg⟩ := mxb_gs_pair M
  obtain ⟨Nh, hNh⟩ := mxb_hbb_all
  have hKf : 0 ≤ 6 * Cg * (8 + 32 * |Cs|) :=
    mul_nonneg (mul_nonneg (by norm_num) hCg0) (by positivity)
  obtain ⟨Nl, hNl⟩ := mx_logabs (6 * Cg * (8 + 32 * |Cs|)) (ps + 1) (-(1 / 100000)) (-(1 / 200000))
    (by norm_num)
  refine ⟨1, 1 / 200000, by norm_num, by norm_num, ps + 1,
    max (max (max Ns Ni) (max Ns1 Npad)) (max (max Nh Nl) 2), fun f N hN hN2 x hx => ?_⟩
  dsimp only
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hsumx := hsumN f N (by omega) hN2 x hx
  have hintx := hintN f N (by omega) hN2 x hx
  have hspd := hspeed f N (by omega) hN2 x hx
  have hpadx := hpad f N (by omega) hN2 x hx
  have hcount := mxb_count x M Cs ps hN2 hspd hsumx
  have hII := mxi_hh_facts N hN0 x.κ
  have hε : 0 < x.D.ε := hx.data.pos.2.1
  have hW : 0 < sc eW N := mx_sc_pos _ N hN0
  have hW1 : sc eW N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eW, eta])
  have hvs : 0 ≤ x.vs := by
    unfold mx_Par.vs
    split_ifs
    · exact inv_nonneg.mpr (by unfold Entries.Uc; exact mx_sc_nonneg _ N)
    · exact le_rfl
  have hs2 : 0 ≤ x.s2 := div_nonneg (by unfold charge; positivity) hε.le
  have hc : 0 ≤ charge N := by unfold charge; positivity
  have hbb : 100 * x.hh * (sc eW N) ^ ((3 : ℝ) / 2) ≤ x.bb := hNh x.κ N (by omega)
  have hh1 : x.hh ≤ 1 := mxb_hh_le x.κ N hN2
  have hεN : (N : ℝ) ^ (-((3 : ℕ) : ℝ)) ≤ x.D.ε := hx.data.poly.2.2.1
  have hlogL : 1 + Real.log (1 + 8 * x.hh / x.D.ε) ≤ 6 * logScale N :=
    mxb_logL hN2 hII.1.le hh1 hε hεN
  have hLs : 1 ≤ logScale N := mxb_logS hN2
  have hζx : Cutoff x.D.ζ := by rw [hx.zeta]; exact hζ
  have hh0 : 0 < x.hh := hII.1
  have hb0 : 0 < x.bb := hII.2.2
  have hA00 : 0 ≤ x.A0 := hII.2.1
  have hcard : ∀ u, ((x.B u).card : ℝ) ≤ x.D.k := fun u => by
    have h2 : (x.B u).card ≤ x.A.card := Finset.card_le_card (fun i hi => (Finset.mem_filter.1 hi).1)
    have h3 : ((x.B u).card : ℝ) ≤ (x.A.card : ℝ) := by exact_mod_cast h2
    exact h3.trans hx.data.card
  have hk0 : 0 ≤ x.D.k := (Nat.cast_nonneg _).trans (hcard 0)
  have hbox : ∀ u ∈ Icc 0 x.t, ∀ i, ‖x.D.γ u i‖ ≤ (N : ℝ) ^ 3 := fun u hu i => by
    have h := hx.data.box i u hu
    rw [Real.rpow_natCast] at h
    exact h
  -- the constant of the counting bound
  set K' : ℝ := |Cs| * logScale N ^ ps with hK'
  have hLp : 1 ≤ logScale N ^ ps := one_le_pow₀ hLs
  have hK'0 : 0 ≤ K' := mul_nonneg (abs_nonneg _) (by linarith)
  have hcnt : ∀ u ∈ Icc 0 x.t, ∀ q : Phase, ‖q.1‖ ≤ (N : ℝ) ^ 3 → ‖q.2‖ ≤ (N : ℝ) ^ 3 →
      ∑ j ∈ x.J, (if ‖q.1 - x.X j u‖ ≤ 2 * x.pwv (q.2 - x.V j u) then x.Gam M (q.2 - x.V j u) else 0) ≤ K' :=
    fun u hu q h1 h2 => (hcount u hu q h1 h2).trans
      (mul_le_mul_of_nonneg_right (le_abs_self Cs) (by linarith))
  -- the pointwise bound
  set L : ℝ := 1 + Real.log (1 + 8 * x.hh / x.D.ε) with hL
  set G : ℝ := x.s2 / (sc eW N) ^ 2 * x.D.k with hG
  have hL0 : 0 ≤ L := by
    have := mx_log_nonneg hε (ρ := 8 * x.hh) (by linarith); linarith
  have hpt : ∀ u ∈ Icc 0 x.t, -(x.spaceDiff (x.gP M) u) ≤
      Cg * L * 8 * (x.s2 / (sc eW N) ^ 2 * x.D.k) * x.Sm (x.qs M) u +
        Cg * L * 8 * (2 * x.s2 ^ 2 * (x.D.k * x.D.k) * K' / (x.hh * (sc eW N) ^ 2)) := by
    intro u hu
    have h := mxb_point ζ hζ M x u hu hζx hε hW hW1 hvs hA00 hb0 hh0 hbb hc hs2 Cg hCg0
      (hCg N) K' hK'0 (hbox u hu) (hcard u) (hcnt u hu)
    refine h.trans (le_of_eq ?_)
    ring
  -- integrability
  have hSm : IntervalIntegrable (fun u => x.Sm (x.qs M) u) volume 0 x.t := by
    have e : (fun u => x.Sm (x.qs M) u) = fun u => ∑ j ∈ x.J, ∑ i ∈ x.B u, x.qs M u i j := by
      funext u; exact Finset.sum_comm
    rw [e]
    have hsum0 := IntervalIntegrable.sum (f := fun j u => ∑ i ∈ x.B u, x.qs M u i j) x.J
      (fun j hj => (hintx j hj).1)
    simpa only [Finset.sum_fn] using hsum0
  have hsrc := mxa_src_cd hx.ready.data x.D hx.ready.physical hpadx.1 x.t hpadx.2 x.σ
    (fun j => hx.sig j) x.J
  have hent : ∀ i ∈ x.A, 0 ≤ x.H.entry x.D i := fun i _ =>
    mxf_entry_nonneg x.D x.H hx.hist hx.ready.physical.range.1 i
  have hk : ContDiff ℝ (⊤ : ℕ∞) (fun z : Phase => mx_gs x.vs (sc eW N) M x.hh x.A0 x.bb x.D.ε x.s2 z.1 z.2) :=
    mx_gs_contDiff x.vs (sc eW N) M x.hh x.A0 x.bb x.D.ε x.s2 hW hW1 hvs hA00 hb0 hh0 hε
  have hb3 := mx_b3_int hζ hx.data hent hx.tpos hsrc
    (fun z : Phase => mx_gs x.vs (sc eW N) M x.hh x.A0 x.bb x.D.ε x.s2 z.1 z.2) hk (fun _ => x.t)
    (fun j _ => ⟨hx.tpos.le, le_rfl⟩)
  have hsdI : IntervalIntegrable (x.spaceDiff (x.gP M)) volume 0 x.t := by
    unfold mx_Par.spaceDiff mx_Par.gP
    rw [hx.zeta]
    exact hb3.2.2.2.1
  -- the time integral
  set α : ℝ := Cg * L * 8 * G with hα
  set β : ℝ := Cg * L * 8 * (2 * x.s2 ^ 2 * (x.D.k * x.D.k) * K' / (x.hh * (sc eW N) ^ 2)) with hβ
  have hint_le : ∫ u in (0 : ℝ)..x.t, -(x.spaceDiff (x.gP M) u) ≤
      ∫ u in (0 : ℝ)..x.t, (α * x.Sm (x.qs M) u + β) := by
    apply intervalIntegral.integral_mono_on hx.tpos.le hsdI.neg ((hSm.const_mul α).add intervalIntegrable_const)
    intro u hu
    exact hpt u hu
  have hRHS : ∫ u in (0 : ℝ)..x.t, (α * x.Sm (x.qs M) u + β) = α * x.Qs M + β * x.t := by
    rw [intervalIntegral.integral_add (hSm.const_mul α) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    unfold mx_Par.Qs
    simp only [smul_eq_mul, sub_zero]
    ring
  -- nonnegativity and the horizon
  have hSm0 : ∀ u ∈ Icc (0 : ℝ) x.t, 0 ≤ x.Sm (x.qs M) u := fun u _ => by
    unfold mx_Par.Sm
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => mxb_qs_nonneg x M u i j hs2 hε hW hvs))
  have hQs0 : 0 ≤ x.Qs M := intervalIntegral.integral_nonneg hx.tpos.le hSm0
  have hZ : x.Zz = x.D.k * sc eH N * x.s2 / x.hh := rfl
  have hZz0 : 0 ≤ x.Zz := by
    rw [hZ]; exact div_nonneg (mul_nonneg (mul_nonneg hk0 (mx_sc_nonneg _ N)) hs2) hh0.le
  have hG0 : 0 ≤ G := by rw [hG]; exact mul_nonneg (div_nonneg hs2 (sq_nonneg _)) hk0
  have hL0' : 0 ≤ Cg * L := mul_nonneg hCg0 hL0
  have hβ0 : 0 ≤ β := by
    rw [hβ]
    exact mul_nonneg (mul_nonneg hL0' (by norm_num))
      (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg hk0 hk0)) hK'0)
        (mul_nonneg hh0.le (sq_nonneg _)))
  have ht2 : x.t ≤ 2 * sc eH N := by
    have h := hx.data.horizon.2.1
    have e : 2 * sc eH N * sc eW N / x.D.ε * (x.D.ε / sc eW N) = 2 * sc eH N := by
      field_simp [hε.ne', hW.ne']
    exact h.trans (le_of_eq e)
  have hmain : α * x.Qs M + β * x.t ≤ Cg * L * (8 + 32 * K') * G * (x.Qs M + x.Zz) := by
    have h1 : β * x.t ≤ β * (2 * sc eH N) := mul_le_mul_of_nonneg_left ht2 hβ0
    have h2 : α * x.Qs M + β * (2 * sc eH N) = Cg * L * (8 + 32 * K') * G * (x.Qs M + x.Zz) -
        Cg * L * G * (8 * x.Zz + 32 * K' * x.Qs M) := by
      rw [hα, hβ, hG, hZ]
      ring
    have h3 : 0 ≤ Cg * L * G * (8 * x.Zz + 32 * K' * x.Qs M) :=
      mul_nonneg (mul_nonneg hL0' hG0) (add_nonneg (mul_nonneg (by norm_num) hZz0)
        (mul_nonneg (mul_nonneg (by norm_num) hK'0) hQs0))
    linarith [h1, h2, h3]
  -- comparison of the constants with the logarithms and the powers of `N`
  have hLp' : (0 : ℝ) ≤ logScale N ^ ps := by linarith
  have hB : 8 + 32 * K' ≤ (8 + 32 * |Cs|) * logScale N ^ ps := by
    rw [hK']; nlinarith [hLp, abs_nonneg Cs]
  have hA : Cg * L ≤ Cg * (6 * logScale N) := mul_le_mul_of_nonneg_left hlogL hCg0
  have hGQ : 0 ≤ G * (x.Qs M + x.Zz) := mul_nonneg hG0 (add_nonneg hQs0 hZz0)
  have hmain2 : Cg * L * (8 + 32 * K') * G * (x.Qs M + x.Zz) ≤
      6 * Cg * (8 + 32 * |Cs|) * logScale N ^ (ps + 1) * G * (x.Qs M + x.Zz) := by
    have hAB : (Cg * L) * (8 + 32 * K') ≤ (Cg * (6 * logScale N)) * ((8 + 32 * |Cs|) * logScale N ^ ps) :=
      mul_le_mul hA hB (by linarith [hK'0]) (mul_nonneg hCg0 (by linarith))
    have e : (Cg * (6 * logScale N)) * ((8 + 32 * |Cs|) * logScale N ^ ps) =
        6 * Cg * (8 + 32 * |Cs|) * logScale N ^ (ps + 1) := by
      rw [pow_succ]; ring
    calc Cg * L * (8 + 32 * K') * G * (x.Qs M + x.Zz)
        = ((Cg * L) * (8 + 32 * K')) * (G * (x.Qs M + x.Zz)) := by ring
      _ ≤ ((Cg * (6 * logScale N)) * ((8 + 32 * |Cs|) * logScale N ^ ps)) * (G * (x.Qs M + x.Zz)) :=
          mul_le_mul_of_nonneg_right hAB hGQ
      _ = 6 * Cg * (8 + 32 * |Cs|) * logScale N ^ (ps + 1) * G * (x.Qs M + x.Zz) := by rw [← e]; ring
  have hGsmall : G ≤ (N : ℝ) ^ (-(1 / 100000 : ℝ)) := by
    have e : G = x.D.k * (charge N / x.D.ε / (sc eW N) ^ 2) := by
      rw [hG]; unfold mx_Par.s2; ring
    rw [e]
    exact hx.data.small
  have hNl' : 6 * Cg * (8 + 32 * |Cs|) * logScale N ^ (ps + 1) * (N : ℝ) ^ (-(1 / 100000 : ℝ)) ≤
      (N : ℝ) ^ (-(1 / 200000 : ℝ)) := hNl N (by omega)
  have hKlg0 : 0 ≤ 6 * Cg * (8 + 32 * |Cs|) * logScale N ^ (ps + 1) :=
    mul_nonneg hKf (pow_nonneg (by linarith) _)
  have hfinal2 : 6 * Cg * (8 + 32 * |Cs|) * logScale N ^ (ps + 1) * G * (x.Qs M + x.Zz) ≤
      (N : ℝ) ^ (-(1 / 200000 : ℝ)) * (x.Qs M + x.Zz) := by
    calc 6 * Cg * (8 + 32 * |Cs|) * logScale N ^ (ps + 1) * G * (x.Qs M + x.Zz)
        ≤ 6 * Cg * (8 + 32 * |Cs|) * logScale N ^ (ps + 1) * (N : ℝ) ^ (-(1 / 100000 : ℝ)) *
            (x.Qs M + x.Zz) := by
          apply mul_le_mul_of_nonneg_right _ (add_nonneg hQs0 hZz0)
          exact mul_le_mul_of_nonneg_left hGsmall hKlg0
      _ ≤ (N : ℝ) ^ (-(1 / 200000 : ℝ)) * (x.Qs M + x.Zz) :=
          mul_le_mul_of_nonneg_right hNl' (add_nonneg hQs0 hZz0)
  refine ⟨hsdI, ?_⟩
  rw [← intervalIntegral.integral_neg]
  calc ∫ u in (0 : ℝ)..x.t, -(x.spaceDiff (x.gP M) u)
      ≤ ∫ u in (0 : ℝ)..x.t, (α * x.Sm (x.qs M) u + β) := hint_le
    _ = α * x.Qs M + β * x.t := hRHS
    _ ≤ Cg * L * (8 + 32 * K') * G * (x.Qs M + x.Zz) := hmain
    _ ≤ 6 * Cg * (8 + 32 * |Cs|) * logScale N ^ (ps + 1) * G * (x.Qs M + x.Zz) := hmain2
    _ ≤ (N : ℝ) ^ (-(1 / 200000 : ℝ)) * (x.Qs M + x.Zz) := hfinal2

end ChaosF.Proofs
