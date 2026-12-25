module

public import ChaosF.Section3.Proofs.MxAddA1
public import ChaosF.Section3.Proofs.MxAddD
public import ChaosF.Section3.Proofs.MxFinal
public import ChaosF.Section3.Proofs.MxPermS
public import ChaosF.Section3.Proofs.CpBalB

/-! # Part F, Section 3: the additional test, the three bounds (FILE MxAddA2, prefix `mxd7_`)

Endpoint and entry terms (`mxd7_J_bound`), the `∂_v`-term (`mxd7_I2_bound`) and the exterior term
(`mxd7_I5_bound`) of the balance `mx_b3` for the test `mxe_gE`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

lemma mxd7_L0 (hh ε : ℝ) (hh0 : 0 < hh) (hε : 0 < ε) : 0 ≤ 1 + Real.log (1 + 8 * hh / ε) := by
  have h8 : 0 ≤ 8 * hh / ε := by positivity
  have : 0 ≤ Real.log (1 + 8 * hh / ε) := Real.log_nonneg (by linarith)
  linarith

lemma mxd7_gam0 (vs W : ℝ) (M : ℕ) (v : Pos) : 0 ≤ mx_Gam vs W M v := by
  unfold mx_Gam
  apply inv_nonneg.mpr
  apply pow_nonneg
  positivity

/-- The standing facts of one application, for `N ≥ 2`. -/
lemma mxd7_facts {ζ : ℝ → ℝ} {T pad Cf cf : ℝ} {m₀ m₁ : ℕ} {K CR CE C₀ : ℝ} {f : ℝ → Phase → ℝ}
    (x : mx_Par N) (hN2 : 2 ≤ N) (hx : mx_Hyp ζ T pad Cf cf m₀ m₁ K CR CE C₀ f x) :
    0 < x.hh ∧ 0 ≤ x.A0 ∧ 0 < x.bb ∧ 0 < x.D.ε ∧ 0 ≤ x.s2 ∧ 0 < sc eW N ∧ sc eW N ≤ 1 ∧
      0 < sc eWr N ∧ sc eWr N ≤ sc eW N ∧ 0 ≤ x.vs := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hII := mxi_hh_facts N hN0 x.κ
  have hε : 0 < x.D.ε := hx.data.pos.2.1
  have hWr : 0 < sc eWr N := mx_sc_pos _ N hN0
  refine ⟨hII.1, hII.2.1, hII.2.2, hε, div_nonneg (by unfold charge; positivity) hε.le,
    mx_sc_pos _ N hN0, Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eW, eta]), hWr,
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [eWr, eW, eta]), ?_⟩
  unfold mx_Par.vs
  split_ifs
  · exact inv_nonneg.mpr (by unfold Entries.Uc; exact mx_sc_nonneg _ N)
  · exact le_rfl

/-- The counting box of the sources (`hx.data.box`). -/
lemma mxd7_box {ζ : ℝ → ℝ} {T pad Cf cf : ℝ} {m₀ m₁ : ℕ} {K CR CE C₀ : ℝ} {f : ℝ → Phase → ℝ}
    {x : mx_Par N} (hx : mx_Hyp ζ T pad Cf cf m₀ m₁ K CR CE C₀ f x) {u : ℝ} (hu : u ∈ Icc 0 x.t)
    (i : Fin N) : ‖x.D.γ u i‖ ≤ (N : ℝ) ^ 3 := by
  have h := hx.data.box i u hu
  rw [Real.rpow_natCast] at h
  exact h

/-- The bound `|mx_ge| ≤ C L s² (1/Wr) Γ 1(near)`, from `mxd7_ge_bounds`. -/
lemma mxd7_ge_abs (M : ℕ) : ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ (vs W Wr hh A0 bb ε s2 : ℝ) (x v : Pos),
    0 < W → 0 < Wr → Wr ≤ W → W ≤ 1 → 0 ≤ vs → 0 ≤ A0 → 0 < bb → 0 < hh → 0 < ε → 0 ≤ s2 →
    |mx_ge vs W Wr M hh A0 bb ε s2 x v| ≤ Cb * (1 + Real.log (1 + 8 * hh / ε)) * s2 * (1 / Wr) *
      (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then mx_Gam vs W M v else 0) := by
  obtain ⟨Cb, hCb0, hb⟩ := mxd7_ge_bounds M
  refine ⟨Cb, hCb0, fun vs W Wr hh A0 bb ε s2 x v hW hWr hWW hW1 hvs hA hb0 hh0 hε hs2 => ?_⟩
  have h := (hb vs W Wr hh A0 bb ε s2 x v hW hWr hWW hW1 hvs hA hb0 hh0 hε hs2).1
  rw [Real.norm_eq_abs] at h
  refine h.trans ?_
  have hL := mxd7_L0 hh ε hh0 hε
  have hG := mxd7_gam0 vs W M v
  have hsq : √(mx_c Wr v) ≤ 1 / Wr := (mxd7_sqrtc Wr W v hWr hWW).1
  have hX : 0 ≤ Cb * (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v :=
    mul_nonneg (mul_nonneg (mul_nonneg hCb0 hL) hs2) hG
  have hinv : 0 ≤ 1 / Wr := div_nonneg zero_le_one hWr.le
  by_cases hx : ‖x‖ ≤ 2 * mx_pw hh A0 bb W v
  · by_cases hv : ‖v‖ ≤ 2 * W
    · rw [if_pos ⟨hx, hv⟩, if_pos hx, mul_one]
      calc Cb * (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v * √(mx_c Wr v)
          ≤ Cb * (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v * (1 / Wr) :=
            mul_le_mul_of_nonneg_left hsq hX
        _ = Cb * (1 + Real.log (1 + 8 * hh / ε)) * s2 * (1 / Wr) * mx_Gam vs W M v := by ring
    · rw [if_neg (fun h => hv h.2), if_pos hx, mul_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCb0 hL) hs2) hinv) hG
  · rw [if_neg (fun h => hx h.1), if_neg hx]
    simp

/-- The velocity derivative bound `|∂_v mx_ge (w)| ≤ C L s² (Wr²)⁻¹ Γ 1(near) |w|`, from `mxd7_ge_bounds`. -/
lemma mxd7_fd_abs (M : ℕ) : ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ (vs W Wr hh A0 bb ε s2 : ℝ) (x v w : Pos),
    0 < W → 0 < Wr → Wr ≤ W → W ≤ 1 → 0 ≤ vs → 0 ≤ A0 → 0 < bb → 0 < hh → 0 < ε → 0 ≤ s2 →
    ‖fderiv ℝ (fun v' => mx_ge vs W Wr M hh A0 bb ε s2 x v') v w‖ ≤
      Cb * (1 + Real.log (1 + 8 * hh / ε)) * s2 * (Wr ^ 2)⁻¹ *
        (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then mx_Gam vs W M v else 0) * ‖w‖ := by
  obtain ⟨Cb, hCb0, hb⟩ := mxd7_ge_bounds M
  refine ⟨Cb, hCb0, fun vs W Wr hh A0 bb ε s2 x v w hW hWr hWW hW1 hvs hA hb0 hh0 hε hs2 => ?_⟩
  have h := (hb vs W Wr hh A0 bb ε s2 x v hW hWr hWW hW1 hvs hA hb0 hh0 hε hs2).2 w
  refine h.trans ?_
  have hL := mxd7_L0 hh ε hh0 hε
  have hG := mxd7_gam0 vs W M v
  have hc : mx_c Wr v ≤ (Wr ^ 2)⁻¹ := (mxd7_sqrtc Wr W v hWr hWW).2
  have hX : 0 ≤ Cb * (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v :=
    mul_nonneg (mul_nonneg (mul_nonneg hCb0 hL) hs2) hG
  have hwn : 0 ≤ ‖w‖ := norm_nonneg w
  by_cases hx : ‖x‖ ≤ 2 * mx_pw hh A0 bb W v
  · by_cases hv : ‖v‖ ≤ 2 * W
    · rw [if_pos ⟨hx, hv⟩, if_pos hx, mul_one]
      calc Cb * (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v * mx_c Wr v * ‖w‖
          ≤ Cb * (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v * (Wr ^ 2)⁻¹ * ‖w‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hX) hwn
        _ = Cb * (1 + Real.log (1 + 8 * hh / ε)) * s2 * (Wr ^ 2)⁻¹ * mx_Gam vs W M v * ‖w‖ := by ring
    · rw [if_neg (fun h => hv h.2), if_pos hx]
      simp only [mul_zero, zero_mul]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCb0 hL) hs2)
        (inv_nonneg.mpr (by positivity))) hG) hwn
  · rw [if_neg (fun h => hx h.1), if_neg hx]
    simp

/-- The counting summand at the point `(u, i)`: the sources with the speed factor of the test `mx_ge`. -/
noncomputable def mxd7_ann (x : mx_Par N) (M : ℕ) (u : ℝ) (i j : Fin N) : ℝ :=
  if ‖(x.D.γ u i).1 - x.X j u‖ ≤ 2 * x.pwv ((x.D.γ u i).2 - x.V j u) then
    x.Gam M ((x.D.γ u i).2 - x.V j u) else 0

lemma mxd7_ann_nonneg (x : mx_Par N) (M : ℕ) (u : ℝ) (i j : Fin N) (hG : ∀ v : Pos, 0 ≤ x.Gam M v) :
    0 ≤ mxd7_ann x M u i j := by
  unfold mxd7_ann
  split_ifs
  · exact hG _
  · exact le_rfl

/-- The counting bound at one point, for every particle `i`. -/
lemma mxd7_count {ζ : ℝ → ℝ} {T pad Cf cf : ℝ} {m₀ m₁ : ℕ} {K CR CE C₀ : ℝ} {f : ℝ → Phase → ℝ}
    {x : mx_Par N} (hx : mx_Hyp ζ T pad Cf cf m₀ m₁ K CR CE C₀ f x) (hN2 : 2 ≤ N) (M : ℕ)
    (Cs : ℝ) (ps : ℕ)
    (hcount : ∀ u ∈ Icc 0 x.t, ∀ q : Phase, ‖q‖ ≤ (N : ℝ) ^ 3 →
      ∑ j ∈ x.J, (if ‖q.1 - x.X j u‖ ≤ 2 * x.pwv (q.2 - x.V j u) then x.Gam M (q.2 - x.V j u) else 0)
        ≤ Cs * logScale N ^ ps)
    {u : ℝ} (hu : u ∈ Icc 0 x.t) (i : Fin N) :
    ∑ j ∈ x.J, mxd7_ann x M u i j ≤ max Cs 0 * logScale N ^ ps := by
  have hL0 : 0 ≤ logScale N := by linarith [mxa_L1 N hN2]
  have h := hcount u hu (x.D.γ u i) (mxd7_box hx hu i)
  calc ∑ j ∈ x.J, mxd7_ann x M u i j
      ≤ Cs * logScale N ^ ps := h
    _ ≤ max Cs 0 * logScale N ^ ps := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hL0 _)

/-- The constant of the per-particle bound of the endpoint term. -/
noncomputable def mxd7_K (Cb : ℝ) (x : mx_Par N) : ℝ :=
  Cb * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.s2 * (1 / sc eWr N)

/-- **The endpoint and entry terms (`ay:pos`).** -/
lemma mxd7_J_bound (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR CE C₀ : ℝ) (M : ℕ) (Cs : ℝ) (ps : ℕ) :
    ∃ (C : ℝ) (p : ℕ) (N₀ : ℕ), 0 ≤ C ∧ ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N →
      ∀ x : mx_Par N, mx_Hyp ζ T pad Cf cf m₀ m₁ K CR CE C₀ f x →
      (∀ u ∈ Icc 0 x.t, ∀ q : Phase, ‖q‖ ≤ (N : ℝ) ^ 3 →
        ∑ j ∈ x.J, (if ‖q.1 - x.X j u‖ ≤ 2 * x.pwv (q.2 - x.V j u) then x.Gam M (q.2 - x.V j u) else 0)
          ≤ Cs * logScale N ^ ps) →
      ∑ j ∈ x.J, ∑ i ∈ x.A.filter (fun i => x.H.entry x.D i ≤ x.tau j),
        (mxe_gk x M ((x.D.γ (x.tau j) i) - (x.X j (x.tau j), x.V j (x.tau j)))
          - mxe_gk x M ((x.D.γ (x.H.entry x.D i) i) - (x.X j (x.H.entry x.D i), x.V j (x.H.entry x.D i))))
        ≤ C * logScale N ^ p * x.Zz := by
  obtain ⟨Cb, hCb0, hab⟩ := mxd7_ge_abs M
  obtain ⟨CL, pL, hCL, hLg⟩ := mxa_Lg
  obtain ⟨Nh, hhle⟩ := mxa_hh_le
  obtain ⟨Ns, hsc⟩ := mxd7_scales
  refine ⟨Cb * CL * max Cs 0, pL + ps, max (max Nh Ns) 2,
    mul_nonneg (mul_nonneg hCb0 hCL) (le_max_right _ _), fun f N hN hN2 x hx hcount => ?_⟩
  have hNh : Nh ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNs : Ns ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  obtain ⟨hhpos, hA0, hbb, hε, hs2, hW, hW1, hWr, hWWr, hvs⟩ := mxd7_facts x hN2 hx
  obtain ⟨hs1, -, -⟩ := hsc N hNs x.κ
  have hs1' : x.hh ≤ sc eH N * sc eWr N := hs1
  have hhle1 : x.hh ≤ 1 := hhle N hNh hN2 x.κ
  have hεb : (N : ℝ) ^ (-3 : ℝ) ≤ x.D.ε := by
    have h := hx.data.poly.2.2.1
    norm_num at h ⊢
    exact h
  have hLog := hLg N hN2 x.hh x.D.ε hhpos hhle1 hεb hε
  have hL1 : 1 ≤ logScale N := mxa_L1 N hN2
  have hL0 : 0 ≤ logScale N := by linarith
  have hk0 : 0 ≤ x.D.k := by linarith [hx.data.pos.2.2.1]
  have hLx := mxd7_L0 x.hh x.D.ε hhpos hε
  have hinv : 1 / sc eWr N ≤ sc eH N / x.hh := by
    rw [div_le_div_iff₀ hWr hhpos]; linarith
  have hG : ∀ v : Pos, 0 ≤ x.Gam M v := fun v => mxd7_gam0 x.vs (sc eW N) M v
  have hK1 : 0 ≤ mxd7_K Cb x :=
    mul_nonneg (mul_nonneg (mul_nonneg hCb0 hLx) hs2) (div_nonneg zero_le_one hWr.le)
  have hK1' : mxd7_K Cb x = Cb * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.s2 * (1 / sc eWr N) := rfl
  have hCs0 : 0 ≤ max Cs 0 * logScale N ^ ps := mul_nonneg (le_max_right _ _) (pow_nonneg hL0 _)
  -- the entry bound for one pair
  have hterm : ∀ j ∈ x.J, ∀ i ∈ x.A,
      (if x.H.entry x.D i ≤ x.tau j then
        (mxe_gk x M ((x.D.γ (x.tau j) i) - (x.X j (x.tau j), x.V j (x.tau j)))
          - mxe_gk x M ((x.D.γ (x.H.entry x.D i) i) - (x.X j (x.H.entry x.D i), x.V j (x.H.entry x.D i))))
       else 0)
      ≤ (if x.H.entry x.D i ≤ x.t then mxd7_K Cb x * mxd7_ann x M (x.H.entry x.D i) i j else 0) := by
    intro j hj i hi
    by_cases h : x.H.entry x.D i ≤ x.tau j
    · have h' : x.H.entry x.D i ≤ x.t := h.trans (mxe_tau_mem x hx.tpos.le j).2
      rw [if_pos h, if_pos h']
      have hA : mxe_gk x M ((x.D.γ (x.tau j) i) - (x.X j (x.tau j), x.V j (x.tau j))) ≤ 0 :=
        mx_ge_nonpos _ _ _ _ _ _ _ _ _ _ _ hW hWr hWWr hvs hA0 hbb hhpos hε hs2
      have hB : -(mxe_gk x M ((x.D.γ (x.H.entry x.D i) i) - (x.X j (x.H.entry x.D i), x.V j (x.H.entry x.D i))))
          ≤ mxd7_K Cb x * mxd7_ann x M (x.H.entry x.D i) i j :=
        (neg_le_abs _).trans (hab _ _ _ _ _ _ _ _ _ _ hW hWr hWWr hW1 hvs hA0 hbb hhpos hε hs2)
      linarith
    · rw [if_neg h]
      split_ifs
      · exact mul_nonneg hK1 (mxd7_ann_nonneg x M _ i j hG)
      · exact le_rfl
  have hcnt : ∀ i ∈ x.A, x.H.entry x.D i ≤ x.t → ∑ j ∈ x.J, mxd7_ann x M (x.H.entry x.D i) i j
      ≤ max Cs 0 * logScale N ^ ps := by
    intro i hi h
    have hent : 0 ≤ x.H.entry x.D i := mxf_entry_nonneg x.D x.H hx.hist hx.ready.physical.range.1 i
    exact mxd7_count hx hN2 M Cs ps hcount ⟨hent, h⟩ i
  have hCs0 : 0 ≤ max Cs 0 * logScale N ^ ps := mul_nonneg (le_max_right _ _) (pow_nonneg hL0 _)
  have hc0 : 0 ≤ mxd7_K Cb x * (max Cs 0 * logScale N ^ ps) := mul_nonneg hK1 hCs0
  simp only [Finset.sum_filter]
  refine (Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun i hi => hterm j hj i hi).trans ?_
  rw [Finset.sum_comm]
  have hinner : ∀ i ∈ x.A, ∑ j ∈ x.J, (if x.H.entry x.D i ≤ x.t then mxd7_K Cb x * mxd7_ann x M (x.H.entry x.D i) i j else 0)
      ≤ (if x.H.entry x.D i ≤ x.t then mxd7_K Cb x * (max Cs 0 * logScale N ^ ps) else 0) := by
    intro i hi
    by_cases h : x.H.entry x.D i ≤ x.t
    · simp only [if_pos h]
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hcnt i hi h) hK1
    · simp [h]
  refine (Finset.sum_le_sum hinner).trans ?_
  have hcard : ∑ i ∈ x.A, (if x.H.entry x.D i ≤ x.t then mxd7_K Cb x * (max Cs 0 * logScale N ^ ps) else 0)
      ≤ (x.D.k) * (mxd7_K Cb x * (max Cs 0 * logScale N ^ ps)) := by
    calc _ ≤ ∑ i ∈ x.A, mxd7_K Cb x * (max Cs 0 * logScale N ^ ps) :=
          Finset.sum_le_sum fun i _ => by
            split_ifs
            exact le_rfl
            exact hc0
      _ = (x.A.card : ℝ) * (mxd7_K Cb x * (max Cs 0 * logScale N ^ ps)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ x.D.k * (mxd7_K Cb x * (max Cs 0 * logScale N ^ ps)) :=
          mul_le_mul_of_nonneg_right hx.data.card hc0
  refine hcard.trans ?_
  have hA1 : (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * (1 / sc eWr N) ≤
      (CL * logScale N ^ pL) * (sc eH N / x.hh) :=
    mul_le_mul hLog hinv (div_nonneg zero_le_one hWr.le) (mul_nonneg hCL (pow_nonneg hL0 _))
  have hPos : 0 ≤ x.D.k * Cb * x.s2 * max Cs 0 * logScale N ^ ps :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hk0 hCb0) hs2) (le_max_right _ _)) (pow_nonneg hL0 _)
  unfold mxd7_K mx_Par.Zz
  calc x.D.k * (Cb * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.s2 * (1 / sc eWr N) *
        (max Cs 0 * logScale N ^ ps))
      = (x.D.k * Cb * x.s2 * max Cs 0 * logScale N ^ ps) *
          ((1 + Real.log (1 + 8 * x.hh / x.D.ε)) * (1 / sc eWr N)) := by ring
    _ ≤ (x.D.k * Cb * x.s2 * max Cs 0 * logScale N ^ ps) *
          ((CL * logScale N ^ pL) * (sc eH N / x.hh)) := mul_le_mul_of_nonneg_left hA1 hPos
    _ = Cb * CL * max Cs 0 * logScale N ^ (pL + ps) * (x.D.k * sc eH N * x.s2 / x.hh) := by
          rw [pow_add]; ring

end ChaosF.Proofs
