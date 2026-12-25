module

public import ChaosF.Section3.Proofs.MxAnnB2
public import ChaosF.Section3.Proofs.MxAnnB3
public import ChaosF.Section3.Proofs.MxPermC2
public import ChaosF.Section3.Proofs.MxFinal

/-! # Part F, Section 3: `mixed_impulse`, the internal forces against the line test (piece P12, prefix `mxob_`)

`mxd_annB`: `-∫ pairDiff (mxn_gA x U) ≤ C k H s² / h₀` (`MxAnnD.mxd_AnnBStmt`).
`pairDiff = spaceDiff + (integrand of Work.Zv)`: the velocity part by `Work.SignedUnif` with the family of line tests,
the spatial part by the mean value theorem along the segment with the count of the sources along a line; the pair
integrals of `s² μ` by `Work.FixedUnif` (`price`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

set_option maxHeartbeats 700000 in
theorem mxd_annB (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ) (hζ : Cutoff ζ) (hG : Work.SignedUnif)
    (hF : Work.FixedUnif) (hline : mxd_LineStmt ζ T pad Cf cf m₀ m₁ K CR) :
    mxd_AnnBStmt ζ T pad Cf cf m₀ m₁ K CR := by
  obtain ⟨Cz, -, hCzb⟩ := hζ.exists_bound
  obtain ⟨C2, C3, Cb, Cx, hC2, hC3, hCb, hCx, hB⟩ := mxob_bounds
  unfold mxd_AnnBStmt mxd_Forall
  intro CE C₀ hCE hC₀ M hM
  have hΔ : sigmaStar < 1 / 100000 := by unfold sigmaStar eta; norm_num
  have hδ : sigmaStar / 2 < eta := by unfold sigmaStar eta; norm_num
  obtain ⟨Cs, hCs, Ns, hsig⟩ := hG Cz (1 / 100000) C₀ eta hΔ hC₀ hδ 3
  obtain ⟨CF, hCF, mF, Nf, hfix⟩ := hF Cz (1 / 100000) C₀ hΔ hC₀ 3
  obtain ⟨Cl, _, hCl, _, pl, Nl, hl'⟩ := hline CE C₀ hCE hC₀ M hM
  obtain ⟨Nn, hnum⟩ := mxob_num (max CR 0) Cl C2 C3 Cb Cx CE Cs CF pl mF (le_max_right _ _) hCl.le hC2 hC3 hCb hCx
    hCE.le hCs.le hCF.le
  obtain ⟨Np, hNp'⟩ := mxa_pad ζ T pad Cf cf m₀ m₁ K CR CE C₀
  refine ⟨4, 1, by norm_num, one_pos, 0, max (max Ns Nf) (max Nl (max Nn Np)), fun f N hN hN2 x hx => ?_⟩
  dsimp only
  intro l hU4 hvsU h2000
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNs, hNf⟩, hNl, hNn, hNpd⟩ := hN
  obtain ⟨hpad, htf⟩ := hNp' f N hNpd hN2 x hx
  have hline' := hl' f N hNl hN2 x hx
  set U : ℝ := 2 ^ l * sc eWr N with hUdef
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hU : 0 < U := by rw [hUdef]; exact mul_pos (by positivity) (mx_sc_pos _ N hNpos)
  have hL0 : 0 ≤ logScale N := zero_le_one.trans (mxa_L1 N hN2)
  -- the scales
  have hII := mxi_hh_facts N hNpos x.κ
  have hhhp : 0 < x.hh := hII.1
  have hbbp : 0 < x.bb := hII.2.2
  set w : ℝ := mx_width N x.κ U with hwdef
  obtain ⟨hB', h1000, hℓ1, hs1, hs2', hs3, hs4⟩ := mxob_scale (U := U) (hh := x.hh) (bb := x.bb) (A0 := x.A0)
    (w := w) hU hhhp hbbp hII.2.1 rfl h2000
  set B' : ℝ := 2 * w with hB'def
  set ℓ : ℝ := x.hh / B' with hℓdef
  set l0 : ℝ := x.hh / x.bb with hl0def
  have hℓ0 : 0 ≤ ℓ := zero_le_one.trans hℓ1
  have hl00 : 0 ≤ l0 := (div_pos hhhp hbbp).le
  have hε : 0 < x.D.ε := hx.data.pos.2.1
  have hs20 : 0 < x.s2 := div_pos (by unfold charge; exact inv_pos.2 hNpos) hε
  have hk1 : (1 : ℝ) ≤ x.D.k := hx.data.pos.2.2.1
  have ht0 : 0 ≤ x.t := hx.tpos.le
  have ht2 : x.t ≤ 2 * sc eH N := by
    have h := hx.data.horizon.2.1
    have hW0 : 0 < sc eW N := mx_sc_pos _ N hNpos
    refine h.trans (le_of_eq ?_)
    show 2 * sc eH N * sc eW N / x.D.ε * (x.D.ε / sc eW N) = 2 * sc eH N
    field_simp
  -- the test
  set k : Phase → ℝ := mxob_k U x.hh B' x.s2 with hkdef
  have hk : ContDiff ℝ (⊤ : ℕ∞) k := mxob_k_cd U x.hh B' x.s2 hU
  have hg : mxn_gA x U = mx_fam x.J k (fun _ => x.t) x.Xb x.V := rfl
  have hsrc : mx_Src x.t x.J ∅ x.Xb x.V x.V (fun j u => E f (x.D.t₀ + u) (x.D.bar u j).1) := by
    have h := mxob_src hx.ready.data x.D hx.ready.physical hpad x.t htf x.J
    refine ⟨h.jumps, h.cont, h.piece, fun j hj u hu hn => ?_⟩
    have h' := h.deriv j hj u hu hn
    have e : x.V j u = (x.D.bar u j).2 := by
      show (x.D.bar (max u 0) j).2 = _
      rw [max_eq_left hu.1.le]
    rw [e]; exact h'
  obtain ⟨hb2, hb3, hb4, hb5⟩ := hB U x.hh B' x.s2 hU hB' h1000 hs20.le
  -- the count of the sources
  set Cnt : ℝ := Cl * logScale N ^ pl with hCntdef
  have hCnt0 : 0 ≤ Cnt := mul_nonneg hCl.le (pow_nonneg hL0 _)
  have hcnt : ∀ u ∈ Icc 0 x.t, ∀ y v : Pos, ‖y‖ ≤ (N : ℝ) ^ 6 → ‖v‖ ≤ (N : ℝ) ^ 6 →
      ∑ j ∈ x.J, mxob_ind U B' x.hh (y - x.Xb j u) (v - x.V j u) ≤ Cnt := by
    intro u hu y v hy hv
    have h := hline' u hu (y, v) (norm_prod_le_iff.2 ⟨hy, hv⟩) l hU4 hvsU h2000
    refine le_trans (le_of_eq ?_) h
    unfold mxob_ind
    rw [Finset.sum_boole]
  -- the box
  have hbox : ∀ u ∈ Icc 0 x.t, ∀ i, ‖x.D.γ u i‖ ≤ (N : ℝ) ^ 3 := by
    intro u hu i
    have h := hx.data.box i u hu
    rwa [Real.rpow_natCast] at h
  have h36 : (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 6 := pow_le_pow_right₀ hN1 (by norm_num)
  have hbx : ∀ u ∈ Icc 0 x.t, ∀ i, ‖(x.D.γ u i).1‖ ≤ (N : ℝ) ^ 3 ∧ ‖(x.D.γ u i).2‖ ≤ (N : ℝ) ^ 3 :=
    fun u hu i => ⟨(norm_fst_le _).trans (hbox u hu i), (norm_snd_le _).trans (hbox u hu i)⟩
  -- the gain `J` of the third derivative
  set Jg : ℝ := if x.res then min 1 (U ^ (1 / 2 : ℝ)) else 1 with hJg
  have hJ0 : 0 ≤ Jg := by
    rw [hJg]; split_ifs
    · exact le_min zero_le_one (Real.rpow_nonneg hU.le _)
    · exact zero_le_one
  have h3J : ℓ ^ 3 / U ^ 4 ≤ l0 ^ 3 * Jg := by
    rw [hJg]; split_ifs
    · rw [mul_min_of_nonneg _ _ (pow_nonneg hl00 3), mul_one]
      exact le_min hs3 hs4
    · rw [mul_one]; exact hs3
  have hJ3 : Jg ≤ 3 * sc (mxob_eJ x.res) N := by
    rw [hJg]; unfold mxob_eJ
    by_cases hr : x.res = true
    · rw [ite_eq_left hr, ite_eq_left hr]
      refine (min_le_right _ _).trans ?_
      set e : ℝ := -(v2 cStar) * eP + 1 / 100000 with he
      have hUc : Entries.Uc N false x.g ≤ sc (-(v2 cStar) * eP) N := by
        have h1 : v2 cStar ≤ v2 x.g := by
          have ev : ∀ g : ℝ, v2 g = 30 / 10000 + (g - cStar) / (EStar - cStar) * (7188 / 10000 - 30 / 10000) :=
            fun g => rfl
          have hE : 0 < EStar - cStar := by norm_num [EStar, cStar]
          rw [ev cStar, ev x.g, sub_self, zero_div, zero_mul, add_zero]
          exact le_add_of_nonneg_right (mul_nonneg (div_nonneg (sub_nonneg.2 hx.level.2) hE.le) (by norm_num))
        have h2 : 0 ≤ eP := by norm_num [eP, eta]
        refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
        simp only [Bool.false_eq_true, ite_false]
        exact mul_le_mul_of_nonneg_right (neg_le_neg h1) h2
      have hUc0 : 0 < Entries.Uc N false x.g := mx_sc_pos _ N hNpos
      have hvs : x.vs = (Entries.Uc N false x.g)⁻¹ := by unfold mx_Par.vs; rw [ite_eq_left hr]
      rw [hvs, inv_mul_le_iff₀ hUc0] at hvsU
      have hUle : U ≤ 8 * sc e N := by
        refine hvsU.trans ?_
        have h8 : (N : ℝ) ^ (1 / 100000 : ℝ) = sc (1 / 100000) N := rfl
        rw [h8]
        refine (mul_le_mul_of_nonneg_right hUc (mul_nonneg (by norm_num) (mx_sc_nonneg _ N))).trans (le_of_eq ?_)
        rw [he, ← mx_sc_add _ _ N hNpos]; ring
      have hsc0 : 0 ≤ sc (e / 2) N := mx_sc_nonneg _ N
      rw [← Real.sqrt_eq_rpow]
      refine Real.sqrt_le_iff.2 ⟨mul_nonneg (by norm_num) hsc0, ?_⟩
      have esq : sc (e / 2) N * sc (e / 2) N = sc e N := by rw [mx_sc_add _ _ N hNpos, add_halves]
      rw [mul_pow, sq (sc (e / 2) N), esq]
      linarith [mx_sc_nonneg e N]
    · rw [ite_eq_right hr, ite_eq_right hr]
      have : sc 0 N = 1 := Real.rpow_zero _
      rw [this]; norm_num
  -- the sizes of the bounds
  have hl0hh : l0 * x.hh ≤ 1 := by
    have h := (mxob_exps x.κ x.res hx.res_prim).2.2.2.2.2
    have e : l0 * x.hh = sc (mx_ehh x.κ - mx_ebb x.κ + mx_ehh x.κ) N := by
      have e1 : x.hh = sc (mx_ehh x.κ) N := mx_hh_eq N x.κ
      have e2 : x.bb = sc (mx_ebb x.κ) N := mx_bcl_eq N x.κ
      rw [hl0def, e1, e2, ← mx_sc_sub _ _ N hNpos, mx_sc_add _ _ N hNpos]
    rw [e]
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1 h.le
  have hl03 : l0 ^ 3 ≤ l0 ^ 2 / x.hh := by
    rw [le_div_iff₀ hhhp, pow_succ, mul_assoc]
    exact mul_le_of_le_one_right (pow_nonneg hl00 2) hl0hh
  set Cg : ℝ := Cnt * x.s2 * l0 ^ 2 * (C2 + C3 * sc eW N * l0 * Jg) with hCgdef
  set Cg0 : ℝ := C2 * Cnt * x.s2 * l0 ^ 2 with hCg0def
  set M2 : ℝ := (2 * Cb + C3 * CE) * Cnt * x.s2 * l0 ^ 2 / x.hh with hM2def
  set Kx : ℝ := Cx * Cnt * x.s2 * l0 ^ 2 / x.hh with hKxdef
  have hW0 : 0 < sc eW N := mx_sc_pos _ N hNpos
  have hsU : 0 ≤ x.s2 / U := div_nonneg hs20.le hU.le
  have hℓU : 0 ≤ ℓ / U := div_nonneg hℓ0 hU.le
  have ha : 0 ≤ C2 * (x.s2 / U) * (ℓ / U) ^ 2 := mul_nonneg (mul_nonneg hC2 hsU) (pow_nonneg hℓU 2)
  have hbb3 : 0 ≤ C3 * (x.s2 / U) * (ℓ / U) ^ 3 := mul_nonneg (mul_nonneg hC3 hsU) (pow_nonneg hℓU 3)
  have haC : C2 * (x.s2 / U) * (ℓ / U) ^ 2 ≤ C2 * x.s2 * l0 ^ 2 := by
    have e : C2 * (x.s2 / U) * (ℓ / U) ^ 2 = C2 * x.s2 * (ℓ ^ 2 / U ^ 3) := by field_simp
    rw [e]; exact mul_le_mul_of_nonneg_left hs2' (mul_nonneg hC2 hs20.le)
  have e3 : C3 * (x.s2 / U) * (ℓ / U) ^ 3 = C3 * x.s2 * (ℓ ^ 3 / U ^ 4) := by field_simp
  have hbC : C3 * (x.s2 / U) * (ℓ / U) ^ 3 ≤ C3 * x.s2 * (l0 ^ 3 * Jg) := by
    rw [e3]; exact mul_le_mul_of_nonneg_left h3J (mul_nonneg hC3 hs20.le)
  have hbC' : C3 * (x.s2 / U) * (ℓ / U) ^ 3 ≤ C3 * x.s2 * (l0 ^ 2 / x.hh) := by
    rw [e3]; exact mul_le_mul_of_nonneg_left (hs3.trans hl03) (mul_nonneg hC3 hs20.le)
  have h2h : ℓ ^ 2 / (x.hh * U ^ 2) ≤ l0 ^ 2 / x.hh := by
    have e : ℓ ^ 2 / (x.hh * U ^ 2) = ℓ ^ 2 / U ^ 2 / x.hh := by rw [div_div, mul_comm]
    rw [e]; exact div_le_div_of_nonneg_right hs1 hhhp.le
  have hcC : Cb * (x.s2 / (B' * U ^ 2) + x.s2 * ℓ ^ 2 / (x.hh * U ^ 2)) ≤ 2 * Cb * x.s2 * (l0 ^ 2 / x.hh) := by
    have e1 : x.s2 / (B' * U ^ 2) = x.s2 * (ℓ / (x.hh * U ^ 2)) := by
      rw [hℓdef]; field_simp
    have h1 : ℓ / (x.hh * U ^ 2) ≤ l0 ^ 2 / x.hh := by
      refine le_trans (div_le_div_of_nonneg_right ?_ (mul_nonneg hhhp.le (sq_nonneg _))) h2h
      rw [sq]; exact le_mul_of_one_le_left hℓ0 hℓ1
    rw [e1, mul_div_assoc x.s2 (ℓ ^ 2)]
    refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1 hs20.le)
      (mul_le_mul_of_nonneg_left h2h hs20.le)) hCb).trans (le_of_eq (by ring))
  have heC : Cx * (x.s2 / U) * (ℓ / U) / B' ≤ Cx * x.s2 * (l0 ^ 2 / x.hh) := by
    have e : Cx * (x.s2 / U) * (ℓ / U) / B' = Cx * x.s2 * (ℓ ^ 2 / (x.hh * U ^ 2)) := by
      rw [hℓdef]; field_simp
    rw [e]; exact mul_le_mul_of_nonneg_left h2h (mul_nonneg hCx hs20.le)
  -- integrability
  have hent : ∀ i ∈ x.A, 0 ≤ x.H.entry x.D i := fun i _ =>
    mxf_entry_nonneg x.D x.H hx.hist hx.ready.physical.range.1 i
  have hz := hx.zeta
  have hd : Work.Data ζ x.pars (1 / 100000) C₀ 3 x.A (x.H.entry x.D) x.D.γ x.t := hx.data
  have hint := mx_b3_int hζ hd hent hx.tpos hsrc k hk (fun _ => x.t) (fun j _ => ⟨ht0, le_rfl⟩)
  have hIz : IntervalIntegrable (fun u => x.pairDiff (mxn_gA x U) u - x.spaceDiff (mxn_gA x U) u) volume 0 x.t := by
    have h3 := hint.2.2.1
    convert h3 using 1
    funext u
    rw [mxc_pair_split, hz, hg]
    rfl
  have hIs : IntervalIntegrable (x.spaceDiff (mxn_gA x U)) volume 0 x.t := by
    have h4 := hint.2.2.2.1
    convert h4 using 1
    funext u
    unfold mx_Par.spaceDiff
    rw [hz, hg]
    rfl
  have hZv : ∫ u in (0 : ℝ)..x.t, (x.pairDiff (mxn_gA x U) u - x.spaceDiff (mxn_gA x U) u) =
      Work.Zv ζ x.pars x.A (x.H.entry x.D) x.D.γ x.t (mxn_gA x U) := by
    unfold Work.Zv Work.pairs
    congr 1
    funext u
    rw [mxc_pair_split, hz]
    rfl
  -- the pair sum of `s² μ` over the fixed set
  set P : ℝ → ℝ := fun u => ∑ i ∈ x.A, ∑ j ∈ x.A.filter (fun j => i < j),
    x.s2 * Sparse.mu (‖(x.D.γ u i).1 - (x.D.γ u j).1‖ / x.D.ε) with hPdef
  have hmu0 : ∀ r : ℝ, 0 ≤ r → 0 ≤ Sparse.mu r := fun r hr => by
    unfold Sparse.mu; exact inv_nonneg.2 (by linarith)
  have hterm0 : ∀ u i j, 0 ≤ x.s2 * Sparse.mu (‖(x.D.γ u i).1 - (x.D.γ u j).1‖ / x.D.ε) := fun u i j =>
    mul_nonneg hs20.le (hmu0 _ (div_nonneg (norm_nonneg _) hε.le))
  have hP0 : ∀ u, 0 ≤ P u := fun u =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hterm0 u i j
  have hPint : IntervalIntegrable P volume 0 x.t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht0]
    have hcX : ∀ i, ContinuousOn (fun u => (x.D.γ u i).1) (Icc 0 x.t) := fun i t ht =>
      (hx.data.system.position i (Finset.mem_univ i) t ht).continuousWithinAt
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    refine continuousOn_const.mul ?_
    unfold Sparse.mu
    refine ContinuousOn.inv₀ (continuousOn_const.add ((((hcX i).sub (hcX j)).norm).div_const _))
      (fun u _ => ?_)
    have : 0 ≤ ‖(x.D.γ u i).1 - (x.D.γ u j).1‖ / x.D.ε := div_nonneg (norm_nonneg _) hε.le
    exact ne_of_gt (by positivity)
  have hBP : ∀ u (G : Fin N → Fin N → ℝ) (c : ℝ), 0 ≤ c →
      (∀ i ∈ x.B u, ∀ j ∈ x.B u, G i j ≤ c * (x.s2 * Sparse.mu (‖(x.D.γ u i).1 - (x.D.γ u j).1‖ / x.D.ε))) →
      ∑ i ∈ x.B u, ∑ j ∈ (x.B u).filter (fun j => i < j), G i j ≤ c * P u := by
    intro u G c hc h
    have hsub : x.B u ⊆ x.A := Finset.filter_subset _ _
    rw [hPdef]
    simp only [Finset.mul_sum]
    refine (Finset.sum_le_sum (g := fun i => ∑ j ∈ (x.B u).filter (fun j => i < j),
      c * (x.s2 * Sparse.mu (‖(x.D.γ u i).1 - (x.D.γ u j).1‖ / x.D.ε))) fun i hi =>
        Finset.sum_le_sum fun j hj => h i hi j (Finset.mem_filter.1 hj).1).trans ?_
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ hsub) (fun j _ _ => mul_nonneg hc (hterm0 u i j))).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ =>
      Finset.sum_nonneg fun j _ => mul_nonneg hc (hterm0 u i j)
  -- the price
  have hfb := hfix ζ hζ hCzb N hNf hN2 x.pars x.A (x.H.entry x.D) x.D.γ x.t hd
  have hs2P : Work.s x.pars N ^ 2 = x.s2 := Real.sq_sqrt hs20.le
  have hprice : ∫ u in (0 : ℝ)..x.t, P u ≤
      CF * logScale N ^ mF * x.D.k ^ 2 * Real.sqrt (charge N * sc eW N * x.t) := by
    have h := hfb.price 0 ⟨le_rfl, ht0⟩ x.t ⟨ht0, le_rfl⟩
    rw [hs2P, sub_zero] at h
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_left (min_le_right _ _)
      (mul_nonneg (mul_nonneg hCF.le (pow_nonneg hL0 _)) (sq_nonneg _))
  have hPint0 : 0 ≤ ∫ u in (0 : ℝ)..x.t, P u := intervalIntegral.integral_nonneg ht0 fun u _ => hP0 u
  have hKx0 : 0 ≤ Kx := div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCx hCnt0) hs20.le) (sq_nonneg _)) hhhp.le
  have hM20 : 0 ≤ M2 := div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (add_nonneg (by linarith) (mul_nonneg hC3 hCE.le)) hCnt0) hs20.le) (sq_nonneg _)) hhhp.le
  have hCg00 : 0 ≤ Cg0 := mul_nonneg (mul_nonneg (mul_nonneg hC2 hCnt0) hs20.le) (sq_nonneg _)
  -- the spatial part
  have hsp : ∀ u ∈ Icc 0 x.t, -x.spaceDiff (mxn_gA x U) u ≤ 8 * Kx * P u := by
    intro u hu
    have e : -x.spaceDiff (mxn_gA x U) u = ∑ i ∈ x.B u, ∑ j ∈ (x.B u).filter (fun j => i < j),
        -((Work.Ag (mxn_gA x U) u (x.D.γ u i).1 (x.D.γ u i).2 -
            Work.Ag (mxn_gA x U) u (x.D.γ u j).1 (x.D.γ u i).2)
          (charge N • coreForce x.D.ζ x.D.ε ((x.D.γ u i).1 - (x.D.γ u j).1))) := by
      unfold mx_Par.spaceDiff
      simp only [Finset.sum_neg_distrib]
    rw [e]
    refine hBP u _ (8 * Kx) (mul_nonneg (by norm_num) hKx0) fun i _ j _ => ?_
    refine (neg_le_abs _).trans ?_
    have hF0 := mxob_force x.D.ζ (by rw [hz]; exact hζ) hε
      (show 0 ≤ charge N by unfold charge; positivity) ((x.D.γ u i).1 - (x.D.γ u j).1)
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1, ∑ q ∈ x.J, mxob_ind U B' x.hh
        ((x.D.γ u j).1 + s • ((x.D.γ u i).1 - (x.D.γ u j).1) - x.Xb q u) ((x.D.γ u i).2 - x.V q u) ≤ Cnt := by
      intro s hs
      refine hcnt u hu _ _ ?_ ((hbx u hu i).2.trans h36)
      have h := (convex_closedBall (0 : Pos) ((N : ℝ) ^ 3)).add_smul_sub_mem
        (x := (x.D.γ u j).1) (y := (x.D.γ u i).1) (by simpa using (hbx u hu j).1)
        (by simpa using (hbx u hu i).1) hs
      exact le_trans (by simpa using h) h36
    have h := mxob_spatial x.J k hk (fun _ => x.t) x.Xb x.V u (x.D.γ u i).1 (x.D.γ u j).1 (x.D.γ u i).2
      (charge N • coreForce x.D.ζ x.D.ε ((x.D.γ u i).1 - (x.D.γ u j).1)) U B' x.hh hB'
      (e := Cx * (x.s2 / U) * (ℓ / U)) (Cnt := Cnt) (mul_nonneg (mul_nonneg hCx hsU) hℓU)
      (fun y z v F => hb5 y z v F) hseg
    rw [hg]
    refine h.trans ?_
    have h1 : Cx * (x.s2 / U) * (ℓ / U) / B' *
        (‖(x.D.γ u i).1 - (x.D.γ u j).1‖ *
          ‖charge N • coreForce x.D.ζ x.D.ε ((x.D.γ u i).1 - (x.D.γ u j).1)‖) ≤
        (Cx * x.s2 * (l0 ^ 2 / x.hh)) *
          (8 * (x.s2 * Sparse.mu (‖(x.D.γ u i).1 - (x.D.γ u j).1‖ / x.D.ε))) :=
      mul_le_mul heC hF0 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg (mul_nonneg hCx hs20.le) (div_nonneg (sq_nonneg _) hhhp.le))
    refine (mul_le_mul_of_nonneg_right h1 hCnt0).trans (le_of_eq ?_)
    rw [hKxdef]; ring
  have hspint : -(∫ u in (0 : ℝ)..x.t, x.spaceDiff (mxn_gA x U) u) ≤ 8 * Kx * ∫ u in (0 : ℝ)..x.t, P u := by
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on ht0 hIs.neg (hPint.const_mul _) hsp
  -- the velocity part
  have htest : Work.Test x.t (mxn_gA x U) (∅ ∪ x.J.image (fun _ => x.t)) := by
    rw [hg]; exact mx_fam_test hsrc k hk (fun _ => x.t) (fun j _ => ⟨ht0, le_rfl⟩)
  have hbound : ∀ u ∈ Icc 0 x.t, ∀ y v : Pos, Work.Box N (2 * 3) y v →
      ‖Work.Hg (mxn_gA x U) u y v‖ + x.pars.U * ‖iteratedFDeriv ℝ 3 (fun v => mxn_gA x U u (y, v)) v‖ ≤ Cg := by
    intro u hu y v hbv
    have hy : ‖y‖ ≤ (N : ℝ) ^ 6 := by
      have h := hbv.1
      rwa [Real.rpow_natCast] at h
    have hv : ‖v‖ ≤ (N : ℝ) ^ 6 := by
      have h := hbv.2
      rwa [Real.rpow_natCast] at h
    rw [hg]
    refine (mxob_Hg x.J k hk (fun _ => x.t) x.Xb x.V u y v (mxob_ind U B' x.hh) (mxob_ind_nonneg _ _ _)
      (a := C2 * (x.s2 / U) * (ℓ / U) ^ 2) (b := C3 * (x.s2 / U) * (ℓ / U) ^ 3) (W := sc eW N) (Cnt := Cnt)
      ha hbb3 hW0.le hb2 hb3 (hcnt u hu y v hy hv)).trans ?_
    refine (mul_le_mul_of_nonneg_right (add_le_add haC (mul_le_mul_of_nonneg_left hbC hW0.le)) hCnt0).trans
      (le_of_eq ?_)
    rw [hCgdef]; ring
  have hsigned := hsig ζ hζ hCzb N hNs hN2 x.pars x.A (x.H.entry x.D) x.D.γ x.t hd (mxn_gA x U) _ Cg htest hbound
  have hpairs : Work.pairs (Sparse.members x.A (x.H.entry x.D)) x.t (fun u i j =>
      Work.s x.pars N ^ 2 * Sparse.mu (‖(x.D.γ u i).1 - (x.D.γ u j).1‖ / x.pars.ε) *
        ‖Work.DHg (mxn_gA x U) u (x.D.γ u j).1 (x.D.γ u j).2‖) ≤ M2 * ∫ u in (0 : ℝ)..x.t, P u := by
    unfold Work.pairs
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht0,
      intervalIntegral.integral_of_le ht0]
    refine integral_mono_of_nonneg ?_ (hPint.const_mul M2).1 ?_
    · refine ae_of_all _ fun u => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
      refine mul_nonneg ?_ (mxc_norm_nn (G := Pos →L[ℝ] Pos →L[ℝ] ℝ) _)
      rw [hs2P]; exact hterm0 u i j
    · have hne : ∀ᵐ u ∂(volume.restrict (Ioc 0 x.t)), u ≠ x.t :=
        ae_restrict_of_ae (Measure.ae_ne volume x.t)
      filter_upwards [hne, ae_restrict_mem measurableSet_Ioc] with u hut hu
      have huo : u ∈ Ioo 0 x.t := ⟨hu.1, lt_of_le_of_ne hu.2 hut⟩
      have huc : u ∈ Icc 0 x.t := ⟨hu.1.le, hu.2⟩
      refine hBP u _ M2 hM20 fun i _ j _ => ?_
      have hnu : u ∉ (∅ : Finset ℝ) ∪ x.J.image (fun _ => x.t) := by
        intro h
        rw [Finset.empty_union, Finset.mem_image] at h
        obtain ⟨_, _, h'⟩ := h
        exact hut h'.symm
      have hD : ‖Work.DHg (mxn_gA x U) u (x.D.γ u j).1 (x.D.γ u j).2‖ ≤ M2 := by
        rw [hg]
        refine (mxob_DHg hsrc k hk (fun _ => x.t) huo hnu _ _ (mxob_ind U B' x.hh) (mxob_ind_nonneg _ _ _)
          (b := C3 * (x.s2 / U) * (ℓ / U) ^ 3)
          (c := Cb * (x.s2 / (B' * U ^ 2) + x.s2 * ℓ ^ 2 / (x.hh * U ^ 2))) (CE := CE) (Cnt := Cnt) hbb3
          (mul_nonneg hCb (add_nonneg (div_nonneg hs20.le (mul_nonneg hB'.le (sq_nonneg _)))
            (div_nonneg (mul_nonneg hs20.le (sq_nonneg _)) (mul_nonneg hhhp.le (sq_nonneg _))))) hCE.le
          hb3 hb4 (fun q _ => hx.acc_ref q u huc)
          (hcnt u huc _ _ ((hbx u huc j).1.trans h36) ((hbx u huc j).2.trans h36))).trans ?_
        refine (mul_le_mul_of_nonneg_right (add_le_add hcC (mul_le_mul_of_nonneg_right hbC' hCE.le))
          hCnt0).trans (le_of_eq ?_)
        rw [hM2def]; ring
      rw [hs2P, mul_comm M2]
      exact mul_le_mul_of_nonneg_left hD (hterm0 u i j)
  have hjumps : ∑ τ ∈ (∅ : Finset ℝ) ∪ x.J.image (fun _ => x.t),
      ∑ i ∈ Sparse.members x.A (x.H.entry x.D) τ,
        ∑ j ∈ (Sparse.members x.A (x.H.entry x.D) τ).filter (fun j => i < j),
          Work.s x.pars N ^ 2 * Sparse.mu (‖(x.D.γ τ i).1 - (x.D.γ τ j).1‖ / x.pars.ε) *
            ‖Work.jump (mxn_gA x U) τ (x.D.γ τ j).1 (x.D.γ τ j).2‖ ≤ x.D.k ^ 2 * x.s2 * Cg0 := by
    rw [hg, hs2P]
    have hX0 : ∀ j, ∀ u, u ≤ 0 → x.Xb j u = x.Xb j 0 := fun j u hu => by
      unfold mx_Par.Xb; rw [max_eq_right hu, max_self]
    have hV0 : ∀ j, ∀ u, u ≤ 0 → x.V j u = x.V j 0 := fun j u hu => by
      unfold mx_Par.V; rw [max_eq_right hu, max_self]
    refine mxc_jump_sum hsrc k hk hX0 hV0 hx.tpos _ (fun τ hτ => ?_) x.A (x.H.entry x.D) x.D.γ x.D.ε x.s2 Cg0
      x.D.k hε.le hs20.le hCg00 ?_ (fun j _ u hu => ?_)
    · rw [Finset.empty_union, Finset.mem_image] at hτ
      obtain ⟨_, _, h'⟩ := hτ
      rw [← h']; exact ⟨ht0, le_rfl⟩
    · exact le_trans (by exact_mod_cast Finset.card_filter_le _ _) hx.data.card
    · have huc : u ∈ Icc 0 x.t := ⟨hu.1.le, hu.2.le⟩
      have htm : x.t ∈ Icc 0 x.t := ⟨ht0, le_rfl⟩
      have h := mxob_Hg x.J k hk (fun _ => x.t) x.Xb x.V u (x.D.γ x.t j).1 (x.D.γ x.t j).2
        (mxob_ind U B' x.hh) (mxob_ind_nonneg _ _ _) (a := C2 * (x.s2 / U) * (ℓ / U) ^ 2)
        (b := C3 * (x.s2 / U) * (ℓ / U) ^ 3) (W := 0) (Cnt := Cnt) ha hbb3 le_rfl hb2 hb3
        (hcnt u huc _ _ ((hbx x.t htm j).1.trans h36) ((hbx x.t htm j).2.trans h36))
      rw [zero_mul, zero_mul, add_zero, add_zero] at h
      refine h.trans ?_
      refine (mul_le_mul_of_nonneg_right haC hCnt0).trans (le_of_eq ?_)
      rw [hCg0def]; ring
  -- the sum
  have hgain : Work.gain x.pars N =
      x.D.k ^ (3 / 2 : ℝ) * sc eW N * Real.sqrt x.s2 + x.D.k ^ 2 * Real.sqrt x.s2 ^ 2 := rfl
  have hNeta : (N : ℝ) ^ eta = sc eta N := rfl
  have hZvle : |Work.Zv ζ x.pars x.A (x.H.entry x.D) x.D.γ x.t (mxn_gA x U)| ≤
      sc eta N * Cg * (x.D.k ^ (3 / 2 : ℝ) * sc eW N * Real.sqrt x.s2 + x.D.k ^ 2 * Real.sqrt x.s2 ^ 2) +
        Cs * (M2 * (∫ u in (0 : ℝ)..x.t, P u) + x.D.k ^ 2 * x.s2 * Cg0) := by
    refine hsigned.trans ?_
    rw [hNeta, hgain]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hpairs hjumps) hCs.le)
  have hsplit : -(∫ u in (0 : ℝ)..x.t, x.pairDiff (mxn_gA x U) u) =
      -(∫ u in (0 : ℝ)..x.t, x.spaceDiff (mxn_gA x U) u) -
        Work.Zv ζ x.pars x.A (x.H.entry x.D) x.D.γ x.t (mxn_gA x U) := by
    have h : ∫ u in (0 : ℝ)..x.t, x.pairDiff (mxn_gA x U) u =
        (∫ u in (0 : ℝ)..x.t, x.spaceDiff (mxn_gA x U) u) +
          ∫ u in (0 : ℝ)..x.t, (x.pairDiff (mxn_gA x U) u - x.spaceDiff (mxn_gA x U) u) := by
      rw [← intervalIntegral.integral_add hIs hIz]
      congr 1
      funext u
      ring
    rw [h, hZv]; ring
  have hkup : x.D.k ≤ max CR 0 * sc (100315 * eta) N :=
    hx.ready.k_up.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (mx_sc_nonneg _ N))
  have hs2up : x.s2 ≤ sc (739 / 1000 - 1) N := by
    have hβ := hx.ready.physical.beta
    have e1 : x.s2 = (N : ℝ) ^ (x.D.β - 1) := by
      have e2 : x.D.ε = (N : ℝ) ^ (-x.D.β) := rfl
      show charge N / x.D.ε = _
      unfold charge
      rw [e2, Real.rpow_neg hNpos.le, Real.rpow_sub hNpos, Real.rpow_one]
      field_simp
    rw [e1]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hβ.2])
  have hfinal := hnum N hNn hN2 x.κ x.res hx.res_prim x.D.k x.s2 x.t Jg hk1 hkup hs20 hs2up ht0 ht2 hJ0 hJ3
    Cnt l0 x.hh x.Zz hCntdef
    (by
      have e1 : x.hh = sc (mx_ehh x.κ) N := mx_hh_eq N x.κ
      have e2 : x.bb = sc (mx_ebb x.κ) N := mx_bcl_eq N x.κ
      rw [hl0def, e1, e2])
    (mx_hh_eq N x.κ) rfl
  rw [← hCgdef, ← hCg0def, ← hM2def] at hfinal
  have hK8 : 8 * (Cx * Cnt * x.s2 * l0 ^ 2 / x.hh) = 8 * Kx := by rw [hKxdef]
  rw [hK8] at hfinal
  have hsum0 : 0 ≤ Cs * M2 + 8 * Kx := add_nonneg (mul_nonneg hCs.le hM20) (mul_nonneg (by norm_num) hKx0)
  have hfin2 := mul_le_mul_of_nonneg_left hprice hsum0
  rw [pow_zero, mul_one, hsplit]
  have habs := neg_le_abs (Work.Zv ζ x.pars x.A (x.H.entry x.D) x.D.γ x.t (mxn_gA x U))
  clear_value Cg Cg0 M2 Kx
  generalize (∫ u in (0 : ℝ)..x.t, x.spaceDiff (mxn_gA x U) u) = Isd at hspint ⊢
  generalize Work.Zv ζ x.pars x.A (x.H.entry x.D) x.D.γ x.t (mxn_gA x U) = Z at habs hZvle ⊢
  generalize (∫ u in (0 : ℝ)..x.t, P u) = IP at hspint hZvle hfin2
  have e : ∀ main Q : ℝ, 8 * Kx * IP + (main + Cs * (M2 * IP + Q)) = main + Cs * Q + (Cs * M2 + 8 * Kx) * IP :=
    fun main Q => by ring
  exact mxob_last hfinal hfin2 habs hZvle hspint (e _ _) rfl

end ChaosF.Proofs
