module

public import ChaosF.Section3.Proofs.RfQ
public import ChaosF.Section9.Proofs.LngCCapCrude
public import ChaosF.Section9.Proofs.LngBInhData

/-! The refined bound for a collection of central slabs on a long prefix.
The power saved in the cube of the resolution absorbs the logarithms in the row estimate. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc eW)
open S9 MeasureTheory Set Classical Filter Topology

set_option maxHeartbeats 640000 in
theorem lngC_cap_q (hrow : rf_rowStmt) (hS : Work.SignedUnif) (hF : Work.FixedUnif)
    (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ Cq Cg : ℝ, 0 < Cq ∧ 0 < Cg ∧ ∃ mg N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N → 2 ≤ N →
    ∀ (D : Block N) (H : Entries N) (n : ℕ) (t : ℝ),
    Work.Data ζ (lngB_inh_par D) (1 / 100000) C₀ 3 (before D H n) (entry D H) D.γ t →
    t ≤ 1 → ∀ δ : ℝ, 0 < δ → Cg * logScale N ^ mg ≤ sc δ N → ∀ (J z Cv Ea ev Vb : ℝ) (B : rf_Box), B.s = Work.s (lngB_inh_par D) N →
    rf_Num N (lngC_cap_par D J) B J D.k Cv Ea ev ((N : ℝ) ^ 3) (rf_Kc N) →
    rf_VelProp ζ (lngC_cap_par D J) (before D H n) D.γ t Cv Ea ev →
    (rf_BoxOK N (lngC_cap_par D J) t (100 * logScale N) Vb B ∨
      (J = 1 ∧ rf_BoxOK N (lngC_cap_par D 0) t (100 * logScale N) Vb B)) →
    B.U ≤ (N : ℝ) ^ 5 → 1 ≤ sc z N → sc δ N * (J * J ^ 2) ≤ sc z N →
    (B.n : ℝ) ≤ 3 * (sc z N * max 1 B.U) →
    lngC_cap_QQ D H n t B ≤ Cq * logScale N ^ 2 *
      (D.k * (charge N / D.ε) / B.U * sc z N * max 1 B.U) := by
  obtain ⟨Crow, hCrow, hrow⟩ := hrow
  obtain ⟨Cz, -, hCzB⟩ := Cutoff.exists_bound hζ
  obtain ⟨C, hC, N₂, hpre⟩ := rf_q_pre hS Cz C₀ hC₀
  have hΔ : sigmaStar < 1 / 100000 := by norm_num [sigmaStar, eta]
  obtain ⟨CF, hCF, mF, N₄, hfix⟩ := hF Cz (1 / 100000) C₀ hΔ hC₀ 3
  obtain ⟨N₅, htent⟩ := tent_unif Cz (1 / 100000) C₀ hΔ hC₀ 3
  obtain ⟨N₉, hbig⟩ := rf_logbig (128 * C + 1)
  refine ⟨8 * C + 11, C * 484 * Crow * CF, by positivity, by positivity, mF + 33,
    max (max N₂ N₄) (max N₅ N₉), ?_⟩
  intro N hN hN2 D H n t hD ht1 δ hδ hpoly J z Cv Ea ev Vb B hBs hNum hVP hcase hU5' hPp1 hJ3a hnc
  have hx : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hL1 := rf_one_le_log hN2
  have ht0 : 0 ≤ t := hD.horizon.1
  have hε : 0 < D.ε := hD.pos.2.1
  have hW : 0 < sc eW N := hD.pos.1
  have hk1 : 1 ≤ D.k := hD.pos.2.2.1
  have hεlo : (N : ℝ) ^ (-(3 : ℝ)) ≤ D.ε := by
    simpa only [Nat.cast_ofNat, lngB_inh_par] using hD.poly.2.2.1
  have hJ21 : 1 ≤ J := hNum.one_le_J0
  have hJ2 : 0 < J := lt_of_lt_of_le one_pos hJ21
  set Pw := lngB_inh_par D with hPwdef
  set A := before D H n with hAdef
  set s := Work.s Pw N with hsdef
  have hcharge : 0 < charge N := by
    change 0 < (N : ℝ)⁻¹
    exact inv_pos.2 hx
  have hs2 : s ^ 2 = charge N / D.ε := Real.sq_sqrt (div_pos hcharge hε).le
  have hspos : 0 < s ^ 2 := by rw [hs2]; exact div_pos hcharge hε
  have hsne : s ≠ 0 := fun h => by rw [h] at hspos; simp at hspos
  have hBss : B.s = s := hBs
  obtain ⟨Jb, hJb, hOK⟩ : ∃ Jb : ℝ, 0 ≤ Jb ∧
      rf_BoxOK N (lngC_cap_par D Jb) t (100 * logScale N) Vb B := by
    rcases hcase with h | ⟨_, h⟩
    · exact ⟨J, hJ2.le, h⟩
    · exact ⟨0, le_rfl, h⟩
  have hBU0 : 0 < B.U := hOK.U_pos
  have hwle : B.w ≤ sc eW N := hOK.w_le
  have hwU : B.w ≤ B.U := hwle.trans hNum.W_le_U
  have ha : 0 < B.a := hOK.a_pos
  have h3J : 0 ≤ 3 * (lngC_cap_par D Jb).J * (lngC_cap_par D Jb).τ0 := by
    have h1 : 0 ≤ Jb := hJb
    have h2 : 0 ≤ (lngC_cap_par D Jb).τ0 := (div_pos hε hW).le
    exact mul_nonneg (mul_nonneg (by norm_num) h1) h2
  have hα0 : 0 ≤ B.α := h3J.trans hOK.central.1
  have hβt : B.β ≤ t := hOK.central.2.trans (by linarith)
  have hαβ : B.α ≤ B.β := hOK.le
  have hmemM : ∀ m ∈ B.M, m < B.n := fun m hm => Finset.mem_range.1 hm
  have hSl : cp_Slabs D.ε B.U B.w B.M B.σ B.σ' (fun _ => B.a) :=
    { pos := ⟨hε, hOK.w_pos, hwU, hBU0⟩
      slab := fun m hm => by
        refine ⟨le_min (hOK.n_le m (hmemM m hm)) ?_, ?_, ha⟩
        · unfold rf_Box.σ; linarith
        · refine (min_le_right _ _).trans (le_of_eq ?_)
          unfold rf_Box.σ; ring
      disj := fun m _ m' _ hne => by
        have key : ∀ p q : ℕ, p < q → B.σ' p ≤ B.σ q := by
          intro p q hpq
          refine (min_le_right _ _).trans ?_
          unfold rf_Box.σ
          have : (p : ℝ) + 1 ≤ q := by exact_mod_cast hpq
          have := mul_le_mul_of_nonneg_right this ha.le
          linarith
        rw [Set.disjoint_left]
        intro u h1 h2
        rcases lt_or_gt_of_ne hne with h | h
        · exact absurd (h1.2.trans_le ((key m m' h).trans h2.1.le)) (lt_irrefl u)
        · exact absurd (h2.2.trans_le ((key m' m h).trans h1.1.le)) (lt_irrefl u) }
  have hσ : ∀ m ∈ B.M, 0 ≤ B.σ m ∧ B.σ' m ≤ t := fun m _ => by
    refine ⟨?_, (min_le_left _ _).trans hβt⟩
    unfold rf_Box.σ
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) ha.le
    linarith
  have hBw : B.w = sc eW N / J := hNum.w_eq
  have hLW' : (logScale N) ^ 2 * B.w ≤ B.U / 16 := by rw [hBw]; exact hNum.Lw
  have key := hpre ζ hζ hCzB N (by omega) hN2 Pw A (entry D H) D.γ t hD ht1 hεlo B.U B.w Vb B.M
    B.σ B.σ' (fun _ => B.a) B.𝒞 B.X B.V B.Xd B.Vd B.J hwle hSl hσ hOK.J_sub hOK.J_end
    (fun m hm e he => hOK.c1 m hm e he) (fun m hm e he => hOK.cont m hm e he)
    (fun u hu huJ m hm e he => hOK.deriv u hu huJ m hm e he)
    (fun u hu m hm e he => ⟨(hOK.pos u hu m hm e he).1, (hOK.pos u hu m hm e he).2.2.trans (le_of_eq (by norm_num))⟩)
    (fun u hu m hm e he => (hOK.pos u hu m hm e he).2.1) hOK.Vb_nn hOK.Vb_small hLW' hU5'
  have hPU : Pw.U = sc eW N := rfl
  have hPε : Pw.ε = D.ε := rfl
  have hPk : Pw.k = D.k := rfl
  have hj : sc eW N / B.w = J := by rw [hBw]; field_simp
  have hMc : B.M.card = B.n := Finset.card_range _
  rw [← hsdef, hPU, hPε, hPk, hj, hMc] at key
  set Q : ℝ → Fin N → ℝ := fun u i =>
    cp_Qp D.ε s B.w B.M B.σ B.σ' (fun _ => B.a) B.𝒞 B.X u (D.γ u i).1 (D.γ u i).2 with hQdef
  set I : ℝ := ∫ u in (0 : ℝ)..t, ∑ i ∈ A, Q u i with hIdef
  have hQ0 : ∀ u i, 0 ≤ Q u i := fun u i => cp_Qp_nonneg hε _ _ _
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg ht0 fun u _ => Finset.sum_nonneg fun i _ => hQ0 u i
  have hγc : ∀ i, ContinuousOn (fun u => (D.γ u i).1) (Icc 0 t) ∧
      ContinuousOn (fun u => (D.γ u i).2) (Icc 0 t) := fun i => cp_IS_cont hD.system i
  have hXc : ∀ m ∈ B.M, ∀ e ∈ B.𝒞 m, Continuous (B.X m e) := fun m hm e he => (hOK.cont m hm e he).1
  have hQI : ∀ i, IntervalIntegrable (fun u => Q u i) volume 0 t := fun i =>
    (cp_PC_Qp hε _ _ _ _ _ _ hXc _ _ (hγc i).1 (hγc i).2).intervalIntegrable_of le_rfl ht0 le_rfl
  have hQS : IntervalIntegrable (fun u => ∑ i ∈ A, Q u i) volume 0 t := by
    have := IntervalIntegrable.sum A (f := fun i u => Q u i) (μ := volume) (a := 0) (b := t) fun i _ => hQI i
    simpa only [Finset.sum_fn] using this
  -- `lngC_cap_QQ` is at most the integral over all labels of `A`
  have hQQ : lngC_cap_QQ D H n t B ≤ I := by
    unfold lngC_cap_QQ
    rw [hBss]
    have hQm := cp_int_Q ζ hζ Pw A (entry D H) D.γ t s B.w B.U B.M B.σ B.σ' (fun _ => B.a) B.𝒞 B.X B.V
      hD.system hSl ht0 (fun m hm e he => ⟨(hOK.cont m hm e he).1.continuousOn,
        (hOK.cont m hm e he).2.continuousOn⟩)
    refine intervalIntegral.integral_mono_on ht0 hQm hQS fun u _ => ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => hQ0 u i
  set M : ℝ := max 1 B.U with hMdef
  have hM1 : 1 ≤ M := le_max_left _ _
  set Z : ℝ := D.k * s ^ 2 / B.U with hZdef
  have hZ0 : 0 ≤ Z := div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) hBU0.le
  set Pp := sc z N with hPpdef
  set Jc := J with hJcdef
  have hJc0 : 0 < Jc := hJ2
  have hJ3 : J ^ 3 ≤ Pp := by
    rw [pow_succ']
    exact (le_mul_of_one_le_left (show 0 ≤ J * J ^ 2 by positivity) (show 1 ≤ sc δ N from
      Real.one_le_rpow hx1 hδ.le)).trans hJ3a
  have hfix' := hfix ζ hζ hCzB N (by omega) hN2 Pw A (entry D H) D.γ t hD
  set Par := lngC_cap_par D J with hPar
  have hParε : Par.ε = D.ε := rfl
  have hParW : Par.W = sc eW N := rfl
  have hParJ : Par.J = Jc := rfl
  have hParlam : Par.lam = s ^ 2 / sc eW N ^ 2 := by rw [hs2]; rfl
  have hsP : Work.s Pw N ^ 2 = Par.lam * Par.W ^ 2 := by
    rw [← hsdef, hParlam, hParW]; field_simp
  have hlam0 : 0 < Par.lam := hNum.par.lam_pos
  have hη0 : 0 < Par.eta := hNum.par.eta_pos
  have hXm : ∀ i, ∀ u ∈ Icc 0 t, ‖D.γ u i‖ ≤ (N : ℝ) ^ 3 := fun i u hu => by
    refine (hD.box i u hu).trans (le_of_eq ?_)
    exact Real.rpow_natCast _ _
  have hTP : rf_TentProp Par (logScale N ^ (-(18 / sigmaStar))) A D.γ t :=
    rf_tent_prop (Pw := Pw) Par rfl hε hW hsP rfl
      (htent ζ hζ hCzB N (by omega) hN2 Pw A (entry D H) D.γ t hD)
  set Λr : ℝ := CF * logScale N ^ mF with hΛr
  have hL0 : 0 ≤ logScale N := le_trans zero_le_one hL1
  have hΛr0 : 0 ≤ Λr := mul_nonneg hCF.le (pow_nonneg hL0 _)
  have hRP : rf_RowProp Par (logScale N ^ (-(18 / sigmaStar))) A D.γ t (Λr * D.k ^ 2) :=
    rf_row_prop hfix' Par rfl rfl hW.ne' hlam0.ne' hsP
  have hKP : rf_KinProp Par A D.γ t (Λr * D.k ^ 2) := rf_kin_prop hfix' Par rfl rfl
  have hrows :
      (∑ i ∈ A, ((∫ u in B.α..B.β, Par.lam * rf_L Par.ε A D.γ i u * rf_f Par B D.γ i u) +
        ∑ τ ∈ B.E, Par.lam * rf_L Par.ε A D.γ i τ)) ≤
        64 * Par.eta / Par.J ^ 2 * (∑ i ∈ A, ((∫ u in B.α..B.β, rf_f Par B D.γ i u) + B.E.card)) +
          Crow * ((rf_Kc N : ℝ) + 1) ^ 2 * (Λr / Par.eta ^ 2) * logScale N ^ 13 * max 1 B.U * D.k * Par.J := by
    rcases hcase with h | ⟨hj1, h⟩
    · exact hrow N ζ Par A D.γ t B J D.k Λr Cv Ea ev ((N : ℝ) ^ 3) Vb _ (rf_Kc N)
        hζ hNum hΛr0 hD.system hD.card hXm hVP hTP hRP hKP h
    · have hnn : 0 ≤ ∑ i ∈ A, ((∫ u in B.α..B.β, rf_f Par B D.γ i u) + B.E.card) := by
        refine Finset.sum_nonneg fun i _ => add_nonneg ?_ (Nat.cast_nonneg _)
        exact intervalIntegral.integral_nonneg hαβ fun u _ =>
          rf_f_nonneg Par hε B hBU0.le ha.le D.γ i u
      have hJone : Par.J = 1 := hj1
      have hsmall : Par.lam * D.k ≤ 64 * Par.eta / Par.J ^ 2 := by
        rw [hJone, one_pow, div_one]
        exact hNum.lam_k.trans (by linarith)
      have hk0 : 0 ≤ D.k := zero_le_one.trans hk1
      have hP0 : 0 < Par.J := hJ2
      have hM0 : 0 < max 1 B.U := lt_max_of_lt_left one_pos
      refine (lngC_cap_crude D A (entry D H) B hD h hα0 hβt).trans ?_
      exact (mul_le_mul_of_nonneg_right hsmall hnn).trans (le_add_of_nonneg_right (by positivity))
  -- the densities vanish outside `[α, β]`
  set dens : Fin N → ℝ → ℝ := fun i u =>
    rf_dens D.ε s B.w B.U B.M B.σ B.σ' (fun _ => B.a) B.𝒞 B.X D.γ i u with hdens
  have hfd : ∀ i u, rf_f Par B D.γ i u = dens i u := fun i u => by
    unfold rf_f
    simp only [hdens, rf_dens, hBss, hParε]
  have hsupp : ∀ u, u ∉ Ico B.α B.β → B.M.filter (fun m => u ∈ Ico (B.σ m) (B.σ' m)) = ∅ := by
    intro u hu
    refine Finset.filter_eq_empty_iff.2 fun m _ h => hu ⟨?_, h.2.trans_le (min_le_left _ _)⟩
    refine le_trans ?_ h.1
    unfold rf_Box.σ
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) ha.le
    linarith
  have hd0 : ∀ i u, u ∉ Ico B.α B.β → dens i u = 0 := fun i u hu => by
    simp only [hdens, rf_dens, cp_Qp, hsupp u hu, Finset.sum_empty, mul_zero, add_zero]
  have hQ00 : ∀ i u, u ∉ Ico B.α B.β → Q u i = 0 := fun i u hu => by
    simp only [hQdef, cp_Qp, hsupp u hu, Finset.sum_empty, mul_zero]
  have hcut : ∀ g' : ℝ → ℝ, IntervalIntegrable g' volume 0 t → (∀ u, u ∉ Ico B.α B.β → g' u = 0) →
      ∫ u in (0 : ℝ)..t, g' u = ∫ u in B.α..B.β, g' u := by
    intro g' hi h0
    have hsub : ∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ t → IntervalIntegrable g' volume p q := fun p q hp hpq hq => by
      refine hi.mono_set ?_
      rw [uIcc_of_le hpq, uIcc_of_le ht0]
      exact Icc_subset_Icc hp hq
    have h1 := hsub 0 B.α le_rfl hα0 (hαβ.trans hβt)
    have h2 := hsub B.α B.β hα0 hαβ hβt
    have h3 := hsub B.β t (hα0.trans hαβ) hβt le_rfl
    have z1 : ∫ u in (0 : ℝ)..B.α, g' u = 0 := by
      refine intervalIntegral.integral_zero_ae ?_
      filter_upwards [(Set.countable_singleton B.α).ae_notMem volume] with u hu hmem
      rw [uIoc_of_le hα0] at hmem
      exact h0 u fun h => hu (le_antisymm hmem.2 h.1)
    have z3 : ∫ u in B.β..t, g' u = 0 := by
      refine intervalIntegral.integral_zero_ae (ae_of_all _ fun u hmem => ?_)
      rw [uIoc_of_le hβt] at hmem
      exact h0 u fun h => absurd (hmem.1.trans h.2) (lt_irrefl _)
    rw [← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3,
      ← intervalIntegral.integral_add_adjacent_intervals h1 h2, z1, z3, zero_add, add_zero]
  have hdI : ∀ i, IntervalIntegrable (dens i) volume 0 t := fun i =>
    (rf_dens_PC hε hXc hγc i).intervalIntegrable_of le_rfl ht0 le_rfl
  have hLd : ∀ i, IntervalIntegrable (fun u => Par.lam * rf_L D.ε A D.γ i u * dens i u) volume 0 t := fun i =>
    (cp_PC_mul (cp_PC_mul (cp_PC_const _) (cp_PC_of_continuousOn
        (rf_L_contOn hε A D.γ (fun j => (hγc j).1) i)))
      (rf_dens_PC hε hXc hγc i)).intervalIntegrable_of le_rfl ht0 le_rfl
  have hReq : rf_R Pw A D.γ t B.w B.U B.M B.σ B.σ' (fun _ => B.a) B.𝒞 B.X =
      ∑ i ∈ A, ((∫ u in B.α..B.β, Par.lam * rf_L Par.ε A D.γ i u * rf_f Par B D.γ i u) +
        ∑ τ ∈ B.E, Par.lam * rf_L Par.ε A D.γ i τ) := by
    unfold rf_R
    rw [← hsdef, hPU, hPε, ← hParlam, hParε]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp only [hfd]
    exact hcut _ (hLd i) fun u hu => by
      have h0 := hd0 i u hu
      simp only [hdens] at h0
      rw [h0, mul_zero]
  have hsumf : ∑ i ∈ A, ((∫ u in B.α..B.β, rf_f Par B D.γ i u) + (B.E.card : ℝ)) ≤
      B.U / s ^ 2 * I + 3 * D.k * B.n := by
    have hind : ∀ m ∈ B.M, IntervalIntegrable (fun u => if u ∈ Ico (B.σ m) (B.σ' m) then B.a⁻¹ else (0 : ℝ))
        volume 0 t := fun m _ =>
      (cp_PC_ite_Ico _ _ (cp_PC_const (t := t) B.a⁻¹)).intervalIntegrable_of le_rfl ht0 le_rfl
    have hone : ∀ m ∈ B.M, ∫ u in (0 : ℝ)..t, (if u ∈ Ico (B.σ m) (B.σ' m) then B.a⁻¹ else (0 : ℝ)) ≤ 1 := by
      intro m hm
      have e : (fun u => if u ∈ Ico (B.σ m) (B.σ' m) then B.a⁻¹ else (0 : ℝ)) =
          (Ico (B.σ m) (B.σ' m)).indicator (fun _ => B.a⁻¹) := by
        funext u; simp [Set.indicator_apply]
      rw [e, intervalIntegral.integral_of_le ht0, setIntegral_indicator measurableSet_Ico, setIntegral_const,
        smul_eq_mul]
      obtain ⟨h1, h2, -⟩ := hSl.slab m hm
      have h3 : volume.real (Ioc 0 t ∩ Ico (B.σ m) (B.σ' m)) ≤ B.a := by
        have h4 : volume.real (Ioc 0 t ∩ Ico (B.σ m) (B.σ' m)) ≤ volume.real (Ico (B.σ m) (B.σ' m)) :=
          measureReal_mono inter_subset_right (by simp)
        rw [Real.volume_real_Ico_of_le h1] at h4
        linarith
      exact (mul_le_mul_of_nonneg_right h3 (inv_nonneg.2 ha.le)).trans (mul_inv_cancel₀ ha.ne').le
    have hdb : ∀ i, ∫ u in B.α..B.β, rf_f Par B D.γ i u ≤ B.U / s ^ 2 * (∫ u in (0 : ℝ)..t, Q u i) + B.n := by
      intro i
      simp only [hfd]
      rw [← hcut _ (hdI i) (hd0 i)]
      have e : (fun u => dens i u) = fun u => B.U / s ^ 2 * Q u i +
          ∑ m ∈ B.M, (if u ∈ Ico (B.σ m) (B.σ' m) then B.a⁻¹ else (0 : ℝ)) := by
        funext u
        simp only [hdens, rf_dens, hQdef, Finset.sum_filter]
      have hsI : IntervalIntegrable (fun u => ∑ m ∈ B.M, (if u ∈ Ico (B.σ m) (B.σ' m) then B.a⁻¹ else (0 : ℝ)))
          volume 0 t := by
        have := IntervalIntegrable.sum B.M
          (f := fun m u => if u ∈ Ico (B.σ m) (B.σ' m) then B.a⁻¹ else (0 : ℝ)) hind
        simpa only [Finset.sum_fn] using this
      rw [e, intervalIntegral.integral_add ((hQI i).const_mul _) hsI, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum hind]
      refine add_le_add le_rfl ((Finset.sum_le_card_nsmul _ _ 1 hone).trans (le_of_eq ?_))
      rw [nsmul_one, hMc]
    have hEc : (B.E.card : ℝ) ≤ 2 * B.n := by
      have : B.E.card ≤ 2 * B.n := by
        unfold rf_Box.E
        refine (Finset.card_union_le _ _).trans ?_
        have h1 := Finset.card_image_le (s := B.M) (f := B.σ)
        have h2 := Finset.card_image_le (s := B.M) (f := B.σ')
        omega
      exact_mod_cast this
    refine (Finset.sum_le_sum fun i _ => add_le_add (hdb i) hEc).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← intervalIntegral.integral_finsetSum fun i _ => hQI i, ← hIdef, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, add_assoc]
    refine add_le_add le_rfl ?_
    have := mul_le_mul_of_nonneg_right hD.card (by positivity : (0:ℝ) ≤ 3 * (B.n : ℝ))
    have e : (A.card : ℝ) * B.n + A.card * (2 * B.n) = A.card * (3 * B.n) := by ring
    rw [e]
    refine this.trans (le_of_eq ?_)
    change D.k * (3 * (B.n : ℝ)) = 3 * D.k * B.n
    ring
  rw [← hReq] at hrows
  set R := rf_R Pw A D.γ t B.w B.U B.M B.σ B.σ' (fun _ => B.a) B.𝒞 B.X with hRdef
  set Y : ℝ := Crow * ((rf_Kc N : ℝ) + 1) ^ 2 * (Λr / Par.eta ^ 2) * logScale N ^ 13 * M * D.k * Jc with hYdef
  set E : ℝ := 64 * Par.eta with hEdef
  set j := J with hjdef
  have hR1 : j ^ 2 * (s ^ 2 / B.U * R) ≤ E * (I + 3 * B.n * Z) + s ^ 2 / B.U * (j ^ 2 * Y) := by
    have hq : 0 ≤ s ^ 2 / B.U := div_nonneg (sq_nonneg _) hBU0.le
    have h1 : R ≤ 64 * Par.eta / Jc ^ 2 * (B.U / s ^ 2 * I + 3 * D.k * B.n) + Y := by
      refine hrows.trans ?_
      rw [hParJ]
      exact add_le_add (mul_le_mul_of_nonneg_left hsumf
        (div_nonneg (mul_nonneg (by norm_num) hη0.le) (sq_nonneg _))) le_rfl
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hq) (sq_nonneg j)
    refine h2.trans ?_
    have e : j ^ 2 * (s ^ 2 / B.U * (64 * Par.eta / Jc ^ 2 * (B.U / s ^ 2 * I + 3 * D.k * B.n) + Y)) =
        j ^ 2 / Jc ^ 2 * (E * (I + 3 * B.n * Z)) + s ^ 2 / B.U * (j ^ 2 * Y) := by
      have hUne : B.U ≠ 0 := hBU0.ne'
      have hJne : Jc ≠ 0 := hJc0.ne'
      rw [hZdef, hEdef]; field_simp
    rw [e]
    refine add_le_add (mul_le_of_le_one_left ?_ ?_) le_rfl
    · exact mul_nonneg (mul_nonneg (by norm_num) hη0.le)
        (add_nonneg hI0 (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hZ0))
    · rw [div_le_one (pow_pos hJc0 2)]
  have hbound : I ≤ C * logScale N ^ 2 * (Z * (B.n + j ^ 3) + E * (I + 3 * B.n * Z) +
      s ^ 2 / B.U * (j ^ 2 * Y)) := by
    refine key.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC.le (sq_nonneg _)))
    rw [add_assoc]
    exact add_le_add le_rfl hR1
  have hηe : Par.eta = (logScale N ^ 8)⁻¹ := by
    change logScale N ^ (-(8 : ℝ)) = _
    rw [Real.rpow_neg hL0]; norm_num
  have hLpos : 0 < logScale N := lt_of_lt_of_le one_pos hL1
  have hE : C * logScale N ^ 2 * E ≤ 1 / 2 := by
    have h1 := hbig N (by omega)
    have h2 : logScale N ≤ logScale N ^ 6 := le_self_pow₀ hL1 (by norm_num)
    have e : C * logScale N ^ 2 * E = 64 * C / logScale N ^ 6 := by
      have hLne : logScale N ≠ 0 := hLpos.ne'
      rw [hEdef, hηe]; field_simp
    rw [e, div_le_iff₀ (pow_pos hLpos 6)]
    linarith
  have hX : C * logScale N ^ 2 * (s ^ 2 / B.U * (j ^ 2 * Y)) ≤ Z * Pp * M := by
    set L := logScale N with hLdef
    have hKc := rf_Kc_le hN2
    rw [← hLdef] at hKc
    have hKc2 : ((rf_Kc N : ℝ) + 1) ^ 2 ≤ 484 * L ^ 2 := by
      refine (pow_le_pow_left₀ (by positivity) hKc 2).trans (le_of_eq (by ring))
    have e : C * L ^ 2 * (s ^ 2 / B.U * (j ^ 2 * Y)) =
        (C * L ^ 2 * (((rf_Kc N : ℝ) + 1) ^ 2) * Crow * (CF * L ^ mF) * L ^ 29) * (Jc * j ^ 2) * (Z * M) := by
      have e2 : Λr / Par.eta ^ 2 = CF * L ^ mF * L ^ 16 := by
        rw [hηe, hΛr]
        have hLne : L ≠ 0 := hLpos.ne'
        field_simp
      rw [hYdef, e2, hZdef]; ring
    have h1 : C * L ^ 2 * (((rf_Kc N : ℝ) + 1) ^ 2) * Crow * (CF * L ^ mF) * L ^ 29 ≤
        C * 484 * Crow * CF * L ^ (mF + 33) := by
      have h2 : C * L ^ 2 * (((rf_Kc N : ℝ) + 1) ^ 2) * Crow * (CF * L ^ mF) * L ^ 29 ≤
          C * L ^ 2 * (484 * L ^ 2) * Crow * (CF * L ^ mF) * L ^ 29 := by
        have hL2 : 0 ≤ C * L ^ 2 := mul_nonneg hC.le (sq_nonneg _)
        have hc1 : 0 ≤ CF * L ^ mF := mul_nonneg hCF.le (pow_nonneg hL0 _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hKc2 hL2) hCrow.le) hc1) (pow_nonneg hL0 _)
      refine h2.trans (le_of_eq ?_)
      rw [pow_add]; ring
    have h3 := h1.trans hpoly
    have hZM : 0 ≤ Z * M := mul_nonneg hZ0 (le_trans zero_le_one hM1)
    have hJj : 0 ≤ Jc * j ^ 2 := mul_nonneg hJc0.le (sq_nonneg _)
    rw [e]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hJj) hZM).trans ?_
    have e3 : Z * Pp * M = Pp * (Z * M) := by ring
    rw [e3]
    exact mul_le_mul_of_nonneg_right hJ3a hZM
  have hfinal := rf_q_fin hC.le hL1 hZ0 hPp1 hM1 hI0 (Nat.cast_nonneg _) hnc hJ3 hE hbound hX
  refine hQQ.trans (hfinal.trans (le_of_eq ?_))
  rw [hZdef, hs2, hPpdef, hMdef]

end ChaosF.Proofs
