module

public import ChaosF.Section3.Proofs.MxPermS
public import ChaosF.Section3.Proofs.MxBalA2
public import ChaosF.Section3.Proofs.MxLineB
public import ChaosF.Section3.Proofs.MxLineC
public import ChaosF.Section3.Proofs.MxAnnD
public import ChaosF.Section3.Proofs.MxCntL
public import ChaosF.Section3.Proofs.MxPermA1
public import ChaosF.Section3.Proofs.MxAddA1
public import ChaosF.Section3.Proofs.MxFinal
public import ChaosF.Section3.Proofs.MxInt
public import ChaosF.Section3.Proofs.CpBalB
public import ChaosF.Section3.Proofs.MxIntA

/-! # Part F, Section 3: helper lemmas for the annular balance (FILE MxAnnA0, prefix `mxn_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The sources of the line test: the reference paths `X̄_j`, `V̄_j`, acceleration `E f (t₀+u) X̄_j`. -/
lemma mxn_src {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f) (D : Block N)
    (hD : D.Physical T pad f) (hpad : D.tf < pad) (t : ℝ) (ht : t ≤ D.tf) (S : Finset (Fin N)) :
    mx_Src t S ∅ (fun j u => (D.bar (max u 0) j).1) (fun j u => (D.bar (max u 0) j).2)
      (fun j u => (D.bar (max u 0) j).2) (fun j u => E f (D.t₀ + u) (D.bar u j).1) := by
  have h0 : 0 ≤ D.tf := hD.range.1
  have hmx : ∀ u ∈ Icc 0 t, max u 0 ∈ Icc 0 D.tf := fun u hu =>
    ⟨le_max_right _ _, max_le (hu.2.trans ht) h0⟩
  refine ⟨fun t' ht' => by simp at ht', fun j _ => ⟨?_, ?_⟩, fun j _ a b ha hab hb _ => ?_,
    fun j _ u hu _ => ?_⟩
  · exact ContinuousOn.comp (g := fun u => (D.bar u j).1) (mxi_bar1_c D hD hpad j)
      (by fun_prop : Continuous fun u : ℝ => max u 0).continuousOn hmx
  · exact ContinuousOn.comp (g := fun u => (D.bar u j).2) (mxi_bar2_c D hD hpad j)
      (by fun_prop : Continuous fun u : ℝ => max u 0).continuousOn hmx
  · refine ⟨?_, ?_⟩
    · have h1 : ContDiffOn ℝ 1 (fun u => (D.bar u j).1) (Icc a b) :=
        cp_cap_contDiffOn_of_deriv hab (fun u hu => (mx_bar_hasDeriv D hD hpad j
          ⟨ha.trans hu.1, hu.2.trans (hb.trans ht)⟩).hasDerivWithinAt)
          ((mxi_bar2_c D hD hpad j).mono (Icc_subset_Icc ha (hb.trans ht)))
      refine h1.congr (fun u hu => ?_)
      show (D.bar (max u 0) j).1 = (D.bar u j).1
      rw [max_eq_left (ha.trans hu.1)]
    · have hE := (cp_cap_E_path hf hD.range.1 hpad hD.start (mxi_bar1_c D hD hpad j)).mono
        (Icc_subset_Icc ha (hb.trans ht))
      have h1 : ContDiffOn ℝ 1 (fun u => (D.bar u j).2) (Icc a b) :=
        cp_cap_contDiffOn_of_deriv hab (fun u hu => (mx_bar_snd_hasDeriv D hD hpad j
          ⟨ha.trans hu.1, hu.2.trans (hb.trans ht)⟩).hasDerivWithinAt) hE
      refine h1.congr (fun u hu => ?_)
      show (D.bar (max u 0) j).2 = (D.bar u j).2
      rw [max_eq_left (ha.trans hu.1)]
  · have hu' : u ∈ Icc 0 D.tf := ⟨hu.1.le, hu.2.le.trans ht⟩
    have hevX : (fun v => (D.bar (max v 0) j).1) =ᶠ[𝓝 u] (fun v => (D.bar v j).1) := by
      filter_upwards [Ioi_mem_nhds hu.1] with v hv
      rw [max_eq_left (le_of_lt hv)]
    have hevV : (fun v => (D.bar (max v 0) j).2) =ᶠ[𝓝 u] (fun v => (D.bar v j).2) := by
      filter_upwards [Ioi_mem_nhds hu.1] with v hv
      rw [max_eq_left (le_of_lt hv)]
    have e : max u 0 = u := max_eq_left hu.1.le
    refine ⟨?_, ?_⟩
    · have h := (mx_bar_hasDeriv D hD hpad j hu').congr_of_eventuallyEq hevX
      rw [e]; exact h
    · exact (mx_bar_snd_hasDeriv D hD hpad j hu').congr_of_eventuallyEq hevV

/-- The scale ratio `hh² ≤ 2 width(U) U²` for `U ≥ Wr` (from `mx_exps`, `width(U) ≥ bb/min(1,U^{3/2})`). -/
lemma mxn_ratio (N : ℕ) (hN : 1 ≤ N) (κ : Cls) (U : ℝ) (hU : sc eWr N ≤ U)
    (hlt : 2000 * mx_width N κ U < mx_hh N κ) :
    mx_hh N κ ^ 2 ≤ 2 * mx_width N κ U * U ^ 2 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨hhpos, hA0, hbpos⟩ := mxi_hh_facts N hN0 κ
  have hWr : 0 < sc eWr N := mx_sc_pos _ N hN0
  have hUpos : 0 < U := lt_of_lt_of_le hWr hU
  have hw_eq : mx_width N κ U = mx_A0 N κ + mx_bcl N κ / min 1 (U ^ (3 / 2 : ℝ)) := by
    unfold mx_width at hlt ⊢
    rcases le_total (mx_hh N κ) (mx_A0 N κ + mx_bcl N κ / min 1 (U ^ (3 / 2 : ℝ))) with h | h
    · rw [min_eq_left h] at hlt; exfalso; linarith
    · exact min_eq_right h
  have hw_low : mx_bcl N κ / min 1 (U ^ (3 / 2 : ℝ)) ≤ mx_width N κ U := by
    rw [hw_eq]; linarith
  have hw0 : 0 ≤ mx_width N κ U :=
    (div_pos hbpos (lt_min one_pos (Real.rpow_pos_of_pos hUpos _))).le.trans hw_low
  have hsq_ehh : mx_hh N κ ^ 2 = sc (mx_ehh κ + mx_ehh κ) N := by
    rw [mx_hh_eq, sq, mx_sc_add _ _ N hN0]
  by_cases hU1 : 1 ≤ U
  · have hm1 : min 1 (U ^ (3 / 2 : ℝ)) = 1 := min_eq_left (Real.one_le_rpow hU1 (by norm_num))
    rw [hm1, div_one] at hw_low
    have hsq1 : mx_hh N κ ^ 2 ≤ mx_bcl N κ := by
      rw [hsq_ehh, mx_bcl_eq]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [(mx_exps κ).2.2.2.2.2.2.2.2.2.2.1])
    have hwU : mx_width N κ U ≤ mx_width N κ U * U ^ 2 :=
      le_mul_of_one_le_right hw0 (one_le_pow₀ hU1)
    linarith
  · have hU1' : U < 1 := not_le.1 hU1
    have hp1 : U ^ (3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hUpos.le hU1'.le (by norm_num)
    have hp0 : 0 < U ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hUpos _
    have hq0 : 0 < U ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hUpos _
    have hm : min 1 (U ^ (3 / 2 : ℝ)) = U ^ (3 / 2 : ℝ) := min_eq_right hp1
    rw [hm] at hw_low
    have hpq : U ^ (3 / 2 : ℝ) * U ^ (1 / 2 : ℝ) = U ^ 2 := by
      rw [← Real.rpow_add hUpos, show (3 / 2 : ℝ) + 1 / 2 = 2 by norm_num, Real.rpow_two]
    have hbq : mx_bcl N κ * U ^ (1 / 2 : ℝ) ≤ mx_width N κ U * U ^ 2 := by
      rw [← hpq]
      have h1 : mx_bcl N κ / U ^ (3 / 2 : ℝ) * (U ^ (3 / 2 : ℝ) * U ^ (1 / 2 : ℝ)) ≤
          mx_width N κ U * (U ^ (3 / 2 : ℝ) * U ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hw_low (mul_pos hp0 hq0).le
      have h2 : mx_bcl N κ / U ^ (3 / 2 : ℝ) * (U ^ (3 / 2 : ℝ) * U ^ (1 / 2 : ℝ)) =
          mx_bcl N κ * U ^ (1 / 2 : ℝ) := by
        field_simp
      linarith
    have hS : sc (eWr * (1 / 2)) N ≤ U ^ (1 / 2 : ℝ) := by
      rw [← mx_pow_sc]
      exact Real.rpow_le_rpow (mx_sc_nonneg _ N) hU (by norm_num)
    have hbS : mx_bcl N κ * sc (eWr * (1 / 2)) N ≤ mx_bcl N κ * U ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hS hbpos.le
    have hsq2 : mx_hh N κ ^ 2 ≤ mx_bcl N κ * sc (eWr * (1 / 2)) N := by
      rw [mx_hh_eq, mx_bcl_eq, sq, mx_sc_add _ _ N hN0, mx_sc_add _ _ N hN0]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [(mx_exps κ).2.2.2.2.2.2.2.2.1])
    have hnn : 0 ≤ mx_bcl N κ * U ^ (1 / 2 : ℝ) := mul_nonneg hbpos.le hq0.le
    linarith

/-- `hh ≤ sc(eH) U` for `U ≥ Wr` (from `mx_exps`). -/
lemma mxn_hh_le (N : ℕ) (hN : 1 ≤ N) (κ : Cls) (U : ℝ) (hU : sc eWr N ≤ U) :
    mx_hh N κ ≤ sc eH N * U := by
  have h := (mx_exps κ).2.2.2.1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  rw [mx_hh_eq]
  calc sc (mx_ehh κ) N ≤ sc (eH + eWr) N :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    _ = sc eH N * sc eWr N := Real.rpow_add hN0 _ _
    _ ≤ sc eH N * U := mul_le_mul_of_nonneg_left hU (mx_sc_nonneg _ N)

/-- The velocity derivative of the test, `≤ Cg s²/hh` on its support (`mx_ga_b2`, `m = 1`). -/
lemma mxn_grad : ∃ C : ℝ, 0 ≤ C ∧ ∀ (U hh B' s2 : ℝ) (x v : Pos), 0 < U → 0 < B' → 1000 * B' ≤ hh →
    0 ≤ s2 → hh ^ 2 ≤ B' * U ^ 2 →
    ‖fderiv ℝ (fun v' : Pos => mx_ga U hh B' s2 x v') v‖ ≤
      C * (s2 / hh) * (if U / 4 ≤ ‖v‖ ∧ ‖v‖ ≤ 4 * U ∧ ‖mx_p x v‖ ≤ 100 * B' ∧
          -2 * hh ≤ mx_sig x v ∧ mx_sig x v ≤ 60 * B' then 1 else 0) := by
  obtain ⟨C, hC⟩ := mx_ga_b2
  refine ⟨|C|, abs_nonneg C, fun U hh B' s2 x v hU hB hB1 hs hr => ?_⟩
  have h := hC U hh B' s2 x v hU hB hB1 hs 1 (by norm_num)
  rw [norm_iteratedFDeriv_one] at h
  have key : (s2 / U) * ((hh / B') / U) ≤ s2 / hh := by
    have e : (s2 / U) * ((hh / B') / U) = (s2 / hh) * (hh ^ 2 / (B' * U ^ 2)) := by
      field_simp
    rw [e]
    have hq : hh ^ 2 / (B' * U ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact hr
    have hs' : 0 ≤ s2 / hh := div_nonneg hs (by linarith)
    nlinarith
  split_ifs at h ⊢ with hind
  · have hS : 0 ≤ s2 / U * ((hh / B') / U) :=
      mul_nonneg (div_nonneg hs hU.le) (div_nonneg (div_nonneg (by linarith) hB.le) hU.le)
    have h1 : C * (s2 / U) * ((hh / B') / U) ^ 1 = C * ((s2 / U) * ((hh / B') / U)) := by ring
    have h2 : C * ((s2 / U) * ((hh / B') / U)) ≤ |C| * (s2 / hh) :=
      le_trans (mul_le_mul_of_nonneg_right (le_abs_self C) hS) (mul_le_mul_of_nonneg_left key (abs_nonneg C))
    linarith
  · simp only [mul_zero] at h ⊢
    linarith

/-- The value of the test, `≤ C s²/U` on its support (`mx_ga_b2`, `m = 0`). -/
lemma mxn_val : ∃ C : ℝ, 0 ≤ C ∧ ∀ (U hh B' s2 : ℝ) (x v : Pos), 0 < U → 0 < B' → 1000 * B' ≤ hh →
    0 ≤ s2 → ‖mx_ga U hh B' s2 x v‖ ≤
      C * (s2 / U) * (if U / 4 ≤ ‖v‖ ∧ ‖v‖ ≤ 4 * U ∧ ‖mx_p x v‖ ≤ 100 * B' ∧
          -2 * hh ≤ mx_sig x v ∧ mx_sig x v ≤ 60 * B' then 1 else 0) := by
  obtain ⟨C, hC⟩ := mx_ga_b2
  refine ⟨|C|, abs_nonneg C, fun U hh B' s2 x v hU hB hB1 hs => ?_⟩
  have h := hC U hh B' s2 x v hU hB hB1 hs 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero, pow_zero, mul_one] at h
  split_ifs at h ⊢ with hind
  · have hS : 0 ≤ s2 / U := div_nonneg hs hU.le
    have := mul_le_mul_of_nonneg_right (le_abs_self C) hS
    linarith
  · simp only [mul_zero] at h ⊢
    linarith

/-- The number of current particles is at most `k`. -/
lemma mxn_card_B {N : ℕ} (A : Finset (Fin N)) (entry : Fin N → ℝ) (k : ℝ) (hA : (A.card : ℝ) ≤ k)
    (u : ℝ) : ((Sparse.members A entry u).card : ℝ) ≤ k := by
  refine le_trans ?_ hA
  exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)

/-- The positions of the particles are bounded by `N^6`. -/
lemma mxn_box {ζ : ℝ → ℝ} {P : Work.Pars} {Δ C₀ : ℝ} {A : Finset (Fin N)} {entry : Fin N → ℝ}
    {γ : ℝ → Config N} {T : ℝ} (hN : (1 : ℝ) ≤ N) (hd : Work.Data ζ P Δ C₀ 3 A entry γ T)
    (i : Fin N) (u : ℝ) (hu : u ∈ Icc 0 T) : ‖γ u i‖ ≤ (N : ℝ) ^ 6 := by
  have h := hd.box i u hu
  have e : (N : ℝ) ^ (((3 : ℕ) : ℝ)) = (N : ℝ) ^ (3 : ℕ) := by rw [Real.rpow_natCast]
  rw [e] at h
  exact h.trans (pow_le_pow_right₀ hN (by norm_num))

/-- Integrability of the square-summed accelerations (as in `mxa_acc_int`). -/
lemma mxn_acc_int {ζ : ℝ → ℝ} {T pad Cf cf : ℝ} {m₀ m₁ : ℕ} {K CR CE C₀ : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ}
    {x : mx_Par N} (hx : mx_Hyp ζ T pad Cf cf m₀ m₁ K CR CE C₀ f x) :
    IntervalIntegrable (fun u => ∑ i ∈ x.B u, ‖Work.acc ζ x.D.ε (x.B u) (x.D.γ u) i‖) volume 0 x.t := by
  have hζ : Cutoff ζ := hx.zeta ▸ hx.ready.physical.cut
  have hS : cp_Slabs x.D.ε 1 (1 / 100000) (∅ : Finset ℕ) (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
    ⟨⟨hx.data.pos.2.1, by norm_num, by norm_num, one_pos⟩, by simp, by simp⟩
  exact cp_int_acc ζ hζ x.pars x.A (x.H.entry x.D) x.D.γ x.t 0 (1 / 100000) 1 ∅ (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ => ∅) (fun _ _ => fun _ => 0) (fun _ _ => fun _ => 0)
    hx.data.system hS hx.tpos.le (by intro m hm; simp at hm)

/-- Integrability of the transport integrand `Sm(ql)` on `[0,t]`: measurable and bounded. -/
lemma mxn_ql_int {ζ : ℝ → ℝ} {T pad Cf cf : ℝ} {m₀ m₁ : ℕ} {K CR CE C₀ : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ}
    {x : mx_Par N} (hx : mx_Hyp ζ T pad Cf cf m₀ m₁ K CR CE C₀ f x) (U : ℝ)
    (hpad : x.D.tf < pad) (htf : x.t ≤ x.D.tf) :
    IntervalIntegrable (fun u => x.Sm (mxn_ql x U) u) volume 0 x.t := by
  have hD := hx.ready.physical
  have ht0 : 0 ≤ x.t := hx.tpos.le
  have hSub : Icc 0 x.t ⊆ Icc 0 x.D.tf := Icc_subset_Icc le_rfl htf
  have hg1 : ∀ i, ContinuousOn (fun u => (x.D.γ u i).1) (Icc 0 x.t) := fun i =>
    (mxi_g1_c x.D hD i).mono hSub
  have hg2 : ∀ i, ContinuousOn (fun u => (x.D.γ u i).2) (Icc 0 x.t) := fun i =>
    (mxi_g2_c x.D hD i).mono hSub
  have hV : ∀ j, ContinuousOn (fun u => x.V j u) (Icc 0 x.t) := fun j =>
    (mxi_Vc x.D hD hpad j).mono hSub
  have hXb : ∀ j, ContinuousOn (fun u => x.Xb j u) (Icc 0 x.t) := fun j =>
    ContinuousOn.comp (g := fun u => (x.D.bar u j).1) (mxi_bar1_c x.D hD hpad j)
      (by fun_prop : Continuous fun u : ℝ => max u 0).continuousOn
      (fun u hu => ⟨le_max_right _ _, max_le (hu.2.trans htf) hD.range.1⟩)
  have hvr : ∀ i j, ContinuousOn (fun u => x.vr u i j) (Icc 0 x.t) := fun i j => (hg2 i).sub (hV j)
  have hxr : ∀ i j, ContinuousOn (fun u => (x.D.γ u i).1 - x.Xb j u) (Icc 0 x.t) :=
    fun i j => (hg1 i).sub (hXb j)
  have key : (fun u => x.Sm (mxn_ql x U) u) = fun u => ∑ i ∈ x.A, ∑ j ∈ x.J,
      (if x.H.entry x.D i ≤ u then mxn_ql x U u i j else 0) := by
    funext u
    unfold mx_Par.Sm mx_Par.B Sparse.members
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : x.H.entry x.D i ≤ u <;> simp [h]
  have hterm : ∀ i ∈ x.A, ∀ j ∈ x.J, IntervalIntegrable
      (fun u => if x.H.entry x.D i ≤ u then mxn_ql x U u i j else 0) volume 0 x.t := by
    intro i _ j _
    have hQm : MeasurableSet ({u | ‖(x.D.γ u i).1 - x.Xb j u‖ ≤ 96 * mx_width N x.κ U ∧
        (U / 2 ≤ ‖x.vr u i j‖ ∧ ‖x.vr u i j‖ ≤ 2 * U)} ∩ Icc 0 x.t) :=
      mxi_and (mxi_le (hxr i j).norm continuousOn_const)
        (mxi_and (mxi_le continuousOn_const (hvr i j).norm) (mxi_le (hvr i j).norm continuousOn_const))
    have h := mxi_t1 (e := x.H.entry x.D i) (G := fun _ => x.s2 / (2 * mx_width N x.κ U))
      (Q := fun u => ‖(x.D.γ u i).1 - x.Xb j u‖ ≤ 96 * mx_width N x.κ U ∧
        (U / 2 ≤ ‖x.vr u i j‖ ∧ ‖x.vr u i j‖ ≤ 2 * U)) ht0 continuousOn_const hQm
    have e : (fun u => if x.H.entry x.D i ≤ u then mxn_ql x U u i j else 0) =
        (fun u => if x.H.entry x.D i ≤ u then (fun _ => x.s2 / (2 * mx_width N x.κ U)) u *
          (if ‖(x.D.γ u i).1 - x.Xb j u‖ ≤ 96 * mx_width N x.κ U ∧
            (U / 2 ≤ ‖x.vr u i j‖ ∧ ‖x.vr u i j‖ ≤ 2 * U) then 1 else 0) else 0) := by
      funext u
      unfold mxn_ql
      split_ifs <;> simp_all
    rw [e]
    exact h
  have hi : ∀ i ∈ x.A, IntervalIntegrable
      (fun u => ∑ j ∈ x.J, (if x.H.entry x.D i ≤ u then mxn_ql x U u i j else 0)) volume 0 x.t := by
    intro i hi
    have h := IntervalIntegrable.sum (f := fun j u => if x.H.entry x.D i ≤ u then mxn_ql x U u i j else 0)
      x.J (fun j hj => hterm i hi j hj)
    convert h using 1
    funext u
    simp [Finset.sum_apply]
  rw [key]
  have h := IntervalIntegrable.sum (f := fun i u => ∑ j ∈ x.J,
    (if x.H.entry x.D i ≤ u then mxn_ql x U u i j else 0)) x.A hi
  convert h using 1
  funext u
  simp [Finset.sum_apply]

/-- A bilinear bound: `‖L v‖ ≤ a b` from `‖L‖ ≤ a`, `‖v‖ ≤ b`. -/
lemma mxn_bil (L : Pos →L[ℝ] ℝ) (v : Pos) (a b : ℝ) (hL : ‖L‖ ≤ a) (hv : ‖v‖ ≤ b) (ha : 0 ≤ a) :
    ‖L v‖ ≤ a * b :=
  (L.le_opNorm v).trans (mul_le_mul hL hv (norm_nonneg _) ha)

/-- The derivative of the family `Ag` in a velocity direction, summed over the sources. -/
lemma mxn_Ag_bd (k : Phase → ℝ) (hk : ContDiff ℝ (⊤ : ℕ∞) k) (S : Finset (Fin N)) (τ : Fin N → ℝ)
    (X V : Fin N → ℝ → Pos) (u : ℝ) (x v w : Pos) (a : Fin N → ℝ)
    (ha : ∀ j ∈ S.filter (fun j => u < τ j), ‖fderiv ℝ (fun v' : Pos => k (x - X j u, v')) (v - V j u)‖ ≤ a j) :
    ‖Work.Ag (mx_fam S k τ X V) u x v w‖ ≤ (∑ j ∈ S.filter (fun j => u < τ j), a j) * ‖w‖ := by
  have hd : Differentiable ℝ k := hk.differentiable (by simp)
  rw [mx_fam_Ag S k hk τ X V u x v w, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [← mx_fd_snd hd (x - X j u) (v - V j u) w]
  exact (ContinuousLinearMap.le_opNorm _ w).trans (mul_le_mul_of_nonneg_right (ha j hj) (norm_nonneg _))

end ChaosF.Proofs
