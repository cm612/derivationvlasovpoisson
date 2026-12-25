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
public import ChaosF.Section3.Proofs.MxAnnA0

/-! # Part F, Section 3: the annular balance for the line test (FILE MxAnnA1, prefix `mxn_`)

`mxd_annA`: the balance `mx_b3` along the reference paths (`X̄_j` positions, `V̄_j` velocities,
`E f (t₀+u) X̄_j` accelerations) for the line test `mxn_gA`, with the line count `mxd_LineStmt`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The indicator of the line count at a particle `i` and a source `j` (the support of `mx_ga_b1`, `mx_ga_b2`). -/
noncomputable def mxn_i2 (x : mx_Par N) (U u : ℝ) (i j : Fin N) : ℝ :=
  if U / 4 ≤ ‖x.vr u i j‖ ∧ ‖x.vr u i j‖ ≤ 4 * U ∧ ‖mx_p ((x.D.γ u i).1 - x.Xb j u) (x.vr u i j)‖ ≤ 100 * (2 * mx_width N x.κ U) ∧
      -2 * x.hh ≤ mx_sig ((x.D.γ u i).1 - x.Xb j u) (x.vr u i j) ∧
      mx_sig ((x.D.γ u i).1 - x.Xb j u) (x.vr u i j) ≤ 60 * (2 * mx_width N x.κ U) then 1 else 0

/-- The transport integral of `mx_b3`, the velocity integral, the acceleration integral and the endpoint sum,
written for the test `mxn_ka` of the speed `U` (definitional forms of `mx_b3`). -/
noncomputable def mxn_I1 (x : mx_Par N) (U : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..x.t, ∑ i ∈ x.B u, ∑ j ∈ x.J.filter (fun j => u < x.t),
    fderiv ℝ (fun y : Pos => mx_ga U x.hh (2 * mx_width N x.κ U) x.s2 y ((x.D.γ u i).2 - x.V j u))
      ((x.D.γ u i).1 - x.Xb j u) ((x.D.γ u i).2 - x.V j u)

noncomputable def mxn_I2 (f : ℝ → Phase → ℝ) (x : mx_Par N) (U : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..x.t, ∑ i ∈ x.B u, ∑ j ∈ x.J.filter (fun j => u < x.t),
    fderiv ℝ (fun v : Pos => mx_ga U x.hh (2 * mx_width N x.κ U) x.s2 ((x.D.γ u i).1 - x.Xb j u) v)
      ((x.D.γ u i).2 - x.V j u) (E f (x.D.t₀ + u) (x.D.bar u j).1)

noncomputable def mxn_I5 (x : mx_Par N) (U : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..x.t, ∑ i ∈ x.B u, Work.Ag (mxn_gA x U) u (x.D.γ u i).1 (x.D.γ u i).2
    (Work.acc x.D.ζ x.D.ε (x.B u) (x.D.γ u) i)

noncomputable def mxn_J0 (x : mx_Par N) (U : ℝ) : ℝ :=
  ∑ j ∈ x.J, ∑ i ∈ x.A.filter (fun i => x.H.entry x.D i ≤ x.t),
    (mxn_ka x U (x.D.γ x.t i - (x.Xb j x.t, x.V j x.t)) -
      mxn_ka x U (x.D.γ (x.H.entry x.D i) i - (x.Xb j (x.H.entry x.D i), x.V j (x.H.entry x.D i))))

/-- The splitting of a difference of linear maps. -/
lemma mxn_split3 (A B C : Pos →L[ℝ] ℝ) (F : Pos) : (A - C) F = (A - B) F + (B - C) F := by
  show A F - C F = (A F - B F) + (B F - C F)
  ring

/-- **The annular term at one speed** (`mxd_AnnAStmt`). -/
theorem mxd_annA (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ) (hζ : Cutoff ζ)
    (hline : mxd_LineStmt ζ T pad Cf cf m₀ m₁ K CR) : mxd_AnnAStmt ζ T pad Cf cf m₀ m₁ K CR := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hgb1⟩ := mx_ga_b1
  obtain ⟨Cg, hCg0, hCg⟩ := mxn_grad
  obtain ⟨Cv, hCv0, hCv⟩ := mxn_val
  intro CE C₀ hCE hC₀ M hM
  obtain ⟨CL, cL, hCL, hcL, pL, NL, hL⟩ := hline CE C₀ hCE hC₀ M hM
  obtain ⟨NK, hNK⟩ := mxa_logbig (2 * C₁ * CL + 2 * Cv * CL + 2 * Cg * CE * CL + Cg * CL * C₀)
  obtain ⟨Npad, hpad⟩ := mxa_pad ζ T pad Cf cf m₀ m₁ K CR CE C₀
  refine ⟨1 / c₁, 1, by positivity, one_pos, pL + 1, max NL (max NK Npad), ?_⟩
  intro f N hN hN2 x hx
  simp only [max_le_iff] at hN
  obtain ⟨hNL, hNK', hNp⟩ := hN
  have hz := hx.zeta
  subst hz
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hKN := hNK N hNK'
  have hII := mxi_hh_facts N hN0 x.κ
  have hhpos : 0 < x.hh := hII.1
  have hA0 : 0 ≤ mx_A0 N x.κ := hII.2.1
  have hbb : 0 < mx_bcl N x.κ := hII.2.2
  have hε : 0 < x.D.ε := hx.data.pos.2.1
  have hs2 : 0 ≤ x.s2 := div_nonneg (by unfold charge; positivity) hε.le
  have hk1 : (1 : ℝ) ≤ x.D.k := hx.data.pos.2.2.1
  have hL1 : 1 ≤ logScale N := mxa_L1 N hN2
  have hL0 : 0 ≤ logScale N := by linarith
  have hLp : 0 ≤ logScale N ^ pL := pow_nonneg hL0 _
  have hsc0 : 0 ≤ sc eH N := mx_sc_nonneg _ N
  have hZ : x.Zz = x.D.k * sc eH N * (x.s2 / x.hh) := by unfold mx_Par.Zz; ring
  have hpd := hpad f N hNp hN2 x hx
  have hpadlt : x.D.tf < pad := hpd.1
  have htf : x.t ≤ x.D.tf := hpd.2
  have htH : x.t ≤ 2 * sc eH N := htf.trans hx.ready.physical.range.2
  have ht0 : 0 ≤ x.t := hx.tpos.le
  have hent : ∀ i ∈ x.A, 0 ≤ x.H.entry x.D i := fun i _ =>
    mxf_entry_nonneg x.D x.H hx.hist hx.ready.physical.range.1 i
  have hsrc : mx_Src x.t x.J ∅ x.Xb x.V x.V (fun j u => E f (x.D.t₀ + u) (x.D.bar u j).1) :=
    mxn_src hx.ready.data x.D hx.ready.physical hpadlt x.t htf x.J
  have hcard : ((x.A.card : ℝ)) ≤ x.D.k := hx.data.card
  have hcount := hL f N hNL hN2 x hx
  intro l
  dsimp only
  intro hUle hvs hw
  set U : ℝ := (2 : ℝ) ^ l * sc eWr N with hUdef
  have hUpos : 0 < U := mul_pos (by positivity) (mx_sc_pos _ N hN0)
  have hWr : sc eWr N ≤ U :=
    le_mul_of_one_le_left (mx_sc_nonneg _ N) (one_le_pow₀ (by norm_num))
  have hwid : 0 < mx_width N x.κ U := by
    unfold mx_width
    refine lt_min hhpos ?_
    have h1 : 0 < min 1 (U ^ (3 / 2 : ℝ)) := lt_min one_pos (Real.rpow_pos_of_pos hUpos _)
    have h2 := div_pos hbb h1
    linarith
  have hB : 0 < 2 * mx_width N x.κ U := by linarith
  have h1000 : 1000 * (2 * mx_width N x.κ U) ≤ x.hh := by linarith
  have hsq : x.hh ^ 2 ≤ (2 * mx_width N x.κ U) * U ^ 2 := mxn_ratio N (by omega) x.κ U hWr hw
  have hsU : x.s2 / U ≤ sc eH N * (x.s2 / x.hh) := by
    have h1 : x.hh ≤ sc eH N * U := mxn_hh_le N (by omega) x.κ U hWr
    have h2 : x.hh / U ≤ sc eH N := (div_le_iff₀ hUpos).mpr h1
    have hhne : x.hh ≠ 0 := hhpos.ne'
    have hUne : U ≠ 0 := hUpos.ne'
    calc x.s2 / U = (x.s2 / x.hh) * (x.hh / U) := by field_simp
      _ ≤ (x.s2 / x.hh) * sc eH N := mul_le_mul_of_nonneg_left h2 (div_nonneg hs2 hhpos.le)
      _ = sc eH N * (x.s2 / x.hh) := by ring
  have hcnt : ∀ u ∈ Icc 0 x.t, ∀ i : Fin N, ∑ j ∈ x.J, mxn_i2 x U u i j ≤ CL * logScale N ^ pL := by
    intro u hu i
    exact (Finset.sum_boole _ _).le.trans (hcount u hu (x.D.γ u i) (mxn_box hN1 hx.data i u hu) l hUle hvs hw)
  have hI2nn : ∀ u i j, 0 ≤ mxn_i2 x U u i j := fun u i j => by
    unfold mxn_i2; split_ifs <;> norm_num
  have hsumI2 : ∀ u ∈ Ioo 0 x.t, ∑ i ∈ x.B u, ∑ j ∈ x.J, mxn_i2 x U u i j ≤
      x.D.k * (CL * logScale N ^ pL) := by
    intro u hu
    calc ∑ i ∈ x.B u, ∑ j ∈ x.J, mxn_i2 x U u i j ≤ ∑ i ∈ x.B u, (CL * logScale N ^ pL) :=
          Finset.sum_le_sum fun i _ => hcnt u (Ioo_subset_Icc_self hu) i
      _ = ((x.B u).card : ℝ) * (CL * logScale N ^ pL) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ x.D.k * (CL * logScale N ^ pL) :=
          mul_le_mul_of_nonneg_right (mxn_card_B x.A _ _ hcard u) (mul_nonneg hCL.le hLp)
  have hkU : ContDiff ℝ (⊤ : ℕ∞) (mxn_ka x U) :=
    mx_ga_contDiff U x.hh (2 * mx_width N x.κ U) x.s2 hUpos
  have hent' := hent
  have hb3 := mx_b3 hζ hx.data hent hx.tpos hsrc (mxn_ka x U) hkU (fun _ => x.t)
    (fun j _ => ⟨hx.tpos.le, le_rfl⟩)
  have hbi := mx_b3_int hζ hx.data hent hx.tpos hsrc (mxn_ka x U) hkU (fun _ => x.t)
    (fun j _ => ⟨hx.tpos.le, le_rfl⟩)
  have hSmI := mxn_ql_int hx U hpadlt htf
  have hGt : 0 ≤ x.s2 / x.hh := div_nonneg hs2 hhpos.le
  have hZ0 : 0 ≤ x.Zz := by
    rw [hZ]; exact mul_nonneg (mul_nonneg (by linarith) hsc0) hGt
  -- transport: the pointwise lower bound of `mx_b3`'s position integrand
  have hterm : ∀ u ∈ Ioo 0 x.t, ∀ i ∈ x.B u, ∀ j ∈ x.J,
      c₁ * mxn_ql x U u i j - C₁ * (x.s2 / x.hh) * mxn_i2 x U u i j ≤
        fderiv ℝ (fun y : Pos => mx_ga U x.hh (2 * mx_width N x.κ U) x.s2 y ((x.D.γ u i).2 - x.V j u))
          ((x.D.γ u i).1 - x.Xb j u) ((x.D.γ u i).2 - x.V j u) := by
    intro u _ i _ j _
    have h := hgb1 U x.hh (2 * mx_width N x.κ U) x.s2 ((x.D.γ u i).1 - x.Xb j u)
      ((x.D.γ u i).2 - x.V j u) hUpos hB h1000 hs2
    have e96 : 96 * mx_width N x.κ U = 48 * (2 * mx_width N x.κ U) := by ring
    unfold mxn_ql mxn_i2 mx_Par.vr
    rw [e96]
    convert h using 1 <;> ring
  have hsumI2 : ∀ u ∈ Ioo 0 x.t, ∑ i ∈ x.B u, ∑ j ∈ x.J, mxn_i2 x U u i j ≤
      x.D.k * (CL * logScale N ^ pL) := by
    intro u hu
    calc ∑ i ∈ x.B u, ∑ j ∈ x.J, mxn_i2 x U u i j ≤ ∑ i ∈ x.B u, (CL * logScale N ^ pL) :=
          Finset.sum_le_sum fun i _ => hcnt u (Ioo_subset_Icc_self hu) i
      _ = ((x.B u).card : ℝ) * (CL * logScale N ^ pL) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ x.D.k * (CL * logScale N ^ pL) :=
          mul_le_mul_of_nonneg_right (mxn_card_B x.A _ _ hcard u) (mul_nonneg hCL.le hLp)
  have hlow : ∀ u ∈ Ioo 0 x.t, c₁ * x.Sm (mxn_ql x U) u -
      C₁ * (x.s2 / x.hh) * (x.D.k * (CL * logScale N ^ pL)) ≤
      ∑ i ∈ x.B u, ∑ j ∈ x.J.filter (fun j => u < x.t),
        fderiv ℝ (fun y : Pos => mx_ga U x.hh (2 * mx_width N x.κ U) x.s2 y ((x.D.γ u i).2 - x.V j u))
          ((x.D.γ u i).1 - x.Xb j u) ((x.D.γ u i).2 - x.V j u) := by
    intro u hu
    rw [Finset.filter_true_of_mem (fun j _ => hu.2)]
    have hnn : 0 ≤ C₁ * (x.s2 / x.hh) := mul_nonneg hC₁.le hGt
    have e : ∑ i ∈ x.B u, ∑ j ∈ x.J, (c₁ * mxn_ql x U u i j - C₁ * (x.s2 / x.hh) * mxn_i2 x U u i j)
        = c₁ * x.Sm (mxn_ql x U) u - C₁ * (x.s2 / x.hh) * ∑ i ∈ x.B u, ∑ j ∈ x.J, mxn_i2 x U u i j := by
      unfold mx_Par.Sm
      simp only [Finset.sum_sub_distrib, Finset.mul_sum]
    have hm := mul_le_mul_of_nonneg_left (hsumI2 u hu) hnn
    calc c₁ * x.Sm (mxn_ql x U) u - C₁ * (x.s2 / x.hh) * (x.D.k * (CL * logScale N ^ pL))
        ≤ c₁ * x.Sm (mxn_ql x U) u - C₁ * (x.s2 / x.hh) * ∑ i ∈ x.B u, ∑ j ∈ x.J, mxn_i2 x U u i j := by
          linarith [hm]
      _ = ∑ i ∈ x.B u, ∑ j ∈ x.J, (c₁ * mxn_ql x U u i j - C₁ * (x.s2 / x.hh) * mxn_i2 x U u i j) := e.symm
      _ ≤ _ := Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hterm u hu i hi j hj
  have hG1 : IntervalIntegrable (fun u => ∑ i ∈ x.B u, ∑ j ∈ x.J.filter (fun j => u < x.t),
      fderiv ℝ (fun y : Pos => mx_ga U x.hh (2 * mx_width N x.κ U) x.s2 y ((x.D.γ u i).2 - x.V j u))
        ((x.D.γ u i).1 - x.Xb j u) ((x.D.γ u i).2 - x.V j u)) volume 0 x.t := hbi.1
  have hF1 : IntervalIntegrable (fun u => c₁ * x.Sm (mxn_ql x U) u -
      C₁ * (x.s2 / x.hh) * (x.D.k * (CL * logScale N ^ pL))) volume 0 x.t :=
    (hSmI.const_mul c₁).sub intervalIntegrable_const
  have hI1 : c₁ * (∫ u in (0 : ℝ)..x.t, x.Sm (mxn_ql x U) u) -
      x.t * (C₁ * (x.s2 / x.hh) * (x.D.k * (CL * logScale N ^ pL))) ≤ mxn_I1 x U := by
    have hm := intervalIntegral.integral_mono_on_of_le_Ioo ht0 hF1 hG1 hlow
    rw [intervalIntegral.integral_sub (hSmI.const_mul c₁) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hm
    simp only [smul_eq_mul, sub_zero] at hm
    unfold mxn_I1
    linarith [hm]
  -- velocity part
  have hvelpt : ∀ u ∈ Ioo 0 x.t, ∑ i ∈ x.B u, ∑ j ∈ x.J.filter (fun j => u < x.t),
      fderiv ℝ (fun v : Pos => mx_ga U x.hh (2 * mx_width N x.κ U) x.s2 ((x.D.γ u i).1 - x.Xb j u) v)
        ((x.D.γ u i).2 - x.V j u) (E f (x.D.t₀ + u) (x.D.bar u j).1) ≤
      (Cg * (x.s2 / x.hh) * CE) * (x.D.k * (CL * logScale N ^ pL)) := by
    intro u hu
    have hu' : u ∈ Icc 0 x.t := Ioo_subset_Icc_self hu
    rw [Finset.filter_true_of_mem (fun j _ => hu.2)]
    have hterm2 : ∀ i ∈ x.B u, ∀ j ∈ x.J,
        fderiv ℝ (fun v : Pos => mx_ga U x.hh (2 * mx_width N x.κ U) x.s2 ((x.D.γ u i).1 - x.Xb j u) v)
          ((x.D.γ u i).2 - x.V j u) (E f (x.D.t₀ + u) (x.D.bar u j).1) ≤
        (Cg * (x.s2 / x.hh) * CE) * mxn_i2 x U u i j := by
      intro i _ j _
      have hg := hCg U x.hh (2 * mx_width N x.κ U) x.s2 ((x.D.γ u i).1 - x.Xb j u)
        ((x.D.γ u i).2 - x.V j u) hUpos hB h1000 hs2 hsq
      have hV := hx.acc_ref j u hu'
      have hb := mxn_bil _ (E f (x.D.t₀ + u) (x.D.bar u j).1) _ CE hg hV
        (mul_nonneg (mul_nonneg hCg0 hGt) (by split_ifs <;> norm_num))
      refine le_trans ((Real.le_norm_self _).trans hb) (le_of_eq ?_)
      unfold mxn_i2 mx_Par.vr
      ring
    calc _ ≤ ∑ i ∈ x.B u, ∑ j ∈ x.J, (Cg * (x.s2 / x.hh) * CE) * mxn_i2 x U u i j :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hterm2 i hi j hj
      _ = (Cg * (x.s2 / x.hh) * CE) * ∑ i ∈ x.B u, ∑ j ∈ x.J, mxn_i2 x U u i j := by
          simp only [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsumI2 u hu)
          (mul_nonneg (mul_nonneg hCg0 hGt) hCE.le)
  have hI2 : mxn_I2 f x U ≤ x.t * ((Cg * (x.s2 / x.hh) * CE) * (x.D.k * (CL * logScale N ^ pL))) := by
    have hG2 : IntervalIntegrable (fun u => ∑ i ∈ x.B u, ∑ j ∈ x.J.filter (fun j => u < x.t),
        fderiv ℝ (fun v : Pos => mx_ga U x.hh (2 * mx_width N x.κ U) x.s2 ((x.D.γ u i).1 - x.Xb j u) v)
          ((x.D.γ u i).2 - x.V j u) (E f (x.D.t₀ + u) (x.D.bar u j).1)) volume 0 x.t := hbi.2.1
    have hm := intervalIntegral.integral_mono_on_of_le_Ioo ht0 hG2 intervalIntegrable_const hvelpt
    rw [intervalIntegral.integral_const] at hm
    simp only [smul_eq_mul, sub_zero] at hm
    unfold mxn_I2
    linarith [hm]
  -- acceleration part
  have hAgpt : ∀ u ∈ Ioo 0 x.t, -((Cg * (x.s2 / x.hh) * (CL * logScale N ^ pL)) *
      ∑ i ∈ x.B u, ‖Work.acc x.D.ζ x.D.ε (x.B u) (x.D.γ u) i‖) ≤
      ∑ i ∈ x.B u, Work.Ag (mxn_gA x U) u (x.D.γ u i).1 (x.D.γ u i).2
        (Work.acc x.D.ζ x.D.ε (x.B u) (x.D.γ u) i) := by
    intro u hu
    have hu' : u ∈ Icc 0 x.t := Ioo_subset_Icc_self hu
    have hK5 : 0 ≤ Cg * (x.s2 / x.hh) := mul_nonneg hCg0 hGt
    have perpt : ∀ i ∈ x.B u, ‖Work.Ag (mxn_gA x U) u (x.D.γ u i).1 (x.D.γ u i).2
        (Work.acc x.D.ζ x.D.ε (x.B u) (x.D.γ u) i)‖ ≤
        (Cg * (x.s2 / x.hh) * (CL * logScale N ^ pL)) * ‖Work.acc x.D.ζ x.D.ε (x.B u) (x.D.γ u) i‖ := by
      intro i _
      have ha : ∀ j ∈ x.J.filter (fun j => u < (fun _ => x.t) j),
          ‖fderiv ℝ (fun v' : Pos => mxn_ka x U ((x.D.γ u i).1 - x.Xb j u, v')) ((x.D.γ u i).2 - x.V j u)‖ ≤
            Cg * (x.s2 / x.hh) * mxn_i2 x U u i j := by
        intro j _
        exact hCg U x.hh (2 * mx_width N x.κ U) x.s2 ((x.D.γ u i).1 - x.Xb j u)
          ((x.D.γ u i).2 - x.V j u) hUpos hB h1000 hs2 hsq
      have hA := mxn_Ag_bd (mxn_ka x U) hkU x.J (fun _ => x.t) x.Xb x.V u (x.D.γ u i).1 (x.D.γ u i).2
        (Work.acc x.D.ζ x.D.ε (x.B u) (x.D.γ u) i) (fun j => Cg * (x.s2 / x.hh) * mxn_i2 x U u i j) ha
      have hsum : ∑ j ∈ x.J.filter (fun j => u < (fun _ => x.t) j), Cg * (x.s2 / x.hh) * mxn_i2 x U u i j
          ≤ Cg * (x.s2 / x.hh) * (CL * logScale N ^ pL) := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ hK5
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun j _ _ => hI2nn u i j)).trans (hcnt u hu' i)
      exact hA.trans (mul_le_mul_of_nonneg_right hsum (norm_nonneg _))
    have hnorm : ‖∑ i ∈ x.B u, Work.Ag (mxn_gA x U) u (x.D.γ u i).1 (x.D.γ u i).2
        (Work.acc x.D.ζ x.D.ε (x.B u) (x.D.γ u) i)‖ ≤
        (Cg * (x.s2 / x.hh) * (CL * logScale N ^ pL)) * ∑ i ∈ x.B u, ‖Work.acc x.D.ζ x.D.ε (x.B u) (x.D.γ u) i‖ :=
      (norm_sum_le _ _).trans (by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi => perpt i hi)
    have habs : |∑ i ∈ x.B u, Work.Ag (mxn_gA x U) u (x.D.γ u i).1 (x.D.γ u i).2
        (Work.acc x.D.ζ x.D.ε (x.B u) (x.D.γ u) i)| ≤
        (Cg * (x.s2 / x.hh) * (CL * logScale N ^ pL)) * ∑ i ∈ x.B u, ‖Work.acc x.D.ζ x.D.ε (x.B u) (x.D.γ u) i‖ := by
      rw [← Real.norm_eq_abs]; exact hnorm
    linarith [neg_abs_le (∑ i ∈ x.B u, Work.Ag (mxn_gA x U) u (x.D.γ u i).1 (x.D.γ u i).2
        (Work.acc x.D.ζ x.D.ε (x.B u) (x.D.γ u) i))]
  have hI5 : -((Cg * (x.s2 / x.hh) * (CL * logScale N ^ pL)) * (C₀ * x.D.k * sc eH N)) ≤ mxn_I5 x U := by
    have hneg : IntervalIntegrable (fun u => -((Cg * (x.s2 / x.hh) * (CL * logScale N ^ pL)) *
        ∑ i ∈ x.B u, ‖Work.acc x.D.ζ x.D.ε (x.B u) (x.D.γ u) i‖)) volume 0 x.t :=
      ((mxn_acc_int hx).const_mul (Cg * (x.s2 / x.hh) * (CL * logScale N ^ pL))).neg
    have hG5 : IntervalIntegrable (fun u => ∑ i ∈ x.B u, Work.Ag (mxn_gA x U) u (x.D.γ u i).1 (x.D.γ u i).2
        (Work.acc x.D.ζ x.D.ε (x.B u) (x.D.γ u) i)) volume 0 x.t := hbi.2.2.2.2
    have hm := intervalIntegral.integral_mono_on_of_le_Ioo ht0 hneg hG5 hAgpt
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hm
    have hK5 : 0 ≤ Cg * (x.s2 / x.hh) * (CL * logScale N ^ pL) :=
      mul_nonneg (mul_nonneg hCg0 hGt) (mul_nonneg hCL.le hLp)
    have hext := mul_le_mul_of_nonneg_left hx.ext hK5
    unfold mxn_I5
    linarith [hm, hext]
  -- the value bound of one line test at a particle (`mxn_val`)
  have hvalu : ∀ u i j, |mxn_ka x U (x.D.γ u i - (x.Xb j u, x.V j u))| ≤
      Cv * (x.s2 / U) * mxn_i2 x U u i j := by
    intro u i j
    rw [← Real.norm_eq_abs]
    have h := hCv U x.hh (2 * mx_width N x.κ U) x.s2 ((x.D.γ u i).1 - x.Xb j u)
      ((x.D.γ u i).2 - x.V j u) hUpos hB h1000 hs2
    unfold mxn_ka mxn_i2 mx_Par.vr
    exact h
  have hcs : 0 ≤ Cv * (x.s2 / U) := mul_nonneg hCv0 (div_nonneg hs2 hUpos.le)
  have hc0 : 0 ≤ CL * logScale N ^ pL := mul_nonneg hCL.le hLp
  have hcF : ((x.A.filter (fun i => x.H.entry x.D i ≤ x.t)).card : ℝ) ≤ x.D.k :=
    le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hcard
  -- the boundary term `J0`: each particle contributes at most a constant times `s²/U`
  have hJ0 : mxn_J0 x U ≤ x.D.k * (Cv * (x.s2 / U) * (2 * (CL * logScale N ^ pL))) := by
    unfold mxn_J0
    rw [Finset.sum_comm]
    have hper : ∀ i ∈ x.A.filter (fun i => x.H.entry x.D i ≤ x.t), ∑ j ∈ x.J,
        (mxn_ka x U (x.D.γ x.t i - (x.Xb j x.t, x.V j x.t)) -
          mxn_ka x U (x.D.γ (x.H.entry x.D i) i - (x.Xb j (x.H.entry x.D i), x.V j (x.H.entry x.D i))))
        ≤ Cv * (x.s2 / U) * (2 * (CL * logScale N ^ pL)) := by
      intro i hi
      have hie : x.H.entry x.D i ≤ x.t := (Finset.mem_filter.1 hi).2
      have hei : x.H.entry x.D i ∈ Icc 0 x.t := ⟨hent i (Finset.mem_filter.1 hi).1, hie⟩
      refine le_trans (Finset.sum_le_sum (g := fun j => Cv * (x.s2 / U) *
        (mxn_i2 x U x.t i j + mxn_i2 x U (x.H.entry x.D i) i j)) fun j _ => ?_) ?_
      · refine (le_abs_self _).trans ((abs_sub _ _).trans ?_)
        linarith [hvalu x.t i j, hvalu (x.H.entry x.D i) i j]
      · have hs : ∑ j ∈ x.J, Cv * (x.s2 / U) * (mxn_i2 x U x.t i j + mxn_i2 x U (x.H.entry x.D i) i j)
            = Cv * (x.s2 / U) * (∑ j ∈ x.J, mxn_i2 x U x.t i j +
              ∑ j ∈ x.J, mxn_i2 x U (x.H.entry x.D i) i j) := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        rw [hs]
        refine mul_le_mul_of_nonneg_left ?_ hcs
        linarith [hcnt x.t ⟨ht0, le_rfl⟩ i, hcnt _ hei i]
    refine le_trans (Finset.sum_le_sum hper) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcF (mul_nonneg hcs (by linarith))
  have hJ0' : mxn_J0 x U ≤ 2 * Cv * (CL * logScale N ^ pL) * x.Zz := by
    refine hJ0.trans ?_
    have hG : Cv * (x.s2 / U) ≤ Cv * (sc eH N * (x.s2 / x.hh)) := mul_le_mul_of_nonneg_left hsU hCv0
    have hk0 : 0 ≤ x.D.k := by linarith
    calc x.D.k * (Cv * (x.s2 / U) * (2 * (CL * logScale N ^ pL)))
        ≤ x.D.k * (Cv * (sc eH N * (x.s2 / x.hh)) * (2 * (CL * logScale N ^ pL))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hG (by linarith)) hk0
      _ = 2 * Cv * (CL * logScale N ^ pL) * x.Zz := by rw [hZ]; ring
  -- the splitting of the pair term into the spatial part and `Work.Zv`
  have hsplit : ∀ u, x.pairDiff (mxn_gA x U) u = x.spaceDiff (mxn_gA x U) u +
      (∑ i ∈ x.B u, ∑ l ∈ (x.B u).filter (fun l => i < l),
        (Work.Ag (mxn_gA x U) u (x.D.γ u l).1 (x.D.γ u i).2 -
          Work.Ag (mxn_gA x U) u (x.D.γ u l).1 (x.D.γ u l).2)
          (charge N • coreForce x.D.ζ x.D.ε ((x.D.γ u i).1 - (x.D.γ u l).1))) := by
    intro u
    unfold mx_Par.pairDiff mx_Par.spaceDiff
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    exact mxn_split3 _ _ _ _
  have keyP : ∀ (p F G : ℝ → ℝ), (∀ u, p u = F u + G u) → IntervalIntegrable F volume 0 x.t →
      IntervalIntegrable G volume 0 x.t →
      ∫ u in (0 : ℝ)..x.t, p u = (∫ u in (0 : ℝ)..x.t, F u) + ∫ u in (0 : ℝ)..x.t, G u := by
    intro p F G hpFG hF hG
    rw [← intervalIntegral.integral_add hF hG]
    congr 1; funext u; exact hpFG u
  have hPD := keyP (fun u => x.pairDiff (mxn_gA x U) u) _ _ (by intro u; exact hsplit u)
    hbi.2.2.2.1 hbi.2.2.1
  have hPDi : IntervalIntegrable (fun u => x.pairDiff (mxn_gA x U) u) volume 0 x.t := by
    have h := hbi.2.2.2.1.add hbi.2.2.1
    convert h using 1
    funext u
    exact hsplit u
  -- the balance identity in the notation of the pieces
  have hid : mxn_J0 x U = mxn_I1 x U - mxn_I2 f x U + (∫ u in (0 : ℝ)..x.t, x.pairDiff (mxn_gA x U) u) +
      mxn_I5 x U := by
    have hb3' : mxn_J0 x U = mxn_I1 x U - mxn_I2 f x U +
        Work.Zv x.D.ζ x.pars x.A (x.H.entry x.D) x.D.γ x.t (mxn_gA x U) +
        (∫ u in (0 : ℝ)..x.t, x.spaceDiff (mxn_gA x U) u) + mxn_I5 x U := hb3
    rw [hPD, hb3']
    unfold Work.Zv
    have e : ∀ a b c d e : ℝ, a - b + c + d + e = a - b + (d + c) + e := fun a b c d e => by ring
    exact e _ _ _ _ _
  -- the absorption
  have E1 : x.t * (C₁ * (x.s2 / x.hh) * (x.D.k * (CL * logScale N ^ pL))) ≤
      2 * (C₁ * (CL * logScale N ^ pL)) * x.Zz := by
    have hX : 0 ≤ C₁ * (x.s2 / x.hh) * (x.D.k * (CL * logScale N ^ pL)) :=
      mul_nonneg (mul_nonneg hC₁.le hGt) (mul_nonneg (by linarith) hc0)
    calc x.t * (C₁ * (x.s2 / x.hh) * (x.D.k * (CL * logScale N ^ pL)))
        ≤ (2 * sc eH N) * (C₁ * (x.s2 / x.hh) * (x.D.k * (CL * logScale N ^ pL))) :=
          mul_le_mul_of_nonneg_right htH hX
      _ = 2 * (C₁ * (CL * logScale N ^ pL)) * x.Zz := by rw [hZ]; ring
  have E2 : x.t * ((Cg * (x.s2 / x.hh) * CE) * (x.D.k * (CL * logScale N ^ pL))) ≤
      2 * (Cg * CE * (CL * logScale N ^ pL)) * x.Zz := by
    have hX : 0 ≤ (Cg * (x.s2 / x.hh) * CE) * (x.D.k * (CL * logScale N ^ pL)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hCg0 hGt) hCE.le) (mul_nonneg (by linarith) hc0)
    calc x.t * ((Cg * (x.s2 / x.hh) * CE) * (x.D.k * (CL * logScale N ^ pL)))
        ≤ (2 * sc eH N) * ((Cg * (x.s2 / x.hh) * CE) * (x.D.k * (CL * logScale N ^ pL))) :=
          mul_le_mul_of_nonneg_right htH hX
      _ = 2 * (Cg * CE * (CL * logScale N ^ pL)) * x.Zz := by rw [hZ]; ring
  have E3 : (Cg * (x.s2 / x.hh) * (CL * logScale N ^ pL)) * (C₀ * x.D.k * sc eH N) =
      Cg * C₀ * (CL * logScale N ^ pL) * x.Zz := by
    rw [hZ]; ring
  have hLpZ : 0 ≤ logScale N ^ pL * x.Zz := mul_nonneg hLp hZ0
  have KZ := mul_le_mul_of_nonneg_right hKN hLpZ
  have hL0ne : logScale N ≠ 0 := by linarith
  have hfin : c₁ * (∫ u in (0 : ℝ)..x.t, x.Sm (mxn_ql x U) u) + (∫ u in (0 : ℝ)..x.t, x.pairDiff (mxn_gA x U) u)
      ≤ logScale N ^ (pL + 1) * x.Zz := by
    rw [pow_succ]
    linarith [hI1, hI2, hI5, hid, hJ0', E1, E2, E3, KZ]
  refine ⟨hPDi, ?_⟩
  have h1 : c₁ * (∫ u in (0 : ℝ)..x.t, x.Sm (mxn_ql x U) u) ≤
      logScale N ^ (pL + 1) * x.Zz - ∫ u in (0 : ℝ)..x.t, x.pairDiff (mxn_gA x U) u := by linarith
  calc (∫ u in (0 : ℝ)..x.t, x.Sm (mxn_ql x U) u)
      = 1 / c₁ * (c₁ * ∫ u in (0 : ℝ)..x.t, x.Sm (mxn_ql x U) u) := by
        rw [← mul_assoc, one_div_mul_cancel hc₁.ne', one_mul]
    _ ≤ 1 / c₁ * (logScale N ^ (pL + 1) * x.Zz - ∫ u in (0 : ℝ)..x.t, x.pairDiff (mxn_gA x U) u) :=
        mul_le_mul_of_nonneg_left h1 (one_div_pos.2 hc₁).le
    _ = 1 / c₁ * logScale N ^ (pL + 1) * x.Zz - 1 / c₁ * ∫ u in (0 : ℝ)..x.t, x.pairDiff (mxn_gA x U) u := by
        ring

end ChaosF.Proofs
