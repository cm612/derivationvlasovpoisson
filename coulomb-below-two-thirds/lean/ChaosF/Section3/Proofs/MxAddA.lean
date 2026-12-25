module

public import ChaosF.Section3.Proofs.MxAddC
public import ChaosF.Section3.Proofs.MxAddA3
public import ChaosF.Section3.Proofs.MxBalA2
public import ChaosF.Section3.Proofs.MxPermS
public import ChaosF.Section3.Proofs.MxG2A

/-! # Part F, Section 3: the additional test, the balance (FILE MxAddA, prefix `mxd_`)

`mxd_addA`: the balance `mxe_AddAStmt` of the additional test (piece P7). It is the balance `mx_b3` for the family `mxe_gE`,
with the `∂_x`-term bounded below (`mxd7_I1_lower`), the endpoint term bounded above (`mxd7_J_bound`), and the
`∂_v`- and exterior terms bounded in absolute value (`mxd7_I2_bound`, `mxd7_I5_bound`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- **The additional test, the balance (P7).** -/
theorem mxd_addA (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ)
    (hsum : mxd_SumStmt ζ T pad Cf cf m₀ m₁ K CR) (hint : mxd_IntStmt ζ T pad Cf cf m₀ m₁ K CR) :
    mxe_AddAStmt ζ T pad Cf cf m₀ m₁ K CR := by
  intro CE C₀ hCE hC₀ M hM
  obtain ⟨Cs, cs, hCs, hcs, ps, Ns, hsA⟩ := hsum CE C₀ hCE hC₀ M hM
  obtain ⟨Ci, ci, hCi, hci, pi, Ni, hiA⟩ := hint CE C₀ hCE hC₀ M hM
  obtain ⟨c₁, C, hc₁, hC, hpt⟩ := mxd7_pt
  obtain ⟨CL, pL, hCL, hLg⟩ := mxa_Lg
  obtain ⟨CJ, pJ, NJ, hCJ, hJ⟩ := mxd7_J_bound ζ T pad Cf cf m₀ m₁ K CR CE C₀ M Cs ps
  obtain ⟨CI2, pI2, NI2, hCI2, hI2⟩ := mxd7_I2_bound ζ T pad Cf cf m₀ m₁ K CR CE C₀ M Cs ps
  obtain ⟨CI5, pI5, NI5, hCI5, hI5⟩ := mxd7_I5_bound ζ T pad Cf cf m₀ m₁ K CR CE C₀ M Cs ps
  obtain ⟨Np, hprov⟩ := mxa_prov ζ T pad Cf cf m₀ m₁ K CR CE C₀ C
  obtain ⟨Npad, hpad⟩ := mxa_pad ζ T pad Cf cf m₀ m₁ K CR CE C₀
  obtain ⟨Nsp, hsp⟩ := mxa_speed ζ T pad Cf cf m₀ m₁ K CR CE C₀
  obtain ⟨Nh, hhle⟩ := mxa_hh_le
  obtain ⟨Nsc, hsc⟩ := mxd7_scales
  obtain ⟨NK, hK⟩ := mxa_logbig (CJ + CI2 + CI5 + C * CL * max Cs 0)
  refine ⟨max (1 / c₁) 1, 1, lt_of_lt_of_le one_pos (le_max_right _ _), one_pos,
    pJ + pI2 + pI5 + pL + ps + 1,
    max (max (max (max Ns Ni) (max NJ NI2)) (max (max NI5 Np) (max Npad NK))) (max (max Nsp Nh) Nsc), ?_⟩
  intro f N hN hN2 x hx
  simp only [max_le_iff, and_assoc] at hN
  obtain ⟨hNs, hNi, hNJ, hNI2, hNI5, hNp, hNpad, hNK, hNsp, hNh, hNsc⟩ := hN
  have hz := hx.zeta
  subst hz
  obtain ⟨hhpos, hA0, hbb0, hε, hs2, hW, hW1, hWr, hWW, hvs⟩ := mxd7_facts x hN2 hx
  have hhb : x.hh ≤ 1 := hhle N hNh hN2 x.κ
  obtain ⟨-, -, -, -, -, -, -, -, hk0, hcard, htsc, htpos, -⟩ := mxa_std hN2 hx hhb
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL1 : 1 ≤ logScale N := mxa_L1 N hN2
  have hL0 : 0 ≤ logScale N := zero_le_one.trans hL1
  have hεb : (N : ℝ) ^ (-3 : ℝ) ≤ x.D.ε := by
    have h := hx.data.poly.2.2.1
    norm_num at h ⊢
    exact h
  have hLg' := hLg N hN2 x.hh x.D.ε hhpos hhb hεb hε
  have hbb' : 100 * x.hh * (sc eW N) ^ ((3 : ℝ) / 2) ≤ x.bb := (hsc N hNsc x.κ).2.2
  have hcount := mxd7_near x M Cs ps hN2 (hsp f N hNsp hN2 x hx) (hsA f N hNs hN2 x hx)
  have hqeI : ∀ j ∈ x.J, IntervalIntegrable (fun u => ∑ i ∈ x.B u, x.qe M u i j) volume 0 x.t :=
    fun j hj => (hiA f N hNi hN2 x hx j hj).2.1
  have hpr := hprov f N hNp hN2 x hx
  have hent : ∀ i ∈ x.A, 0 ≤ x.H.entry x.D i := fun i _ =>
    mxf_entry_nonneg x.D x.H hx.hist hx.ready.physical.range.1 i
  have hk : ContDiff ℝ (⊤ : ℕ∞) (mxe_gk x M) :=
    mx_ge_contDiff x.vs (sc eW N) (sc eWr N) M x.hh x.A0 x.bb x.D.ε x.s2 hW hWr hW1 hvs hA0 hbb0 hhpos hε
  obtain ⟨hpd1, hpd2⟩ := hpad f N hNpad hN2 x hx
  have hsrc := mxa_src_cd hx.ready.data x.D hx.ready.physical hpd1 x.t hpd2 x.σ (fun j => hx.sig j) x.J
  have hτ : ∀ j ∈ x.J, x.tau j ∈ Icc 0 x.t := fun j _ => mxe_tau_mem x hx.tpos.le j
  have hb3 := mx_b3 hζ hx.data hent hx.tpos hsrc (mxe_gk x M) hk x.tau hτ
  have hbi := mx_b3_int hζ hx.data hent hx.tpos hsrc (mxe_gk x M) hk x.tau hτ
  -- the pair term: splitting into the spatial part and `Work.Zv`
  have hsplit : ∀ u, x.pairDiff (mxe_gE x M) u = x.spaceDiff (mxe_gE x M) u +
      (∑ i ∈ x.B u, ∑ l ∈ (x.B u).filter (fun l => i < l),
        (Work.Ag (mxe_gE x M) u (x.D.γ u l).1 (x.D.γ u i).2 - Work.Ag (mxe_gE x M) u (x.D.γ u l).1 (x.D.γ u l).2)
          (charge N • coreForce x.D.ζ x.D.ε ((x.D.γ u i).1 - (x.D.γ u l).1))) := by
    intro u
    unfold mx_Par.pairDiff mx_Par.spaceDiff
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [mxe_sub_apply]
    ring
  have key : ∀ (p F G : ℝ → ℝ), (∀ u, p u = F u + G u) → IntervalIntegrable F volume 0 x.t →
      IntervalIntegrable G volume 0 x.t →
      ∫ u in (0 : ℝ)..x.t, p u = (∫ u in (0 : ℝ)..x.t, F u) + ∫ u in (0 : ℝ)..x.t, G u := by
    intro p F G hpFG hF hG
    rw [← intervalIntegral.integral_add hF hG]
    congr 1; funext u; exact hpFG u
  have hPD := key (fun u => x.pairDiff (mxe_gE x M) u) _ _ (fun u => hsplit u) hbi.2.2.2.1 hbi.2.2.1
  beta_reduce at hPD
  have hPDint : IntervalIntegrable (fun u => x.pairDiff (mxe_gE x M) u) volume 0 x.t := by
    have e : (fun u => x.pairDiff (mxe_gE x M) u) = fun u => x.spaceDiff (mxe_gE x M) u +
        (∑ i ∈ x.B u, ∑ l ∈ (x.B u).filter (fun l => i < l),
          (Work.Ag (mxe_gE x M) u (x.D.γ u l).1 (x.D.γ u i).2 - Work.Ag (mxe_gE x M) u (x.D.γ u l).1 (x.D.γ u l).2)
            (charge N • coreForce x.D.ζ x.D.ε ((x.D.γ u i).1 - (x.D.γ u l).1))) := funext hsplit
    rw [e]
    exact hbi.2.2.2.1.add hbi.2.2.1
  have hZv : Work.Zv x.D.ζ x.pars x.A (x.H.entry x.D) x.D.γ x.t (mxe_gE x M) =
      ∫ u in (0 : ℝ)..x.t, ∑ i ∈ x.B u, ∑ l ∈ (x.B u).filter (fun l => i < l),
        (Work.Ag (mxe_gE x M) u (x.D.γ u l).1 (x.D.γ u i).2 - Work.Ag (mxe_gE x M) u (x.D.γ u l).1 (x.D.γ u l).2)
          (charge N • coreForce x.D.ζ x.D.ε ((x.D.γ u i).1 - (x.D.γ u l).1)) := by
    unfold Work.Zv; rfl
  have hb3' : (∑ j ∈ x.J, ∑ i ∈ x.A.filter (fun i => x.H.entry x.D i ≤ x.tau j),
        (mxe_gk x M ((x.D.γ (x.tau j) i) - (x.X j (x.tau j), x.V j (x.tau j)))
          - mxe_gk x M ((x.D.γ (x.H.entry x.D i) i) - (x.X j (x.H.entry x.D i), x.V j (x.H.entry x.D i)))))
      = (∫ u in (0 : ℝ)..x.t, ∑ i ∈ x.B u, ∑ j ∈ x.J.filter (fun j => u < x.tau j),
            fderiv ℝ (fun y => mxe_gk x M (y, (x.D.γ u i).2 - x.V j u)) ((x.D.γ u i).1 - x.X j u)
              ((x.D.γ u i).2 - (if u < x.σ j then (x.D.γ u j).2 else (x.D.bar u j).2)))
        - (∫ u in (0 : ℝ)..x.t, ∑ i ∈ x.B u, ∑ j ∈ x.J.filter (fun j => u < x.tau j),
            fderiv ℝ (fun v => mxe_gk x M ((x.D.γ u i).1 - x.X j u, v)) ((x.D.γ u i).2 - x.V j u)
              (E f (x.D.t₀ + u) (x.D.bar u j).1))
        + Work.Zv x.D.ζ x.pars x.A (x.H.entry x.D) x.D.γ x.t (mxe_gE x M)
        + (∫ u in (0 : ℝ)..x.t, x.spaceDiff (mxe_gE x M) u)
        + (∫ u in (0 : ℝ)..x.t, ∑ i ∈ x.B u,
            Work.Ag (mxe_gE x M) u (x.D.γ u i).1 (x.D.γ u i).2 (Work.acc x.D.ζ x.D.ε (x.B u) (x.D.γ u) i)) :=
    hb3
  have hid : (∑ j ∈ x.J, ∑ i ∈ x.A.filter (fun i => x.H.entry x.D i ≤ x.tau j),
        (mxe_gk x M ((x.D.γ (x.tau j) i) - (x.X j (x.tau j), x.V j (x.tau j)))
          - mxe_gk x M ((x.D.γ (x.H.entry x.D i) i) - (x.X j (x.H.entry x.D i), x.V j (x.H.entry x.D i)))))
      = (∫ u in (0 : ℝ)..x.t, ∑ i ∈ x.B u, ∑ j ∈ x.J.filter (fun j => u < x.tau j),
            fderiv ℝ (fun y => mxe_gk x M (y, (x.D.γ u i).2 - x.V j u)) ((x.D.γ u i).1 - x.X j u)
              ((x.D.γ u i).2 - (if u < x.σ j then (x.D.γ u j).2 else (x.D.bar u j).2)))
        - (∫ u in (0 : ℝ)..x.t, ∑ i ∈ x.B u, ∑ j ∈ x.J.filter (fun j => u < x.tau j),
            fderiv ℝ (fun v => mxe_gk x M ((x.D.γ u i).1 - x.X j u, v)) ((x.D.γ u i).2 - x.V j u)
              (E f (x.D.t₀ + u) (x.D.bar u j).1))
        + (∫ u in (0 : ℝ)..x.t, x.pairDiff (mxe_gE x M) u)
        + (∫ u in (0 : ℝ)..x.t, ∑ i ∈ x.B u,
            Work.Ag (mxe_gE x M) u (x.D.γ u i).1 (x.D.γ u i).2 (Work.acc x.D.ζ x.D.ε (x.B u) (x.D.γ u) i)) := by
    rw [hb3', hZv, hPD]
    ring
  -- the bounds of the four terms of the balance
  have hI1 := mxd7_I1_lower hN2 x hx M Cs ps c₁ C hc₁ hC hpt hhb hbb' hpr hcount hqeI hbi.1
  have hJb := hJ f N hNJ hN2 x hx hcount
  obtain ⟨-, hI2u⟩ := abs_le.mp (hI2 f N hNI2 hN2 x hx hcount)
  obtain ⟨hI5l, -⟩ := abs_le.mp (hI5 f N hNI5 hN2 x hx hcount)
  have hhne : x.hh ≠ 0 := hhpos.ne'
  have hZ0 : 0 ≤ x.Zz := by
    unfold mx_Par.Zz
    exact div_nonneg (mul_nonneg (mul_nonneg hk0 (mx_sc_nonneg _ N)) hs2) hhpos.le
  -- the annular term: `(1 + log) ≤ CL L^pL`, `t ≤ 2 sc eH N`
  have hE1 : C * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * (x.s2 / (2 * x.hh)) *
      (x.D.k * (max Cs 0 * logScale N ^ ps)) * x.t ≤
      C * CL * max Cs 0 * logScale N ^ (pL + ps) * x.Zz := by
    have a1 : C * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) ≤ C * (CL * logScale N ^ pL) :=
      mul_le_mul_of_nonneg_left hLg' hC
    have a2 : 0 ≤ x.s2 / (2 * x.hh) := div_nonneg hs2 (by linarith)
    have a3 : 0 ≤ x.D.k * (max Cs 0 * logScale N ^ ps) :=
      mul_nonneg hk0 (mul_nonneg (le_max_right _ _) (pow_nonneg hL0 _))
    have a4 : 0 ≤ C * (CL * logScale N ^ pL) * (x.s2 / (2 * x.hh)) *
        (x.D.k * (max Cs 0 * logScale N ^ ps)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hC (mul_nonneg hCL (pow_nonneg hL0 _))) a2) a3
    have a5 : C * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * (x.s2 / (2 * x.hh)) *
        (x.D.k * (max Cs 0 * logScale N ^ ps)) ≤
        C * (CL * logScale N ^ pL) * (x.s2 / (2 * x.hh)) * (x.D.k * (max Cs 0 * logScale N ^ ps)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a1 a2) a3
    have a6 := mul_le_mul a5 htsc htpos.le a4
    have e : C * (CL * logScale N ^ pL) * (x.s2 / (2 * x.hh)) *
        (x.D.k * (max Cs 0 * logScale N ^ ps)) * (2 * sc eH N) =
        C * CL * max Cs 0 * logScale N ^ (pL + ps) * x.Zz := by
      unfold mx_Par.Zz
      rw [pow_add]
      field_simp
    linarith [a6, e]
  -- the powers of the logarithm, all bounded by the common one
  have h1 : logScale N ^ pJ ≤ logScale N ^ (pJ + pI2 + pI5 + pL + ps) :=
    pow_le_pow_right₀ hL1 (by omega)
  have h2 : logScale N ^ pI2 ≤ logScale N ^ (pJ + pI2 + pI5 + pL + ps) :=
    pow_le_pow_right₀ hL1 (by omega)
  have h3 : logScale N ^ pI5 ≤ logScale N ^ (pJ + pI2 + pI5 + pL + ps) :=
    pow_le_pow_right₀ hL1 (by omega)
  have h4 : logScale N ^ (pL + ps) ≤ logScale N ^ (pJ + pI2 + pI5 + pL + ps) :=
    pow_le_pow_right₀ hL1 (by omega)
  have t1 : CJ * logScale N ^ pJ * x.Zz ≤ CJ * logScale N ^ (pJ + pI2 + pI5 + pL + ps) * x.Zz :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hCJ) hZ0
  have t2 : CI2 * logScale N ^ pI2 * x.Zz ≤ CI2 * logScale N ^ (pJ + pI2 + pI5 + pL + ps) * x.Zz :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hCI2) hZ0
  have t3 : CI5 * logScale N ^ pI5 * x.Zz ≤ CI5 * logScale N ^ (pJ + pI2 + pI5 + pL + ps) * x.Zz :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hCI5) hZ0
  have t4 : C * CL * max Cs 0 * logScale N ^ (pL + ps) * x.Zz ≤
      C * CL * max Cs 0 * logScale N ^ (pJ + pI2 + pI5 + pL + ps) * x.Zz :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h4 (mul_nonneg (mul_nonneg hC hCL) (le_max_right _ _))) hZ0
  have hKZ : (CJ + CI2 + CI5 + C * CL * max Cs 0) * logScale N ^ (pJ + pI2 + pI5 + pL + ps) * x.Zz ≤
      logScale N * logScale N ^ (pJ + pI2 + pI5 + pL + ps) * x.Zz :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hK N hNK) (pow_nonneg hL0 _)) hZ0
  have hsucc : logScale N ^ (pJ + pI2 + pI5 + pL + ps + 1) * x.Zz =
      logScale N * logScale N ^ (pJ + pI2 + pI5 + pL + ps) * x.Zz := by
    ring
  have hfin : c₁ * x.Qe M + ∫ u in (0 : ℝ)..x.t, x.pairDiff (mxe_gE x M) u ≤
      logScale N ^ (pJ + pI2 + pI5 + pL + ps + 1) * x.Zz := by
    linarith [hid, hI1, hJb, hI2u, hI5l, hE1, t1, t2, t3, t4, hKZ, hsucc]
  -- `Qe ≥ 0`, then the algebra of `mxd7_alg`
  have hG : ∀ v : Pos, 0 ≤ x.Gam M v := fun v => mxd7_gam0 x.vs (sc eW N) M v
  have hqe0 : ∀ u i j, 0 ≤ x.qe M u i j := by
    intro u i j
    have hcc : mx_c (sc eW N) (x.vr u i j) ≤ mx_c (sc eWr N) (x.vr u i j) := by
      unfold mx_c
      refine inv_anti₀ (by positivity) ?_
      nlinarith [pow_le_pow_left₀ hWr.le hWW 2]
    have hF2 : 0 ≤ x.F2 M (x.vr u i j) := by
      unfold mx_Par.F2
      exact mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (hG _)) (sub_nonneg.2 hcc)
    unfold mx_Par.qe
    split_ifs with h1 h2
    · exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hs2 hF2) (by positivity))
        (by linarith [norm_nonneg (x.xr u i j)])) (by norm_num)
    · simp
    · exact le_rfl
  have hQ : 0 ≤ x.Qe M := by
    show 0 ≤ ∫ u in (0 : ℝ)..x.t, x.Sm (x.qe M) u
    exact intervalIntegral.integral_nonneg hx.tpos.le
      (fun u _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hqe0 u i j)
  have hmain := mxd7_alg hc₁ hQ hfin
  refine ⟨hPDint, ?_⟩
  linarith [hmain]

end ChaosF.Proofs
