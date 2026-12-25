module

public import ChaosF.Section3.Proofs.MxBalA2
public import ChaosF.Section3.Proofs.MxG1D
public import ChaosF.Section3.Proofs.MxFinal
public import ChaosF.Section3.Proofs.MxPath
public import ChaosF.Section3.Proofs.MxPermA2

/-! # Part F, Section 3: the permanent test, the balance identity (FILE MxPermA, prefix `mxa_`)

Statement `mxd_permA`: the balance `mx_b3` with the test `gs` of all sources, the pointwise lower bound
of its `∂_x`-part (`mx_gs_a3`), and the endpoint, `∂_v`- and exterior terms. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The algebra of the permanent test: from `c₁ Q + P ≤ L^p X` (with `X ≥ 0`, `Q ≥ 0`) one gets
`Q ≤ C L^p X - C P`, `C = max (1/c₁) 1`. -/
lemma mxa_alg {Q P X L c₁ : ℝ} {p : ℕ} (hc : 0 < c₁) (hQ : 0 ≤ Q)
    (h : c₁ * Q + P ≤ L ^ p * X) :
    Q ≤ max (1 / c₁) 1 * L ^ p * X - max (1 / c₁) 1 * P := by
  set C := max (1 / c₁) 1 with hCdef
  have hC0 : 0 ≤ C := le_trans zero_le_one (le_max_right _ _)
  have hCc : 1 ≤ C * c₁ := by
    have h1 : 1 / c₁ ≤ C := le_max_left _ _
    have h2 : 1 ≤ C * c₁ := by
      have := mul_le_mul_of_nonneg_right h1 hc.le
      rwa [one_div, inv_mul_cancel₀ hc.ne'] at this
    exact h2
  have h1 : C * (c₁ * Q + P) ≤ C * (L ^ p * X) := mul_le_mul_of_nonneg_left h hC0
  have h3 : Q ≤ C * c₁ * Q := by nlinarith
  nlinarith

/-- Absorption of the constants of the three endpoint and exterior bounds and of the log factor into one power. -/
lemma mxa_abs {Qs P Ann Zz J0 I1 I2 I5 L Lg c₁ C3 CJ CI2 CI5 CL : ℝ} {pJ pI2 pI5 pL : ℕ}
    (hc : 0 < c₁) (hC3 : 0 ≤ C3) (hQ : 0 ≤ Qs) (hAnn : 0 ≤ Ann) (hZ : 0 ≤ Zz) (hL1 : 1 ≤ L)
    (hCJ : 0 ≤ CJ) (hCI2 : 0 ≤ CI2) (hCI5 : 0 ≤ CI5) (hCL : 0 ≤ CL)
    (h1 : c₁ * Qs - C3 * Lg * Ann ≤ I1)
    (hid : J0 = I1 - I2 + P + I5)
    (hJ : |J0| ≤ CJ * L ^ pJ * Zz) (hI2 : |I2| ≤ CI2 * L ^ pI2 * Zz) (hI5 : |I5| ≤ CI5 * L ^ pI5 * Zz)
    (hLg : 0 ≤ Lg) (hLg' : Lg ≤ CL * L ^ pL)
    (hKL : CJ + CI2 + CI5 + C3 * CL ≤ L) :
    c₁ * Qs + P ≤ L ^ (pJ + pI2 + pI5 + pL + 1) * (Zz + Ann) := by
  set q := pJ + pI2 + pI5 + pL with hq
  have hL0 : 0 ≤ L := by linarith
  have hpow : ∀ a : ℕ, a ≤ q → L ^ a ≤ L ^ q := fun a ha => pow_le_pow_right₀ hL1 ha
  have hLq : 0 ≤ L ^ q := pow_nonneg hL0 q
  have eJ : CJ * L ^ pJ * Zz ≤ CJ * L ^ q * Zz :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow pJ (by omega)) hCJ) hZ
  have eI2 : CI2 * L ^ pI2 * Zz ≤ CI2 * L ^ q * Zz :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow pI2 (by omega)) hCI2) hZ
  have eI5 : CI5 * L ^ pI5 * Zz ≤ CI5 * L ^ q * Zz :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow pI5 (by omega)) hCI5) hZ
  have eLg : C3 * Lg * Ann ≤ C3 * (CL * L ^ q) * Ann := by
    apply mul_le_mul_of_nonneg_right _ hAnn
    exact mul_le_mul_of_nonneg_left (hLg'.trans (mul_le_mul_of_nonneg_left (hpow pL (by omega)) hCL)) hC3
  have hJ' : J0 ≤ CJ * L ^ q * Zz := le_trans (le_abs_self _) (hJ.trans eJ)
  have hI2' : I2 ≤ CI2 * L ^ q * Zz := le_trans (le_abs_self _) (hI2.trans eI2)
  have hI5' : -I5 ≤ CI5 * L ^ q * Zz := le_trans (neg_le_abs I5) (hI5.trans eI5)
  have hsum : c₁ * Qs + P ≤ (CJ + CI2 + CI5) * L ^ q * Zz + C3 * CL * L ^ q * Ann := by
    have e1 : c₁ * Qs + P ≤ J0 + I2 - I5 + C3 * Lg * Ann := by
      rw [hid] at *; linarith
    nlinarith [e1, hJ', hI2', hI5', eLg]
  have hK1 : (CJ + CI2 + CI5) * L ^ q * Zz + C3 * CL * L ^ q * Ann ≤ L * L ^ q * (Zz + Ann) := by
    have hA : 0 ≤ L ^ q * Zz := mul_nonneg hLq hZ
    have hB : 0 ≤ L ^ q * Ann := mul_nonneg hLq hAnn
    have hKc : CJ + CI2 + CI5 ≤ L := by linarith [mul_nonneg hC3 hCL]
    nlinarith [mul_le_mul_of_nonneg_right hKc hA, mul_le_mul_of_nonneg_right
      (show C3 * CL ≤ L by linarith [mul_nonneg hCJ hCL, mul_nonneg hCI2 hCL, mul_nonneg hCI5 hCL]) hB]
  calc c₁ * Qs + P ≤ (CJ + CI2 + CI5) * L ^ q * Zz + C3 * CL * L ^ q * Ann := hsum
    _ ≤ L * L ^ q * (Zz + Ann) := hK1
    _ = L ^ (q + 1) * (Zz + Ann) := by ring

/-- The counting sum with the speed cut `N^4` of `mxd_SumStmt` is the sum without it, for particles. -/
lemma mxa_near {N : ℕ} (x : mx_Par N) (M : ℕ) (Cs : ℝ) (ps : ℕ) (hN2 : 2 ≤ N)
    (hspd : ∀ j ∈ x.J, ∀ u ∈ Icc 0 x.t, ‖(x.D.bar u j).2‖ ≤ (N : ℝ) ^ 4 / 2)
    (hs : ∀ u ∈ Icc 0 x.t, ∀ q : Phase, ‖q‖ ≤ (N : ℝ) ^ 6 →
      ∑ j ∈ x.J, (if ‖q.1 - x.X j u‖ ≤ 2 * x.pwv (q.2 - x.V j u) ∧ ‖q.2 - x.V j u‖ ≤ (N : ℝ) ^ 4
        then x.Gam M (q.2 - x.V j u) else 0) ≤ Cs * logScale N ^ ps) :
    ∀ u ∈ Icc 0 x.t, ∀ q : Phase, ‖q‖ ≤ (N : ℝ) ^ 3 →
      ∑ j ∈ x.J, (if ‖q.1 - x.X j u‖ ≤ 2 * x.pwv (q.2 - x.V j u) then x.Gam M (q.2 - x.V j u) else 0)
        ≤ Cs * logScale N ^ ps := by
  intro u hu q hq
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hq6 : ‖q‖ ≤ (N : ℝ) ^ 6 := by
    refine hq.trans ?_
    have : (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact this
  refine le_trans (le_of_eq ?_) (hs u hu q hq6)
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have h2 : ‖q.2‖ ≤ (N : ℝ) ^ 3 := (norm_snd_le q).trans hq
  have hV := hspd j hj u hu
  have hsp : ‖q.2 - x.V j u‖ ≤ (N : ℝ) ^ 4 := by
    have hVd : x.V j u = (x.D.bar (max u 0) j).2 := rfl
    have hmax : max u 0 = u := max_eq_left hu.1
    have hV' : ‖x.V j u‖ ≤ (N : ℝ) ^ 4 / 2 := by
      unfold mx_Par.V; rw [hmax]; exact hV
    have hd := norm_sub_le q.2 (x.V j u)
    have h3 : (N : ℝ) ^ 3 + (N : ℝ) ^ 4 / 2 ≤ (N : ℝ) ^ 4 := by
      have : (N : ℝ) ^ 3 * 2 ≤ (N : ℝ) ^ 4 := by nlinarith [pow_pos (by linarith : (0 : ℝ) < N) 3]
      linarith
    linarith
  simp only [hsp, and_true]

/-! ### The pieces of the balance identity `mx_b3` for the test `gs` -/

lemma mxa_split3 (A B C : Pos →L[ℝ] ℝ) (F : Pos) : (A - C) F = (A - B) F + (B - C) F := by
  show A F - C F = (A F - B F) + (B F - C F)
  ring

/-- The per-application balance (the core of `mxd_permA`). -/
theorem mxa_perm_x (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR CE C₀ : ℝ)
    (f : ℝ → Phase → ℝ) {N : ℕ} (hN2 : 2 ≤ N) (x : mx_Par N)
    (hx : mx_Hyp ζ T pad Cf cf m₀ m₁ K CR CE C₀ f x) (M : ℕ)
    (c₁ C3 : ℝ) (hc₁ : 0 < c₁) (hC3 : 0 ≤ C3) (hpt : mxa_PtStmt c₁ C3)
    (hpad : x.D.tf < pad) (htf : x.t ≤ x.D.tf)
    (hprov : ∀ j ∈ x.J, ∀ u ∈ Ioo 0 x.t, ∀ i ∈ x.B u, ‖x.xr u i j‖ ≤ 2 * x.pwv (x.vr u i j) →
        C3 * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) *
          ‖(if u < x.σ j then (x.D.γ u j).2 else (x.D.bar u j).2) - x.V j u‖ ≤ ‖x.vr u i j‖)
    (hint : ∀ j ∈ x.J, IntervalIntegrable (fun u => ∑ i ∈ x.B u, x.qs M u i j) volume 0 x.t ∧
      IntervalIntegrable (fun u => ∑ i ∈ x.B u, x.qa M u i j) volume 0 x.t)
    (CJ : ℝ) (pJ : ℕ) (hCJ : 0 ≤ CJ) (hJ : |mxa_J0 x M| ≤ CJ * logScale N ^ pJ * x.Zz)
    (CI2 : ℝ) (pI2 : ℕ) (hCI2 : 0 ≤ CI2) (hI2 : |mxa_I2 f x M| ≤ CI2 * logScale N ^ pI2 * x.Zz)
    (CI5 : ℝ) (pI5 : ℕ) (hCI5 : 0 ≤ CI5) (hI5 : |mxa_I5 ζ x M| ≤ CI5 * logScale N ^ pI5 * x.Zz)
    (CL : ℝ) (pL : ℕ) (hCL : 0 ≤ CL)
    (hLg : 1 + Real.log (1 + 8 * x.hh / x.D.ε) ≤ CL * logScale N ^ pL)
    (hKL : CJ + CI2 + CI5 + C3 * CL ≤ logScale N) :
    x.Qs M ≤ max (1 / c₁) 1 * logScale N ^ (pJ + pI2 + pI5 + pL + 1) * (x.Zz + x.Ann M)
      - max (1 / c₁) 1 * ∫ u in (0 : ℝ)..x.t, x.pairDiff (x.gP M) u := by
  have hz := hx.zeta
  subst hz
  -- the identity `mx_b3` for the test `gs` of all sources
  have hent : ∀ i ∈ x.A, 0 ≤ x.H.entry x.D i := fun i _ =>
    mxf_entry_nonneg x.D x.H hx.hist hx.ready.physical.range.1 i
  have hk : ContDiff ℝ (⊤ : ℕ∞) (fun z : Phase => mx_gs x.vs (sc eW N) M x.hh x.A0 x.bb x.D.ε x.s2 z.1 z.2) := by
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hW1 : sc eW N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eW, eta])
    have hvs : 0 ≤ x.vs := by
      unfold mx_Par.vs
      split_ifs
      · exact inv_nonneg.mpr (by unfold Entries.Uc; exact mx_sc_nonneg _ N)
      · exact le_rfl
    have hII := mxi_hh_facts N hN0 x.κ
    exact mx_gs_contDiff x.vs (sc eW N) M x.hh x.A0 x.bb x.D.ε x.s2 (mx_sc_pos _ N hN0) hW1 hvs
      hII.2.1 hII.2.2 hII.1 hx.data.pos.2.1
  have hsrc := mxa_src_cd hx.ready.data x.D hx.ready.physical hpad x.t htf x.σ (fun j => hx.sig j) x.J
  have hb3 := mx_b3 hζ hx.data hent hx.tpos hsrc
    (fun z : Phase => mx_gs x.vs (sc eW N) M x.hh x.A0 x.bb x.D.ε x.s2 z.1 z.2) hk (fun _ => x.t)
    (fun j _ => ⟨hx.tpos.le, le_rfl⟩)
  have hbi := mx_b3_int hζ hx.data hent hx.tpos hsrc
    (fun z : Phase => mx_gs x.vs (sc eW N) M x.hh x.A0 x.bb x.D.ε x.s2 z.1 z.2) hk (fun _ => x.t)
    (fun j _ => ⟨hx.tpos.le, le_rfl⟩)
  -- standing facts of the application
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hII := mxi_hh_facts N hN0 x.κ
  have hhpos : 0 < x.hh := hII.1
  have hA0' : 0 ≤ x.A0 := hII.2.1
  have hbb : 0 < x.bb := hII.2.2
  have hε : 0 < x.D.ε := hx.data.pos.2.1
  have hWpos : 0 < sc eW N := mx_sc_pos _ N hN0
  have hW1 : sc eW N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eW, eta])
  have hvs : 0 ≤ x.vs := by
    unfold mx_Par.vs
    split_ifs
    · exact inv_nonneg.mpr (by unfold Entries.Uc; exact mx_sc_nonneg _ N)
    · exact le_rfl
  have hs2 : 0 ≤ x.s2 := div_nonneg (by unfold charge; positivity) hε.le
  have hk1 : (1 : ℝ) ≤ x.D.k := hx.data.pos.2.2.1
  have hL1 : 1 ≤ logScale N := mxa_L1 N hN2
  have hK0 : 0 ≤ 1 + Real.log (1 + 8 * x.hh / x.D.ε) := by
    have : 0 ≤ Real.log (1 + 8 * x.hh / x.D.ε) :=
      Real.log_nonneg (by linarith [div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hhpos.le) hε.le])
    linarith
  have hGam0 : ∀ v : Pos, 0 ≤ x.Gam M v := fun v => by
    unfold mx_Par.Gam mx_Gam; apply inv_nonneg.mpr; apply pow_nonneg; positivity
  have hc0 : ∀ v : Pos, 0 ≤ mx_c (sc eW N) v := fun v => by unfold mx_c; positivity
  have hpw0 : ∀ v : Pos, 0 < x.pwv v := fun v =>
    mx_pw_pos x.hh x.A0 x.bb (sc eW N) hhpos hA0' hbb hWpos v
  have hZ0 : 0 ≤ x.Zz := by
    unfold mx_Par.Zz
    exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (mx_sc_nonneg _ N)) hs2) hhpos.le
  have hqs0 : ∀ u i j, 0 ≤ x.qs M u i j := by
    intro u i j
    unfold mx_Par.qs
    refine mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hs2 (hGam0 _)) (by positivity))
      (hc0 _)) (by linarith [norm_nonneg (x.xr u i j)])) ?_
    split_ifs <;> norm_num
  have hqa0 : ∀ u i j, 0 ≤ x.qa M u i j := by
    intro u i j
    unfold mx_Par.qa
    refine mul_nonneg (div_nonneg (mul_nonneg hs2 (hGam0 _)) (hpw0 _).le) ?_
    split_ifs <;> norm_num
  have hSm : ∀ q : ℝ → Fin N → Fin N → ℝ, (∀ j ∈ x.J, IntervalIntegrable (fun u => ∑ i ∈ x.B u, q u i j) volume 0 x.t) →
      IntervalIntegrable (fun u => x.Sm q u) volume 0 x.t := by
    intro q hq
    have e : (fun u => x.Sm q u) = fun u => ∑ j ∈ x.J, ∑ i ∈ x.B u, q u i j := by
      funext u; unfold mx_Par.Sm; exact Finset.sum_comm
    rw [e]
    have := IntervalIntegrable.sum (f := fun j u => ∑ i ∈ x.B u, q u i j) x.J (fun j hj => hq j hj)
    convert this using 1
    funext u; simp [Finset.sum_apply]
  have hQ : 0 ≤ x.Qs M := by
    show 0 ≤ ∫ u in (0 : ℝ)..x.t, x.Sm (x.qs M) u
    exact intervalIntegral.integral_nonneg hx.tpos.le
      (fun u _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hqs0 u i j)
  have hAnn : 0 ≤ x.Ann M := by
    show 0 ≤ ∫ u in (0 : ℝ)..x.t, x.Sm (x.qa M) u
    exact intervalIntegral.integral_nonneg hx.tpos.le
      (fun u _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hqa0 u i j)
  -- the pointwise lower bound of the `∂_x`-integrand
  have hlowpt : ∀ u ∈ Ioo 0 x.t, c₁ * x.Sm (x.qs M) u -
      C3 * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.Sm (x.qa M) u ≤
      ∑ i ∈ x.B u, ∑ j ∈ x.J.filter (fun j => u < x.t),
        fderiv ℝ (fun y => mx_gs x.vs (sc eW N) M x.hh x.A0 x.bb x.D.ε x.s2 y ((x.D.γ u i).2 - x.V j u))
          ((x.D.γ u i).1 - x.X j u) ((x.D.γ u i).2 - (if u < x.σ j then (x.D.γ u j).2 else (x.D.bar u j).2)) := by
    intro u hu
    have e : c₁ * x.Sm (x.qs M) u - C3 * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.Sm (x.qa M) u =
        ∑ i ∈ x.B u, ∑ j ∈ x.J, (c₁ * x.qs M u i j - C3 * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.qa M u i j) := by
      unfold mx_Par.Sm; simp only [Finset.mul_sum, Finset.sum_sub_distrib]
    rw [e, Finset.filter_true_of_mem (fun j _ => hu.2)]
    refine Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => ?_))
    have hp := hpt M x.vs (sc eW N) x.hh x.A0 x.bb x.D.ε x.s2 (x.xr u i j) (x.vr u i j)
      ((if u < x.σ j then (x.D.γ u j).2 else (x.D.bar u j).2) - x.V j u)
      hWpos hW1 hvs hA0' hbb hhpos hε hs2 (hprov j hj u hu i hi)
    have hvr : x.vr u i j - ((if u < x.σ j then (x.D.γ u j).2 else (x.D.bar u j).2) - x.V j u) =
        (x.D.γ u i).2 - (if u < x.σ j then (x.D.γ u j).2 else (x.D.bar u j).2) := by
      unfold mx_Par.vr; abel
    rw [hvr] at hp
    exact hp
  have hI1le : c₁ * x.Qs M - C3 * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.Ann M ≤ mxa_I1 x M := by
    have hf : IntervalIntegrable (fun u => c₁ * x.Sm (x.qs M) u -
        C3 * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.Sm (x.qa M) u) volume 0 x.t :=
      ((hSm _ (fun j hj => (hint j hj).1)).const_mul c₁).sub
        ((hSm _ (fun j hj => (hint j hj).2)).const_mul _)
    have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hx.tpos.le hf hbi.1 hlowpt
    have hlin : ∫ u in (0 : ℝ)..x.t, (c₁ * x.Sm (x.qs M) u -
        C3 * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.Sm (x.qa M) u) =
        c₁ * x.Qs M - C3 * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.Ann M := by
      rw [intervalIntegral.integral_sub ((hSm _ (fun j hj => (hint j hj).1)).const_mul c₁)
        ((hSm _ (fun j hj => (hint j hj).2)).const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      rfl
    rw [← hlin]
    exact hmono
  -- the pair term: the pointwise splitting into the spatial part and `Work.Zv`
  have hsplit : ∀ u, x.pairDiff (x.gP M) u = x.spaceDiff (x.gP M) u +
      (∑ i ∈ x.B u, ∑ l ∈ (x.B u).filter (fun l => i < l),
        (Work.Ag (x.gP M) u (x.D.γ u l).1 (x.D.γ u i).2 - Work.Ag (x.gP M) u (x.D.γ u l).1 (x.D.γ u l).2)
          (charge N • coreForce x.D.ζ x.D.ε ((x.D.γ u i).1 - (x.D.γ u l).1))) := by
    intro u
    unfold mx_Par.pairDiff mx_Par.spaceDiff
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    exact mxa_split3 _ _ _ _
  have key : ∀ (p F G : ℝ → ℝ), (∀ u, p u = F u + G u) → IntervalIntegrable F volume 0 x.t →
      IntervalIntegrable G volume 0 x.t → ∫ u in (0 : ℝ)..x.t, p u = (∫ u in (0 : ℝ)..x.t, F u) + ∫ u in (0 : ℝ)..x.t, G u := by
    intro p F G hpFG hF hG
    rw [← intervalIntegral.integral_add hF hG]
    congr 1; funext u; exact hpFG u
  have hPD := key (fun u => x.pairDiff (x.gP M) u) _ _ (by intro u; exact hsplit u) hbi.2.2.2.1 hbi.2.2.1
  -- the balance identity in the notation of the pieces
  have hid : mxa_J0 x M = mxa_I1 x M - mxa_I2 f x M + (∫ u in (0 : ℝ)..x.t, x.pairDiff (x.gP M) u) + mxa_I5 x.D.ζ x M := by
    have hb3' : mxa_J0 x M = mxa_I1 x M - mxa_I2 f x M + Work.Zv x.D.ζ x.pars x.A (x.H.entry x.D) x.D.γ x.t (x.gP M) +
        (∫ u in (0 : ℝ)..x.t, x.spaceDiff (x.gP M) u) + mxa_I5 x.D.ζ x M := hb3
    rw [hPD, hb3']
    unfold Work.Zv
    have e : ∀ a b c d e : ℝ, a - b + c + d + e = a - b + (d + c) + e := fun a b c d e => by ring
    exact e _ _ _ _ _
  have hJ' := hJ
  have habs := mxa_abs hc₁ hC3 hQ hAnn hZ0 hL1 hCJ hCI2 hCI5 hCL hI1le hid hJ hI2 hI5
    (by linarith [hK0]) hLg hKL
  exact mxa_alg hc₁ hQ habs

/-- **The permanent test, the balance (P4).** -/
theorem mxd_permA (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ)
    (hsum : mxd_SumStmt ζ T pad Cf cf m₀ m₁ K CR) (hint : mxd_IntStmt ζ T pad Cf cf m₀ m₁ K CR) :
    mxd_PermAStmt ζ T pad Cf cf m₀ m₁ K CR := by
  intro CE C₀ hCE hC₀ M hM
  obtain ⟨Cs, cs, hCs, hcs, ps, Ns, hsA⟩ := hsum CE C₀ hCE hC₀ M hM
  obtain ⟨Ci, ci, hCi, hci, pi, Ni, hiA⟩ := hint CE C₀ hCE hC₀ M hM
  obtain ⟨c₁, C3, hc₁, hC3, hpt⟩ := mxa_pt
  obtain ⟨CL, pL, hCL, hLg⟩ := mxa_Lg
  obtain ⟨Nsp, hsp⟩ := mxa_speed ζ T pad Cf cf m₀ m₁ K CR CE C₀
  obtain ⟨CJ, pJ, NJ, hCJ, hJ⟩ := mxa_J0_bound ζ T pad Cf cf m₀ m₁ K CR CE C₀ M Cs ps
  obtain ⟨CI2, pI2, NI2, hCI2, hI2⟩ := mxa_I2_bound ζ T pad Cf cf m₀ m₁ K CR CE C₀ M Cs ps
  obtain ⟨CI5, pI5, NI5, hCI5, hI5⟩ := mxa_I5_bound ζ T pad Cf cf m₀ m₁ K CR CE C₀ M Cs ps
  obtain ⟨Np, hprov⟩ := mxa_prov ζ T pad Cf cf m₀ m₁ K CR CE C₀ C3
  obtain ⟨Npad, hpad⟩ := mxa_pad ζ T pad Cf cf m₀ m₁ K CR CE C₀
  obtain ⟨NK, hK⟩ := mxa_logbig (CJ + CI2 + CI5 + C3 * CL)
  obtain ⟨Nh, hhle⟩ := mxa_hh_le
  refine ⟨max (1 / c₁) 1, 1, lt_of_lt_of_le one_pos (le_max_right _ _), one_pos,
    pJ + pI2 + pI5 + pL + 1,
    max (max (max (max Ns Ni) (max NJ NI2)) (max NI5 Np)) (max (max Npad NK) (max Nsp Nh)), ?_⟩
  intro f N hN hN2 x hx
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨⟨hA, hA'⟩, ⟨hB, hC⟩⟩, ⟨hD, hE⟩⟩, ⟨⟨hF, hG⟩, ⟨hH, hI⟩⟩⟩ := hN
  have hs3 := mxa_near x M Cs ps hN2 (hsp f N hH hN2 x hx) (hsA f N hA hN2 x hx)
  have hpd := hpad f N hF hN2 x hx
  obtain ⟨hpd1, hpd2⟩ := hpd
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hhpos : 0 < x.hh := by
    show 0 < mx_hh N x.κ
    cases x.κ <;> exact mx_sc_pos _ N hN0
  have hhb : x.hh ≤ 1 := hhle N hI hN2 x.κ
  have hεb : (N : ℝ) ^ (-3 : ℝ) ≤ x.D.ε := by
    have h := hx.data.poly.2.2.1
    norm_num at h ⊢
    exact h
  have hεpos : 0 < x.D.ε := block_eps_pos x.D hN2
  have hLg' := hLg N hN2 x.hh x.D.ε hhpos hhb hεb hεpos
  exact mxa_perm_x ζ hζ T pad Cf cf m₀ m₁ K CR CE C₀ f hN2 x hx M c₁ C3 hc₁ hC3 hpt hpd1 hpd2
    (fun j hj u hu i hi hxle => hprov f N hE hN2 x hx j hj u hu i hi hxle)
    (fun j hj => ⟨(hiA f N hA' hN2 x hx j hj).1, (hiA f N hA' hN2 x hx j hj).2.2⟩)
    CJ pJ hCJ (hJ f N hB hN2 x hx hs3)
    CI2 pI2 hCI2 (hI2 f N hC hN2 x hx hs3)
    CI5 pI5 hCI5 (hI5 f N hD hN2 x hx hs3)
    CL pL hCL hLg' (hK N hG)

end ChaosF.Proofs
