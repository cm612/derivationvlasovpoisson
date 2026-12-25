module

public import ChaosF.Section3.Proofs.MxPermC3
public import ChaosF.Section3.Proofs.MxPermA1
public import ChaosF.Section3.Proofs.MxPermC5
public import ChaosF.Section3.Proofs.MxPermS
public import ChaosF.Section3.Proofs.MxFinal

/-! # Part F, Section 3: the permanent velocity test `mxd_permC` (FILE MxPermC, prefix `mxd_`, `mxc_`)

`mxd_permC` is `Work.SignedUnif` applied to the family of all sources (`mx_fam_test`, `mxa_src_cd`), with the
box bound `mxc_Hg_bound`, the pair bound `mxc_DHg_bound` and the jump bound `mxc_jump_sum`. The pointwise bound
`hpt` is turned into the statement by the exponent lemmas of `MxPermC5`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

/-- **The permanent velocity test.** -/
theorem mxd_permC (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ)
    (hG : Work.SignedUnif) (hsum : mxd_SumStmt ζ T pad Cf cf m₀ m₁ K CR)
    (hint : mxd_IntStmt ζ T pad Cf cf m₀ m₁ K CR) :
    mxd_PermCStmt ζ T pad Cf cf m₀ m₁ K CR := by
  unfold mxd_PermCStmt mxd_Forall
  intro CE C₀ hCE hC₀ M hM
  unfold mxd_SumStmt mxd_Forall at hsum
  unfold mxd_IntStmt mxd_Forall at hint
  obtain ⟨Cs, cs, -, -, ps, Ns, hcnt⟩ := hsum CE C₀ hCE hC₀ M hM
  obtain ⟨Ci, ci, -, -, pI, NI, hint'⟩ := hint CE C₀ hCE hC₀ M hM
  obtain ⟨CH, pH, NH, hCH0, hH⟩ := mxc_Hg_bound ζ T pad Cf cf m₀ m₁ K CR CE C₀ M Cs ps
  obtain ⟨CD, pD, ND, hCD0, hD⟩ := mxc_DHg_bound ζ T pad Cf cf m₀ m₁ K CR CE C₀ M Cs ps
  obtain ⟨Cz, -, hCzB⟩ := hζ.exists_bound
  have hΔ : sigmaStar < 1 / 100000 := by unfold sigmaStar eta; norm_num
  have hδ : sigmaStar / 2 < eta := by unfold sigmaStar eta; norm_num
  obtain ⟨CG, hCG0, NG, hGB⟩ := hG Cz (1 / 100000) C₀ eta hΔ hC₀ hδ 3
  obtain ⟨Np, hNp⟩ := mxa_pad ζ T pad Cf cf m₀ m₁ K CR CE C₀
  have hpt : ∀ (f : ℝ → Phase → ℝ) (N : ℕ), max (max NH ND) (max (max NG Np) (max NI Ns)) ≤ N → 2 ≤ N →
      ∀ x : mx_Par N, mx_Hyp ζ T pad Cf cf m₀ m₁ K CR CE C₀ f x →
      IntervalIntegrable (fun u => x.pairDiff (x.gP M) u - x.spaceDiff (x.gP M) u) volume 0 x.t ∧
      |∫ u in (0 : ℝ)..x.t, (x.pairDiff (x.gP M) u - x.spaceDiff (x.gP M) u)| ≤
        (N : ℝ) ^ eta * (CH * logScale N ^ pH * x.s2 / (sc eW N) ^ 3) * Work.gain x.pars N +
          CG * (CD * logScale N ^ pD * (x.D.k * x.s2 / (sc eW N) ^ 2) * (x.Qs M + x.Zz) +
            x.D.k ^ 2 * x.s2 * (CH * logScale N ^ pH * x.s2 / (sc eW N) ^ 3)) := by
    intro f N hN hN2 x hx
    have hNH : NH ≤ N := by omega
    have hND : ND ≤ N := by omega
    have hNG : NG ≤ N := by omega
    have hNp' : Np ≤ N := by omega
    have hNI : NI ≤ N := by omega
    have hNs : Ns ≤ N := by omega
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hcn := hcnt f N hNs hN2 x hx
    have hbox := hH f N hNH hN2 x hx hcn
    have hint1 := hint' f N hNI hN2 x hx
    have hdh := hD f N hND hN2 x hx hcn (fun j hj => (hint1 j hj).1)
    obtain ⟨hpad, htf⟩ := hNp f N hNp' hN2 x hx
    have hII := mxi_hh_facts N hN0 x.κ
    have hhpos : 0 < x.hh := hII.1
    have hA0' : 0 ≤ x.A0 := hII.2.1
    have hbb : 0 < x.bb := hII.2.2
    have hWp : 0 < sc eW N := mx_sc_pos eW N hN0
    have hW1 : sc eW N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eW, eta])
    have hε : 0 < x.D.ε := hx.data.pos.2.1
    have hs2 : 0 ≤ x.s2 := div_nonneg (by unfold charge; positivity) hε.le
    have hsq : Work.s x.pars N ^ 2 = x.s2 := by
      show Real.sqrt (charge N / x.D.ε) ^ 2 = x.s2
      rw [Real.sq_sqrt (div_nonneg (by unfold charge; positivity) hε.le)]
      rfl
    have hk : ContDiff ℝ (⊤ : ℕ∞) (fun z : Phase => mx_gs x.vs (sc eW N) M x.hh x.A0 x.bb x.D.ε x.s2 z.1 z.2) :=
      mx_gs_contDiff x.vs (sc eW N) M x.hh x.A0 x.bb x.D.ε x.s2 hWp hW1 (mxs_vs_nonneg hN2 x) hA0' hbb hhpos hε
    have hent : ∀ i ∈ x.A, 0 ≤ x.H.entry x.D i := fun i _ =>
      mxf_entry_nonneg x.D x.H hx.hist hx.ready.physical.range.1 i
    have hs := mxa_src_cd hx.ready.data x.D hx.ready.physical hpad x.t htf x.σ (fun j => hx.sig j) x.J
    have hzint := mxc_zv_int x hx.zeta hζ M hx.data hent hx.tpos hs hk
    refine ⟨hzint, ?_⟩
    rw [mxc_zv_eq ζ x hx.zeta M]
    have htest : Work.Test x.t (x.gP M) (x.J.image x.σ ∪ x.J.image (fun _ => x.t)) :=
      mx_fam_test hs _ hk _ (fun j _ => ⟨hx.tpos.le, le_rfl⟩)
    have hZ := hGB ζ hζ hCzB N hNG hN2 x.pars x.A (x.H.entry x.D) x.D.γ x.t hx.data (x.gP M)
      (x.J.image x.σ ∪ x.J.image (fun _ => x.t)) _ htest hbox
    simp only [hsq] at hZ
    -- the pair term
    have hpairs : Work.pairs (Sparse.members x.A (x.H.entry x.D)) x.t (fun u i l =>
        x.s2 * Sparse.mu (‖(x.D.γ u i).1 - (x.D.γ u l).1‖ / x.D.ε) * ‖Work.DHg (x.gP M) u (x.D.γ u l).1 (x.D.γ u l).2‖)
        ≤ CD * logScale N ^ pD * (x.D.k * x.s2 / (sc eW N) ^ 2) * (x.Qs M + x.Zz) := hdh
    -- the box bound at the end points
    have hbox6 : ∀ i t, t ∈ Icc 0 x.t → Work.Box N (2 * 3) (x.D.γ t i).1 (x.D.γ t i).2 := by
      intro i t ht
      have h := hx.data.box i t ht
      have hle : (N : ℝ) ^ ((3 : ℕ) : ℝ) ≤ (N : ℝ) ^ ((2 * 3 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      have hn := le_trans h hle
      exact ⟨le_trans (norm_fst_le _) hn, le_trans (norm_snd_le _) hn⟩
    have hbd : ∀ l ∈ Sparse.members x.A (x.H.entry x.D) x.t, ∀ u ∈ Ioo 0 x.t,
        ‖Work.Hg (x.gP M) u (x.D.γ x.t l).1 (x.D.γ x.t l).2‖ ≤
          CH * logScale N ^ pH * x.s2 / (sc eW N) ^ 3 := by
      intro l hl u hu
      have hl' : x.t ∈ Icc 0 x.t := ⟨hx.tpos.le, le_rfl⟩
      have h := hbox u (Ioo_subset_Icc_self hu) _ _ (hbox6 l x.t hl')
      exact le_trans (le_add_of_nonneg_right (mul_nonneg hWp.le (norm_nonneg _))) h
    have hcardR : ((Sparse.members x.A (x.H.entry x.D) x.t).card : ℝ) ≤ x.D.k :=
      le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hx.data.card
    have hCg0 : 0 ≤ CH * logScale N ^ pH * x.s2 / (sc eW N) ^ 3 := by
      have hL0 : 0 ≤ logScale N := by linarith [mxa_L1 N hN2]
      exact div_nonneg (mul_nonneg (mul_nonneg hCH0 (pow_nonneg hL0 _)) hs2) (pow_nonneg hWp.le _)
    have hX0 : ∀ j, ∀ u, u ≤ 0 → x.X j u = x.X j 0 := fun j u hu => by
      unfold mx_Par.X; rw [max_eq_right hu, max_eq_right le_rfl]
    have hV0 : ∀ j, ∀ u, u ≤ 0 → x.V j u = x.V j 0 := fun j u hu => by
      unfold mx_Par.V; rw [max_eq_right hu, max_eq_right le_rfl]
    have hJ' : ∀ τ ∈ x.J.image x.σ ∪ x.J.image (fun _ => x.t), τ ∈ Icc 0 x.t := by
      intro τ hτ
      rcases Finset.mem_union.1 hτ with h | h
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
        exact ⟨(hx.sig j).1, (hx.sig j).2⟩
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
        exact ⟨hx.tpos.le, le_rfl⟩
    have hjump := mxc_jump_sum hs _ hk hX0 hV0 hx.tpos _ hJ' x.A (x.H.entry x.D) x.D.γ x.D.ε x.s2
      (CH * logScale N ^ pH * x.s2 / (sc eW N) ^ 3) x.D.k hε.le hs2 hCg0 hcardR hbd
    have hfin := mul_le_mul_of_nonneg_left (add_le_add hpairs hjump) hCG0.le
    exact le_trans hZ (add_le_add le_rfl hfin)
  obtain ⟨Nsc, hsc⟩ := mxc_n_scale |CR| (abs_nonneg _)
  obtain ⟨Nl, hl⟩ := mx_logabs (CG * CD) pD (-(1 / 100000)) (-(1 / 200000)) (by norm_num)
  refine ⟨(2 + CG) * CH + 1, 1 / 200000, by positivity, by norm_num, pH,
    max (max (max NH ND) (max (max NG Np) (max NI Ns))) (max Nsc Nl), fun f N hN hN2 x hx => ?_⟩
  obtain ⟨hI, hb⟩ := hpt f N ((le_max_left _ _).trans hN) hN2 x hx
  refine ⟨hI, hb.trans ?_⟩
  have hNsc : Nsc ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNl : Nl ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hhpos : 0 < x.hh := (mxi_hh_facts N hN0 x.κ).1
  have hWp : 0 < sc eW N := mx_sc_pos eW N hN0
  have hε : 0 < x.D.ε := hx.data.pos.2.1
  have hs2 : 0 ≤ x.s2 := div_nonneg (by unfold charge; positivity) hε.le
  have hk0 : 0 ≤ x.D.k := zero_le_one.trans hx.data.pos.2.2.1
  have hL0 : 0 ≤ logScale N := zero_le_one.trans (mxa_L1 N hN2)
  have hsm : x.D.k * (x.s2 / (sc eW N) ^ 2) ≤ (N : ℝ) ^ (-(1 / 100000) : ℝ) := hx.data.small
  have hsm1 : x.D.k * (x.s2 / (sc eW N) ^ 2) ≤ 1 :=
    hsm.trans (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num))
  obtain ⟨h1, h2⟩ := hsc N hNsc hN2 x.κ (x.D.k * x.s2) (mul_nonneg hk0 hs2) (mxc_n_ks hN2 hx)
  have hfin := mxc_n_fin (Nη := (N : ℝ) ^ eta) (A := CH * logScale N ^ pH) (CG := CG) hk0 hs2 hWp hhpos
    (mul_nonneg hCH0 (pow_nonneg hL0 _)) hCG0.le (Real.rpow_nonneg hN0.le _) hsm1 h1 h2
  have hZ0 : 0 ≤ x.Zz := div_nonneg (mul_nonneg (mul_nonneg hk0 (mx_sc_nonneg _ N)) hs2) hhpos.le
  have hQ0 := mxc_n_Qs hx M
  have hgain : Work.gain x.pars N = x.D.k ^ (3 / 2 : ℝ) * sc eW N * Real.sqrt x.s2 + x.D.k ^ 2 * x.s2 := by
    show x.D.k ^ (3 / 2 : ℝ) * sc eW N * Real.sqrt x.s2 + x.D.k ^ 2 * Real.sqrt x.s2 ^ 2 = _
    rw [Real.sq_sqrt hs2]
  have hpair : CG * (CD * logScale N ^ pD * (x.D.k * x.s2 / (sc eW N) ^ 2) * (x.Qs M + x.Zz)) ≤
      (N : ℝ) ^ (-(1 / 200000) : ℝ) * (x.Qs M + x.Zz) := by
    have hl' : CG * CD * logScale N ^ pD * (N : ℝ) ^ (-(1 / 100000) : ℝ) ≤ (N : ℝ) ^ (-(1 / 200000) : ℝ) := hl N hNl
    have e : CG * (CD * logScale N ^ pD * (x.D.k * x.s2 / (sc eW N) ^ 2) * (x.Qs M + x.Zz)) =
        CG * CD * logScale N ^ pD * (x.D.k * (x.s2 / (sc eW N) ^ 2)) * (x.Qs M + x.Zz) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hl') (add_nonneg hQ0 hZ0)
    exact mul_le_mul_of_nonneg_left hsm (mul_nonneg (mul_nonneg hCG0.le hCD0) (pow_nonneg hL0 _))
  have hmain : (N : ℝ) ^ eta * (CH * logScale N ^ pH * x.s2 / (sc eW N) ^ 3) * Work.gain x.pars N +
      CG * (x.D.k ^ 2 * x.s2 * (CH * logScale N ^ pH * x.s2 / (sc eW N) ^ 3)) ≤
      ((2 + CG) * CH + 1) * logScale N ^ pH * x.Zz := by
    rw [hgain]
    have hP : 0 ≤ logScale N ^ pH * x.Zz := mul_nonneg (pow_nonneg hL0 _) hZ0
    have e : (2 + CG) * (CH * logScale N ^ pH) * (x.D.k * sc eH N * x.s2 / x.hh) =
        (2 + CG) * CH * (logScale N ^ pH * x.Zz) := by unfold mx_Par.Zz; ring
    rw [e] at hfin
    refine hfin.trans ?_
    nlinarith [hP]
  rw [mul_add CG]
  linarith [hpair, hmain]

end ChaosF.Proofs
