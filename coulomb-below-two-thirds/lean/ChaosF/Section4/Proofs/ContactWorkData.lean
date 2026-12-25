module
public import ChaosF.Section3.Proofs.MkDataB
public import ChaosF.Section4.FrameDefs

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Classical Filter Topology S3

/-- The fixed prefix, with all labels entered at time zero, satisfies the
work-data conditions using the actual regular bounds of the run. -/
theorem contact_work_data (T pad Cf cf K CR C c : ℝ) (m₀ m₁ m : ℕ)
    (hCR : 1 ≤ CR) (hC : 0 < C) :
    ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N →
      ∀ D : Block N, D.Ready T pad Cf cf m₀ m₁ K CR f →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
      H.RegularBounds D f C c m →
      Work.Data D.ζ ⟨sc eW N, D.ε, D.k, 2 * sc eH N * sc eW N / D.ε, 0⟩
        (1 / 100000) (2*C) 3 (H.before D n) (fun _ => 0) D.γ t := by
  obtain ⟨N₂, hNum⟩ := mk_numeric CR hCR
  refine ⟨max N₂ 3, fun f N hN hN2 D hR' H hH n t hP hRB => ?_⟩
  have hN₂' : N₂ ≤ N := (le_max_left _ _).trans hN
  have hN3 : 3 ≤ N := (le_max_right _ 3).trans hN
  have hx3 : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hx1 : (1 : ℝ) ≤ N := by linarith
  have hx : (0 : ℝ) < N := by linarith
  obtain ⟨hcur, hcard, hY⟩ := hP
  obtain ⟨hβ1, hβ2⟩ := hR'.physical.beta
  obtain ⟨hN1, hN2n, hN3n, hN4, hN5, hN6⟩ := hNum N hN₂' hN3 D.β hβ1 hβ2
  have hD := hR'.physical
  have ht0 : 0 ≤ t := hcur.2.1
  have htf : t ≤ D.tf := hcur.2.2.1
  have hεdef : D.ε = coreRadius D.β N := rfl
  have hεpos : 0 < D.ε := block_eps_pos D (by omega)
  have hWpos : 0 < sc eW N := Real.rpow_pos_of_pos hx _
  have hWne : sc eW N ≠ 0 := hWpos.ne'
  have hεne : D.ε ≠ 0 := hεpos.ne'
  have hk1 : (1 : ℝ) ≤ D.k := by
    refine le_trans ?_ hR'.k_low
    unfold likelihoodScale
    exact Real.one_le_rpow hx1 (by unfold eta; norm_num)
  have hsc : ∀ e : ℝ, sc e N = (N : ℝ) ^ e := fun _ => rfl
  have hHsW : sc eH N ≤ sc eW N := hN6
  have hkpos : 0 ≤ D.k := by linarith
  have hεle : D.ε ≤ 1 := by
    rw [hεdef]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith [hβ1])
  have hεlo : (N : ℝ) ^ (-((3 : ℕ) : ℝ)) ≤ D.ε := by
    rw [hεdef, coreRadius]
    exact mk_rpow_le hx1 (by push_cast; linarith [hβ2])
  have hWlo : (N : ℝ) ^ (-((3 : ℕ) : ℝ)) ≤ sc eW N := by
    rw [hsc]
    exact mk_rpow_le hx1 (by push_cast; unfold eW eta; norm_num)
  have hWup : sc eW N ≤ (N : ℝ) ^ ((3 : ℕ) : ℝ) := by
    rw [hsc]
    exact mk_rpow_le hx1 (by push_cast; unfold eW eta; norm_num)
  have hM : 8 / D.ε ^ 2 * t ≤ (N : ℝ) ^ 2 := by
    have h1 : t ≤ 2 * sc eH N := htf.trans hD.range.2
    have h2 : 8 / D.ε ^ 2 * t ≤ 8 / D.ε ^ 2 * (2 * sc eH N) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 := hN4
    rw [← hεdef] at h3
    exact h2.trans h3
  have ht1 : t ≤ 1 := by
    have h1 : t ≤ 2 * sc eH N := htf.trans hD.range.2
    linarith
  obtain ⟨hbd1, hbd2⟩ := mk_ext_bounds D H hcur ht0
  have hYk : H.Y D t ≤ D.k * sc eW N := hY.trans (mul_le_mul_of_nonneg_left hHsW hkpos)
  have hsumB : C * (D.k * sc eH N + H.Y D t) ≤ 2 * C * D.k * sc eW N := by
    have h1 : D.k * sc eH N + H.Y D t ≤ 2 * (D.k * sc eW N) := by
      linarith [mul_le_mul_of_nonneg_left hHsW hkpos]
    have h2 := mul_le_mul_of_nonneg_left h1 hC.le
    have h3 : C * (2 * (D.k * sc eW N)) = 2 * C * D.k * sc eW N := by ring
    linarith [h2, h3]
  have hRe := hRB.exterior n t hcur hcard
  have hbdU : H.extU D n t ≤ 2 * C * D.k * sc eW N := by linarith
  have hbdB : H.extB D t ≤ 2 * C * D.k * sc eW N := by linarith
  have hsmall : D.k * (charge N / D.ε / sc eW N ^ 2) ≤ (N : ℝ) ^ (-(1 / 100000 : ℝ)) := by
    calc D.k * (charge N / D.ε / sc eW N ^ 2)
        ≤ (CR * likelihoodScale N) * (charge N / D.ε / sc eW N ^ 2) :=
          mul_le_mul_of_nonneg_right hR'.k_up (div_nonneg (div_nonneg (sv_charge_nonneg N) hεpos.le) (sq_nonneg _))
      _ = CR * (likelihoodScale N * (charge N / D.ε / sc eW N ^ 2)) := by ring
      _ ≤ (N : ℝ) ^ (-(1 / 100000 : ℝ)) := hN1
  have ht_mul : t ≤ 2 * sc eH N * sc eW N / D.ε * (D.ε / sc eW N) := by
    have e : 2 * sc eH N * sc eW N / D.ε * (D.ε / sc eW N) = 2 * sc eH N := by
      field_simp
    rw [e]; exact htf.trans hD.range.2
  have hkTh : D.k ≤ 2 * sc eH N * sc eW N / D.ε := hR'.k_up.trans hN2n
  have hTh : 2 * sc eH N * sc eW N / D.ε ≤ (N : ℝ) ^ (1 / 2 : ℝ) := hN3n
  have hbox := mk_box D hD hN2 hx3 hR'.box ht0 htf ht1 hM
  refine ⟨⟨hWpos, hεpos, hk1, le_refl _⟩, ⟨hWlo, hWup, hεlo, hεle⟩, hcard, hsmall,
    ⟨ht0, ht_mul, hkTh, hTh⟩, mk_sys_univ D hD htf, ?_, ?_, ?_, ?_, ?_⟩
  · intro i s hs
    have h3 : (N : ℝ) ^ ((3 : ℕ) : ℝ) = (N : ℝ) ^ (3 : ℕ) := by rw [Real.rpow_natCast]
    rw [h3]
    exact hbox i s hs
  · exact (mk_ext_int D hD hN2 H n ht0 htf).trans hbdU
  · have he : (∫ u in (0 : ℝ)..t, ∑ i ∈ Sparse.members (H.before D n) (fun _ => 0) u,
          ‖Work.acc D.ζ D.ε (Sparse.members (H.before D n) (fun _ => 0) u) (D.γ u) i‖) =
        ∫ u in (0 : ℝ)..t, ∑ i ∈ H.before D n, ‖Work.acc D.ζ D.ε (H.before D n) (D.γ u) i‖ := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le ht0] at hu
      simp [Sparse.members,hu.1]
    rw [he]
    exact (mk_ext_int D hD hN2 H n ht0 htf).trans hbdU
  · intro i _ t₁ ht₁ t₂ ht₂
    have hm := mk_outside (i := i) D hD hN2 H hH hcur htf hRB.occupation ht₁.1 ht₂.1 ht₂.2
    refine hm.trans ?_
    show C * logScale N ^ 4 * (t₂ - t₁) ≤ 2 * C * (logScale N ^ 4 * (t₂ - t₁) + 0 * (D.ε / sc eW N))
    have hX : 0 ≤ logScale N ^ 4 * (t₂ - t₁) := mul_nonneg (by positivity) (by linarith [ht₂.1])
    rw [zero_mul, add_zero]
    nlinarith [mul_nonneg hC.le hX]
  · show (0 : ℝ) * _ ≤ _
    rw [zero_mul]
    exact Real.rpow_nonneg hx.le _

/-- On a whole block the small mixed impulse of the valid run supplies
the terminal prefix bound, without any new regularity assumption. -/
theorem contact_run_data (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) :
    ∃ N₀ : ℕ, ∀ (E : Env), E.T = T → ∀ (N : ℕ), N₀ ≤ N → 2 ≤ N →
      ∀ (Z : ℝ → Config N) (te : ℝ) (R : Run N), R.Valid E Z te pad Cf cf r →
      ∀ l < nSteps (blockLen E.T N) te,
        let D := R.block E Z te l
        Work.Data E.ζ ⟨sc eW N, D.ε, D.k, 2 * sc eH N * sc eW N / D.ε, 0⟩
          (1 / 100000) (2*r.C) 3 (R.U E Z te l) (fun _ => 0) D.γ D.tf := by
  obtain ⟨N₀, hN₀⟩ := contact_work_data T pad Cf cf r.K r.CR r.C r.c r.m₀ r.m₁ r.m hr.1 hr.2.2.1
  refine ⟨N₀, ?_⟩
  intro E hET N hN hN2 Z te R hR l hl D
  obtain ⟨hReady,hHist,hcard,hY,hRB⟩ := hR l hl
  have hReady' : D.Ready T pad Cf cf r.m₀ r.m₁ r.K r.CR E.f := hET ▸ hReady
  have hcur : (R.H l).Current D (R.H l).len D.tf :=
    ⟨le_rfl,hReady.physical.range.1,le_rfl,fun i hi => (hHist.range i hi).2,fun hi => (lt_irrefl _ hi).elim⟩
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hk : 0 ≤ R.k := le_trans (by unfold likelihoodScale; positivity : 0 ≤ likelihoodScale N) hReady.k_low
  have hNpow : (N : ℝ) ^ (-r.c) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith [hr.2.2.2])
  have hHs : scBigH N = sc eH N := by unfold scBigH powScale sc eH; norm_num
  have hY' : (R.H l).Y D D.tf ≤ D.k * sc eH N := by
    calc
      _ ≤ (N : ℝ) ^ (-r.c) * R.k * min (scBigH N) (scds N) := hY
      _ ≤ 1 * R.k * scBigH N := by
        have hmin : 0 ≤ min (scBigH N) (scds N) := by
          apply le_min <;> simp only [scBigH,scds,powScale] <;> positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_right hNpow hk) (min_le_left _ _) hmin (by positivity)
      _ = _ := by rw [one_mul,hHs]; rfl
  exact hN₀ E.f N hN hN2 D hReady' (R.H l) hHist (R.H l).len D.tf ⟨hcur,hcard,hY'⟩ hRB

end ChaosF.Proofs
