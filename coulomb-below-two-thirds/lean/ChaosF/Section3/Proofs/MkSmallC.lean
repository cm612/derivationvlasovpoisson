module

public import ChaosF.Section3.Proofs.MkSmallB
public import ChaosF.Section3.Proofs.MkGivenFinal
public import ChaosF.Section3.Proofs.SparseSum
public import ChaosF.Section3.Proofs.SparseLevel
public import ChaosF.Section3.Proofs.SparseSum3
public import ChaosF.Section3.Proofs.SparseDlow2

/-! # Part F, Section 3: the small-centre bound `mk_small` (FILE MkSmallC, prefix `mks_` / `mk_`)

`mk_small`: on a prefix `(n,t)`, for one size `V ≤ Rflat` and a finite set `𝒞` of lattice centres of mesh `V`, each crowded
at a time `τ c ∈ [0,t]` and not above level `12 V` before it, the number of centres is at most a constant times the number of
crowded centres plus the integral of the sparse sum.  The proof sums the bump derivatives (`mks_fund_sum`) over the centres,
bounds the sum at time `0` by the lattice count, and the integrand pointwise by `mks_pointwise`.  The exterior term uses
`mk_ext_int` and the regular bound of `Ready`, as in `mk_given`; no fixed-set hypothesis is needed. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical

namespace Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The integrand of `sparseSum` at the time `u`. -/
noncomputable def mks_Sint (ζ : ℝ → ℝ) (P : Sparse.Params) (A : Finset (Fin N)) (entry : Fin N → ℝ)
    (γ : ℝ → Config N) (R u : ℝ) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ Sparse.pairLevel P A entry γ u i j ≤ R),
    Sparse.pairF ζ P.ε (γ u) i j * min (Sparse.relSize P.H (γ u i) (γ u j)) (Sparse.pairLevel P A entry γ u i j) /
      Sparse.pairLevel P A entry γ u i j ^ 2

/-- The truncation of an integral at a centre's time: `∫_0^t 1(u < T) g = ∫_0^T g`, and the truncated function is integrable. -/
lemma mks_ite {g : ℝ → ℝ} {t T : ℝ} (ht : 0 ≤ t) (hT0 : 0 ≤ T) (hTt : T ≤ t) (hg : ContinuousOn g (Icc 0 t)) :
    IntervalIntegrable (fun u => if u < T then g u else 0) volume 0 t ∧
      ∫ u in (0 : ℝ)..t, (if u < T then g u else 0) = ∫ u in (0 : ℝ)..T, g u := by
  have hgi : IntervalIntegrable g volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    exact hg.integrableOn_Icc
  exact ⟨sd_ite_ii ht hgi, sd_ite_int ht hT0 hTt hgi⟩

/-- The sum over the centres of the lattice count at one label: `∑_c θ_c(z) ≤ 43⁶`. -/
lemma mks_sum_theta_le {V : ℝ} (hV : 0 < V) (𝒞 : Finset Phase) (hlat : ∀ c ∈ 𝒞, Sparse.IsLattice V c)
    {ι : Type*} (A : Finset ι) (z : ι → Phase) :
    ∑ c ∈ 𝒞, ∑ i ∈ A, ec_theta ((2 * V)⁻¹ • (z i - c)) ≤ 43 ^ 6 * (A.card : ℝ) := by
  rw [Finset.sum_comm]
  have h1 : ∀ i ∈ A, ∑ c ∈ 𝒞, ec_theta ((2 * V)⁻¹ • (z i - c)) ≤ 43 ^ 6 := by
    intro i _
    have h2 : ∑ c ∈ 𝒞, ec_theta ((2 * V)⁻¹ • (z i - c)) ≤
        ∑ c ∈ 𝒞, (if ‖z i - c‖ ≤ 20 * V then (1 : ℝ) else 0) := by
      refine Finset.sum_le_sum (fun c _ => ?_)
      by_cases h : ‖z i - c‖ ≤ 20 * V
      · rw [if_pos h]
        exact (ec_theta_range _).2
      · rw [if_neg h, mks_theta_zero hV (not_le.mp h).le]
    rw [Finset.sum_boole] at h2
    have h3 : ((𝒞.filter (fun c => ‖z i - c‖ ≤ 20 * V)).card : ℝ) ≤ 43 ^ 6 := by
      exact_mod_cast mks_count hV 𝒞 hlat (z i)
    exact h2.trans h3
  calc ∑ i ∈ A, ∑ c ∈ 𝒞, ec_theta ((2 * V)⁻¹ • (z i - c))
      ≤ ∑ i ∈ A, (43 ^ 6 : ℝ) := Finset.sum_le_sum h1
    _ = 43 ^ 6 * (A.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The number of labels of `A` near a centre is at most the sum of the bumps at the same mark. -/
lemma mks_near_le {V H t : ℝ} (hV : 0 < V) (A : Finset (Fin N)) (Z : Config N) (c : Phase) :
    ((Sparse.near A H 0 t (10 * V) c Z).card : ℝ) ≤
      ∑ i ∈ A, ec_theta ((2 * V)⁻¹ • (Sparse.mark H 0 t (Z i) - c)) := by
  unfold Sparse.near
  rw [Finset.natCast_card_filter]
  refine Finset.sum_le_sum (fun i _ => ?_)
  by_cases h : ‖Sparse.mark H 0 t (Z i) - c‖ ≤ 10 * V
  · rw [if_pos h, mks_theta_one hV h]
  · rw [if_neg h]
    exact (ec_theta_range _).1

/-- Continuity of the summed bump derivative of the centre `c` over the fixed set. -/
lemma mks_gc_cont {ζ : ℝ → ℝ} {ε : ℝ} {A : Finset (Fin N)} {γ : ℝ → Config N} {f : ℝ → Fin N → Pos} {T : ℝ}
    (hζ : ContinuousOn ζ (Ici 0)) (hε : 0 < ε) (hsys : Sparse.IsSystem ζ ε A 0 T γ f) {Hs V : ℝ} {c : Phase} :
    ContinuousOn (fun u => ∑ i ∈ A, ec_G Hs (2 * V) c (Sparse.mark Hs 0 u (γ u i)) u (mks_acc ζ ε A f γ i u))
      (Icc 0 T) :=
  continuousOn_finsetSum _ (fun i hi => mks_cont_G (Hs := Hs) (W := 2 * V) (c := c) (X := fun u => (γ u i).1)
    (V := fun u => (γ u i).2) (a := fun u => mks_acc ζ ε A f γ i u)
    (fun u hu => hsys.position i hi u hu) (fun u hu => hsys.velocity i hi u hu) (mks_acc_cont hζ hε hsys hi))

/-- The fundamental theorem for one centre, with the time of its activity truncated. -/
lemma mks_ite_fund {ζ : ℝ → ℝ} {ε : ℝ} {A : Finset (Fin N)} {γ : ℝ → Config N} {f : ℝ → Fin N → Pos} {T : ℝ}
    (hζ : ContinuousOn ζ (Ici 0)) (hε : 0 < ε) (hsys : Sparse.IsSystem ζ ε A 0 T γ f) {Hs V : ℝ} {c : Phase}
    {τc : ℝ} (hτ : τc ∈ Icc 0 T) :
    ∑ i ∈ A, ec_theta ((2 * V)⁻¹ • (Sparse.mark Hs 0 τc (γ τc i) - c)) =
      ∑ i ∈ A, ec_theta ((2 * V)⁻¹ • (Sparse.mark Hs 0 0 (γ 0 i) - c)) +
        ∫ u in (0 : ℝ)..T, (if u < τc then ∑ i ∈ A, ec_G Hs (2 * V) c (Sparse.mark Hs 0 u (γ u i)) u
          (mks_acc ζ ε A f γ i u) else 0) := by
  have h1 := mks_fund_sum (Hs := Hs) (V := V) (c := c) hζ hε hsys hτ
  have hcont := mks_gc_cont (Hs := Hs) (V := V) (c := c) hζ hε hsys
  have h0T : 0 ≤ T := le_trans hτ.1 hτ.2
  have h2 := (mks_ite h0T hτ.1 hτ.2 hcont).2
  rw [h2]
  linarith

/-- Large `N`: `13 ≤ logScale N`. -/
lemma mks_log13 : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 13 ≤ logScale N := by
  refine ⟨⌈Real.exp 13⌉₊, fun N hN => ?_⟩
  have hN' : Real.exp 13 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hlog : logScale N = Real.log (2 * (N : ℝ)) := rfl
  rw [hlog]
  calc (13 : ℝ) = Real.log (Real.exp 13) := (Real.log_exp 13).symm
    _ ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_pos 13])

/-- **The small-centre bound** (`mk_small`): on a prefix `(n,t)` of a history, for one size `V ≤ Rflat` and centres `𝒞`
of mesh `V` crowded at times `τ c ∈ [0,t]`, the number of centres times the crowd is at most `C (k + sparseSum)`, with
`C`, `N₀` depending only on the data `K`, `CR`.  No hypothesis on the fixed set is needed. -/
theorem mk_small (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ) (hK : RegK T pad Cf cf K)
    (hCR : 1 ≤ CR) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ →
      D.Ready T pad Cf cf m₀ m₁ K CR f → ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
      ∀ V : ℝ, D.par.IsSize N V → V ≤ D.par.Rflat N → ∀ (𝒞 : Finset Phase) (τ : Phase → ℝ),
        (∀ c ∈ 𝒞, Sparse.IsLattice V c ∧ τ c ∈ Icc 0 t ∧
            D.par.crowd N V ≤ ((Sparse.near (H.before D n) D.par.H 0 (τ c) (10 * V) c (D.γ (τ c))).card : ℝ) ∧
            ∀ u, 0 ≤ u → u < τ c → Sparse.level D.par (H.before D n) (H.entry D) D.γ u c ≤ 12 * V) →
        (𝒞.card : ℝ) * D.par.crowd N V ≤
          C * (D.k + Sparse.sparseSum D.ζ D.par (H.before D n) (H.entry D) D.γ t
            (logScale N * D.par.Rflat N)) := by
  obtain ⟨L, L2, hL0, hL, hL20, hL2⟩ := ec_smooth_bounds_gen ec_theta_contDiff ec_theta_compact
  obtain ⟨Cr, c_r, hCr, -, m_r, N₁, hR⟩ := hK m₀ m₁ CR (by linarith)
  obtain ⟨c_a, hc_a, m_a, Na, hAd⟩ := params_admissible_proof CR hCR
  obtain ⟨Np, hNp⟩ := mk_pad' pad
  obtain ⟨NL, hNL⟩ := mks_log13
  have hK1 : 0 ≤ 43 ^ 6 * (1 + 2 * L * Cr) := mul_nonneg (by norm_num) (by nlinarith)
  have hK2 : 0 ≤ 507 * 43 ^ 6 * (L2 + 2 * L) := mul_nonneg (by norm_num) (by linarith)
  refine ⟨43 ^ 6 * (1 + 2 * L * Cr) + 507 * 43 ^ 6 * (L2 + 2 * L) + 1, by linarith,
    max (max (max N₁ Na) (max Np NL)) 4, ?_⟩
  intro f N hN hN2 D hζD hR' H hH n t hP V hV hVR 𝒞 τ hc
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hN₁', hNa'⟩, hNp', hNL'⟩, hN4⟩ := hN
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN4' : (4 : ℝ) ≤ N := by exact_mod_cast hN4
  have hL3 : 3 ≤ logScale N ^ 2 := ss_L2 hN4
  have hL13 : 13 ≤ logScale N := hNL N hNL'
  have hcut : Cutoff D.ζ := hζD ▸ hζ
  have hζc : ContinuousOn D.ζ (Ici 0) := by
    rw [hζD]
    exact hζ.smooth.continuousOn
  have hcur := hP.1
  have ht0 : 0 ≤ t := hcur.2.1
  have htf : t ≤ D.tf := hcur.2.2.1
  have hcard : ((H.before D n).card : ℝ) ≤ D.k := hP.2.1
  have hYb := hP.2.2
  have hD := hR'.physical
  have hβ := hD.beta
  have hk1 : likelihoodScale N ≤ D.k := hR'.k_low
  have hk2 : D.k ≤ CR * likelihoodScale N := hR'.k_up
  have hlik : 0 < likelihoodScale N := by
    unfold likelihoodScale
    exact Real.rpow_pos_of_pos (by linarith) _
  have hk : 0 < D.k := lt_of_lt_of_le hlik hk1
  have hk0 : 0 ≤ D.k := hk.le
  have hpadD : D.tf < pad := lt_of_le_of_lt hD.range.2 (hNp N hNp' hN2 hR'.data.pad_pos)
  have htH : t ≤ 2 * D.par.H := htf.trans hD.range.2
  have hAdm : D.par.Admissible N c_a CR m_a := (hAd N hNa' hN2 D.β hβ D.k hk1 hk2).1
  obtain ⟨-, -, -, hHp, hWrp, hWp⟩ := hAdm.pos
  have hR1p : 0 < D.par.R1 N := R1_pos D.par hN2 hWp
  have hVWr : D.par.Wr ≤ V := by
    obtain ⟨l, hl, -⟩ := hV
    have h1 : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
    rw [hl]
    nlinarith
  have hVpos : 0 < V := lt_of_lt_of_le hWrp hVWr
  have hHW : D.par.H ≤ D.par.Wr := by
    have h1 : (N : ℝ) ^ (-c_a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have h2 := mul_le_mul_of_nonneg_right h1 hWrp.le
    linarith [hAdm.H_Wr]
  have hHV : D.par.H ≤ V := hHW.trans hVWr
  have hε : 0 < D.par.ε := block_eps_pos D hN2
  -- the exterior term, as in `mk_given`
  have hRB := hR f hR'.data N hN₁' hN2 D hD hR'.m₀_eq hk1 hk2 hR'.ref hR'.force H hH
  have hRe := hRB.exterior n t hcur hcard
  have hH0 : 0 < sc eH N := sp_sc_pos hN' eH
  have hkH : 0 ≤ D.k * sc eH N := mul_nonneg hk0 hH0.le
  have h1 : Cr * (D.k * sc eH N + H.Y D t) ≤ Cr * (2 * (D.k * sc eH N)) :=
    mul_le_mul_of_nonneg_left (by linarith) hCr.le
  obtain ⟨hB0, -⟩ := mk_ext_bounds D H hcur ht0
  have hE2 : H.extU D n t ≤ 2 * Cr * (D.k * sc eH N) := by linarith
  set A := H.before D n with hA
  set fx : ℝ → Fin N → Pos := fun u i => Work.acc D.ζ D.ε A (D.γ u) i with hfx
  have hsys : Sparse.IsSystem D.ζ D.par.ε A 0 t D.γ fx := mk_sys D hD hN2 A ht0 htf
  have hEx : ∫ u in (0 : ℝ)..t, ∑ i ∈ A, ‖fx u i‖ ≤ 2 * Cr * (D.k * sc eH N) :=
    (mk_ext_int D hD hN2 H n ht0 htf).trans hE2
  have hFc : ContinuousOn (fun u => ∑ i ∈ A, ‖fx u i‖) (Icc 0 t) :=
    continuousOn_finsetSum _ (fun i hi => (hsys.exterior i hi).norm)
  have hFi : IntervalIntegrable (fun u => ∑ i ∈ A, ‖fx u i‖) volume 0 t :=
    hFc.intervalIntegrable_of_Icc ht0
  have hSi : IntervalIntegrable (mks_Sint D.ζ D.par A (H.entry D) D.γ (logScale N * D.par.Rflat N)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht0]
    exact sm_D hcut D.par A (H.entry D) D.γ fx t c_a CR m_a hAdm hN2 hL3 ht0 htH hsys _
  have hRR : 13 * V ≤ logScale N * D.par.Rflat N := by
    have := mul_le_mul_of_nonneg_right hL13 (hVpos.le.trans hVR)
    linarith
  have hS0 : 0 ≤ Sparse.sparseSum D.ζ D.par A (H.entry D) D.γ t (logScale N * D.par.Rflat N) :=
    sparseSum_nonneg D.ζ D.par A (H.entry D) D.γ t _ hWrp hHp hR1p ht0
  set S := Sparse.sparseSum D.ζ D.par A (H.entry D) D.γ t (logScale N * D.par.Rflat N) with hSdef
  have hlatV : ∀ c ∈ 𝒞, Sparse.IsLattice V c := fun c hc' => (hc c hc').1
  have hτ : ∀ c ∈ 𝒞, τ c ∈ Icc 0 t := fun c hc' => (hc c hc').2.1
  -- the pointwise bound of the summed bump derivatives
  have hpt : ∀ u ∈ Icc 0 t, ∑ c ∈ 𝒞, (if u < τ c then ∑ i ∈ A, ec_G D.par.H (2 * V) c
        (Sparse.mark D.par.H 0 u (D.γ u i)) u (mks_acc D.ζ D.par.ε A fx D.γ i u) else 0) ≤
      L / V * (∑ i ∈ A, ‖fx u i‖) * 43 ^ 6 + 507 * 43 ^ 6 * (L2 + 2 * L) *
        mks_Sint D.ζ D.par A (H.entry D) D.γ (logScale N * D.par.Rflat N) u := by
    intro u hu
    exact mks_pointwise (L := L) (L2 := L2) (V := V) (u := u) (R := logScale N * D.par.Rflat N) (A := A)
      D.ζ D.par.ε D.par (H.entry D) D.γ fx 𝒞 τ hL0 hL20 hL hL2 hHp hVpos hu.1 (hu.2.trans htH) hlatV
      (fun c hc' hu' => (hc c hc').2.2.2 u hu.1 hu')
      (fun w w' => sl_lip D.par A (H.entry D) D.γ c_a CR m_a hAdm hN2 hL3 u (hu.2.trans htH) w w')
      (fun w => lt_of_lt_of_le hWrp (sl_ge D.par A (H.entry D) D.γ u w hWrp hHp hR1p)) hRR
  -- the time integral of the summed bumps
  have hint : ∀ c ∈ 𝒞, IntervalIntegrable (fun u => if u < τ c then ∑ i ∈ A, ec_G D.par.H (2 * V) c
      (Sparse.mark D.par.H 0 u (D.γ u i)) u (mks_acc D.ζ D.par.ε A fx D.γ i u) else 0) volume 0 t :=
    fun c hc' => (mks_ite ht0 (hτ c hc').1 (hτ c hc').2 (mks_gc_cont hζc hε hsys)).1
  have hsplit : ∑ c ∈ 𝒞, ∑ i ∈ A, ec_theta ((2 * V)⁻¹ • (Sparse.mark D.par.H 0 (τ c) (D.γ (τ c) i) - c)) =
      ∑ c ∈ 𝒞, ∑ i ∈ A, ec_theta ((2 * V)⁻¹ • (Sparse.mark D.par.H 0 0 (D.γ 0 i) - c)) +
        ∑ c ∈ 𝒞, ∫ u in (0 : ℝ)..t, (if u < τ c then ∑ i ∈ A, ec_G D.par.H (2 * V) c
          (Sparse.mark D.par.H 0 u (D.γ u i)) u (mks_acc D.ζ D.par.ε A fx D.γ i u) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun c hc' => ?_)
    exact mks_ite_fund hζc hε hsys (hτ c hc')
  have hIsum : ∑ c ∈ 𝒞, ∫ u in (0 : ℝ)..t, (if u < τ c then ∑ i ∈ A, ec_G D.par.H (2 * V) c
          (Sparse.mark D.par.H 0 u (D.γ u i)) u (mks_acc D.ζ D.par.ε A fx D.γ i u) else 0) =
      ∫ u in (0 : ℝ)..t, ∑ c ∈ 𝒞, (if u < τ c then ∑ i ∈ A, ec_G D.par.H (2 * V) c
          (Sparse.mark D.par.H 0 u (D.γ u i)) u (mks_acc D.ζ D.par.ε A fx D.γ i u) else 0) :=
    (intervalIntegral.integral_finsetSum hint).symm
  have hGint : IntervalIntegrable (fun u => ∑ c ∈ 𝒞, (if u < τ c then ∑ i ∈ A, ec_G D.par.H (2 * V) c
          (Sparse.mark D.par.H 0 u (D.γ u i)) u (mks_acc D.ζ D.par.ε A fx D.γ i u) else 0)) volume 0 t :=
    by
      have h := IntervalIntegrable.sum 𝒞 hint
      convert h using 1
      funext u
      simp only [Finset.sum_apply]
  have hXi : IntervalIntegrable (fun u => L / V * (∑ i ∈ A, ‖fx u i‖) * 43 ^ 6) volume 0 t :=
    (hFi.const_mul (L / V)).mul_const (43 ^ 6)
  have hYi : IntervalIntegrable (fun u => 507 * 43 ^ 6 * (L2 + 2 * L) *
      mks_Sint D.ζ D.par A (H.entry D) D.γ (logScale N * D.par.Rflat N) u) volume 0 t :=
    hSi.const_mul _
  have hmono := intervalIntegral.integral_mono_on ht0 hGint (hXi.add hYi) (fun u hu => hpt u hu)
  have hX_eq : ∫ u in (0 : ℝ)..t, L / V * (∑ i ∈ A, ‖fx u i‖) * 43 ^ 6 =
      L / V * (∫ u in (0 : ℝ)..t, ∑ i ∈ A, ‖fx u i‖) * 43 ^ 6 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  have hY_eq : ∫ u in (0 : ℝ)..t, 507 * 43 ^ 6 * (L2 + 2 * L) *
      mks_Sint D.ζ D.par A (H.entry D) D.γ (logScale N * D.par.Rflat N) u =
      507 * 43 ^ 6 * (L2 + 2 * L) * Sparse.sparseSum D.ζ D.par A (H.entry D) D.γ t
        (logScale N * D.par.Rflat N) := by
    rw [intervalIntegral.integral_const_mul]
    rfl
  have hRHS : ∫ u in (0 : ℝ)..t, (L / V * (∑ i ∈ A, ‖fx u i‖) * 43 ^ 6 +
      507 * 43 ^ 6 * (L2 + 2 * L) * mks_Sint D.ζ D.par A (H.entry D) D.γ (logScale N * D.par.Rflat N) u) =
      (∫ u in (0 : ℝ)..t, L / V * (∑ i ∈ A, ‖fx u i‖) * 43 ^ 6) +
        ∫ u in (0 : ℝ)..t, 507 * 43 ^ 6 * (L2 + 2 * L) *
          mks_Sint D.ζ D.par A (H.entry D) D.γ (logScale N * D.par.Rflat N) u :=
    intervalIntegral.integral_add hXi hYi
  -- the exterior integral: `(L/V) H ≤ L`
  have hLVH : L / V * sc eH N ≤ L := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hVpos]
    exact mul_le_mul_of_nonneg_left hHV hL0
  have hLV : L / V * (∫ u in (0 : ℝ)..t, ∑ i ∈ A, ‖fx u i‖) ≤ 2 * Cr * D.k * L := by
    calc L / V * (∫ u in (0 : ℝ)..t, ∑ i ∈ A, ‖fx u i‖)
        ≤ L / V * (2 * Cr * (D.k * sc eH N)) := mul_le_mul_of_nonneg_left hEx (div_nonneg hL0 hVpos.le)
      _ = (2 * Cr * D.k) * (L / V * sc eH N) := by ring
      _ ≤ (2 * Cr * D.k) * L := mul_le_mul_of_nonneg_left hLVH
          (mul_nonneg (mul_nonneg (by norm_num) hCr.le) hk0)
      _ = 2 * Cr * D.k * L := by ring
  have hXb : L / V * (∫ u in (0 : ℝ)..t, ∑ i ∈ A, ‖fx u i‖) * 43 ^ 6 ≤ 2 * Cr * D.k * L * 43 ^ 6 :=
    mul_le_mul_of_nonneg_right hLV (by norm_num)
  have hθ0 : ∑ c ∈ 𝒞, ∑ i ∈ A, ec_theta ((2 * V)⁻¹ • (Sparse.mark D.par.H 0 0 (D.γ 0 i) - c)) ≤ 43 ^ 6 * D.k :=
    (mks_sum_theta_le hVpos 𝒞 hlatV A (fun i => Sparse.mark D.par.H 0 0 (D.γ 0 i))).trans
      (mul_le_mul_of_nonneg_left hcard (by norm_num))
  have hθτ : (𝒞.card : ℝ) * D.par.crowd N V ≤
      ∑ c ∈ 𝒞, ∑ i ∈ A, ec_theta ((2 * V)⁻¹ • (Sparse.mark D.par.H 0 (τ c) (D.γ (τ c) i) - c)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum (fun c hc' => ?_)
    exact ((hc c hc').2.2.1).trans (mks_near_le hVpos A (D.γ (τ c)) c)
  rw [hIsum] at hsplit
  have hfin1 : (𝒞.card : ℝ) * D.par.crowd N V ≤ 43 ^ 6 * D.k + 2 * Cr * D.k * L * 43 ^ 6 +
      507 * 43 ^ 6 * (L2 + 2 * L) * S := by
    have hA1 := add_le_add hθ0 hmono
    have hA3 := hθτ.trans (hsplit.le.trans hA1)
    rw [hRHS, hX_eq, hY_eq] at hA3
    linarith [hA3, hθ0, hXb]
  have hfin2 : (43 ^ 6 * (1 + 2 * L * Cr) + 507 * 43 ^ 6 * (L2 + 2 * L) + 1) * (D.k + S) =
      (43 ^ 6 * D.k + 2 * Cr * D.k * L * 43 ^ 6 + 507 * 43 ^ 6 * (L2 + 2 * L) * S) +
        (43 ^ 6 * (1 + 2 * L * Cr) * S + 507 * 43 ^ 6 * (L2 + 2 * L) * D.k + D.k + S) := by ring
  have hfin3 : 0 ≤ 43 ^ 6 * (1 + 2 * L * Cr) * S + 507 * 43 ^ 6 * (L2 + 2 * L) * D.k + D.k + S :=
    add_nonneg (add_nonneg (add_nonneg (mul_nonneg hK1 hS0) (mul_nonneg hK2 hk0)) hk0) hS0
  rw [hfin2]
  linarith

end Proofs

end ChaosF
