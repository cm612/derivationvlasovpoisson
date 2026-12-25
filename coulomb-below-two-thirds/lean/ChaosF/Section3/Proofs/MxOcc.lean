module

public import ChaosF.Section3.Proofs.MxDefs
public import ChaosF.Section3.Proofs.MxPath
public import ChaosF.Section3.Proofs.MxOccA
public import ChaosF.Section3.Proofs.MkFirst
public import ChaosF.Section3.Proofs.MkGivenFinal
public import ChaosF.Section3.Proofs.ParamsAdmissible
public import ChaosF.Section3.Proofs.RegBasic
public import ChaosF.Section3.Proofs.MxNum

/-! # Part F, Section 3: occupation next to an unmarked source (FILE MxOcc, prefix `mxo_`, statement `mxd_OccStmt`)

For a current label `e` and a source `j` not yet marked at the time `u` (`u < tau j`):
* `mxo_tau_le`, `mxo_not_marked`: the first marking time `tau j ≤ t`, and `j` is unmarked before it;
* `mxo_geom`: the mark of `e` at time `u` is within `13 U` of the mark of `j` at time `0`;
* `mxo_level`: hence the level at the mark of `e` is at most `2U` (`mk_level`, `sl_lip`);
* `mxd_occ`: the statement, from `mxo_level` and the count `mxo_count`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

lemma mxo_tau_bdd {N : ℕ} (x : mx_Par N) (ht : 0 ≤ x.t) (j : Fin N) :
    BddBelow ({x.t} ∪ {u | 0 ≤ u ∧ u ≤ x.t ∧ x.H.Marked x.D x.n u j}) := by
  refine ⟨0, ?_⟩
  rintro s (hs | hs)
  · rw [Set.mem_singleton_iff.1 hs]
    exact ht
  · exact hs.1

lemma mxo_tau_le {N : ℕ} (x : mx_Par N) (ht : 0 ≤ x.t) (j : Fin N) : x.tau j ≤ x.t := by
  unfold mx_Par.tau
  exact csInf_le (mxo_tau_bdd x ht j) (Or.inl (Set.mem_singleton _))

/-- Before the first marking time of `j` the label `j` is unmarked. -/
lemma mxo_not_marked {N : ℕ} (x : mx_Par N) (ht : 0 ≤ x.t) (j : Fin N) (u : ℝ) (hu : u < x.tau j) :
    ¬ x.H.Marked x.D x.n u j := by
  intro hM
  have hM2 := hM
  unfold Entries.Marked at hM2
  obtain ⟨n', -, u', hu'le, hcur, -⟩ := hM2
  have h0' : 0 ≤ u' := by
    unfold Entries.Current at hcur
    exact hcur.2.1
  have h0 : 0 ≤ u := h0'.trans hu'le
  have hut : u ≤ x.t := hu.le.trans (mxo_tau_le x ht j)
  have hle : x.tau j ≤ u := by
    unfold mx_Par.tau
    exact csInf_le (mxo_tau_bdd x ht j) (Or.inr ⟨h0, hut, hM⟩)
  exact absurd hu (not_lt.2 hle)

/-- **The geometry of the mark**: for a current label `e` and an unmarked-at-`u` source `j`, the marks at `(u, γ u e)` and
`(0, γ 0 j)` are within `13 U` (`U ≥ W_r`, `‖x_e - X_j(u)‖ ≤ H U`, `‖v_e - V_j(u)‖ ≤ U`). -/
lemma mxo_geom {ζ : ℝ → ℝ} {T pad Cf cf K CR CE C₀ : ℝ} {m₀ m₁ : ℕ} {f : ℝ → Phase → ℝ} {N : ℕ}
    (x : mx_Par N) (hx : mx_Hyp ζ T pad Cf cf m₀ m₁ K CR CE C₀ f x) (hN : (2 : ℝ) ≤ N)
    (hpad : x.D.tf < pad) (hCE : 0 ≤ CE) (hGd : guard N x.κ ≤ sc eWr N) (hE : CE * sc eH N ≤ sc eWr N)
    {j : Fin N} (hj : j ∈ x.J) {u : ℝ} (hu : u ∈ Icc 0 x.t) (e : Fin N) {U : ℝ} (hUW : sc eWr N ≤ U)
    (hvr : ‖x.vr u e j‖ ≤ U) (hxr : ‖x.xr u e j‖ ≤ sc eH N * U) :
    ‖Sparse.mark x.D.par.H 0 u (x.D.γ u e) - Sparse.mark x.D.par.H 0 0 (x.D.γ 0 j)‖ ≤ 13 * U := by
  have hD : x.D.Physical T pad f := hx.ready.physical
  have hH0 : 0 < sc eH N := sp_sc_pos hN eH
  have hWr0 : 0 < sc eWr N := sp_sc_pos hN eWr
  have hu0 : 0 ≤ u := hu.1
  have hut : u ≤ x.t := hu.2
  have htf : x.t ≤ x.D.tf := hx.pref.1.2.2.1
  have hu2 : u ≤ 2 * sc eH N := hut.trans (htf.trans hD.range.2)
  have hbar0 : x.D.bar 0 j = x.D.γ 0 j := rg_bar_zero x.D hD hpad j
  -- the reference velocity: `V̄(s) - V̄(0)` is bounded by `CE s`
  have hVd : ∀ s ∈ Icc 0 x.t, ‖(x.D.bar s j).2 - (x.D.bar 0 j).2‖ ≤ CE * s := by
    intro s hs
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun r => (x.D.bar r j).2)
      (f' := fun r => E f (x.D.t₀ + r) (x.D.bar r j).1) (a := 0) (b := s) (C := CE)
      (fun r hr => (mx_bar_snd_hasDeriv x.D hD hpad j ⟨hr.1, hr.2.trans (hs.2.trans htf)⟩).hasDerivWithinAt)
      (fun r hr => hx.acc_ref j r ⟨hr.1, hr.2.le.trans hs.2⟩) s ⟨hs.1, le_rfl⟩
    simpa using h
  -- the reference position: `X̄(s) - s V̄(0)` has derivative `V̄(s) - V̄(0)`
  have hXd : ∀ s ∈ Icc 0 x.t, HasDerivAt (fun r => (x.D.bar r j).1 - r • (x.D.bar 0 j).2)
      ((x.D.bar s j).2 - (x.D.bar 0 j).2) s := by
    intro s hs
    have h1 := (mx_bar_hasDeriv x.D hD hpad j ⟨hs.1, hs.2.trans htf⟩).sub
      ((hasDerivAt_id' s).smul_const (x.D.bar 0 j).2)
    convert h1 using 1
    simp
  have hXb : ‖(x.D.bar u j).1 - u • (x.D.bar 0 j).2 - (x.D.bar 0 j).1‖ ≤ CE * u * u := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun r => (x.D.bar r j).1 - r • (x.D.bar 0 j).2)
      (f' := fun r => (x.D.bar r j).2 - (x.D.bar 0 j).2) (a := 0) (b := u) (C := CE * u)
      (fun r hr => (hXd r ⟨hr.1, hr.2.trans hut⟩).hasDerivWithinAt)
      (fun r hr => (hVd r ⟨hr.1, hr.2.le.trans hut⟩).trans (mul_le_mul_of_nonneg_left hr.2.le hCE)) u ⟨hu0, le_rfl⟩
    simpa using h
  have hQ : ‖(x.D.bar u j).1 - (x.D.bar 0 j).1 - u • (x.D.bar u j).2‖ ≤ 2 * CE * u * u := by
    have hid : (x.D.bar u j).1 - (x.D.bar 0 j).1 - u • (x.D.bar u j).2 =
        ((x.D.bar u j).1 - u • (x.D.bar 0 j).2 - (x.D.bar 0 j).1) -
          u • ((x.D.bar u j).2 - (x.D.bar 0 j).2) := by
      module
    rw [hid]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hu0]
    have h2 := hVd u ⟨hu0, hut⟩
    nlinarith [mul_le_mul_of_nonneg_left h2 hu0, hXb]
  -- the source deviation at the stopped time
  have hdv : ‖(x.D.γ (min u (x.σ j)) j).1 - (x.D.bar (min u (x.σ j)) j).1‖ ≤ 2 * sc eH N * guard N x.κ :=
    hx.posg j hj (min u (x.σ j)) ⟨le_min hu0 (hx.sig j).1, (min_le_left _ _).trans hut⟩ (min_le_right _ _)
  have hX_eq : x.X j u = (x.D.bar u j).1 + ((x.D.γ (min u (x.σ j)) j).1 - (x.D.bar (min u (x.σ j)) j).1) := by
    simp only [mx_Par.X, mx_X, max_eq_left hu0]
  have hV_eq : x.V j u = (x.D.bar u j).2 := by
    simp only [mx_Par.V, max_eq_left hu0]
  have hxr' : x.xr u e j = (x.D.γ u e).1 - ((x.D.bar u j).1 + ((x.D.γ (min u (x.σ j)) j).1 - (x.D.bar (min u (x.σ j)) j).1)) := by
    unfold mx_Par.xr
    rw [hX_eq]
  have hvr' : x.vr u e j = (x.D.γ u e).2 - (x.D.bar u j).2 := by
    unfold mx_Par.vr
    rw [hV_eq]
  -- the first component
  have hW1 : (x.D.γ u e).1 - (u - 0) • (x.D.γ u e).2 - ((x.D.γ 0 j).1 - ((0 : ℝ) - 0) • (x.D.γ 0 j).2) =
      x.xr u e j + ((x.D.γ (min u (x.σ j)) j).1 - (x.D.bar (min u (x.σ j)) j).1) - u • x.vr u e j +
        ((x.D.bar u j).1 - (x.D.bar 0 j).1 - u • (x.D.bar u j).2) := by
    rw [hxr', hvr', ← hbar0]
    module
  have hfst : (Sparse.mark x.D.par.H 0 u (x.D.γ u e) - Sparse.mark x.D.par.H 0 0 (x.D.γ 0 j)).1 =
      x.D.par.H⁻¹ • ((x.D.γ u e).1 - (u - 0) • (x.D.γ u e).2 - ((x.D.γ 0 j).1 - ((0 : ℝ) - 0) • (x.D.γ 0 j).2)) := by
    rw [Prod.fst_sub]
    simp only [Sparse.mark]
    rw [← smul_sub]
  have hsnd : (Sparse.mark x.D.par.H 0 u (x.D.γ u e) - Sparse.mark x.D.par.H 0 0 (x.D.γ 0 j)).2 =
      x.vr u e j + ((x.D.bar u j).2 - (x.D.bar 0 j).2) := by
    simp only [Sparse.mark, Prod.snd_sub]
    rw [hvr', ← hbar0]
    abel
  have hH' : x.D.par.H = sc eH N := rfl
  have hHn : ‖x.D.par.H⁻¹‖ = (sc eH N)⁻¹ := by
    rw [hH', norm_inv, Real.norm_of_nonneg hH0.le]
  rw [norm_prod_le_iff]
  constructor
  · rw [hfst, norm_smul, hHn, hW1, inv_mul_le_iff₀ hH0]
    have h2 : ‖(x.D.γ (min u (x.σ j)) j).1 - (x.D.bar (min u (x.σ j)) j).1‖ ≤ 2 * sc eH N * U := by
      refine hdv.trans ?_
      have := mul_le_mul_of_nonneg_left (hGd.trans hUW) (by linarith : (0 : ℝ) ≤ 2 * sc eH N)
      linarith
    have h3 : ‖u • x.vr u e j‖ ≤ 2 * sc eH N * U := by
      rw [norm_smul, Real.norm_of_nonneg hu0]
      exact mul_le_mul hu2 hvr (norm_nonneg _) (by linarith)
    have hCH : CE * sc eH N ≤ U := hE.trans hUW
    have h4 : 2 * CE * u * u ≤ 8 * sc eH N * U := by
      have h5 : CE * u * u ≤ CE * (2 * sc eH N) * (2 * sc eH N) := by
        gcongr
      have h6 : CE * (2 * sc eH N) * (2 * sc eH N) = 4 * sc eH N * (CE * sc eH N) := by ring
      have h7 : 4 * sc eH N * (CE * sc eH N) ≤ 4 * sc eH N * U :=
        mul_le_mul_of_nonneg_left hCH (by linarith)
      linarith
    have t1 := norm_sub_le (x.xr u e j + ((x.D.γ (min u (x.σ j)) j).1 - (x.D.bar (min u (x.σ j)) j).1))
      (u • x.vr u e j)
    have t2 := norm_add_le (x.xr u e j) ((x.D.γ (min u (x.σ j)) j).1 - (x.D.bar (min u (x.σ j)) j).1)
    have t3 := norm_add_le (x.xr u e j + ((x.D.γ (min u (x.σ j)) j).1 - (x.D.bar (min u (x.σ j)) j).1) - u • x.vr u e j)
      ((x.D.bar u j).1 - (x.D.bar 0 j).1 - u • (x.D.bar u j).2)
    linarith
  · rw [hsnd]
    have hCu : CE * u ≤ 2 * U := by
      have := mul_le_mul_of_nonneg_left hu2 hCE
      linarith [hE.trans hUW]
    have t := norm_add_le (x.vr u e j) ((x.D.bar u j).2 - (x.D.bar 0 j).2)
    have h8 := hVd u ⟨hu0, hut⟩
    linarith

lemma mxo_sup_nonneg (P : Sparse.Params) (N : ℕ) (hW : 0 < P.W) : 0 ≤ P.sup N := by
  unfold Sparse.Params.sup
  exact div_nonneg (mul_nonneg (by positivity) hW.le) (Real.sqrt_nonneg _)

/-- The size `24 W ≤ R₀ ≤ R_max` from the admissibility `N^{2ν} W ≤ N^{-c} R₀` and `N^c ≥ 24`. -/
lemma mxo_R0 {P : Sparse.Params} {N : ℕ} {c C₁ : ℝ} {m : ℕ} (hA : P.Admissible N c C₁ m)
    (hN : (1 : ℝ) ≤ N) (h24 : 24 ≤ (N : ℝ) ^ c) (hν : 0 ≤ P.ν) : 24 * P.W ≤ P.R0 N ∧ P.R0 N ≤ P.Rmax N := by
  have hNpos : (0 : ℝ) < N := by linarith
  have hW : 0 < P.W := hA.pos.2.2.2.2.2
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (2 * P.ν) := Real.one_le_rpow hN (by linarith)
  have hcc : (N : ℝ) ^ c * (N : ℝ) ^ (-c) = 1 := by
    rw [← Real.rpow_add hNpos]
    simp
  have hWR := hA.W_R0
  have key : (N : ℝ) ^ c * ((N : ℝ) ^ (2 * P.ν) * P.W) ≤ P.R0 N :=
    calc (N : ℝ) ^ c * ((N : ℝ) ^ (2 * P.ν) * P.W) ≤ (N : ℝ) ^ c * ((N : ℝ) ^ (-c) * P.R0 N) :=
          mul_le_mul_of_nonneg_left hWR (by positivity)
      _ = ((N : ℝ) ^ c * (N : ℝ) ^ (-c)) * P.R0 N := by ring
      _ = P.R0 N := by rw [hcc, one_mul]
  have hW1 : P.W ≤ (N : ℝ) ^ (2 * P.ν) * P.W := le_mul_of_one_le_left hW.le h1
  have hW24 : 24 * P.W ≤ (N : ℝ) ^ c * ((N : ℝ) ^ (2 * P.ν) * P.W) :=
    calc 24 * P.W ≤ (N : ℝ) ^ c * P.W := mul_le_mul_of_nonneg_right h24 hW.le
      _ ≤ (N : ℝ) ^ c * ((N : ℝ) ^ (2 * P.ν) * P.W) := mul_le_mul_of_nonneg_left hW1 (by positivity)
  have hR0 : 24 * P.W ≤ P.R0 N := hW24.trans key
  refine ⟨hR0, ?_⟩
  unfold Sparse.Params.Rmax
  exact le_mul_of_one_le_left (by linarith) (Real.one_le_rpow hN hν)

/-- **The level next to an unmarked source**: `K_u(z_e) ≤ 2U` (`mk_level` at the mark of `j`, then `sl_lip`). -/
lemma mxo_level {ζ : ℝ → ℝ} {T pad Cf cf K CR CE C₀ : ℝ} {m₀ m₁ : ℕ} {f : ℝ → Phase → ℝ} {N : ℕ}
    (x : mx_Par N) (hx : mx_Hyp ζ T pad Cf cf m₀ m₁ K CR CE C₀ f x) (hN : 2 ≤ N) (hL : 3 ≤ logScale N ^ 2)
    {c₁ C₁ : ℝ} {m : ℕ} (hA : x.D.par.Admissible N c₁ C₁ m)
    (hpad : x.D.tf < pad) (hCE : 0 ≤ CE) (hGd : guard N x.κ ≤ sc eWr N) (hE : CE * sc eH N ≤ sc eWr N)
    {j : Fin N} (hj : j ∈ x.J) {u : ℝ} (hu : u ∈ Ico 0 x.t) (hτ : u < x.tau j) (e : Fin N) {U : ℝ}
    (hUW : sc eWr N ≤ U) (hvr : ‖x.vr u e j‖ ≤ U) (hxr : ‖x.xr u e j‖ ≤ sc eH N * U) :
    Sparse.level x.D.par x.A (x.H.entry x.D) x.D.γ u (Sparse.mark x.D.par.H 0 u (x.D.γ u e)) ≤ 2 * U := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hWp : 0 < sc eWr N := sp_sc_pos hN2 eWr
  have hD : x.D.Physical T pad f := hx.ready.physical
  have htj : x.tau j ≤ x.t := mxo_tau_le x hx.tpos.le j
  have hmk := mk_level x.D x.H hx.hist hD hN hx.pref.1 j htj
    (fun u' hu' => mxo_not_marked x hx.tpos.le j u' hu') u hτ
  have htf : x.t ≤ x.D.tf := hx.pref.1.2.2.1
  have hut2 : u ≤ 2 * x.D.par.H := hu.2.le.trans (htf.trans hD.range.2)
  have hlip := sl_lip x.D.par x.A (x.H.entry x.D) x.D.γ c₁ C₁ m hA hN hL u hut2
    (Sparse.mark x.D.par.H 0 u (x.D.γ u e)) (Sparse.mark x.D.par.H 0 0 (x.D.γ 0 j))
  have h1 := (abs_sub_le_iff.1 hlip).1
  have hgeo := mxo_geom x hx hN2 hpad hCE hGd hE hj ⟨hu.1, hu.2.le⟩ e hUW hvr hxr
  have hWr : x.D.par.Wr = sc eWr N := rfl
  have hmk' : Sparse.level x.D.par x.A (x.H.entry x.D) x.D.γ u (Sparse.mark x.D.par.H 0 0 (x.D.γ 0 j)) ≤ sc eWr N := hmk
  linarith

/-- **The occupation statement** `mxd_OccStmt` (`ad:active`). -/
theorem mxd_occ {ζ : ℝ → ℝ} {T pad Cf cf K CR : ℝ} (m₀ m₁ : ℕ) (hF : FixedStmt) (hζ : Cutoff ζ)
    (hK : RegK T pad Cf cf K) (hCR : 1 ≤ CR) : mxd_OccStmt ζ T pad Cf cf m₀ m₁ K CR := by
  obtain ⟨Cg, hCg, mg, Ng, hG⟩ := mk_given ζ hζ T pad Cf cf m₀ m₁ K CR hK hCR hF
  obtain ⟨c_a, hc_a, m_a, Na, hAd⟩ := params_admissible_proof CR hCR
  obtain ⟨Np, hNp⟩ := mk_pad' pad
  obtain ⟨N48, h48⟩ := mx_absorb 48 0 (6 * eta) (by unfold eta; norm_num)
  obtain ⟨N24, h24⟩ := mx_absorb 24 0 c_a hc_a
  obtain ⟨NG1, hG1⟩ := mx_absorb 4 (eD aStar) eWr mx_exps2.2.1
  obtain ⟨NG2, hG2⟩ := mx_absorb 4 (eD EStar) eWr mx_exps2.1
  obtain ⟨NG3, hG3⟩ := mx_absorb 1 eds eWr mx_exps2.2.2.1
  unfold mxd_OccStmt mxd_Forall
  intro CE C₀ hCE hC₀ M hM
  obtain ⟨NE, hEE⟩ := mx_absorb CE eH eWr (by unfold eH eWr eta; norm_num)
  refine ⟨6 * (1 + Cg) + 2, 1, by linarith, one_pos, 0,
    max (max (max Ng Na) (max Np (max N48 N24))) (max (max NE NG1) (max NG2 (max NG3 4))),
    fun f N hN hN2 x hx => ?_⟩
  dsimp only
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hNg, hNa⟩, hNp', hN48, hN24⟩, ⟨⟨hNE, hNG1⟩, hNG2, hNG3, hN4⟩⟩ := hN
  have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNR : (1 : ℝ) ≤ N := by linarith
  have hL3 : 3 ≤ logScale N ^ 2 := by
    have := mxo_L2 hN4
    nlinarith
  have hβ := hx.ready.physical.beta
  have hk1 := hx.ready.k_low
  have hk2 := hx.ready.k_up
  have hA : x.D.par.Admissible N c_a CR m_a := (hAd N hNa hN2 x.D.β hβ x.D.k hk1 hk2).1
  have hD : x.D.Physical T pad f := hx.ready.physical
  have hpad : x.D.tf < pad := lt_of_le_of_lt hD.range.2 (hNp N hNp' hN2 hx.ready.data.pad_pos)
  have hgiv := hG f N hNg hN2 x.D hx.zeta hx.ready x.H hx.hist x.n x.t hx.pref
  have h48' : (48 : ℝ) ≤ sc (6 * eta) N := by
    have := h48 N hN48
    simp only [sc, Real.rpow_zero, mul_one] at this
    exact this
  have h24' : (24 : ℝ) ≤ (N : ℝ) ^ c_a := by
    have := h24 N hN24
    simp only [sc, Real.rpow_zero, mul_one] at this
    exact this
  have hGd : guard N x.κ ≤ sc eWr N := by
    have key : ∀ κ : Cls, guard N κ ≤ sc eWr N := by
      intro κ
      cases κ with
      | primary => exact hG2 N hNG2
      | medium => exact hG1 N hNG1
      | secondary =>
        have h := hG3 N hNG3
        rw [one_mul] at h
        exact h
    exact key x.κ
  have hEE' : CE * sc eH N ≤ sc eWr N := hEE N hNE
  intro u hu e he j hj hτ U hUW hU8 hvr hxr
  have hWp : 0 < sc eWr N := sp_sc_pos hN2' eWr
  have hWs : 0 < sc eW N := sp_sc_pos hN2' eW
  have hU0 : 0 ≤ U := hWp.le.trans hUW
  have hUpos : 0 < U := lt_of_lt_of_le hWp hUW
  have hR1 : x.D.par.R1 N = sc (6 * eta) N * sc eW N := rfl
  have hR1pos : 0 < x.D.par.R1 N := by
    rw [hR1]
    exact mul_pos (sp_sc_pos hN2' (6 * eta)) hWs
  have hsup : 0 ≤ x.D.par.sup N := mxo_sup_nonneg x.D.par N hWs
  have hR0 := mxo_R0 hA hNR h24' (by show (0 : ℝ) ≤ 6 * eta; unfold eta; norm_num)
  have hWs' : 0 < x.D.par.W := hWs
  have hR0a : 24 * sc eW N ≤ x.D.par.R0 N := hR0.1
  have hR0nn : 0 ≤ x.D.par.R0 N := by linarith
  have h48W : 48 * sc eW N ≤ x.D.par.R1 N := by
    rw [hR1]
    exact mul_le_mul_of_nonneg_right h48' hWs.le
  have hUR : U ≤ x.D.par.R1 N := by linarith
  have h6 : 6 * U ≤ x.D.par.R1 N := by linarith
  have h3 : 3 * U ≤ x.D.par.Rmax N := by linarith [hR0.2]
  have hu2 : u ≤ 2 * x.D.par.H := hu.2.le.trans ((hx.pref.1.2.2.1).trans hD.range.2)
  have hzl := mxo_level x hx hN2 hL3 hA hpad hCE.le hGd hEE' hj hu hτ e hUW hvr hxr
  have hcount := mxo_count x.D.par N x.A (x.H.entry x.D) x.D.γ u hu.1 hu2 (sp_sc_pos hN2' eH)
    hWp hR1pos hWs hsup hR0nn e hUpos hUW hUR h6 h3 hCg.le hzl
    (fun V c hV hVR hc => hgiv.regular1 u ⟨hu.1, hu.2.le⟩ V c hV hVR hc)
  refine ⟨?_, ?_⟩
  · nlinarith [mul_nonneg hCg.le hU0]
  · rw [pow_zero, mul_one]
    nlinarith [mxo_crowd_nonneg x.D.par N hWs hU0 hsup hR0nn, hcount]

end ChaosF.Proofs
