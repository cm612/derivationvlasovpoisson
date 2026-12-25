module

public import ChaosF.Section3.Proofs.RfTent2

/-! # Part F, Section 3: the heights of the tents (FILE RfTent, prefix `rf_t1_`, theorem `rf_tent_piece`)

The height `H i t` is the supremum of the `h ∈ [0, J]` with `λ τ0⁻² · tent_h(L_i)(t) ≤ η`.  It is attained (closedness), at least `1`
(the tent of height `1` is at most `λ k ≤ η`), continuous-in-`h` (Lipschitz), and saturated below `J`.  The oscillation bound on the
central half of the tent comes from `rf_VelProp` and the tent bound (`RfTent2.lean`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 S3.Entries MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The tent function of the row `L_i` at height `h`. -/
noncomputable def rf_t1G (P : rf_Par) (A : Finset (Fin N)) (γ : ℝ → Config N) (i : Fin N) (t h : ℝ) : ℝ :=
  P.lam / P.τ0 ^ 2 * rf_tent P.τ0 h t (rf_L P.ε A γ i)

/-- The height: the supremum of the admissible heights in `[0,J]`. -/
noncomputable def rf_t1H (P : rf_Par) (A : Finset (Fin N)) (γ : ℝ → Config N) (i : Fin N) (t : ℝ) : ℝ :=
  sSup (Icc (0:ℝ) P.J ∩ (rf_t1G P A γ i t ⁻¹' Iic P.eta))

/-- The oscillation bound, for a given height `H ∈ [1,J]` with admissible tent. -/
lemma rf_t1_osc_point {ζ : ℝ → ℝ} {T C1 Ea ev k : ℝ} {P : rf_Par} {A : Finset (Fin N)} {γ : ℝ → Config N}
    (hpar : rf_ParOK P) (hsys : Sparse.IsSystem ζ P.ε Finset.univ 0 T γ (fun _ _ => 0))
    (hcard : (A.card : ℝ) ≤ k) (hvel : rf_VelProp ζ P A γ T C1 Ea ev)
    (hC1 : 0 ≤ C1) (hC1s : 1000 * (C1 * P.eta) ≤ 1) (hEa : 0 ≤ Ea) (hev : 0 ≤ ev)
    (hx : (Ea * P.J * P.τ0 + ev) * P.J ≤ P.W / 200) (i : Fin N) (hi : i ∈ A) (t : ℝ)
    (ht : t ∈ rf_central P T) (H : ℝ) (hH1 : 1 ≤ H) (hHJ : H ≤ P.J)
    (htent : P.lam / P.τ0 ^ 2 * rf_tent P.τ0 H t (rf_L P.ε A γ i) ≤ P.eta) :
    ∫ u in (t - H * P.τ0 / 2)..(t + H * P.τ0 / 2), ‖rf_acc ζ P.ε γ i u‖ ≤ P.W / (100 * H) := by
  have hε := hpar.ε_pos
  have hW := hpar.W_pos
  have hlam := hpar.lam_pos
  have hJ1 := hpar.one_le_J
  have hτ : 0 < P.τ0 := div_pos hε hW
  have hJ0 : 0 ≤ P.J := by linarith
  have ht' : 3 * P.J * P.τ0 ≤ t ∧ t ≤ T - 3 * P.J * P.τ0 := ht
  obtain ⟨ht1, ht2⟩ := ht'
  have hJτ : 0 ≤ P.J * P.τ0 := mul_nonneg hJ0 hτ.le
  have hHτ : H * P.τ0 ≤ P.J * P.τ0 := mul_le_mul_of_nonneg_right hHJ hτ.le
  have hH0 : 0 < H := by linarith
  have hHτ0 : 0 ≤ H * P.τ0 := mul_nonneg hH0.le hτ.le
  have hw0 : 0 ≤ t - P.J * P.τ0 := by linarith
  have hw1 : t + P.J * P.τ0 ≤ T := by linarith
  have hcont : ContinuousOn (rf_L P.ε A γ i) (Icc (t - P.J * P.τ0) (t + P.J * P.τ0)) :=
    (rf_t1_L_contOn hε hsys A i).mono (Icc_subset_Icc hw0 hw1)
  have hcH : ContinuousOn (rf_L P.ε A γ i) (Icc (t - H * P.τ0) (t + H * P.τ0)) :=
    hcont.mono (Icc_subset_Icc (by linarith) (by linarith))
  have hcH2 : ContinuousOn (rf_L P.ε A γ i) (Icc (t - H * P.τ0 / 2) (t + H * P.τ0 / 2)) :=
    hcont.mono (Icc_subset_Icc (by linarith) (by linarith))
  have hLint := rf_t1_osc (rf_L P.ε A γ i) hτ hlam hH0 (fun u => (rf_t1_L_bound hε A γ i u).1) hcH htent
  have hLI : IntervalIntegrable (rf_L P.ε A γ i) volume (t - H * P.τ0 / 2) (t + H * P.τ0 / 2) :=
    hcH2.intervalIntegrable_of_Icc (by linarith)
  have hc0 : 0 ≤ C1 * (P.lam * P.W / P.τ0) :=
    mul_nonneg hC1 (div_nonneg (mul_nonneg hlam.le hW.le) hτ.le)
  have hv := hvel i hi (t - H * P.τ0 / 2) ⟨by linarith, by linarith⟩ (t + H * P.τ0 / 2)
    ⟨by linarith, by linarith⟩
  have hsplit : (∫ u in (t - H * P.τ0 / 2)..(t + H * P.τ0 / 2),
      (C1 * (P.lam * P.W / P.τ0) * rf_L P.ε A γ i u + Ea)) =
      C1 * (P.lam * P.W / P.τ0) * (∫ u in (t - H * P.τ0 / 2)..(t + H * P.τ0 / 2), rf_L P.ε A γ i u) +
        Ea * (H * P.τ0) := by
    rw [intervalIntegral.integral_add (hLI.const_mul (C1 * (P.lam * P.W / P.τ0)))
      intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  have hmul := mul_le_mul_of_nonneg_left hLint hc0
  calc (∫ u in (t - H * P.τ0 / 2)..(t + H * P.τ0 / 2), ‖rf_acc ζ P.ε γ i u‖)
      ≤ (∫ u in (t - H * P.τ0 / 2)..(t + H * P.τ0 / 2),
          (C1 * (P.lam * P.W / P.τ0) * rf_L P.ε A γ i u + Ea)) + ev := hv
    _ = C1 * (P.lam * P.W / P.τ0) * (∫ u in (t - H * P.τ0 / 2)..(t + H * P.τ0 / 2), rf_L P.ε A γ i u) +
          Ea * (H * P.τ0) + ev := by rw [hsplit]
    _ ≤ C1 * (P.lam * P.W / P.τ0) * (2 * P.eta * P.τ0 / (P.lam * H)) + (Ea * (H * P.τ0) + ev) := by
          linarith [hmul]
    _ ≤ P.W / (100 * H) := rf_t1_arith hC1 hEa hev hτ hlam hW hH1 hHJ hC1s hx

/-- The four properties of the height at a central point. -/
lemma rf_t1_point {ζ : ℝ → ℝ} {T C1 Ea ev k : ℝ} {P : rf_Par} {A : Finset (Fin N)} {γ : ℝ → Config N}
    (hpar : rf_ParOK P) (hsys : Sparse.IsSystem ζ P.ε Finset.univ 0 T γ (fun _ _ => 0))
    (hcard : (A.card : ℝ) ≤ k) (hvel : rf_VelProp ζ P A γ T C1 Ea ev) (hlamk : P.lam * k ≤ P.eta)
    (hC1 : 0 ≤ C1) (hC1s : 1000 * (C1 * P.eta) ≤ 1) (hEa : 0 ≤ Ea) (hev : 0 ≤ ev)
    (hx : (Ea * P.J * P.τ0 + ev) * P.J ≤ P.W / 200) (i : Fin N) (hi : i ∈ A) (t : ℝ)
    (ht : t ∈ rf_central P T) :
    (1 ≤ rf_t1H P A γ i t ∧ rf_t1H P A γ i t ≤ P.J) ∧
      P.lam / P.τ0 ^ 2 * rf_tent P.τ0 (rf_t1H P A γ i t) t (rf_L P.ε A γ i) ≤ P.eta ∧
      (rf_t1H P A γ i t < P.J →
        P.eta ≤ P.lam / P.τ0 ^ 2 * rf_tent P.τ0 (rf_t1H P A γ i t) t (rf_L P.ε A γ i)) ∧
      (∫ u in (t - rf_t1H P A γ i t * P.τ0 / 2)..(t + rf_t1H P A γ i t * P.τ0 / 2), ‖rf_acc ζ P.ε γ i u‖) ≤
        P.W / (100 * rf_t1H P A γ i t) := by
  have hε := hpar.ε_pos
  have hW := hpar.W_pos
  have hlam := hpar.lam_pos
  have hJ1 := hpar.one_le_J
  have hτ : 0 < P.τ0 := div_pos hε hW
  have hJ0 : 0 ≤ P.J := by linarith
  have ht' : 3 * P.J * P.τ0 ≤ t ∧ t ≤ T - 3 * P.J * P.τ0 := ht
  obtain ⟨ht1, ht2⟩ := ht'
  have hJτ : 0 ≤ P.J * P.τ0 := mul_nonneg hJ0 hτ.le
  have hτJ : P.τ0 ≤ P.J * P.τ0 := le_mul_of_one_le_left hτ.le hJ1
  have hw0 : 0 ≤ t - P.J * P.τ0 := by linarith
  have hw1 : t + P.J * P.τ0 ≤ T := by linarith
  have hcont : ContinuousOn (rf_L P.ε A γ i) (Icc (t - P.J * P.τ0) (t + P.J * P.τ0)) :=
    (rf_t1_L_contOn hε hsys A i).mono (Icc_subset_Icc hw0 hw1)
  have hbd : ∀ u, |rf_L P.ε A γ i u| ≤ k := fun u => by
    obtain ⟨h1, h2⟩ := rf_t1_L_bound hε A γ i u
    rw [abs_of_nonneg h1]
    linarith
  have hk0 : 0 ≤ k := le_trans (Nat.cast_nonneg _) hcard
  have hLc0 : 0 ≤ 2 * P.J * P.lam * k :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hJ0) hlam.le) hk0
  have hlip : ∀ h ∈ Icc (0:ℝ) P.J, ∀ h' ∈ Icc (0:ℝ) P.J,
      |rf_t1G P A γ i t h - rf_t1G P A γ i t h'| ≤ 2 * P.J * P.lam * k * |h - h'| :=
    fun h hh h' hh' => rf_t1_G_lip (M := k) (rf_L P.ε A γ i) hτ hlam.le hJ0 hcont (fun u _ => hbd u)
      hh.1 hh.2 hh'.1 hh'.2
  have hc1 : ContinuousOn (rf_L P.ε A γ i) (Icc (t - P.τ0) (t + P.τ0)) :=
    (rf_t1_L_contOn hε hsys A i).mono (Icc_subset_Icc (by linarith) (by linarith))
  have hG1 : rf_t1G P A γ i t 1 ≤ P.eta := by
    have h := rf_t1_one_le (rf_L P.ε A γ i) hτ hlam.le hk0 hc1 (fun u _ => hbd u) (t := t)
    unfold rf_t1G
    linarith
  obtain ⟨hs1, hs2, hs3, hs4⟩ := rf_t1_sup (G := rf_t1G P A γ i t) hJ1 hLc0 hlip hG1
  have hosc := rf_t1_osc_point hpar hsys hcard hvel hC1 hC1s hEa hev hx i hi t ht
    (rf_t1H P A γ i t) hs1 hs2 hs3
  exact ⟨⟨hs1, hs2⟩, hs3, hs4, hosc⟩

/-- RfTent: the heights of the tents. -/
theorem rf_tent_piece : rf_tentStmt := by
  intro N ζ P A γ T B J0 k C1 Ea ev Xm K _ hnum hsys hcard hvel
  have hpar : rf_ParOK P := hnum.par
  refine ⟨rf_t1H P A γ, ⟨fun i hi t ht => (rf_t1_point hpar hsys hcard hvel hnum.lam_k hnum.C1_nn
    hnum.C1_small hnum.Ea_nn hnum.ev_nn hnum.ext_small i hi t ht).1,
    fun i hi t ht => (rf_t1_point hpar hsys hcard hvel hnum.lam_k hnum.C1_nn
    hnum.C1_small hnum.Ea_nn hnum.ev_nn hnum.ext_small i hi t ht).2.1,
    fun i hi t ht => (rf_t1_point hpar hsys hcard hvel hnum.lam_k hnum.C1_nn
    hnum.C1_small hnum.Ea_nn hnum.ev_nn hnum.ext_small i hi t ht).2.2.1,
    fun i hi t ht => (rf_t1_point hpar hsys hcard hvel hnum.lam_k hnum.C1_nn
    hnum.C1_small hnum.Ea_nn hnum.ev_nn hnum.ext_small i hi t ht).2.2.2⟩⟩

end ChaosF.Proofs
