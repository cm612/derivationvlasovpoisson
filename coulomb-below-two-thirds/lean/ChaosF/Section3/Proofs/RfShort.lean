module

public import ChaosF.Section3.Proofs.RfTent2

/-! # Part F, Section 3: the short instances (FILE RfShort, prefix `rf_sh_`, theorem `rf_short_piece_T0`)

A short instance `(i, cell q)` has `H i t ∈ [h, 2h)` and `H i t < J` at a witness `t`, so the tent of the row is saturated there.
The tent of the part of the row above `ρ ε` is at least `η/2`, hence `∫_{window} L_out ≥ η τ0/(4 λ h)` on the window of half width
`H τ0`; Cauchy-Schwarz gives `∫_{window} L_out² ≥ η² τ0/(64 λ² h³)`.  The windows of the cells of one label have length `≤ 4hτ0`
and each point lies in at most `66` of them, so `RowProp` bounds the number of short instances.

The statement `rf_shortStmt` is proved under the extra hypothesis `0 ≤ T` (for `T < 0` the bound `Rw ≥ 0` is not implied). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 S3.Entries MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {ζ : ℝ → ℝ} {T : ℝ} {γ : ℝ → Config N}

lemma rf_sh_split (ε ρ : ℝ) (A : Finset (Fin N)) (γ : ℝ → Config N) (i : Fin N) (u : ℝ) :
    rf_Lin ε ρ A γ i u + rf_Lout ε ρ A γ i u = rf_L ε A γ i u := by
  simp only [rf_Lin, rf_Lout, rf_L, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs with h1 h2 <;> first | (exfalso; linarith) | ring

lemma rf_sh_Lout_nonneg {ε ρ : ℝ} (hε : 0 < ε) (A : Finset (Fin N)) (γ : ℝ → Config N) (i : Fin N) (u : ℝ) :
    0 ≤ rf_Lout ε ρ A γ i u := by
  unfold rf_Lout
  refine Finset.sum_nonneg fun l _ => ?_
  unfold Sparse.mu
  exact inv_nonneg.2 (by linarith [div_nonneg (norm_nonneg ((γ u i).1 - (γ u l).1)) hε.le])

lemma rf_sh_Lout_le {ε ρ : ℝ} (hε : 0 < ε) (A : Finset (Fin N)) (γ : ℝ → Config N) (i : Fin N) (u : ℝ) :
    rf_Lout ε ρ A γ i u ≤ (A.card : ℝ) := by
  have hLin : 0 ≤ rf_Lin ε ρ A γ i u := by
    unfold rf_Lin
    refine Finset.sum_nonneg fun l _ => ?_
    unfold Sparse.mu
    exact inv_nonneg.2 (by linarith [div_nonneg (norm_nonneg ((γ u i).1 - (γ u l).1)) hε.le])
  have := rf_sh_split ε ρ A γ i u
  linarith [(rf_t1_L_bound hε A γ i u).2]

/-- The indicator of a closed condition on a continuous function, times a continuous function, is integrable on `[a,b]`. -/
lemma rf_sh_ind {a b c : ℝ} {F f : ℝ → ℝ} (hF : ContinuousOn F (Icc a b)) (hf : ContinuousOn f (Icc a b)) :
    IntegrableOn (fun u => if c ≤ f u then F u else 0) (Icc a b) := by
  have hcl : IsClosed (Icc a b ∩ f ⁻¹' Ici c) := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  refine ((hF.integrableOn_compact isCompact_Icc).indicator hcl.measurableSet).congr_fun ?_
    measurableSet_Icc
  intro u hu
  by_cases hxu : c ≤ f u <;> simp [hu, hxu]

/-- `L_out` is integrable on `[a,b] ⊆ [0,T]`. -/
lemma rf_sh_Lout_int {ε ρ a b : ℝ} (hε : 0 < ε)
    (hsys : Sparse.IsSystem ζ ε Finset.univ 0 T γ (fun _ _ => 0)) (A : Finset (Fin N)) (i : Fin N)
    (hab : Icc a b ⊆ Icc 0 T) : IntegrableOn (fun u => rf_Lout ε ρ A γ i u) (Icc a b) := by
  have e : (fun u => rf_Lout ε ρ A γ i u) = fun u => ∑ l ∈ A.erase i,
      (if ρ * ε ≤ ‖(γ u i).1 - (γ u l).1‖ then Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / ε) else 0) := by
    funext u
    unfold rf_Lout
    rw [Finset.sum_filter]
  rw [e]
  refine integrable_finsetSum _ fun l _ => ?_
  have hx : ContinuousOn (fun u => ‖(γ u i).1 - (γ u l).1‖) (Icc a b) :=
    (((rf_pos_contOn hsys i).sub (rf_pos_contOn hsys l)).norm).mono hab
  have hd : ContinuousOn (fun u => ‖(γ u i).1 - (γ u l).1‖ / ε) (Icc a b) := hx.div_const ε
  have hF : ContinuousOn (fun u => Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / ε)) (Icc a b) := by
    unfold Sparse.mu
    refine (continuousOn_const.add hd).inv₀ fun u _ => ?_
    show (1 : ℝ) + ‖(γ u i).1 - (γ u l).1‖ / ε ≠ 0
    have := div_nonneg (norm_nonneg ((γ u i).1 - (γ u l).1)) hε.le
    linarith [this]
  exact rf_sh_ind (c := ρ * ε) (F := fun u => Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / ε))
    (f := fun u => ‖(γ u i).1 - (γ u l).1‖) hF hx

/-- `L_out²` is integrable on `[a,b] ⊆ [0,T]`. -/
lemma rf_sh_Lout_sq_int {ε ρ a b : ℝ} (hε : 0 < ε)
    (hsys : Sparse.IsSystem ζ ε Finset.univ 0 T γ (fun _ _ => 0)) (A : Finset (Fin N)) (i : Fin N)
    (hab : Icc a b ⊆ Icc 0 T) : IntegrableOn (fun u => (rf_Lout ε ρ A γ i u) ^ 2) (Icc a b) := by
  have hI := rf_sh_Lout_int (ρ := ρ) hε hsys A i hab
  refine Integrable.mono' (hI.const_mul (A.card : ℝ)) (hI.aestronglyMeasurable.pow 2)
    (ae_of_all _ fun u => ?_)
  have h0 := rf_sh_Lout_nonneg (ρ := ρ) hε A γ i u
  have h1 := rf_sh_Lout_le (ρ := ρ) hε A γ i u
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith

/-- Cauchy-Schwarz on an interval: `(∫ f)² ≤ (b - a) ∫ f²`. -/
lemma rf_sh_cs {f : ℝ → ℝ} {a b : ℝ} (hf : IntervalIntegrable f volume a b)
    (hf2 : IntervalIntegrable (fun u => f u ^ 2) volume a b) (hab : a ≤ b) :
    (∫ u in a..b, f u) ^ 2 ≤ (b - a) * ∫ u in a..b, f u ^ 2 := by
  rcases eq_or_lt_of_le hab with h | h
  · subst h
    simp
  · have hL : 0 < b - a := by linarith
    set m := ∫ u in a..b, f u with hm
    set F2 := ∫ u in a..b, f u ^ 2 with hF2
    set c := m / (b - a) with hc
    have hcm : m = c * (b - a) := by
      rw [hc]
      field_simp
    have h0 : 0 ≤ ∫ u in a..b, (f u - c) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun u _ => sq_nonneg _)
    have i1 : IntervalIntegrable (fun u => f u ^ 2 - (2 * c) * f u) volume a b :=
      hf2.sub (hf.const_mul _)
    have i2 : IntervalIntegrable (fun _ => c ^ 2) volume a b := intervalIntegrable_const
    have e : ∫ u in a..b, (f u - c) ^ 2 = F2 - 2 * c * m + c ^ 2 * (b - a) := by
      have e1 : (fun u => (f u - c) ^ 2) = fun u => (f u ^ 2 - (2 * c) * f u + c ^ 2) := by
        funext u
        ring
      rw [e1, intervalIntegral.integral_add i1 i2, intervalIntegral.integral_sub hf2 (hf.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, hm, hF2]
      simp only [smul_eq_mul]
      ring
    have k1 : 0 ≤ F2 - c ^ 2 * (b - a) := by
      have := h0
      rw [e, hcm] at this
      nlinarith
    have k2 : m ^ 2 ≤ (b - a) * F2 := by
      rw [hcm]
      nlinarith [mul_nonneg hL.le k1]
    exact k2

/-- The instance estimate: a short witness gives `η² τ0/(64 λ² h³) ≤ ∫_{window} L_out²`. -/
lemma rf_sh_inst {P : rf_Par} {ρ : ℝ} {A : Finset (Fin N)} {H : Fin N → ℝ → ℝ}
    (hP : rf_ParOK P) (hlamJ : P.lam * P.J ^ 2 ≤ P.eta)
    (hsys : Sparse.IsSystem ζ P.ε Finset.univ 0 T γ (fun _ _ => 0)) (hH : rf_Heights ζ P A γ T H)
    (hTent : rf_TentProp P ρ A γ T) {i : Fin N} (hi : i ∈ A) {h t : ℝ} (hh : 0 < h)
    (hht : h ≤ H i t) (hH2 : H i t ≤ 2 * h) (hHJ : H i t < P.J) (ht : t ∈ rf_central P T) :
    P.eta ^ 2 * P.τ0 / (64 * P.lam ^ 2 * h ^ 3) ≤
      ∫ u in (t - H i t * P.τ0)..(t + H i t * P.τ0), (rf_Lout P.ε ρ A γ i u) ^ 2 := by
  have hτ0 : 0 < P.τ0 := div_pos hP.ε_pos hP.W_pos
  have hHpos : 0 < H i t := lt_of_lt_of_le hh hht
  have hHJle : H i t ≤ P.J := hHJ.le
  have hc1 : 3 * P.J * P.τ0 ≤ t := ht.1
  have hc2 : t ≤ T - 3 * P.J * P.τ0 := ht.2
  have hJ0 : 0 ≤ P.J * P.τ0 := mul_nonneg (by linarith [hP.one_le_J]) hτ0.le
  have hHτ : H i t * P.τ0 ≤ P.J * P.τ0 := mul_le_mul_of_nonneg_right hHJle hτ0.le
  have hHτ0 : 0 ≤ H i t * P.τ0 := mul_nonneg hHpos.le hτ0.le
  have e3 : 3 * P.J * P.τ0 = 3 * (P.J * P.τ0) := by ring
  have hwin : Icc (t - H i t * P.τ0) (t + H i t * P.τ0) ⊆ Icc 0 T := by
    intro s hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hle : t - H i t * P.τ0 ≤ t + H i t * P.τ0 := by linarith
  have hsat := hH.sat i hi t ht hHJ
  have hlamH : P.lam * H i t ^ 2 ≤ P.eta :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hHpos.le hHJle 2) hP.lam_pos.le) hlamJ
  have hLin := hTent i hi t (H i t) hHpos hwin hlamH (hH.tent i hi t ht)
  have hLo_int := rf_sh_Lout_int (ρ := ρ) hP.ε_pos hsys A i hwin
  have hLo_I : IntervalIntegrable (fun u => rf_Lout P.ε ρ A γ i u) volume (t - H i t * P.τ0)
      (t + H i t * P.τ0) := (intervalIntegrable_iff_integrableOn_Icc_of_le hle).2 hLo_int
  have hLo2_I : IntervalIntegrable (fun u => (rf_Lout P.ε ρ A γ i u) ^ 2) volume (t - H i t * P.τ0)
      (t + H i t * P.τ0) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hle).2 (rf_sh_Lout_sq_int (ρ := ρ) hP.ε_pos hsys A i hwin)
  have hwc : ContinuousOn (fun u => H i t * P.τ0 - |t - u|) (Icc (t - H i t * P.τ0) (t + H i t * P.τ0)) := by
    have : Continuous fun u : ℝ => H i t * P.τ0 - |t - u| := by fun_prop
    exact this.continuousOn
  have hLc : ContinuousOn (rf_L P.ε A γ i) (Icc (t - H i t * P.τ0) (t + H i t * P.τ0)) :=
    (rf_t1_L_contOn hP.ε_pos hsys A i).mono hwin
  have hI_Lo : IntervalIntegrable (fun u => (H i t * P.τ0 - |t - u|) * rf_Lout P.ε ρ A γ i u) volume
      (t - H i t * P.τ0) (t + H i t * P.τ0) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
    exact ((hLo_int.mul_continuousOn hwc isCompact_Icc)).congr_fun
      (fun u _ => mul_comm _ _) measurableSet_Icc
  have hI_L : IntervalIntegrable (fun u => (H i t * P.τ0 - |t - u|) * rf_L P.ε A γ i u) volume
      (t - H i t * P.τ0) (t + H i t * P.τ0) :=
    (ContinuousOn.mul hwc hLc).intervalIntegrable_of_Icc hle
  have hI_Li : IntervalIntegrable (fun u => (H i t * P.τ0 - |t - u|) * rf_Lin P.ε ρ A γ i u) volume
      (t - H i t * P.τ0) (t + H i t * P.τ0) := by
    have e : (fun u => (H i t * P.τ0 - |t - u|) * rf_Lin P.ε ρ A γ i u) =
        fun u => (H i t * P.τ0 - |t - u|) * rf_L P.ε A γ i u -
          (H i t * P.τ0 - |t - u|) * rf_Lout P.ε ρ A γ i u := by
      funext u
      rw [← rf_sh_split P.ε ρ A γ i u]
      ring
    rw [e]
    exact hI_L.sub hI_Lo
  have hsplit : rf_tent P.τ0 (H i t) t (rf_L P.ε A γ i) =
      rf_tent P.τ0 (H i t) t (rf_Lin P.ε ρ A γ i) + rf_tent P.τ0 (H i t) t (rf_Lout P.ε ρ A γ i) := by
    unfold rf_tent
    rw [← intervalIntegral.integral_add hI_Li hI_Lo]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [← rf_sh_split P.ε ρ A γ i u]
    ring
  have hLoT : P.eta / 2 ≤ P.lam / P.τ0 ^ 2 * rf_tent P.τ0 (H i t) t (rf_Lout P.ε ρ A γ i) := by
    rw [hsplit, mul_add] at hsat
    linarith
  set I := ∫ u in (t - H i t * P.τ0)..(t + H i t * P.τ0), rf_Lout P.ε ρ A γ i u with hI
  have hTLo : rf_tent P.τ0 (H i t) t (rf_Lout P.ε ρ A γ i) ≤ H i t * P.τ0 * I := by
    unfold rf_tent
    rw [hI, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hle hI_Lo (hLo_I.const_mul _) fun u _ => ?_
    have hLo0 := rf_sh_Lout_nonneg (ρ := ρ) hP.ε_pos A γ i u
    have : H i t * P.τ0 - |t - u| ≤ H i t * P.τ0 := by linarith [abs_nonneg (t - u)]
    exact mul_le_mul_of_nonneg_right this hLo0
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hle
    (fun u _ => rf_sh_Lout_nonneg (ρ := ρ) hP.ε_pos A γ i u)
  have hIlow : P.eta * P.τ0 / (4 * P.lam * h) ≤ I := by
    have h1 : P.eta / 2 ≤ P.lam / P.τ0 ^ 2 * (H i t * P.τ0 * I) :=
      le_trans hLoT (mul_le_mul_of_nonneg_left hTLo (div_nonneg hP.lam_pos.le (sq_nonneg _)))
    have h2 : P.lam / P.τ0 ^ 2 * (H i t * P.τ0 * I) = P.lam * H i t * I / P.τ0 := by
      field_simp
    rw [h2, le_div_iff₀ hτ0] at h1
    have h3 : P.lam * H i t * I ≤ P.lam * (2 * h) * I :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH2 hP.lam_pos.le) hI0
    rw [div_le_iff₀ (mul_pos (mul_pos (by norm_num) hP.lam_pos) hh)]
    nlinarith
  set F2 := ∫ u in (t - H i t * P.τ0)..(t + H i t * P.τ0), (rf_Lout P.ε ρ A γ i u) ^ 2 with hF2
  have hCS := rf_sh_cs hLo_I hLo2_I hle
  have hlen : (t + H i t * P.τ0) - (t - H i t * P.τ0) = 2 * H i t * P.τ0 := by ring
  rw [hlen] at hCS
  have hF2nn : 0 ≤ F2 := intervalIntegral.integral_nonneg hle (fun u _ => sq_nonneg _)
  have hY0 : 0 ≤ P.eta * P.τ0 / (4 * P.lam * h) :=
    div_nonneg (mul_nonneg hP.eta_pos.le hτ0.le) (by nlinarith [hP.lam_pos])
  have hYI : (P.eta * P.τ0 / (4 * P.lam * h)) ^ 2 ≤ I ^ 2 := pow_le_pow_left₀ hY0 hIlow 2
  have h4 : 2 * H i t * P.τ0 * F2 ≤ 4 * h * P.τ0 * F2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) hF2nn
  have hXY : (P.eta * P.τ0 / (4 * P.lam * h)) ^ 2 = 4 * h * P.τ0 * (P.eta ^ 2 * P.τ0 / (64 * P.lam ^ 2 * h ^ 3)) := by
    field_simp
    ring
  have hpos4 : 0 < 4 * h * P.τ0 := by positivity
  have hfin : 4 * h * P.τ0 * (P.eta ^ 2 * P.τ0 / (64 * P.lam ^ 2 * h ^ 3)) ≤ 4 * h * P.τ0 * F2 := by
    rw [← hXY]
    linarith
  exact le_of_mul_le_mul_left hfin hpos4

/-- The window of the cell `q` of the short scale `h`. -/
noncomputable def rf_sh_win (τ h : ℝ) (q : ℤ) : Set ℝ :=
  Icc ((q : ℝ) * (h * τ / 16) - 2 * h * τ) (((q : ℝ) + 1) * (h * τ / 16) + 2 * h * τ)

/-- A point of the window of the cell `q` has `q` in a fixed range of `66` integers. -/
lemma rf_sh_count {c u : ℝ} (hc : 0 < c) {q : ℤ} (h1 : (q : ℝ) * c - 32 * c ≤ u)
    (h2 : u ≤ ((q : ℝ) + 1) * c + 32 * c) :
    q ∈ Finset.Icc (⌊u / c⌋ - 33) (⌊u / c⌋ + 32) := by
  have hm1 : ((⌊u / c⌋ : ℤ) : ℝ) ≤ u / c := Int.floor_le _
  have hm2 : u / c < ((⌊u / c⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  have hmc : ((⌊u / c⌋ : ℤ) : ℝ) * c ≤ u := (le_div_iff₀ hc).1 hm1
  have hmc2 : u < (((⌊u / c⌋ : ℤ) : ℝ) + 1) * c := (div_lt_iff₀ hc).1 hm2
  rw [Finset.mem_Icc]
  constructor
  · have h5 : ((⌊u / c⌋ : ℤ) : ℝ) * c ≤ ((q : ℝ) + 33) * c := by nlinarith
    have h3 : ((⌊u / c⌋ : ℤ) : ℝ) ≤ (q : ℝ) + 33 := le_of_mul_le_mul_right h5 hc
    have h4 : ⌊u / c⌋ ≤ q + 33 := by exact_mod_cast h3
    omega
  · have h5 : ((q : ℝ) - 32) * c < (((⌊u / c⌋ : ℤ) : ℝ) + 1) * c := by nlinarith
    have h3 : (q : ℝ) - 32 < ((⌊u / c⌋ : ℤ) : ℝ) + 1 := lt_of_mul_lt_mul_right h5 hc.le
    have h4 : q < ⌊u / c⌋ + 33 := by
      have h6 : (q : ℝ) < (((⌊u / c⌋ + 33 : ℤ)) : ℝ) := by push_cast; linarith
      exact_mod_cast h6
    omega

/-- `RowProp` gives the short bound: the statement `rf_shortStmt` under `0 ≤ T`. -/
theorem rf_short_piece_T0 :
    ∀ (N : ℕ) (ζ : ℝ → ℝ) (P : rf_Par) (A : Finset (Fin N)) (γ : ℝ → Config N) (T : ℝ) (H : Fin N → ℝ → ℝ)
      (B : rf_Box) (J0 k C1 Ea ev Xm ρ Rw : ℝ) (K : ℕ), Cutoff ζ → rf_Num N P B J0 k C1 Ea ev Xm K →
      Sparse.IsSystem ζ P.ε Finset.univ 0 T γ (fun _ _ => 0) → rf_Heights ζ P A γ T H →
      rf_TentProp P ρ A γ T → rf_RowProp P ρ A γ T Rw → 0 ≤ T →
      ∀ h : ℝ, 1 ≤ h → h ≤ P.J → ∀ S : Finset (Fin N × ℤ), (∀ p ∈ S, rf_isShort P A T H h p.1 p.2) →
        (S.card : ℝ) ≤ 10000 * Rw * P.lam * h ^ 3 / P.eta ^ 2 := by
  intro N ζ P A γ T H B J0 k C1 Ea ev Xm ρ Rw K hζ hnum hsys hH hTent hRow hT h hh1 hhJ S hS
  have hP := hnum.par
  have hlamJ := hnum.lam_J
  have hτ0 : 0 < P.τ0 := div_pos hP.ε_pos hP.W_pos
  have hh : 0 < h := by linarith
  have hc : 0 < h * P.τ0 / 16 := div_pos (mul_pos hh hτ0) (by norm_num)
  have hRw0 : 0 ≤ Rw := by
    unfold rf_RowProp at hRow
    have hnn : 0 ≤ ∫ u in (0 : ℝ)..T, ∑ i ∈ A, (rf_Lout P.ε ρ A γ i u) ^ 2 :=
      intervalIntegral.integral_nonneg hT (fun u _ => Finset.sum_nonneg fun i _ => sq_nonneg _)
    have hpos : 0 < P.τ0 / P.lam := div_pos hτ0 hP.lam_pos
    exact (mul_nonneg_iff_of_pos_right hpos).1 (le_trans hnn hRow)
  have hwit : ∀ p ∈ S, ∃ t, t ∈ rf_cell P.τ0 h p.2 ∧ t ∈ rf_central P T ∧ h ≤ H p.1 t ∧
      H p.1 t ≤ 2 * h ∧ H p.1 t < P.J ∧ p.1 ∈ A := by
    intro p hp
    have hp' := hS p hp
    unfold rf_isShort at hp'
    obtain ⟨hi, t, ht, hct, h1, h2, h3⟩ := hp'
    exact ⟨t, ht, hct, h1, h2, h3, hi⟩
  have hbT : ∀ p ∈ S, rf_sh_win P.τ0 h p.2 ⊆ Icc 0 T := by
    intro p hp
    obtain ⟨t, ht, hct, h1, h2, h3, hi⟩ := hwit p hp
    have hc1 : 3 * P.J * P.τ0 ≤ t := hct.1
    have hc2 : t ≤ T - 3 * P.J * P.τ0 := hct.2
    have hhτ : h * P.τ0 ≤ P.J * P.τ0 := mul_le_mul_of_nonneg_right hhJ hτ0.le
    have hJ0 : 0 ≤ P.J * P.τ0 := mul_nonneg (by linarith [hP.one_le_J]) hτ0.le
    have ht1 : (p.2 : ℝ) * (h * P.τ0 / 16) ≤ t := ht.1
    have ht2 : t < ((p.2 : ℝ) + 1) * (h * P.τ0 / 16) := ht.2
    intro s hs
    unfold rf_sh_win at hs
    exact ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hJp : ∀ p ∈ S, P.eta ^ 2 * P.τ0 / (64 * P.lam ^ 2 * h ^ 3) ≤
      ∫ u in rf_sh_win P.τ0 h p.2, (rf_Lout P.ε ρ A γ p.1 u) ^ 2 := by
    intro p hp
    obtain ⟨t, ht, hct, h1, h2, h3, hi⟩ := hwit p hp
    have hinst := rf_sh_inst (ρ := ρ) hP hlamJ hsys hH hTent hi hh h1 h2 h3 hct
    have ht1 : (p.2 : ℝ) * (h * P.τ0 / 16) ≤ t := ht.1
    have ht2 : t < ((p.2 : ℝ) + 1) * (h * P.τ0 / 16) := ht.2
    have hHτ : H p.1 t * P.τ0 ≤ 2 * h * P.τ0 := mul_le_mul_of_nonneg_right h2 hτ0.le
    have hHτ0 : 0 ≤ H p.1 t * P.τ0 := mul_nonneg (by linarith) hτ0.le
    have hsub1 : (p.2 : ℝ) * (h * P.τ0 / 16) - 2 * h * P.τ0 ≤ t - H p.1 t * P.τ0 := by nlinarith
    have hsub2 : t + H p.1 t * P.τ0 ≤ ((p.2 : ℝ) + 1) * (h * P.τ0 / 16) + 2 * h * P.τ0 := by nlinarith
    have hab : t - H p.1 t * P.τ0 ≤ t + H p.1 t * P.τ0 := by linarith
    have hwin_sub : rf_sh_win P.τ0 h p.2 ⊆ Icc 0 T := hbT p hp
    have hmono := intervalIntegral.integral_mono_interval hsub1 hab hsub2
      (ae_of_all _ fun u => sq_nonneg _)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by
        have := hsub1; have := hsub2; unfold rf_sh_win at hwin_sub; linarith [hsub1, hab, hsub2])).2
        (rf_sh_Lout_sq_int (ρ := ρ) hP.ε_pos hsys A p.1 hwin_sub))
    have hcd : (p.2 : ℝ) * (h * P.τ0 / 16) - 2 * h * P.τ0 ≤
        ((p.2 : ℝ) + 1) * (h * P.τ0 / 16) + 2 * h * P.τ0 := by nlinarith
    calc P.eta ^ 2 * P.τ0 / (64 * P.lam ^ 2 * h ^ 3)
        ≤ ∫ u in (t - H p.1 t * P.τ0)..(t + H p.1 t * P.τ0), (rf_Lout P.ε ρ A γ p.1 u) ^ 2 := hinst
      _ ≤ ∫ u in ((p.2 : ℝ) * (h * P.τ0 / 16) - 2 * h * P.τ0)..
            (((p.2 : ℝ) + 1) * (h * P.τ0 / 16) + 2 * h * P.τ0), (rf_Lout P.ε ρ A γ p.1 u) ^ 2 := hmono
      _ = ∫ u in rf_sh_win P.τ0 h p.2, (rf_Lout P.ε ρ A γ p.1 u) ^ 2 := by
        unfold rf_sh_win
        rw [intervalIntegral.integral_of_le hcd, integral_Icc_eq_integral_Ioc]
  have hsumJ : (S.card : ℝ) * (P.eta ^ 2 * P.τ0 / (64 * P.lam ^ 2 * h ^ 3)) ≤
      ∑ p ∈ S, ∫ u in rf_sh_win P.τ0 h p.2, (rf_Lout P.ε ρ A γ p.1 u) ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hJp
  have hint_eq : ∑ p ∈ S, ∫ u in rf_sh_win P.τ0 h p.2, (rf_Lout P.ε ρ A γ p.1 u) ^ 2 =
      ∫ u in Icc 0 T, ∑ p ∈ S, (rf_sh_win P.τ0 h p.2).indicator (fun v => (rf_Lout P.ε ρ A γ p.1 v) ^ 2) u := by
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [setIntegral_indicator (by unfold rf_sh_win; exact measurableSet_Icc),
        Set.inter_eq_right.2 (hbT p hp)]
    · intro p _
      exact (rf_sh_Lout_sq_int (ρ := ρ) hP.ε_pos hsys A p.1 subset_rfl).indicator
        (by unfold rf_sh_win; exact measurableSet_Icc)
  have hpt : ∀ u ∈ Icc 0 T, ∑ p ∈ S, (rf_sh_win P.τ0 h p.2).indicator
      (fun v => (rf_Lout P.ε ρ A γ p.1 v) ^ 2) u ≤ ∑ i ∈ A, 66 * (rf_Lout P.ε ρ A γ i u) ^ 2 := by
    intro u _
    have e1 : ∑ p ∈ S, (rf_sh_win P.τ0 h p.2).indicator (fun v => (rf_Lout P.ε ρ A γ p.1 v) ^ 2) u =
        ∑ p ∈ S.filter (fun p => u ∈ rf_sh_win P.τ0 h p.2), (rf_Lout P.ε ρ A γ p.1 u) ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : u ∈ rf_sh_win P.τ0 h p.2 <;> simp [Set.indicator_apply, hp]
    rw [e1]
    have hsub : S.filter (fun p => u ∈ rf_sh_win P.τ0 h p.2) ⊆
        A ×ˢ Finset.Icc (⌊u / (h * P.τ0 / 16)⌋ - 33) (⌊u / (h * P.τ0 / 16)⌋ + 32) := by
      intro p hp
      obtain ⟨hpS, hu'⟩ := Finset.mem_filter.1 hp
      obtain ⟨t, ht, hct, h1, h2, h3, hi⟩ := hwit p hpS
      rw [Finset.mem_product]
      refine ⟨hi, rf_sh_count hc ?_ ?_⟩
      · unfold rf_sh_win at hu'
        linarith [hu'.1]
      · unfold rf_sh_win at hu'
        linarith [hu'.2]
    calc ∑ p ∈ S.filter (fun p => u ∈ rf_sh_win P.τ0 h p.2), (rf_Lout P.ε ρ A γ p.1 u) ^ 2
        ≤ ∑ p ∈ A ×ˢ Finset.Icc (⌊u / (h * P.τ0 / 16)⌋ - 33) (⌊u / (h * P.τ0 / 16)⌋ + 32),
            (rf_Lout P.ε ρ A γ p.1 u) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      _ = ∑ i ∈ A, 66 * (rf_Lout P.ε ρ A γ i u) ^ 2 := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only
          rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
          have h66 : (⌊u / (h * P.τ0 / 16)⌋ + 32 + 1 - (⌊u / (h * P.τ0 / 16)⌋ - 33)) = 66 := by ring
          rw [h66]
          norm_num
  have hXu : ∫ u in Icc 0 T, ∑ p ∈ S, (rf_sh_win P.τ0 h p.2).indicator
      (fun v => (rf_Lout P.ε ρ A γ p.1 v) ^ 2) u ≤
      ∫ u in Icc 0 T, ∑ i ∈ A, 66 * (rf_Lout P.ε ρ A γ i u) ^ 2 :=
    setIntegral_mono_on
      (integrable_finsetSum _ fun p _ => (rf_sh_Lout_sq_int (ρ := ρ) hP.ε_pos hsys A p.1 subset_rfl).indicator
        (by unfold rf_sh_win; exact measurableSet_Icc))
      (integrable_finsetSum _ fun i _ => (rf_sh_Lout_sq_int (ρ := ρ) hP.ε_pos hsys A i subset_rfl).const_mul 66)
      measurableSet_Icc hpt
  have hRHS : ∫ u in Icc 0 T, ∑ i ∈ A, 66 * (rf_Lout P.ε ρ A γ i u) ^ 2 =
      66 * ∫ u in Icc 0 T, ∑ i ∈ A, (rf_Lout P.ε ρ A γ i u) ^ 2 := by
    have e : (fun u => ∑ i ∈ A, 66 * (rf_Lout P.ε ρ A γ i u) ^ 2) =
        fun u => 66 * ∑ i ∈ A, (rf_Lout P.ε ρ A γ i u) ^ 2 := by
      funext u
      rw [Finset.mul_sum]
    rw [e, integral_const_mul]
  have hRow' : ∫ u in Icc 0 T, ∑ i ∈ A, (rf_Lout P.ε ρ A γ i u) ^ 2 ≤ Rw * (P.τ0 / P.lam) := by
    unfold rf_RowProp at hRow
    rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc] at hRow
    exact hRow
  have hbig : (S.card : ℝ) * (P.eta ^ 2 * P.τ0 / (64 * P.lam ^ 2 * h ^ 3)) ≤ 66 * (Rw * (P.τ0 / P.lam)) := by
    calc (S.card : ℝ) * (P.eta ^ 2 * P.τ0 / (64 * P.lam ^ 2 * h ^ 3))
        ≤ ∑ p ∈ S, ∫ u in rf_sh_win P.τ0 h p.2, (rf_Lout P.ε ρ A γ p.1 u) ^ 2 := hsumJ
      _ = ∫ u in Icc 0 T, ∑ p ∈ S, (rf_sh_win P.τ0 h p.2).indicator
            (fun v => (rf_Lout P.ε ρ A γ p.1 v) ^ 2) u := hint_eq
      _ ≤ ∫ u in Icc 0 T, ∑ i ∈ A, 66 * (rf_Lout P.ε ρ A γ i u) ^ 2 := hXu
      _ = 66 * ∫ u in Icc 0 T, ∑ i ∈ A, (rf_Lout P.ε ρ A γ i u) ^ 2 := hRHS
      _ ≤ 66 * (Rw * (P.τ0 / P.lam)) := mul_le_mul_of_nonneg_left hRow' (by norm_num)
  have hτne : P.τ0 ≠ 0 := hτ0.ne'
  have hlne : P.lam ≠ 0 := hP.lam_pos.ne'
  have hhne : h ≠ 0 := hh.ne'
  have hK : 0 ≤ 64 * P.lam ^ 2 * h ^ 3 / P.τ0 :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg hh.le 3)) hτ0.le
  have hbig2 := mul_le_mul_of_nonneg_right hbig hK
  have e1 : (S.card : ℝ) * (P.eta ^ 2 * P.τ0 / (64 * P.lam ^ 2 * h ^ 3)) * (64 * P.lam ^ 2 * h ^ 3 / P.τ0)
      = (S.card : ℝ) * P.eta ^ 2 := by
    field_simp
  have e2 : 66 * (Rw * (P.τ0 / P.lam)) * (64 * P.lam ^ 2 * h ^ 3 / P.τ0) = 4224 * Rw * P.lam * h ^ 3 := by
    field_simp
    ring
  have hfin1 : (S.card : ℝ) * P.eta ^ 2 ≤ 4224 * Rw * P.lam * h ^ 3 := by
    linarith [hbig2, e1, e2]
  have hnn : 0 ≤ Rw * P.lam * h ^ 3 := mul_nonneg (mul_nonneg hRw0 hP.lam_pos.le) (pow_nonneg hh.le 3)
  rw [le_div_iff₀ (pow_pos hP.eta_pos 2)]
  nlinarith [hfin1, hnn]

end ChaosF.Proofs
