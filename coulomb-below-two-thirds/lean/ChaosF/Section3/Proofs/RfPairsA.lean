module

public import ChaosF.Section3.Proofs.RfBase

/-! # Part F, Section 3: the pairs estimate `rf_pairsStmt` (FILE RfPairsA, prefix `rf_pr_`)

Definitions and statements of the pointwise estimate, of the cell integration and of the count sums. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 S3.Entries MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-! ## Objects -/

/-- The distance of two labels. -/
noncomputable def rf_pr_dist (γ : ℝ → Config N) (i l : Fin N) (u : ℝ) : ℝ :=
  ‖(γ u i).1 - (γ u l).1‖

/-- The relative speed of two labels. -/
noncomputable def rf_pr_dv (γ : ℝ → Config N) (i l : Fin N) (u : ℝ) : ℝ :=
  ‖(γ u i).2 - (γ u l).2‖

/-- The index of the cell of scale `h` containing `s`. -/
noncomputable def rf_pr_cell (τ0 h s : ℝ) : ℤ :=
  ⌊s / (h * τ0 / 16)⌋

/-- The labels `l ≠ i` having at a point of the cell `q` (scale `h`) a height `≥ h` and a relative speed `≤ W/h`. -/
noncomputable def rf_pr_G (P : rf_Par) (T : ℝ) (A : Finset (Fin N)) (γ : ℝ → Config N) (H : Fin N → ℝ → ℝ)
    (h : ℝ) (q : ℤ) (i : Fin N) : Finset (Fin N) :=
  (A.erase i).filter fun l => ∃ t ∈ rf_cell P.τ0 h q, t ∈ rf_central P T ∧ h ≤ H l t ∧
    rf_pr_dv γ i l t ≤ P.W / h

/-- Coefficient of the class `W1`: the label `i` is short in the cell `q`. -/
noncomputable def rf_pr_c1 (P : rf_Par) (T : ℝ) (A : Finset (Fin N)) (γ : ℝ → Config N) (H : Fin N → ℝ → ℝ)
    (h : ℝ) (q : ℤ) (i : Fin N) : ℝ :=
  if rf_isShort P A T H h i q then
    ∑ l ∈ rf_pr_G P T A γ H h q i, 2 * P.lam * Sparse.mu (rf_pr_dist γ i l (q * (h * P.τ0 / 16)) / P.ε)
  else 0

/-- Coefficient of the class `W2`: the label `l` is short in the cell `q`, and `i ∈ G(q,l)`. -/
noncomputable def rf_pr_c2 (P : rf_Par) (T : ℝ) (A : Finset (Fin N)) (γ : ℝ → Config N) (H : Fin N → ℝ → ℝ)
    (h : ℝ) (q : ℤ) (i : Fin N) : ℝ :=
  ∑ l ∈ A.erase i, if rf_isShort P A T H h l q ∧ i ∈ rf_pr_G P T A γ H h q l then
    2 * P.lam * Sparse.mu (rf_pr_dist γ i l (q * (h * P.τ0 / 16)) / P.ε) else 0

/-- Coefficient of the class `W3`: the kinetic instances `(i,l,q)` at the scales `h`, `R`. -/
noncomputable def rf_pr_c3 (P : rf_Par) (T : ℝ) (A : Finset (Fin N)) (γ : ℝ → Config N) (H : Fin N → ℝ → ℝ)
    (h R : ℝ) (q : ℤ) (i : Fin N) : ℝ :=
  ∑ l ∈ A.erase i, if rf_isKin P A γ T H h R i l q then 2 * P.lam / R else 0

/-- The cells of scale `h` meeting `[α,β]`. -/
noncomputable def rf_pr_Q (τ0 h α β : ℝ) : Finset ℤ :=
  Finset.Icc (rf_pr_cell τ0 h α) (rf_pr_cell τ0 h β)

/-! ## Elementary facts -/

lemma rf_pr_mu_two {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : |x - y| ≤ 1 / 8) :
    Sparse.mu x ≤ 2 * Sparse.mu y ∧ Sparse.mu y ≤ 2 * Sparse.mu x := by
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < 1 + y := by linarith
  have hxy := (abs_le.1 h)
  unfold Sparse.mu
  rw [inv_eq_one_div, inv_eq_one_div]
  constructor
  · rw [div_le_iff₀ h1, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ h2]
    linarith
  · rw [div_le_iff₀ h2, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ h1]
    linarith

/-- The cell of `s` contains `s`. -/
lemma rf_pr_mem_cell {τ0 h s : ℝ} (hτ : 0 < h * τ0) :
    s ∈ rf_cell τ0 h (rf_pr_cell τ0 h s) := by
  have hpos : 0 < h * τ0 / 16 := by positivity
  have h1 := Int.floor_le (s / (h * τ0 / 16))
  have h2 := Int.lt_floor_add_one (s / (h * τ0 / 16))
  unfold rf_cell rf_pr_cell
  constructor
  · rw [le_div_iff₀ hpos] at h1; linarith
  · rw [div_lt_iff₀ hpos] at h2; linarith

/-! ## Pointwise estimate -/

lemma rf_pr_mu_nonneg {P : rf_Par} (hP : rf_ParOK P) (x : Pos) (y : Pos) :
    0 ≤ Sparse.mu (‖x - y‖ / P.ε) := by
  unfold Sparse.mu
  refine inv_nonneg.2 ?_
  have := div_nonneg (norm_nonneg (x - y)) hP.ε_pos.le
  linarith

/-- Continuity of the row `λ L_i` on `[0,T]`. -/
lemma rf_pr_L_cont {ζ : ℝ → ℝ} {P : rf_Par} {A : Finset (Fin N)} {γ : ℝ → Config N} {T : ℝ}
    (hε : 0 < P.ε) (hsys : Sparse.IsSystem ζ P.ε Finset.univ 0 T γ (fun _ _ => 0)) (i : Fin N) :
    ContinuousOn (fun u => P.lam * rf_L P.ε A γ i u) (Icc 0 T) := by
  unfold rf_L
  refine ContinuousOn.mul continuousOn_const ?_
  refine continuousOn_finsetSum _ fun l _ => ?_
  unfold Sparse.mu
  refine ContinuousOn.inv₀ ?_ ?_
  · refine ContinuousOn.add continuousOn_const ?_
    refine ContinuousOn.div_const ?_ _
    refine ContinuousOn.norm ?_
    exact (rf_pos_contOn hsys i).sub (rf_pos_contOn hsys l)
  · intro u _
    have := div_nonneg (norm_nonneg ((γ u i).1 - (γ u l).1)) hε.le
    exact ne_of_gt (by linarith)

/-- The separation of two labels changes by at most `ε/8` on a cell of scale `h` (the witnesses `s0`, `t'`
give the heights of `i` and the relative speed of `l`). -/
lemma rf_pr_sep {ζ : ℝ → ℝ} {P : rf_Par} {A : Finset (Fin N)} {γ : ℝ → Config N} {T : ℝ} {H : Fin N → ℝ → ℝ}
    (hζ : Cutoff ζ) (hP : rf_ParOK P)
    (hsys : Sparse.IsSystem ζ P.ε Finset.univ 0 T γ (fun _ _ => 0)) (hH : rf_Heights ζ P A γ T H)
    {i l : Fin N} (hi : i ∈ A) (hl : l ∈ A) {h : ℝ} (h0 : 0 < h) (hJ : h ≤ P.J) {q : ℤ}
    {s0 t' u c : ℝ} (hs0 : s0 ∈ rf_cell P.τ0 h q) (hs0c : s0 ∈ rf_central P T) (hHi : h ≤ H i s0)
    (ht' : t' ∈ rf_cell P.τ0 h q) (ht'c : t' ∈ rf_central P T) (hHl : h ≤ H l t')
    (hv : rf_pr_dv γ i l t' ≤ P.W / h)
    (hu : u ∈ Icc (q * (h * P.τ0 / 16)) ((q + 1) * (h * P.τ0 / 16)))
    (hc : c ∈ Icc (q * (h * P.τ0 / 16)) ((q + 1) * (h * P.τ0 / 16))) :
    |rf_pr_dist γ i l u - rf_pr_dist γ i l c| ≤ P.ε / 8 := by
  have hτ0 : 0 < P.τ0 := div_pos hP.ε_pos hP.W_pos
  have hW := hP.W_pos
  have hε := hP.ε_pos
  have hh0 : h ≠ 0 := h0.ne'
  have hW0 : P.W ≠ 0 := hW.ne'
  have hWτ : P.W * P.τ0 = P.ε := by unfold rf_Par.τ0; field_simp
  have hhτ0 : 0 ≤ h * P.τ0 := by positivity
  -- points of the closed cell are within `h τ0/16` of each other
  have hcl : ∀ x ∈ Icc (q * (h * P.τ0 / 16)) ((q + 1) * (h * P.τ0 / 16)),
      ∀ y ∈ Icc (q * (h * P.τ0 / 16)) ((q + 1) * (h * P.τ0 / 16)), |x - y| ≤ h * P.τ0 / 16 := by
    intro x hx y hy
    have eL : ((q : ℝ) + 1) * (h * P.τ0 / 16) = q * (h * P.τ0 / 16) + h * P.τ0 / 16 := by ring
    rw [abs_sub_le_iff]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  -- the window of a central point `t` with height `H0 ≥ h` contains the closed cell
  have hwin : ∀ (t H0 : ℝ), t ∈ rf_cell P.τ0 h q → t ∈ rf_central P T → h ≤ H0 → H0 ≤ P.J →
      0 ≤ t - H0 * P.τ0 / 2 ∧ t + H0 * P.τ0 / 2 ≤ T ∧
      ∀ x ∈ Icc (q * (h * P.τ0 / 16)) ((q + 1) * (h * P.τ0 / 16)),
        x ∈ Icc (t - H0 * P.τ0 / 2) (t + H0 * P.τ0 / 2) := by
    intro t H0 ht htc hh hHJ
    have hHτ : h * P.τ0 ≤ H0 * P.τ0 := mul_le_mul_of_nonneg_right hh hτ0.le
    have hJτ : H0 * P.τ0 ≤ P.J * P.τ0 := mul_le_mul_of_nonneg_right hHJ hτ0.le
    have hJ0 : 0 ≤ P.J * P.τ0 := mul_nonneg (by linarith [hP.one_le_J]) hτ0.le
    refine ⟨by linarith [htc.1], by linarith [htc.2], fun x hx => ?_⟩
    have hxt := hcl x hx t (Ico_subset_Icc_self ht)
    rw [abs_sub_le_iff] at hxt
    simp only [Set.mem_Icc] at hxt ⊢
    constructor <;> linarith [hxt.1, hxt.2]
  obtain ⟨hw1, hw2, hwx⟩ := hwin s0 (H i s0) hs0 hs0c hHi (hH.range i hi s0 hs0c).2
  obtain ⟨vw1, vw2, vwx⟩ := hwin t' (H l t') ht' ht'c hHl (hH.range l hl t' ht'c).2
  have hcT : ∀ x ∈ Icc (q * (h * P.τ0 / 16)) ((q + 1) * (h * P.τ0 / 16)), x ∈ Icc 0 T := fun x hx =>
    ⟨le_trans hw1 (hwx x hx).1, le_trans (hwx x hx).2 hw2⟩
  -- the velocity variation over the cell (of `i` in the window of `s0`, of `l` in the window of `t'`)
  have hvi : ∀ x ∈ Icc (q * (h * P.τ0 / 16)) ((q + 1) * (h * P.τ0 / 16)),
      ‖(γ x i).2 - (γ t' i).2‖ ≤ P.W / (100 * h) := by
    intro x hx
    have h1 := rf_vel_osc hζ hP.ε_pos hsys i hw1 hw2 (hwx x hx) (hwx t' (Ico_subset_Icc_self ht'))
    refine h1.trans ((hH.osc i hi s0 hs0c).trans (div_le_div_of_nonneg_left hW.le (by linarith) ?_))
    linarith [(hH.range i hi s0 hs0c).2]
  have hvl : ∀ x ∈ Icc (q * (h * P.τ0 / 16)) ((q + 1) * (h * P.τ0 / 16)),
      ‖(γ x l).2 - (γ t' l).2‖ ≤ P.W / (100 * h) := by
    intro x hx
    have h1 := rf_vel_osc hζ hP.ε_pos hsys l vw1 vw2 (vwx x hx) (vwx t' (Ico_subset_Icc_self ht'))
    refine h1.trans ((hH.osc l hl t' ht'c).trans (div_le_div_of_nonneg_left hW.le (by linarith) ?_))
    linarith [(hH.range l hl t' ht'c).2]
  have hdv : ∀ x ∈ Icc (q * (h * P.τ0 / 16)) ((q + 1) * (h * P.τ0 / 16)),
      ‖(γ x i).2 - (γ x l).2‖ ≤ 102 / 100 * (P.W / h) := by
    intro x hx
    unfold rf_pr_dv at hv
    have hA := hvi x hx
    have hB := hvl x hx
    have h100 : P.W / (100 * h) = (P.W / h) / 100 := by ring
    have e : (γ x i).2 - (γ x l).2 =
        ((γ x i).2 - (γ t' i).2) - ((γ x l).2 - (γ t' l).2) + ((γ t' i).2 - (γ t' l).2) := by abel
    rw [e]
    have h3 := norm_add_le (((γ x i).2 - (γ t' i).2) - ((γ x l).2 - (γ t' l).2)) ((γ t' i).2 - (γ t' l).2)
    have h4 := norm_sub_le ((γ x i).2 - (γ t' i).2) ((γ x l).2 - (γ t' l).2)
    linarith
  -- the difference of positions is Lipschitz with constant `102/100 · W/h` on the cell
  have hder : ∀ x ∈ Icc (q * (h * P.τ0 / 16)) ((q + 1) * (h * P.τ0 / 16)),
      HasDerivWithinAt (fun v => (γ v i).1 - (γ v l).1) ((γ x i).2 - (γ x l).2)
        (Icc (q * (h * P.τ0 / 16)) ((q + 1) * (h * P.τ0 / 16))) x := fun x hx =>
    ((hsys.position i (Finset.mem_univ _) x (hcT x hx)).sub
      (hsys.position l (Finset.mem_univ _) x (hcT x hx))).mono (fun y hy => hcT y hy)
  have hconv : Convex ℝ (Icc (q * (h * P.τ0 / 16)) ((q + 1) * (h * P.τ0 / 16))) := convex_Icc _ _
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun v => (γ v i).1 - (γ v l).1) (f' := fun x => (γ x i).2 - (γ x l).2)
    (C := 102 / 100 * (P.W / h)) hder hdv hconv hc hu
  have hC0 : 0 ≤ 102 / 100 * (P.W / h) := by positivity
  have hnorm : ‖u - c‖ ≤ h * P.τ0 / 16 := by
    rw [Real.norm_eq_abs]; exact hcl u hu c hc
  have hmul := mul_le_mul_of_nonneg_left hnorm hC0
  have eCL : 102 / 100 * (P.W / h) * (h * P.τ0 / 16) = 102 / 1600 * (P.W * P.τ0) := by
    field_simp
    ring
  have h1 := abs_norm_sub_norm_le ((γ u i).1 - (γ u l).1) ((γ c i).1 - (γ c l).1)
  unfold rf_pr_dist
  linarith [h1, hmvt, hmul, eCL, hWτ, hε]

/-! ## Integration over the cells -/

/-- Integration of a step function of the cells against `f`. -/
lemma rf_pr_int_step {f : ℝ → ℝ} {α β τ0 h : ℝ} (hτ : 0 < h * τ0) (hαβ : α ≤ β)
    (hf : IntervalIntegrable f volume α β) (Q : Finset ℤ) (c : ℤ → ℝ) :
    (∫ u in α..β, f u * (∑ q ∈ Q, if u ∈ rf_cell τ0 h q then c q else 0)) =
      ∑ q ∈ Q, c q * (∫ u in rf_cell τ0 h q ∩ Icc α β, f u) := by
  have hfI : IntegrableOn f (Icc α β) := (intervalIntegrable_iff_integrableOn_Icc_of_le hαβ).1 hf
  have e : ∀ q : ℤ, (fun u => f u * (if u ∈ rf_cell τ0 h q then c q else 0)) =
      (rf_cell τ0 h q).indicator (fun u => c q * f u) := by
    intro q
    funext u
    by_cases hu : u ∈ rf_cell τ0 h q <;> simp [hu, Set.indicator, mul_comm]
  have hm : ∀ q : ℤ, MeasurableSet (rf_cell τ0 h q) := fun q => measurableSet_Ico
  have hint : ∀ q : ℤ, IntegrableOn (fun u => f u * (if u ∈ rf_cell τ0 h q then c q else 0)) (Icc α β) := by
    intro q
    rw [e q]
    exact (hfI.const_mul (c q)).indicator (hm q)
  have key : ∀ q : ℤ, (∫ u in Icc α β, f u * (if u ∈ rf_cell τ0 h q then c q else 0)) =
      c q * ∫ u in rf_cell τ0 h q ∩ Icc α β, f u := by
    intro q
    rw [e q, integral_indicator (hm q), Measure.restrict_restrict (hm q),
      integral_const_mul]
  rw [intervalIntegral.integral_of_le hαβ, ← integral_Icc_eq_integral_Ioc]
  simp_rw [Finset.mul_sum]
  rw [MeasureTheory.integral_finsetSum Q (fun q _ => hint q)]
  exact Finset.sum_congr rfl fun q _ => key q

/-- Point masses of a step function of the cells. -/
lemma rf_pr_E_step (τ0 h : ℝ) (E : Finset ℝ) (Q : Finset ℤ) (c : ℤ → ℝ) :
    (∑ τ ∈ E, ∑ q ∈ Q, if τ ∈ rf_cell τ0 h q then c q else 0) =
      ∑ q ∈ Q, c q * ((E.filter (fun τ => τ ∈ rf_cell τ0 h q)).card : ℝ) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  split_ifs <;> simp

/-! ## The tent bound for a short label -/

/-- The labels of the cell of a short label carry total weight `≤ 40 η/h²` (the tent of the short label). -/
lemma rf_pr_G_bound {ζ : ℝ → ℝ} {P : rf_Par} {A : Finset (Fin N)} {γ : ℝ → Config N} {T : ℝ} {H : Fin N → ℝ → ℝ}
    (hζ : Cutoff ζ) (hP : rf_ParOK P) (hsys : Sparse.IsSystem ζ P.ε Finset.univ 0 T γ (fun _ _ => 0))
    (hH : rf_Heights ζ P A γ T H) {i : Fin N} (hi : i ∈ A) {h : ℝ} (h0 : 0 < h) {q : ℤ}
    (hs : rf_isShort P A T H h i q) :
    ∑ l ∈ rf_pr_G P T A γ H h q i, P.lam * Sparse.mu (rf_pr_dist γ i l (q * (h * P.τ0 / 16)) / P.ε) ≤
      40 * P.eta / h ^ 2 := by
  unfold rf_isShort at hs
  obtain ⟨hiA, s0, hs0, hs0c, hHi, _, hHJ⟩ := hs
  have hτ0 : 0 < P.τ0 := div_pos hP.ε_pos hP.W_pos
  have hε := hP.ε_pos
  have hη := hP.eta_pos
  have hJ : h ≤ P.J := by linarith
  have hH1 := hH.range i hiA s0 hs0c
  have hT := hH.tent i hiA s0 hs0c
  unfold rf_tent at hT
  have hhτ0 : 0 ≤ h * P.τ0 := by positivity
  have hHτ : h * P.τ0 ≤ H i s0 * P.τ0 := mul_le_mul_of_nonneg_right hHi hτ0.le
  have hJτ : H i s0 * P.τ0 ≤ P.J * P.τ0 := mul_le_mul_of_nonneg_right hH1.2 hτ0.le
  have hJ0 : 0 ≤ P.J * P.τ0 := mul_nonneg (by linarith [hP.one_le_J]) hτ0.le
  have hHτpos : 0 ≤ H i s0 * P.τ0 := le_trans hhτ0 hHτ
  have eL : ((q : ℝ) + 1) * (h * P.τ0 / 16) = q * (h * P.τ0 / 16) + h * P.τ0 / 16 := by ring
  have hs0c1 : 3 * P.J * P.τ0 ≤ s0 := hs0c.1
  have hs0c2 : s0 ≤ T - 3 * P.J * P.τ0 := hs0c.2
  have hs0cell := hs0
  simp only [rf_cell, Set.mem_Ico] at hs0cell
  -- the window of the tent of `i` at `s0` lies in `[0,T]`
  have hsub : Icc (s0 - H i s0 * P.τ0) (s0 + H i s0 * P.τ0) ⊆ Icc 0 T := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  -- continuity of the row on `[0,T]`
  have hLc : ContinuousOn (fun u => rf_L P.ε A γ i u) (Icc 0 T) := by
    have h1 : ContinuousOn (fun u => (1 / P.lam) * (P.lam * rf_L P.ε A γ i u)) (Icc 0 T) :=
      continuousOn_const.mul (rf_pr_L_cont hP.ε_pos hsys i)
    refine h1.congr fun u _ => ?_
    have hlam : P.lam ≠ 0 := hP.lam_pos.ne'
    dsimp only
    rw [← mul_assoc, one_div_mul_cancel hlam, one_mul]
  -- the tent integrand
  set Hs := H i s0 with hHs
  set F : ℝ → ℝ := fun u => (Hs * P.τ0 - |s0 - u|) * rf_L P.ε A γ i u with hF
  have hFc : ContinuousOn F (Icc (s0 - Hs * P.τ0) (s0 + Hs * P.τ0)) := by
    refine ContinuousOn.mul ?_ (hLc.mono hsub)
    exact (continuousOn_const.sub (continuous_abs.comp (continuous_const.sub continuous_id)).continuousOn)
  have hFnn : ∀ u ∈ Icc (s0 - Hs * P.τ0) (s0 + Hs * P.τ0), 0 ≤ F u := by
    intro u hu
    have hab : |s0 - u| ≤ Hs * P.τ0 := abs_le.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩
    refine mul_nonneg (by linarith) ?_
    unfold rf_L
    exact Finset.sum_nonneg fun l _ => rf_pr_mu_nonneg hP _ _
  have hwl : s0 - Hs * P.τ0 ≤ s0 + Hs * P.τ0 := by linarith
  have hFwin : IntervalIntegrable F volume (s0 - Hs * P.τ0) (s0 + Hs * P.τ0) :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hwl]; exact hFc)
  -- the cell `[c0, d]` of `s0`
  have hcd : q * (h * P.τ0 / 16) ≤ (q + 1) * (h * P.τ0 / 16) := by linarith
  have hcellwin : s0 - Hs * P.τ0 ≤ q * (h * P.τ0 / 16) ∧ (q + 1) * (h * P.τ0 / 16) ≤ s0 + Hs * P.τ0 := by
    constructor <;> linarith [hs0cell.1, hs0cell.2]
  have hcellint : IntervalIntegrable F volume (q * (h * P.τ0 / 16)) ((q + 1) * (h * P.τ0 / 16)) :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hcd]; exact hFc.mono (Icc_subset_Icc hcellwin.1 hcellwin.2))
  have hmono : (∫ u in (q * (h * P.τ0 / 16))..((q + 1) * (h * P.τ0 / 16)), F u) ≤
      ∫ u in (s0 - Hs * P.τ0)..(s0 + Hs * P.τ0), F u :=
    intervalIntegral.integral_mono_interval hcellwin.1 hcd hcellwin.2
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => hFnn u (Ioc_subset_Icc_self hu))
      hFwin
  -- the lower bound on the cell
  set S : ℝ := ∑ l ∈ rf_pr_G P T A γ H h q i, Sparse.mu (rf_pr_dist γ i l (q * (h * P.τ0 / 16)) / P.ε) with hSdef
  have hc0mem : (q * (h * P.τ0 / 16)) ∈ Icc (q * (h * P.τ0 / 16)) ((q + 1) * (h * P.τ0 / 16)) :=
    ⟨le_refl _, by linarith⟩
  have hmu : ∀ l ∈ rf_pr_G P T A γ H h q i, ∀ u ∈ Icc (q * (h * P.τ0 / 16)) ((q + 1) * (h * P.τ0 / 16)),
      (1 / 2) * Sparse.mu (rf_pr_dist γ i l (q * (h * P.τ0 / 16)) / P.ε) ≤ Sparse.mu (rf_pr_dist γ i l u / P.ε) := by
    intro l hl u hu
    obtain ⟨hlE, t', ht', ht'c, hHl, hv⟩ := Finset.mem_filter.1 hl
    have hlA : l ∈ A := (Finset.mem_erase.1 hlE).2
    have hsep := rf_pr_sep hζ hP hsys hH hiA hlA h0 hJ hs0 hs0c hHi ht' ht'c hHl hv hu hc0mem
    have hx : 0 ≤ rf_pr_dist γ i l u / P.ε := div_nonneg (norm_nonneg _) hε.le
    have hy : 0 ≤ rf_pr_dist γ i l (q * (h * P.τ0 / 16)) / P.ε := div_nonneg (norm_nonneg _) hε.le
    have hratio : |rf_pr_dist γ i l u / P.ε - rf_pr_dist γ i l (q * (h * P.τ0 / 16)) / P.ε| ≤ 1 / 8 := by
      rw [← sub_div, abs_div, abs_of_pos hε, div_le_iff₀ hε]
      linarith
    have := (rf_pr_mu_two hx hy hratio).2
    linarith
  have hLlow : ∀ u ∈ Icc (q * (h * P.τ0 / 16)) ((q + 1) * (h * P.τ0 / 16)),
      (1 / 2) * S ≤ rf_L P.ε A γ i u := by
    intro u hu
    unfold rf_L
    calc (1 / 2) * S = ∑ l ∈ rf_pr_G P T A γ H h q i, (1 / 2) * Sparse.mu (rf_pr_dist γ i l (q * (h * P.τ0 / 16)) / P.ε) := by
          rw [hSdef, Finset.mul_sum]
      _ ≤ ∑ l ∈ rf_pr_G P T A γ H h q i, Sparse.mu (rf_pr_dist γ i l u / P.ε) :=
          Finset.sum_le_sum fun l hl => hmu l hl u hu
      _ ≤ ∑ l ∈ (A.erase i), Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun l _ _ => rf_pr_mu_nonneg hP _ _)
  set κ : ℝ := (15 / 16) * (h * P.τ0) * ((1 / 2) * S) with hκ
  have hκnn : 0 ≤ (1 / 2) * S := by
    rw [hSdef]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun l _ => rf_pr_mu_nonneg hP _ _)
  have hκle : ∀ u ∈ Icc (q * (h * P.τ0 / 16)) ((q + 1) * (h * P.τ0 / 16)), κ ≤ F u := by
    intro u hu
    have hus : |s0 - u| ≤ h * P.τ0 / 16 := by
      rw [abs_sub_le_iff]
      constructor <;> linarith [hu.1, hu.2, hs0cell.1, hs0cell.2, eL]
    have hA : (15 / 16) * (h * P.τ0) ≤ Hs * P.τ0 - |s0 - u| := by
      linarith
    have hAnn : 0 ≤ Hs * P.τ0 - |s0 - u| := by linarith
    exact mul_le_mul hA (hLlow u hu) hκnn hAnn
  have hint_low : (∫ u in (q * (h * P.τ0 / 16))..((q + 1) * (h * P.τ0 / 16)), κ) ≤
      ∫ u in (q * (h * P.τ0 / 16))..((q + 1) * (h * P.τ0 / 16)), F u :=
    intervalIntegral.integral_mono_on hcd intervalIntegrable_const hcellint hκle
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint_low
  have hLcell : ((q + 1) * (h * P.τ0 / 16)) - q * (h * P.τ0 / 16) = h * P.τ0 / 16 := by ring
  rw [hLcell] at hint_low
  -- the tent bound at `s0`
  have hlam0 : 0 ≤ P.lam := hP.lam_pos.le
  have hcoef : 0 ≤ P.lam / P.τ0 ^ 2 := by positivity
  have hT' : P.lam / P.τ0 ^ 2 * (∫ u in (s0 - Hs * P.τ0)..(s0 + Hs * P.τ0), F u) ≤ P.eta := hT
  have hT2 := mul_le_mul_of_nonneg_left (le_trans hint_low hmono) hcoef
  have hfin : P.lam * S * (15 / 512) * h ^ 2 ≤ P.eta := by
    have e : P.lam / P.τ0 ^ 2 * (κ * (h * P.τ0 / 16)) = P.lam * S * (15 / 512) * h ^ 2 := by
      rw [hκ]; field_simp; ring
    linarith [hT2, hT', e]
  rw [← Finset.mul_sum, ← hSdef, le_div_iff₀ (by positivity)]
  linarith [hfin, hη]

lemma rf_pr_c1_le {ζ : ℝ → ℝ} {P : rf_Par} {A : Finset (Fin N)} {γ : ℝ → Config N} {T : ℝ} {H : Fin N → ℝ → ℝ}
    (hζ : Cutoff ζ) (hP : rf_ParOK P) (hsys : Sparse.IsSystem ζ P.ε Finset.univ 0 T γ (fun _ _ => 0))
    (hH : rf_Heights ζ P A γ T H) {i : Fin N} (hi : i ∈ A) {h : ℝ} (h0 : 0 < h) (q : ℤ) :
    rf_pr_c1 P T A γ H h q i ≤ if rf_isShort P A T H h i q then 80 * P.eta / h ^ 2 else 0 := by
  unfold rf_pr_c1
  split_ifs with hs
  · have e : ∑ l ∈ rf_pr_G P T A γ H h q i, 2 * P.lam * Sparse.mu (rf_pr_dist γ i l (q * (h * P.τ0 / 16)) / P.ε) =
        2 * ∑ l ∈ rf_pr_G P T A γ H h q i, P.lam * Sparse.mu (rf_pr_dist γ i l (q * (h * P.τ0 / 16)) / P.ε) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [e]
    have := rf_pr_G_bound hζ hP hsys hH hi h0 hs
    have e2 : 80 * P.eta / h ^ 2 = 2 * (40 * P.eta / h ^ 2) := by ring
    rw [e2]
    linarith
  · exact le_rfl

/-- Nonnegativity of the charge of a cell. -/
lemma rf_pr_nu_nonneg {α β h τ0 : ℝ} (hαβ : α ≤ β) {f : ℝ → ℝ} (hf0 : ∀ u, 0 ≤ f u) (q : ℤ) (E : Finset ℝ) :
    0 ≤ rf_nu α β h τ0 q f E := by
  unfold rf_nu
  refine add_nonneg (setIntegral_nonneg (measurableSet_Ico.inter measurableSet_Icc) fun u _ => hf0 u) ?_
  exact Nat.cast_nonneg _

/-- The cell index of a point of `[α,β]` lies in the cells of scale `h` meeting `[α,β]`. -/
lemma rf_pr_step_eq {τ0 h α β s : ℝ} (hτ : 0 < h * τ0) (hs : s ∈ Icc α β) (c : ℤ → ℝ) :
    (∑ q ∈ rf_pr_Q τ0 h α β, if s ∈ rf_cell τ0 h q then c q else 0) = c (rf_pr_cell τ0 h s) := by
  have hmem : rf_pr_cell τ0 h s ∈ rf_pr_Q τ0 h α β := by
    unfold rf_pr_Q
    rw [Finset.mem_Icc]
    have hpos : 0 < h * τ0 / 16 := by positivity
    constructor
    · unfold rf_pr_cell
      exact Int.floor_mono (div_le_div_of_nonneg_right hs.1 hpos.le)
    · unfold rf_pr_cell
      exact Int.floor_mono (div_le_div_of_nonneg_right hs.2 hpos.le)
  rw [Finset.sum_eq_single_of_mem _ hmem]
  · simp [rf_pr_mem_cell hτ]
  · intro q _ hq
    have hnot : s ∉ rf_cell τ0 h q := by
      intro hsq
      apply hq
      have hpos : 0 < h * τ0 / 16 := by positivity
      have hfl : rf_pr_cell τ0 h s = q := by
        unfold rf_pr_cell
        rw [Int.floor_eq_iff]
        obtain ⟨hA1, hA2⟩ := hsq
        constructor
        · rw [le_div_iff₀ hpos]; linarith
        · rw [div_lt_iff₀ hpos]; linarith
      exact hfl.symm
    simp [hnot]

/-- A class-2 coefficient has a witness for `i`. -/
lemma rf_pr_c2_wit {P : rf_Par} {A : Finset (Fin N)} {γ : ℝ → Config N} {T : ℝ} {H : Fin N → ℝ → ℝ}
    {h : ℝ} {q : ℤ} {i : Fin N} (hc : rf_pr_c2 P T A γ H h q i ≠ 0) :
    ∃ t ∈ rf_cell P.τ0 h q, t ∈ rf_central P T ∧ h ≤ H i t := by
  obtain ⟨l, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  split_ifs at hne with hcond
  · obtain ⟨_, hG⟩ := hcond
    unfold rf_pr_G at hG
    obtain ⟨_, t, ht, htc, hHt, _⟩ := Finset.mem_filter.1 hG
    exact ⟨t, ht, htc, hHt⟩
  · exact absurd rfl hne

/-- The sum of the class-2 coefficients of a cell over `i` is bounded by the number of short labels in the cell. -/
lemma rf_pr_c2_sum {ζ : ℝ → ℝ} {P : rf_Par} {A : Finset (Fin N)} {γ : ℝ → Config N} {T : ℝ} {H : Fin N → ℝ → ℝ}
    (hζ : Cutoff ζ) (hP : rf_ParOK P) (hsys : Sparse.IsSystem ζ P.ε Finset.univ 0 T γ (fun _ _ => 0))
    (hH : rf_Heights ζ P A γ T H) {h : ℝ} (h0 : 0 < h) (q : ℤ) :
    ∑ i ∈ A, rf_pr_c2 P T A γ H h q i ≤
      ∑ l ∈ A, if rf_isShort P A T H h l q then 80 * P.eta / h ^ 2 else 0 := by
  unfold rf_pr_c2
  have hself : ∀ i ∈ A, (if rf_isShort P A T H h i q ∧ i ∈ rf_pr_G P T A γ H h q i then
      2 * P.lam * Sparse.mu (rf_pr_dist γ i i (q * (h * P.τ0 / 16)) / P.ε) else 0) = 0 := by
    intro i _
    rw [if_neg]
    intro hG
    have h2 := hG.2
    unfold rf_pr_G at h2
    exact (Finset.mem_erase.1 (Finset.mem_filter.1 h2).1).1 rfl
  have e1 : ∀ i ∈ A, (∑ l ∈ A.erase i, if rf_isShort P A T H h l q ∧ i ∈ rf_pr_G P T A γ H h q l then
      2 * P.lam * Sparse.mu (rf_pr_dist γ i l (q * (h * P.τ0 / 16)) / P.ε) else 0) =
      ∑ l ∈ A, if rf_isShort P A T H h l q ∧ i ∈ rf_pr_G P T A γ H h q l then
      2 * P.lam * Sparse.mu (rf_pr_dist γ i l (q * (h * P.τ0 / 16)) / P.ε) else 0 := by
    intro i hi
    exact Finset.sum_erase _ (f := fun l => if rf_isShort P A T H h l q ∧ i ∈ rf_pr_G P T A γ H h q l then
      2 * P.lam * Sparse.mu (rf_pr_dist γ i l (q * (h * P.τ0 / 16)) / P.ε) else 0) (hself i hi)
  rw [Finset.sum_congr rfl e1, Finset.sum_comm]
  refine Finset.sum_le_sum fun l _ => ?_
  by_cases hs : rf_isShort P A T H h l q
  · have hlA : l ∈ A := hs.1
    have hsub : rf_pr_G P T A γ H h q l ⊆ A := fun m hm => (Finset.mem_erase.1 (Finset.mem_filter.1 hm).1).2
    have e2 : ∑ i ∈ A, (if rf_isShort P A T H h l q ∧ i ∈ rf_pr_G P T A γ H h q l then
        2 * P.lam * Sparse.mu (rf_pr_dist γ i l (q * (h * P.τ0 / 16)) / P.ε) else 0) =
        2 * ∑ i ∈ rf_pr_G P T A γ H h q l, P.lam * Sparse.mu (rf_pr_dist γ l i (q * (h * P.τ0 / 16)) / P.ε) := by
      simp only [hs, true_and]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold rf_pr_dist
      rw [norm_sub_rev]; ring
    have hG := rf_pr_G_bound hζ hP hsys hH hlA h0 hs
    have e3 : 80 * P.eta / h ^ 2 = 2 * (40 * P.eta / h ^ 2) := by ring
    rw [e2, if_pos hs, e3]
    exact mul_le_mul_of_nonneg_left hG (by norm_num)
  · simp [hs]

/-- The class-3 coefficients over the cells `Q` and the labels are bounded by the number of kinetic instances. -/
lemma rf_pr_c3_sum {P : rf_Par} {A : Finset (Fin N)} {γ : ℝ → Config N} {T : ℝ} {H : Fin N → ℝ → ℝ}
    (hP : rf_ParOK P) {h R X : ℝ} (hR : 0 < R) (Q : Finset ℤ)
    (hcount : ∀ S : Finset (Fin N × Fin N × ℤ), (∀ p ∈ S, rf_isKin P A γ T H h R p.1 p.2.1 p.2.2) →
      (S.card : ℝ) ≤ X) :
    ∑ i ∈ A, ∑ q ∈ Q, rf_pr_c3 P T A γ H h R q i ≤ 2 * P.lam / R * X := by
  have e1 : ∀ i ∈ A, ∀ q : ℤ, (∑ l ∈ A.erase i, if rf_isKin P A γ T H h R i l q then 2 * P.lam / R else 0) =
      ∑ l ∈ A, if rf_isKin P A γ T H h R i l q then 2 * P.lam / R else 0 := by
    intro i _ q
    refine Finset.sum_erase _ (f := fun l => if rf_isKin P A γ T H h R i l q then 2 * P.lam / R else 0) ?_
    rw [if_neg]
    intro hk
    exact hk.2.2.1 rfl
  unfold rf_pr_c3
  rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun q _ => e1 i hi q]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm]
  have hprod : ∑ i ∈ A, ∑ l ∈ A, ∑ q ∈ Q, (if rf_isKin P A γ T H h R i l q then 2 * P.lam / R else 0) =
      ∑ p ∈ A ×ˢ (A ×ˢ Q), (if rf_isKin P A γ T H h R p.1 p.2.1 p.2.2 then 2 * P.lam / R else 0) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_product]
  rw [hprod, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc := hcount ((A ×ˢ (A ×ˢ Q)).filter fun p => rf_isKin P A γ T H h R p.1 p.2.1 p.2.2)
    (fun p hp => (Finset.mem_filter.1 hp).2)
  have hc0 : (0 : ℝ) ≤ 2 * P.lam / R := by
    have := hP.lam_pos
    positivity
  rw [mul_comm (2 * P.lam / R) X]
  exact mul_le_mul_of_nonneg_right hc hc0

end ChaosF.Proofs
