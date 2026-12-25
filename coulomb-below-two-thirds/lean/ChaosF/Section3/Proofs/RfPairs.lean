module

public import ChaosF.Section3.Proofs.RfPairsP

/-! # Part F, Section 3: `rf_pairsStmt` from the pointwise estimate (FILE RfPairs, prefix `rf_pr_`)

Integration over the cells and the count sums; the pointwise estimate `rf_pr_point` is taken from RfPairsA. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 S3.Entries MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- Interval integrability of `f` times a finite sum of cell indicators. -/
lemma rf_pr_ite_intble {f : ℝ → ℝ} {α β τ0 h : ℝ} (hτ : 0 < h * τ0) (hαβ : α ≤ β)
    (hf : IntervalIntegrable f volume α β) (Q : Finset ℤ) (c : ℤ → ℝ) :
    IntervalIntegrable (fun u => f u * (∑ q ∈ Q, if u ∈ rf_cell τ0 h q then c q else 0)) volume α β := by
  have hfI : IntegrableOn f (Icc α β) := (intervalIntegrable_iff_integrableOn_Icc_of_le hαβ).1 hf
  have hm : ∀ q : ℤ, MeasurableSet (rf_cell τ0 h q) := fun q => measurableSet_Ico
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hαβ]
  simp_rw [Finset.mul_sum]
  refine integrable_finsetSum _ fun q _ => ?_
  have e : (fun u => f u * (if u ∈ rf_cell τ0 h q then c q else 0)) =
      (rf_cell τ0 h q).indicator (fun u => c q * f u) := by
    funext u
    by_cases hu : u ∈ rf_cell τ0 h q <;> simp [hu, Set.indicator, mul_comm]
  rw [e]
  exact (hfI.const_mul (c q)).indicator (hm q)

/-- A finite family of cell sums, with the integrability of the product. -/
lemma rf_pr_gen_intble {f : ℝ → ℝ} {α β τ0 : ℝ} {ι : Type*} (J : Finset ι) (h : ι → ℝ) (c : ι → ℤ → ℝ)
    (hτ : ∀ j ∈ J, 0 < h j * τ0) (hαβ : α ≤ β) (hf : IntervalIntegrable f volume α β) :
    IntervalIntegrable (fun u => f u * (∑ j ∈ J, ∑ q ∈ rf_pr_Q τ0 (h j) α β,
      if u ∈ rf_cell τ0 (h j) q then c j q else 0)) volume α β := by
  have hs : ∀ u, f u * (∑ j ∈ J, ∑ q ∈ rf_pr_Q τ0 (h j) α β, if u ∈ rf_cell τ0 (h j) q then c j q else 0) =
      ∑ j ∈ J, f u * (∑ q ∈ rf_pr_Q τ0 (h j) α β, if u ∈ rf_cell τ0 (h j) q then c j q else 0) :=
    fun u => Finset.mul_sum _ _ _
  simp only [hs]
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hαβ]
  refine integrable_finsetSum _ fun j hj => ?_
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hαβ).1
    (rf_pr_ite_intble (hτ j hj) hαβ hf _ _)

/-- Integral of `f` times a finite family of cell sums. -/
lemma rf_pr_gen_int {f : ℝ → ℝ} {α β τ0 : ℝ} {ι : Type*} (J : Finset ι) (h : ι → ℝ) (c : ι → ℤ → ℝ)
    (hτ : ∀ j ∈ J, 0 < h j * τ0) (hαβ : α ≤ β) (hf : IntervalIntegrable f volume α β) :
    (∫ u in α..β, f u * (∑ j ∈ J, ∑ q ∈ rf_pr_Q τ0 (h j) α β,
      if u ∈ rf_cell τ0 (h j) q then c j q else 0)) =
      ∑ j ∈ J, ∑ q ∈ rf_pr_Q τ0 (h j) α β, c j q * (∫ u in rf_cell τ0 (h j) q ∩ Icc α β, f u) := by
  have hs : ∀ u, f u * (∑ j ∈ J, ∑ q ∈ rf_pr_Q τ0 (h j) α β, if u ∈ rf_cell τ0 (h j) q then c j q else 0) =
      ∑ j ∈ J, f u * (∑ q ∈ rf_pr_Q τ0 (h j) α β, if u ∈ rf_cell τ0 (h j) q then c j q else 0) :=
    fun u => Finset.mul_sum _ _ _
  simp only [hs]
  rw [intervalIntegral.integral_finsetSum]
  · exact Finset.sum_congr rfl fun j hj => rf_pr_int_step (hτ j hj) hαβ hf _ _
  · intro j hj
    exact rf_pr_ite_intble (hτ j hj) hαβ hf _ _

/-- Point masses of a finite family of cell sums. -/
lemma rf_pr_gen_E {τ0 α β : ℝ} {ι : Type*} (J : Finset ι) (h : ι → ℝ) (c : ι → ℤ → ℝ) (E : Finset ℝ) :
    (∑ τ ∈ E, ∑ j ∈ J, ∑ q ∈ rf_pr_Q τ0 (h j) α β, if τ ∈ rf_cell τ0 (h j) q then c j q else 0) =
      ∑ j ∈ J, ∑ q ∈ rf_pr_Q τ0 (h j) α β, c j q * ((E.filter (fun τ => τ ∈ rf_cell τ0 (h j) q)).card : ℝ) := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => rf_pr_E_step τ0 (h j) E _ (c j)

/-- The class-1/2 part of the pointwise bound (sum over the cells of scale `2^j`). -/
noncomputable def rf_pr_X (P : rf_Par) (T : ℝ) (A : Finset (Fin N)) (γ : ℝ → Config N) (H : Fin N → ℝ → ℝ)
    (K : ℕ) (α β : ℝ) (i : Fin N) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (K + 1), ∑ q ∈ rf_pr_Q P.τ0 ((2 : ℝ) ^ j) α β,
    if u ∈ rf_cell P.τ0 ((2 : ℝ) ^ j) q then
      rf_pr_c1 P T A γ H ((2 : ℝ) ^ j) q i + rf_pr_c2 P T A γ H ((2 : ℝ) ^ j) q i else 0

/-- The class-3 part of the pointwise bound (sum over the scales `2^a`, `a ∈ [-K,K]`, and `R = 2^b`). -/
noncomputable def rf_pr_Y (P : rf_Par) (T : ℝ) (A : Finset (Fin N)) (γ : ℝ → Config N) (H : Fin N → ℝ → ℝ)
    (K : ℕ) (α β : ℝ) (i : Fin N) (u : ℝ) : ℝ :=
  ∑ p ∈ Finset.Icc (-(K : ℤ)) K ×ˢ Finset.range (K + 1), ∑ q ∈ rf_pr_Q P.τ0 ((2 : ℝ) ^ p.1) α β,
    if u ∈ rf_cell P.τ0 ((2 : ℝ) ^ p.1) q then rf_pr_c3 P T A γ H ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) q i else 0

lemma rf_pr_c2_nonneg {P : rf_Par} {A : Finset (Fin N)} {γ : ℝ → Config N} {T : ℝ} {H : Fin N → ℝ → ℝ}
    (hP : rf_ParOK P) {h : ℝ} {q : ℤ} {i : Fin N} : 0 ≤ rf_pr_c2 P T A γ H h q i := by
  unfold rf_pr_c2
  refine Finset.sum_nonneg fun l _ => ?_
  split_ifs
  · have := hP.lam_pos
    have := rf_pr_mu_nonneg hP (γ (q * (h * P.τ0 / 16)) i).1 (γ (q * (h * P.τ0 / 16)) l).1
    unfold rf_pr_dist
    positivity
  · exact le_rfl

lemma rf_pr_c3_nonneg {P : rf_Par} {A : Finset (Fin N)} {γ : ℝ → Config N} {T : ℝ} {H : Fin N → ℝ → ℝ}
    (hP : rf_ParOK P) {h R : ℝ} (hR : 0 < R) {q : ℤ} {i : Fin N} : 0 ≤ rf_pr_c3 P T A γ H h R q i := by
  unfold rf_pr_c3
  refine Finset.sum_nonneg fun l _ => ?_
  split_ifs
  · have := hP.lam_pos
    positivity
  · exact le_rfl

/-- The integrated bound for one label `i ∈ A`. -/
lemma rf_pr_integ_i {ζ : ℝ → ℝ} {P : rf_Par} {A : Finset (Fin N)} {γ : ℝ → Config N} {T : ℝ} {H : Fin N → ℝ → ℝ}
    {B : rf_Box} {J0 k C1 Ea ev Xm : ℝ} {K : ℕ}
    (hζ : Cutoff ζ) (hN : rf_Num N P B J0 k C1 Ea ev Xm K)
    (hsys : Sparse.IsSystem ζ P.ε Finset.univ 0 T γ (fun _ _ => 0)) (hH : rf_Heights ζ P A γ T H)
    (hX : ∀ i, ∀ u ∈ Icc 0 T, ‖γ u i‖ ≤ Xm) {i : Fin N} (hi : i ∈ A) {α β : ℝ} (hαβ : α ≤ β)
    (hα : 3 * P.J * P.τ0 ≤ α) (hβ : β ≤ T - 3 * P.J * P.τ0) {E : Finset ℝ} (hE : ∀ τ ∈ E, τ ∈ Icc α β)
    {g : ℝ → ℝ} (hg0 : ∀ u, 0 ≤ g u) (hgi : IntervalIntegrable g volume α β) :
    (∫ u in α..β, P.lam * rf_L P.ε A γ i u * g u) + (∑ τ ∈ E, P.lam * rf_L P.ε A γ i τ) ≤
      8 * P.eta / P.J ^ 2 * ((∫ u in α..β, g u) + (E.card : ℝ)) +
        ((∑ j ∈ Finset.range (K + 1), ∑ q ∈ rf_pr_Q P.τ0 ((2 : ℝ) ^ j) α β,
          (rf_pr_c1 P T A γ H ((2 : ℝ) ^ j) q i + rf_pr_c2 P T A γ H ((2 : ℝ) ^ j) q i) *
            rf_nu α β ((2 : ℝ) ^ j) P.τ0 q g E) +
        ∑ p ∈ Finset.Icc (-(K : ℤ)) K ×ˢ Finset.range (K + 1), ∑ q ∈ rf_pr_Q P.τ0 ((2 : ℝ) ^ p.1) α β,
          rf_pr_c3 P T A γ H ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) q i * rf_nu α β ((2 : ℝ) ^ p.1) P.τ0 q g E) := by
  have hP := hN.par
  have hτ0 : 0 < P.τ0 := div_pos hP.ε_pos hP.W_pos
  have h3 : 0 ≤ 3 * P.J * P.τ0 := mul_nonneg (mul_nonneg (by norm_num) (by linarith [hP.one_le_J])) hτ0.le
  have hsub : Icc α β ⊆ Icc 0 T := fun s hs =>
    ⟨le_trans h3 (hα.trans hs.1), by linarith [hs.2]⟩
  have hpt : ∀ s ∈ Icc α β, P.lam * rf_L P.ε A γ i s ≤
      8 * P.eta / P.J ^ 2 + (rf_pr_X P T A γ H K α β i s + rf_pr_Y P T A γ H K α β i s) := by
    intro s hs
    have hsc : s ∈ rf_central P T := ⟨hα.trans hs.1, hs.2.trans hβ⟩
    have h1 := rf_pr_point hζ hN hsys hH hX hi hsc
    have e1 : (∑ a ∈ Finset.range (K + 1), (rf_pr_c1 P T A γ H ((2 : ℝ) ^ a) (rf_pr_cell P.τ0 ((2 : ℝ) ^ a) s) i +
          rf_pr_c2 P T A γ H ((2 : ℝ) ^ a) (rf_pr_cell P.τ0 ((2 : ℝ) ^ a) s) i)) =
        ∑ a ∈ Finset.range (K + 1), ∑ q ∈ rf_pr_Q P.τ0 ((2 : ℝ) ^ a) α β,
          if s ∈ rf_cell P.τ0 ((2 : ℝ) ^ a) q then
            rf_pr_c1 P T A γ H ((2 : ℝ) ^ a) q i + rf_pr_c2 P T A γ H ((2 : ℝ) ^ a) q i else 0 :=
      Finset.sum_congr rfl fun a _ => (rf_pr_step_eq (mul_pos (by positivity : (0:ℝ) < (2:ℝ) ^ a) hτ0) hs
        (fun q => rf_pr_c1 P T A γ H ((2 : ℝ) ^ a) q i + rf_pr_c2 P T A γ H ((2 : ℝ) ^ a) q i)).symm
    have e2 : (∑ a ∈ Finset.Icc (-(K : ℤ)) K, ∑ b ∈ Finset.range (K + 1),
          rf_pr_c3 P T A γ H ((2 : ℝ) ^ a) ((2 : ℝ) ^ b) (rf_pr_cell P.τ0 ((2 : ℝ) ^ a) s) i) =
        ∑ p ∈ Finset.Icc (-(K : ℤ)) K ×ˢ Finset.range (K + 1), ∑ q ∈ rf_pr_Q P.τ0 ((2 : ℝ) ^ p.1) α β,
          if s ∈ rf_cell P.τ0 ((2 : ℝ) ^ p.1) q then rf_pr_c3 P T A γ H ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) q i
          else 0 := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      exact (rf_pr_step_eq (mul_pos (by positivity : (0:ℝ) < (2:ℝ) ^ a) hτ0) hs
        (fun q => rf_pr_c3 P T A γ H ((2 : ℝ) ^ a) ((2 : ℝ) ^ b) q i)).symm
    unfold rf_pr_X rf_pr_Y
    rw [← e1, ← e2]
    exact h1
  have hLc : ContinuousOn (fun u => P.lam * rf_L P.ε A γ i u) (uIcc α β) := by
    rw [uIcc_of_le hαβ]; exact (rf_pr_L_cont hP.ε_pos hsys i).mono hsub
  have hLf : IntervalIntegrable (fun u => P.lam * rf_L P.ε A γ i u * g u) volume α β := by
    have := hgi.mul_continuousOn hLc
    convert this using 1
    funext u; ring
  have hXi : IntervalIntegrable (fun u => g u * rf_pr_X P T A γ H K α β i u) volume α β :=
    rf_pr_gen_intble (f := g) (Finset.range (K + 1)) (fun j => (2 : ℝ) ^ j)
      (fun j q => rf_pr_c1 P T A γ H ((2 : ℝ) ^ j) q i + rf_pr_c2 P T A γ H ((2 : ℝ) ^ j) q i)
      (fun j _ => mul_pos (pow_pos (by norm_num) j) hτ0) hαβ hgi
  have hYi : IntervalIntegrable (fun u => g u * rf_pr_Y P T A γ H K α β i u) volume α β :=
    rf_pr_gen_intble (f := g) (Finset.Icc (-(K : ℤ)) K ×ˢ Finset.range (K + 1)) (fun p => (2 : ℝ) ^ p.1)
      (fun p q => rf_pr_c3 P T A γ H ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) q i)
      (fun p _ => mul_pos (zpow_pos (by norm_num) p.1) hτ0) hαβ hgi
  set c0 : ℝ := 8 * P.eta / P.J ^ 2 with hc0
  have hG : (∫ u in α..β, (c0 + (rf_pr_X P T A γ H K α β i u + rf_pr_Y P T A γ H K α β i u)) * g u) =
      c0 * (∫ u in α..β, g u) + ((∫ u in α..β, g u * rf_pr_X P T A γ H K α β i u) +
        (∫ u in α..β, g u * rf_pr_Y P T A γ H K α β i u)) := by
    have e : ∀ u, (c0 + (rf_pr_X P T A γ H K α β i u + rf_pr_Y P T A γ H K α β i u)) * g u =
        c0 * g u + (g u * rf_pr_X P T A γ H K α β i u + g u * rf_pr_Y P T A γ H K α β i u) :=
      fun u => by ring
    simp only [e]
    rw [intervalIntegral.integral_add ((hgi.const_mul c0)) (hXi.add hYi),
      intervalIntegral.integral_add hXi hYi, intervalIntegral.integral_const_mul]
  have hGi : IntervalIntegrable (fun u => (c0 + (rf_pr_X P T A γ H K α β i u +
      rf_pr_Y P T A γ H K α β i u)) * g u) volume α β := by
    convert ((hgi.const_mul c0).add (hXi.add hYi)) using 1
    funext u; ring
  have hI : (∫ u in α..β, P.lam * rf_L P.ε A γ i u * g u) ≤
      ∫ u in α..β, (c0 + (rf_pr_X P T A γ H K α β i u + rf_pr_Y P T A γ H K α β i u)) * g u :=
    intervalIntegral.integral_mono_on hαβ hLf hGi fun u hu =>
      mul_le_mul_of_nonneg_right (hpt u hu) (hg0 u)
  have hE' : (∑ τ ∈ E, P.lam * rf_L P.ε A γ i τ) ≤
      (E.card : ℝ) * c0 + ((∑ τ ∈ E, rf_pr_X P T A γ H K α β i τ) + (∑ τ ∈ E, rf_pr_Y P T A γ H K α β i τ)) := by
    have := Finset.sum_le_sum fun τ hτ => hpt τ (hE τ hτ)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at this
    linarith
  have hgX : (∫ u in α..β, g u * rf_pr_X P T A γ H K α β i u) =
      ∑ j ∈ Finset.range (K + 1), ∑ q ∈ rf_pr_Q P.τ0 ((2 : ℝ) ^ j) α β,
        (rf_pr_c1 P T A γ H ((2 : ℝ) ^ j) q i + rf_pr_c2 P T A γ H ((2 : ℝ) ^ j) q i) *
          (∫ u in rf_cell P.τ0 ((2 : ℝ) ^ j) q ∩ Icc α β, g u) :=
    rf_pr_gen_int (f := g) (α := α) (β := β) (τ0 := P.τ0) (Finset.range (K + 1))
    (fun j => (2 : ℝ) ^ j) (fun j q => rf_pr_c1 P T A γ H ((2 : ℝ) ^ j) q i + rf_pr_c2 P T A γ H ((2 : ℝ) ^ j) q i)
    (fun j _ => mul_pos (pow_pos (by norm_num) j) hτ0) hαβ hgi
  have hgY : (∫ u in α..β, g u * rf_pr_Y P T A γ H K α β i u) =
      ∑ p ∈ Finset.Icc (-(K : ℤ)) K ×ˢ Finset.range (K + 1), ∑ q ∈ rf_pr_Q P.τ0 ((2 : ℝ) ^ p.1) α β,
        rf_pr_c3 P T A γ H ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) q i *
          (∫ u in rf_cell P.τ0 ((2 : ℝ) ^ p.1) q ∩ Icc α β, g u) :=
    rf_pr_gen_int (f := g) (α := α) (β := β) (τ0 := P.τ0)
    (Finset.Icc (-(K : ℤ)) K ×ˢ Finset.range (K + 1)) (fun p => (2 : ℝ) ^ p.1)
    (fun p q => rf_pr_c3 P T A γ H ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) q i)
    (fun p _ => mul_pos (zpow_pos (by norm_num) p.1) hτ0) hαβ hgi
  have hEX : (∑ τ ∈ E, rf_pr_X P T A γ H K α β i τ) =
      ∑ j ∈ Finset.range (K + 1), ∑ q ∈ rf_pr_Q P.τ0 ((2 : ℝ) ^ j) α β,
        (rf_pr_c1 P T A γ H ((2 : ℝ) ^ j) q i + rf_pr_c2 P T A γ H ((2 : ℝ) ^ j) q i) *
          ((E.filter (fun τ => τ ∈ rf_cell P.τ0 ((2 : ℝ) ^ j) q)).card : ℝ) :=
    rf_pr_gen_E (τ0 := P.τ0) (α := α) (β := β) (Finset.range (K + 1)) (fun j => (2 : ℝ) ^ j)
      (fun j q => rf_pr_c1 P T A γ H ((2 : ℝ) ^ j) q i + rf_pr_c2 P T A γ H ((2 : ℝ) ^ j) q i) E
  have hEY : (∑ τ ∈ E, rf_pr_Y P T A γ H K α β i τ) =
      ∑ p ∈ Finset.Icc (-(K : ℤ)) K ×ˢ Finset.range (K + 1), ∑ q ∈ rf_pr_Q P.τ0 ((2 : ℝ) ^ p.1) α β,
        rf_pr_c3 P T A γ H ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) q i *
          ((E.filter (fun τ => τ ∈ rf_cell P.τ0 ((2 : ℝ) ^ p.1) q)).card : ℝ) :=
    rf_pr_gen_E (τ0 := P.τ0) (α := α) (β := β) (Finset.Icc (-(K : ℤ)) K ×ˢ Finset.range (K + 1))
      (fun p => (2 : ℝ) ^ p.1) (fun p q => rf_pr_c3 P T A γ H ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) q i) E
  have hrf : (∑ j ∈ Finset.range (K + 1), ∑ q ∈ rf_pr_Q P.τ0 ((2 : ℝ) ^ j) α β,
        (rf_pr_c1 P T A γ H ((2 : ℝ) ^ j) q i + rf_pr_c2 P T A γ H ((2 : ℝ) ^ j) q i) *
          rf_nu α β ((2 : ℝ) ^ j) P.τ0 q g E) =
      (∑ j ∈ Finset.range (K + 1), ∑ q ∈ rf_pr_Q P.τ0 ((2 : ℝ) ^ j) α β,
        (rf_pr_c1 P T A γ H ((2 : ℝ) ^ j) q i + rf_pr_c2 P T A γ H ((2 : ℝ) ^ j) q i) *
          (∫ u in rf_cell P.τ0 ((2 : ℝ) ^ j) q ∩ Icc α β, g u)) +
      (∑ j ∈ Finset.range (K + 1), ∑ q ∈ rf_pr_Q P.τ0 ((2 : ℝ) ^ j) α β,
        (rf_pr_c1 P T A γ H ((2 : ℝ) ^ j) q i + rf_pr_c2 P T A γ H ((2 : ℝ) ^ j) q i) *
          ((E.filter (fun τ => τ ∈ rf_cell P.τ0 ((2 : ℝ) ^ j) q)).card : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold rf_nu
    ring
  have hrf' : (∑ p ∈ Finset.Icc (-(K : ℤ)) K ×ˢ Finset.range (K + 1), ∑ q ∈ rf_pr_Q P.τ0 ((2 : ℝ) ^ p.1) α β,
        rf_pr_c3 P T A γ H ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) q i * rf_nu α β ((2 : ℝ) ^ p.1) P.τ0 q g E) =
      (∑ p ∈ Finset.Icc (-(K : ℤ)) K ×ˢ Finset.range (K + 1), ∑ q ∈ rf_pr_Q P.τ0 ((2 : ℝ) ^ p.1) α β,
        rf_pr_c3 P T A γ H ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) q i * (∫ u in rf_cell P.τ0 ((2 : ℝ) ^ p.1) q ∩ Icc α β, g u)) +
      (∑ p ∈ Finset.Icc (-(K : ℤ)) K ×ˢ Finset.range (K + 1), ∑ q ∈ rf_pr_Q P.τ0 ((2 : ℝ) ^ p.1) α β,
        rf_pr_c3 P T A γ H ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) q i *
          ((E.filter (fun τ => τ ∈ rf_cell P.τ0 ((2 : ℝ) ^ p.1) q)).card : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold rf_nu
    ring
  rw [mul_add]
  linarith [hI, hG, hE', hgX, hgY, hEX, hEY, hrf, hrf']

/-- Counting the short labels of a cell family (`Cs k h³`). -/
lemma rf_pr_count {ζ : ℝ → ℝ} {P : rf_Par} {A : Finset (Fin N)} {γ : ℝ → Config N} {T : ℝ} {H : Fin N → ℝ → ℝ}
    {k Cs : ℝ} (hS : ∀ h : ℝ, 1 ≤ h → h ≤ P.J → ∀ S : Finset (Fin N × ℤ),
      (∀ p ∈ S, rf_isShort P A T H h p.1 p.2) → (S.card : ℝ) ≤ Cs * k * h ^ 3)
    {h : ℝ} (h1 : 1 ≤ h) (hJ : h ≤ P.J) (Q : Finset ℤ) {C : ℝ} (hC : 0 ≤ C) :
    ∑ i ∈ A, ∑ q ∈ Q, (if rf_isShort P A T H h i q then C else 0) ≤ Cs * k * h ^ 3 * C := by
  rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc := hS h h1 hJ ((A ×ˢ Q).filter fun p => rf_isShort P A T H h p.1 p.2)
    (fun p hp => (Finset.mem_filter.1 hp).2)
  exact mul_le_mul_of_nonneg_right hc hC

/-- `m · max(1,h) ≤ 2J` for the factor `m = 1 + J0 min(1,1/h)`. -/
lemma rf_pr_mmax {P : rf_Par} {J0 h : ℝ} (hJ0 : 0 ≤ J0) (hJ0J : J0 ≤ P.J) (hJ1 : 1 ≤ P.J) (hh : 0 < h)
    (hhJ : h ≤ P.J) : (1 + J0 * min 1 (1 / h)) * max 1 h ≤ 2 * P.J := by
  rcases le_total 1 h with h1 | h1
  · rw [max_eq_right h1, min_eq_right (by rw [div_le_one hh]; exact h1)]
    have e : (1 + J0 * (1 / h)) * h = h + J0 := by field_simp
    rw [e]; linarith
  · rw [max_eq_left h1, min_eq_left (by rw [le_div_iff₀ hh]; linarith)]
    linarith

/-- The coefficients of a scale `h > J` vanish. -/
lemma rf_pr_c12_zero {ζ : ℝ → ℝ} {P : rf_Par} {A : Finset (Fin N)} {γ : ℝ → Config N} {T : ℝ}
    {H : Fin N → ℝ → ℝ} (hH : rf_Heights ζ P A γ T H) {h : ℝ} (hJ : P.J < h) (q : ℤ) (i : Fin N) :
    rf_pr_c1 P T A γ H h q i = 0 ∧ rf_pr_c2 P T A γ H h q i = 0 := by
  constructor
  · unfold rf_pr_c1
    rw [if_neg]
    rintro ⟨hiA, t, _, htc, hHt, _⟩
    linarith [(hH.range i hiA t htc).2]
  · unfold rf_pr_c2
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [if_neg]
    rintro ⟨⟨hlA, t, _, htc, hHt, _⟩, _⟩
    linarith [(hH.range l hlA t htc).2]

/-- The class-3 coefficients of a scale `h > J` vanish. -/
lemma rf_pr_c3_zero {ζ : ℝ → ℝ} {P : rf_Par} {A : Finset (Fin N)} {γ : ℝ → Config N} {T : ℝ}
    {H : Fin N → ℝ → ℝ} (hH : rf_Heights ζ P A γ T H) {h R : ℝ} (hJ : P.J < h) (q : ℤ) (i : Fin N) :
    rf_pr_c3 P T A γ H h R q i = 0 := by
  unfold rf_pr_c3
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [if_neg]
  rintro ⟨hiA, _, _, t, _, htc, hHt, _⟩
  linarith [(hH.range i hiA t htc).2]

/-- The class-1 and class-2 parts at one scale `h = 2^j`. -/
lemma rf_pr_c12_part {ζ : ℝ → ℝ} {P : rf_Par} {A : Finset (Fin N)} {γ : ℝ → Config N} {T : ℝ}
    {H : Fin N → ℝ → ℝ} {B : rf_Box} {J0 k C1 Ea ev Xm Cs Bn α β : ℝ} {K : ℕ} {f : Fin N → ℝ → ℝ} {E : Finset ℝ}
    (hζ : Cutoff ζ) (hN : rf_Num N P B J0 k C1 Ea ev Xm K)
    (hsys : Sparse.IsSystem ζ P.ε Finset.univ 0 T γ (fun _ _ => 0)) (hH : rf_Heights ζ P A γ T H)
    (hS : ∀ h : ℝ, 1 ≤ h → h ≤ P.J → ∀ S : Finset (Fin N × ℤ),
      (∀ p ∈ S, rf_isShort P A T H h p.1 p.2) → (S.card : ℝ) ≤ Cs * k * h ^ 3)
    (hCs : 0 ≤ Cs) (hBn : 0 ≤ Bn) (hαβ : α ≤ β)
    (hnu : ∀ i ∈ A, ∀ h : ℝ, 0 < h → h ≤ P.J → ∀ q : ℤ, (∃ t ∈ rf_cell P.τ0 h q, t ∈ rf_central P T ∧ h ≤ H i t) →
      rf_nu α β h P.τ0 q (f i) E ≤ Bn * (1 + J0 * min 1 (1 / h)))
    (hf0 : ∀ i ∈ A, ∀ u, 0 ≤ f i u) (j : ℕ) :
    ∑ i ∈ A, ∑ q ∈ rf_pr_Q P.τ0 ((2 : ℝ) ^ j) α β,
      (rf_pr_c1 P T A γ H ((2 : ℝ) ^ j) q i + rf_pr_c2 P T A γ H ((2 : ℝ) ^ j) q i) *
        rf_nu α β ((2 : ℝ) ^ j) P.τ0 q (f i) E ≤ 320 * P.eta * Cs * k * Bn * P.J := by
  have hP := hN.par
  have hk : 0 ≤ k := le_trans zero_le_one hN.one_le_k
  have hη0 : 0 ≤ P.eta := hP.eta_pos.le
  have hJ0 : 0 ≤ J0 := le_trans zero_le_one hN.one_le_J0
  have hJ1 : 1 ≤ P.J := hP.one_le_J
  have hh1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hh0 : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  by_cases hJh : (2 : ℝ) ^ j ≤ P.J
  · set h : ℝ := (2 : ℝ) ^ j with hhdef
    have hm := rf_pr_mmax (P := P) hJ0 hN.J0_le hJ1 hh0 hJh
    have hmm : 0 ≤ (1 + J0 * min 1 (1 / h)) := by
      have : 0 ≤ min 1 (1 / h) := le_min zero_le_one (div_nonneg zero_le_one hh0.le)
      nlinarith
    have hCnn : 0 ≤ (80 * P.eta / h ^ 2) * (Bn * (1 + J0 * min 1 (1 / h))) :=
      mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hη0) (sq_nonneg h)) (mul_nonneg hBn hmm)
    have hmax : (1 + J0 * min 1 (1 / h)) * h = (1 + J0 * min 1 (1 / h)) * max 1 h := by
      rw [max_eq_right hh1]
    -- class 1
    have hA : ∑ i ∈ A, ∑ q ∈ rf_pr_Q P.τ0 h α β, rf_pr_c1 P T A γ H h q i * rf_nu α β h P.τ0 q (f i) E ≤
        160 * P.eta * Cs * k * Bn * P.J := by
      have step1 : ∑ i ∈ A, ∑ q ∈ rf_pr_Q P.τ0 h α β, rf_pr_c1 P T A γ H h q i * rf_nu α β h P.τ0 q (f i) E ≤
          ∑ i ∈ A, ∑ q ∈ rf_pr_Q P.τ0 h α β, (if rf_isShort P A T H h i q then
            (80 * P.eta / h ^ 2) * (Bn * (1 + J0 * min 1 (1 / h))) else 0) := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun q _ => ?_
        by_cases hs : rf_isShort P A T H h i q
        · rw [if_pos hs]
          have hc : rf_pr_c1 P T A γ H h q i ≤ 80 * P.eta / h ^ 2 := by
            have := rf_pr_c1_le hζ hP hsys hH hi (by linarith : 0 < h) q
            rwa [if_pos hs] at this
          obtain ⟨t, ht, htc, hHt, _⟩ := hs.2
          have hr := hnu i hi h (by linarith) hJh q ⟨t, ht, htc, hHt⟩
          have hr0 := rf_pr_nu_nonneg (h := h) (τ0 := P.τ0) hαβ (hf0 i hi) q E
          calc _ ≤ (80 * P.eta / h ^ 2) * rf_nu α β h P.τ0 q (f i) E := mul_le_mul_of_nonneg_right hc hr0
            _ ≤ _ := mul_le_mul_of_nonneg_left hr (div_nonneg (mul_nonneg (by norm_num) hη0) (sq_nonneg h))
        · rw [if_neg hs]
          unfold rf_pr_c1
          rw [if_neg hs]
          simp
      refine step1.trans ((rf_pr_count (ζ := ζ) (γ := γ) hS hh1 hJh (rf_pr_Q P.τ0 h α β) hCnn).trans ?_)
      have e : Cs * k * h ^ 3 * ((80 * P.eta / h ^ 2) * (Bn * (1 + J0 * min 1 (1 / h)))) =
          80 * P.eta * Cs * k * Bn * ((1 + J0 * min 1 (1 / h)) * h) := by
        field_simp
      rw [e]
      have h80 : 0 ≤ 80 * P.eta * Cs * k * Bn := by positivity
      nlinarith [hm, hmax]
    -- class 2
    set M : ℝ := Bn * (1 + J0 * min 1 (1 / h)) with hM
    have hM0 : 0 ≤ M := mul_nonneg hBn hmm
    have hpt : ∀ i ∈ A, ∀ q : ℤ, rf_pr_c2 P T A γ H h q i * rf_nu α β h P.τ0 q (f i) E ≤
        rf_pr_c2 P T A γ H h q i * M := by
      intro i hi q
      have hc2 := rf_pr_c2_nonneg (T := T) (A := A) (γ := γ) (H := H) (h := h) (q := q) (i := i) hP
      by_cases hz : rf_pr_c2 P T A γ H h q i = 0
      · rw [hz]; simp
      · obtain ⟨t, ht, htc, hHt⟩ := rf_pr_c2_wit hz
        exact mul_le_mul_of_nonneg_left (hnu i hi h (by linarith) hJh q ⟨t, ht, htc, hHt⟩) hc2
    have hsum : ∑ i ∈ A, ∑ q ∈ rf_pr_Q P.τ0 h α β, rf_pr_c2 P T A γ H h q i * rf_nu α β h P.τ0 q (f i) E ≤
        ∑ i ∈ A, ∑ q ∈ rf_pr_Q P.τ0 h α β, rf_pr_c2 P T A γ H h q i * M :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun q _ => hpt i hi q
    have hsw : ∑ i ∈ A, ∑ q ∈ rf_pr_Q P.τ0 h α β, rf_pr_c2 P T A γ H h q i * M =
        ∑ q ∈ rf_pr_Q P.τ0 h α β, (∑ i ∈ A, rf_pr_c2 P T A γ H h q i) * M := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ => (Finset.sum_mul _ _ _).symm
    have hc2s : ∑ q ∈ rf_pr_Q P.τ0 h α β, (∑ i ∈ A, rf_pr_c2 P T A γ H h q i) * M ≤
        ∑ q ∈ rf_pr_Q P.τ0 h α β, (∑ l ∈ A, if rf_isShort P A T H h l q then 80 * P.eta / h ^ 2 else 0) * M :=
      Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_right (rf_pr_c2_sum hζ hP hsys hH hh0 q) hM0
    have hreshape : ∑ q ∈ rf_pr_Q P.τ0 h α β, (∑ l ∈ A, if rf_isShort P A T H h l q then 80 * P.eta / h ^ 2 else 0) * M =
        ∑ l ∈ A, ∑ q ∈ rf_pr_Q P.τ0 h α β, if rf_isShort P A T H h l q then (80 * P.eta / h ^ 2) * M else 0 := by
      simp only [Finset.sum_mul, ite_mul, zero_mul]
      exact Finset.sum_comm
    have hCnn : 0 ≤ (80 * P.eta / h ^ 2) * M := mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hη0) (sq_nonneg h)) hM0
    have hcnt := rf_pr_count (ζ := ζ) (γ := γ) hS hh1 hJh (rf_pr_Q P.τ0 h α β) hCnn
    have hXh : (1 + J0 * min 1 (1 / h)) * h ≤ 2 * P.J := by rw [hmax]; exact hm
    have hMh2 : M * h ≤ 2 * P.J * Bn := by
      have e : M * h = Bn * ((1 + J0 * min 1 (1 / h)) * h) := by rw [hM]; ring
      rw [e]
      calc Bn * ((1 + J0 * min 1 (1 / h)) * h) ≤ Bn * (2 * P.J) := mul_le_mul_of_nonneg_left hXh hBn
        _ = 2 * P.J * Bn := by ring
    have hpos80 : 0 ≤ 80 * P.eta * Cs * k := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hη0) hCs) hk
    have hfinal : Cs * k * h ^ 3 * ((80 * P.eta / h ^ 2) * M) ≤ 160 * P.eta * Cs * k * Bn * P.J := by
      have e : Cs * k * h ^ 3 * ((80 * P.eta / h ^ 2) * M) = 80 * P.eta * Cs * k * (M * h) := by
        field_simp
      rw [e]
      calc 80 * P.eta * Cs * k * (M * h) ≤ 80 * P.eta * Cs * k * (2 * P.J * Bn) :=
            mul_le_mul_of_nonneg_left hMh2 hpos80
        _ = 160 * P.eta * Cs * k * Bn * P.J := by ring
    have hB : ∑ i ∈ A, ∑ q ∈ rf_pr_Q P.τ0 h α β, rf_pr_c2 P T A γ H h q i * rf_nu α β h P.τ0 q (f i) E ≤
        160 * P.eta * Cs * k * Bn * P.J :=
      hsum.trans (hsw ▸ hc2s.trans (hreshape ▸ hcnt.trans hfinal))
    simp only [add_mul, Finset.sum_add_distrib]
    linarith [hA, hB]
  · have hJh' : P.J < (2 : ℝ) ^ j := not_le.1 hJh
    have hz : ∀ i ∈ A, ∀ q : ℤ, (rf_pr_c1 P T A γ H ((2 : ℝ) ^ j) q i + rf_pr_c2 P T A γ H ((2 : ℝ) ^ j) q i) *
        rf_nu α β ((2 : ℝ) ^ j) P.τ0 q (f i) E = 0 := by
      intro i _ q
      rw [(rf_pr_c12_zero hH hJh' q i).1, (rf_pr_c12_zero hH hJh' q i).2]
      simp
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun q _ => hz i hi q]
    simp only [Finset.sum_const_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hη0) hCs) hk) hBn)
      (by linarith)

/-- The class-3 part at the scales `h = 2^a`, `R = 2^b`. -/
lemma rf_pr_c3_part {ζ : ℝ → ℝ} {P : rf_Par} {A : Finset (Fin N)} {γ : ℝ → Config N} {T : ℝ}
    {H : Fin N → ℝ → ℝ} {B : rf_Box} {J0 k C1 Ea ev Xm Ck Bn α β : ℝ} {K : ℕ} {f : Fin N → ℝ → ℝ} {E : Finset ℝ}
    (hζ : Cutoff ζ) (hN : rf_Num N P B J0 k C1 Ea ev Xm K)
    (hsys : Sparse.IsSystem ζ P.ε Finset.univ 0 T γ (fun _ _ => 0)) (hH : rf_Heights ζ P A γ T H)
    (hK : ∀ h R : ℝ, 0 < h → h ≤ P.J → 1 ≤ R → ∀ S : Finset (Fin N × Fin N × ℤ),
      (∀ p ∈ S, rf_isKin P A γ T H h R p.1 p.2.1 p.2.2) → (S.card : ℝ) ≤ Ck * k ^ 2 * R * max 1 h)
    (hCk : 0 ≤ Ck) (hBn : 0 ≤ Bn) (hαβ : α ≤ β)
    (hnu : ∀ i ∈ A, ∀ h : ℝ, 0 < h → h ≤ P.J → ∀ q : ℤ, (∃ t ∈ rf_cell P.τ0 h q, t ∈ rf_central P T ∧ h ≤ H i t) →
      rf_nu α β h P.τ0 q (f i) E ≤ Bn * (1 + J0 * min 1 (1 / h)))
    (hf0 : ∀ i ∈ A, ∀ u, 0 ≤ f i u) (a : ℤ) (b : ℕ) :
    ∑ i ∈ A, ∑ q ∈ rf_pr_Q P.τ0 ((2 : ℝ) ^ a) α β,
      rf_pr_c3 P T A γ H ((2 : ℝ) ^ a) ((2 : ℝ) ^ b) q i * rf_nu α β ((2 : ℝ) ^ a) P.τ0 q (f i) E ≤
      4 * Ck * k * Bn * P.J := by
  have hP := hN.par
  have hτ0 : 0 < P.τ0 := div_pos hP.ε_pos hP.W_pos
  have hk : 0 ≤ k := le_trans zero_le_one hN.one_le_k
  have hJ1 : 1 ≤ P.J := hP.one_le_J
  have hJ0 : 0 ≤ J0 := le_trans zero_le_one hN.one_le_J0
  have hRnn : 0 ≤ 4 * Ck * k * Bn * P.J := by
    have := hJ1
    positivity
  have hh0 : (0 : ℝ) < (2 : ℝ) ^ a := zpow_pos (by norm_num) a
  have hR0 : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hR1 : (1 : ℝ) ≤ (2 : ℝ) ^ b := one_le_pow₀ (by norm_num)
  by_cases hJh : (2 : ℝ) ^ a ≤ P.J
  · set h : ℝ := (2 : ℝ) ^ a with hhdef
    set R : ℝ := (2 : ℝ) ^ b with hRdef
    have hmm := rf_pr_mmax (P := P) hJ0 hN.J0_le hJ1 hh0 hJh
    have hm0 : 0 ≤ 1 + J0 * min 1 (1 / h) := by
      have : 0 ≤ min 1 (1 / h) := le_min zero_le_one (div_nonneg zero_le_one hh0.le)
      nlinarith
    set M : ℝ := Bn * (1 + J0 * min 1 (1 / h)) with hM
    have hM0 : 0 ≤ M := mul_nonneg hBn hm0
    have hwit : ∀ i q, rf_pr_c3 P T A γ H h R q i ≠ 0 →
        ∃ t ∈ rf_cell P.τ0 h q, t ∈ rf_central P T ∧ h ≤ H i t := by
      intro i q hz
      obtain ⟨l, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
      split_ifs at hne with hk'
      · obtain ⟨_, _, _, t, ht, htc, hHt, _⟩ := hk'
        exact ⟨t, ht, htc, hHt⟩
      · exact absurd rfl hne
    have hpt : ∀ i ∈ A, ∀ q : ℤ, rf_pr_c3 P T A γ H h R q i * rf_nu α β h P.τ0 q (f i) E ≤
        rf_pr_c3 P T A γ H h R q i * M := by
      intro i hi q
      have hc3 := rf_pr_c3_nonneg (T := T) (A := A) (γ := γ) (H := H) (h := h) (R := R) (q := q) (i := i) hP hR0
      by_cases hz : rf_pr_c3 P T A γ H h R q i = 0
      · rw [hz]; simp
      · obtain ⟨t, ht, htc, hHt⟩ := hwit i q hz
        exact mul_le_mul_of_nonneg_left (hnu i hi h hh0 hJh q ⟨t, ht, htc, hHt⟩) hc3
    have hsum : ∑ i ∈ A, ∑ q ∈ rf_pr_Q P.τ0 h α β, rf_pr_c3 P T A γ H h R q i * rf_nu α β h P.τ0 q (f i) E ≤
        ∑ i ∈ A, ∑ q ∈ rf_pr_Q P.τ0 h α β, rf_pr_c3 P T A γ H h R q i * M :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun q _ => hpt i hi q
    have e1 : ∑ i ∈ A, ∑ q ∈ rf_pr_Q P.τ0 h α β, rf_pr_c3 P T A γ H h R q i * M =
        (∑ i ∈ A, ∑ q ∈ rf_pr_Q P.τ0 h α β, rf_pr_c3 P T A γ H h R q i) * M := by
      simp only [Finset.sum_mul]
    have hcount := rf_pr_c3_sum (P := P) (A := A) (γ := γ) (T := T) (H := H) hP hR0 (rf_pr_Q P.τ0 h α β)
      (fun S hS => hK h R hh0 hJh hR1 S hS)
    have hcnt := mul_le_mul_of_nonneg_right hcount hM0
    have hMmax : M * max 1 h ≤ 2 * P.J * Bn := by
      have e : M * max 1 h = Bn * ((1 + J0 * min 1 (1 / h)) * max 1 h) := by rw [hM]; ring
      rw [e]
      calc Bn * ((1 + J0 * min 1 (1 / h)) * max 1 h) ≤ Bn * (2 * P.J) := mul_le_mul_of_nonneg_left hmm hBn
        _ = 2 * P.J * Bn := by ring
    have hlk : P.lam * k ≤ 1 := le_trans hN.lam_k hP.eta_le
    have hlam0 : 0 ≤ P.lam := hP.lam_pos.le
    have hkey : 2 * P.lam / R * (Ck * k ^ 2 * R * max 1 h) * M = 2 * P.lam * Ck * k ^ 2 * (M * max 1 h) := by
      field_simp
    have hbound : 2 * P.lam * Ck * k ^ 2 * (M * max 1 h) ≤ 2 * P.lam * Ck * k ^ 2 * (2 * P.J * Bn) :=
      mul_le_mul_of_nonneg_left hMmax (by positivity)
    have hlk2 : P.lam * k ^ 2 ≤ k := by
      calc P.lam * k ^ 2 = (P.lam * k) * k := by ring
        _ ≤ 1 * k := mul_le_mul_of_nonneg_right hlk hk
        _ = k := one_mul k
    have hfin : 2 * P.lam * Ck * k ^ 2 * (2 * P.J * Bn) ≤ 4 * Ck * k * Bn * P.J := by
      have e : 2 * P.lam * Ck * k ^ 2 * (2 * P.J * Bn) = 4 * Ck * Bn * P.J * (P.lam * k ^ 2) := by ring
      rw [e]
      have hq : 0 ≤ 4 * Ck * Bn * P.J := by have := hJ1; positivity
      calc 4 * Ck * Bn * P.J * (P.lam * k ^ 2) ≤ 4 * Ck * Bn * P.J * k := mul_le_mul_of_nonneg_left hlk2 hq
        _ = 4 * Ck * k * Bn * P.J := by ring
    calc ∑ i ∈ A, ∑ q ∈ rf_pr_Q P.τ0 h α β, rf_pr_c3 P T A γ H h R q i * rf_nu α β h P.τ0 q (f i) E
        ≤ ∑ i ∈ A, ∑ q ∈ rf_pr_Q P.τ0 h α β, rf_pr_c3 P T A γ H h R q i * M := hsum
      _ = (∑ i ∈ A, ∑ q ∈ rf_pr_Q P.τ0 h α β, rf_pr_c3 P T A γ H h R q i) * M := e1
      _ ≤ 2 * P.lam / R * (Ck * k ^ 2 * R * max 1 h) * M := hcnt
      _ = 2 * P.lam * Ck * k ^ 2 * (M * max 1 h) := hkey
      _ ≤ 2 * P.lam * Ck * k ^ 2 * (2 * P.J * Bn) := hbound
      _ ≤ 4 * Ck * k * Bn * P.J := hfin
  · have hz : ∀ i ∈ A, ∀ q : ℤ, rf_pr_c3 P T A γ H ((2 : ℝ) ^ a) ((2 : ℝ) ^ b) q i *
        rf_nu α β ((2 : ℝ) ^ a) P.τ0 q (f i) E = 0 := by
      intro i _ q
      rw [rf_pr_c3_zero hH (not_le.1 hJh) q i]
      simp
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun q _ => hz i hi q]
    simp only [Finset.sum_const_zero]
    exact hRnn

/-- RfPairs: the sum over the ordered pairs (`rf_pairsStmt`). -/
theorem rf_pairs_piece : rf_pairsStmt := by
  intro N ζ P A γ T H B J0 k C1 Ea ev Xm Cs Ck Bn α β K f E hζ hN hsys hk0 hX hH hCs hCk hBn hS hKin
    hαβ hα hβ hE hf0 hfi hnu
  have hP := hN.par
  have hη := hP.eta_pos
  have hη1 := hP.eta_le
  have hJ1 := hP.one_le_J
  have hJ0 : 0 < P.J := by linarith
  have hk : 0 ≤ k := le_trans zero_le_one hN.one_le_k
  have hW : 0 ≤ Bn * k * P.J := by
    have : 0 ≤ P.J := by linarith
    positivity
  have hint : ∀ i ∈ A, (∫ u in α..β, P.lam * rf_L P.ε A γ i u * f i u) + ∑ τ ∈ E, P.lam * rf_L P.ε A γ i τ ≤
      8 * P.eta / P.J ^ 2 * ((∫ u in α..β, f i u) + (E.card : ℝ)) +
        ((∑ j ∈ Finset.range (K + 1), ∑ q ∈ rf_pr_Q P.τ0 ((2 : ℝ) ^ j) α β,
          (rf_pr_c1 P T A γ H ((2 : ℝ) ^ j) q i + rf_pr_c2 P T A γ H ((2 : ℝ) ^ j) q i) *
            rf_nu α β ((2 : ℝ) ^ j) P.τ0 q (f i) E) +
        ∑ p ∈ Finset.Icc (-(K : ℤ)) K ×ˢ Finset.range (K + 1), ∑ q ∈ rf_pr_Q P.τ0 ((2 : ℝ) ^ p.1) α β,
          rf_pr_c3 P T A γ H ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) q i * rf_nu α β ((2 : ℝ) ^ p.1) P.τ0 q (f i) E) :=
    fun i hi => rf_pr_integ_i hζ hN hsys hH hX hi hαβ hα hβ hE (hf0 i hi) (hfi i hi)
  have hXnn : 0 ≤ ∑ i ∈ A, ((∫ u in α..β, f i u) + (E.card : ℝ)) :=
    Finset.sum_nonneg fun i hi => add_nonneg (intervalIntegral.integral_nonneg hαβ fun u _ => hf0 i hi u)
      (Nat.cast_nonneg _)
  -- class 1 and 2
  have hZ1 : ∑ i ∈ A, (∑ j ∈ Finset.range (K + 1), ∑ q ∈ rf_pr_Q P.τ0 ((2 : ℝ) ^ j) α β,
      (rf_pr_c1 P T A γ H ((2 : ℝ) ^ j) q i + rf_pr_c2 P T A γ H ((2 : ℝ) ^ j) q i) *
        rf_nu α β ((2 : ℝ) ^ j) P.τ0 q (f i) E) ≤
      ∑ j ∈ Finset.range (K + 1), 320 * P.eta * Cs * k * Bn * P.J := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun j _ => rf_pr_c12_part hζ hN hsys hH hS hCs hBn hαβ hnu hf0 j
  -- class 3
  have hZ2 : ∑ i ∈ A, (∑ p ∈ Finset.Icc (-(K : ℤ)) K ×ˢ Finset.range (K + 1), ∑ q ∈ rf_pr_Q P.τ0 ((2 : ℝ) ^ p.1) α β,
      rf_pr_c3 P T A γ H ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) q i * rf_nu α β ((2 : ℝ) ^ p.1) P.τ0 q (f i) E) ≤
      ∑ p ∈ Finset.Icc (-(K : ℤ)) K ×ˢ Finset.range (K + 1), 4 * Ck * k * Bn * P.J := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun p _ => rf_pr_c3_part hζ hN hsys hH hKin hCk hBn hαβ hnu hf0 p.1 p.2
  have hcard : ((Finset.Icc (-(K : ℤ)) K ×ˢ Finset.range (K + 1)).card : ℝ) ≤ 2 * ((K : ℝ) + 1) ^ 2 := by
    have hc : (Finset.Icc (-(K : ℤ)) K ×ˢ Finset.range (K + 1)).card = (2 * K + 1) * (K + 1) := by
      rw [Finset.card_product, Int.card_Icc, Finset.card_range]
      congr 1
      omega
    rw [hc]
    push_cast
    nlinarith
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hZ1
  push_cast at hZ1
  rw [Finset.sum_const, nsmul_eq_mul] at hZ2
  have hY := Finset.sum_le_sum hint
  have hsplit : ∑ i ∈ A, (8 * P.eta / P.J ^ 2 * ((∫ u in α..β, f i u) + (E.card : ℝ)) +
        ((∑ j ∈ Finset.range (K + 1), ∑ q ∈ rf_pr_Q P.τ0 ((2 : ℝ) ^ j) α β,
          (rf_pr_c1 P T A γ H ((2 : ℝ) ^ j) q i + rf_pr_c2 P T A γ H ((2 : ℝ) ^ j) q i) *
            rf_nu α β ((2 : ℝ) ^ j) P.τ0 q (f i) E) +
        ∑ p ∈ Finset.Icc (-(K : ℤ)) K ×ˢ Finset.range (K + 1), ∑ q ∈ rf_pr_Q P.τ0 ((2 : ℝ) ^ p.1) α β,
          rf_pr_c3 P T A γ H ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) q i * rf_nu α β ((2 : ℝ) ^ p.1) P.τ0 q (f i) E)) =
      8 * P.eta / P.J ^ 2 * ∑ i ∈ A, ((∫ u in α..β, f i u) + (E.card : ℝ)) +
        (∑ i ∈ A, (∑ j ∈ Finset.range (K + 1), ∑ q ∈ rf_pr_Q P.τ0 ((2 : ℝ) ^ j) α β,
          (rf_pr_c1 P T A γ H ((2 : ℝ) ^ j) q i + rf_pr_c2 P T A γ H ((2 : ℝ) ^ j) q i) *
            rf_nu α β ((2 : ℝ) ^ j) P.τ0 q (f i) E) +
        ∑ i ∈ A, ∑ p ∈ Finset.Icc (-(K : ℤ)) K ×ˢ Finset.range (K + 1), ∑ q ∈ rf_pr_Q P.τ0 ((2 : ℝ) ^ p.1) α β,
          rf_pr_c3 P T A γ H ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2) q i * rf_nu α β ((2 : ℝ) ^ p.1) P.τ0 q (f i) E) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsplit] at hY
  have hfac : 0 ≤ P.eta / P.J ^ 2 * ∑ i ∈ A, ((∫ u in α..β, f i u) + (E.card : ℝ)) :=
    mul_nonneg (div_nonneg hη.le (sq_nonneg _)) hXnn
  have hfac2 : 8 * P.eta / P.J ^ 2 * ∑ i ∈ A, ((∫ u in α..β, f i u) + (E.card : ℝ)) ≤
      64 * P.eta / P.J ^ 2 * ∑ i ∈ A, ((∫ u in α..β, f i u) + (E.card : ℝ)) := by
    have e1 : 8 * P.eta / P.J ^ 2 * ∑ i ∈ A, ((∫ u in α..β, f i u) + (E.card : ℝ)) =
        8 * (P.eta / P.J ^ 2 * ∑ i ∈ A, ((∫ u in α..β, f i u) + (E.card : ℝ))) := by ring
    have e2 : 64 * P.eta / P.J ^ 2 * ∑ i ∈ A, ((∫ u in α..β, f i u) + (E.card : ℝ)) =
        64 * (P.eta / P.J ^ 2 * ∑ i ∈ A, ((∫ u in α..β, f i u) + (E.card : ℝ))) := by ring
    rw [e1, e2]; linarith
  -- the final arithmetic
  have hK0 : (0 : ℝ) ≤ (K : ℝ) + 1 := by positivity
  have hQ : ((K : ℝ) + 1) ≤ ((K : ℝ) + 1) ^ 2 := by nlinarith
  have hX0 : 0 ≤ Cs * (Bn * k * P.J) := mul_nonneg hCs hW
  have hA : ((K : ℝ) + 1) * (320 * P.eta * Cs * k * Bn * P.J) ≤ ((K : ℝ) + 1) ^ 2 * (320 * (Cs * (Bn * k * P.J))) := by
    have h1 : 320 * P.eta * Cs * k * Bn * P.J ≤ 320 * (Cs * (Bn * k * P.J)) := by
      have e : 320 * P.eta * Cs * k * Bn * P.J = 320 * P.eta * (Cs * (Bn * k * P.J)) := by ring
      rw [e]; nlinarith
    exact (mul_le_mul_of_nonneg_left h1 hK0).trans (mul_le_mul_of_nonneg_right hQ (by positivity))
  have hT0 : 0 ≤ 4 * Ck * k * Bn * P.J := by positivity
  have hB : ((Finset.Icc (-(K : ℤ)) K ×ˢ Finset.range (K + 1)).card : ℝ) * (4 * Ck * k * Bn * P.J) ≤
      ((K : ℝ) + 1) ^ 2 * (8 * (Ck * (Bn * k * P.J))) := by
    calc ((Finset.Icc (-(K : ℤ)) K ×ˢ Finset.range (K + 1)).card : ℝ) * (4 * Ck * k * Bn * P.J)
        ≤ (2 * ((K : ℝ) + 1) ^ 2) * (4 * Ck * k * Bn * P.J) := mul_le_mul_of_nonneg_right hcard hT0
      _ = ((K : ℝ) + 1) ^ 2 * (8 * (Ck * (Bn * k * P.J))) := by ring
  have hq0 : 0 ≤ ((K : ℝ) + 1) ^ 2 * (Cs * (Bn * k * P.J)) := mul_nonneg (sq_nonneg _) hX0
  have hq1 : 0 ≤ ((K : ℝ) + 1) ^ 2 * (Ck * (Bn * k * P.J)) := mul_nonneg (sq_nonneg _) (mul_nonneg hCk hW)
  linarith [hY, hZ1, hZ2, hfac2, hA, hB, hq0, hq1]

end ChaosF.Proofs
