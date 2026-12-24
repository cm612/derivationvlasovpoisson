module
public import RepulsiveChaos.Restart.Shell.Lower

@[expose] public section
namespace RepulsiveChaos
open Set Filter Topology MeasureTheory

/-- Leibniz bound at one point: `‖Dᵏ(g • H) x‖ ≤ 2^k A K / r^k` when `g` has global bounds `A/r^k`
and `H` is `C²` off `0` with bounds `K/r^k` at `x`. -/
theorem iface_smul_pt {g : Pos → ℝ} {H : Pos → Pos} {r A K : ℝ} (hr : 0 < r)
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hg : ContDiff ℝ 2 g)
    (hgb : ∀ k : ℕ, k ≤ 2 → ∀ x : Pos, ‖iteratedFDeriv ℝ k g x‖ ≤ A / r^k)
    (hHc : ContDiffOn ℝ 2 H {x : Pos | x ≠ 0}) {x : Pos} (hx0 : x ≠ 0)
    (hHb : ∀ k : ℕ, k ≤ 2 → ‖iteratedFDeriv ℝ k H x‖ ≤ K / r^k) :
    ∀ k : ℕ, k ≤ 2 → ‖iteratedFDeriv ℝ k (fun y => g y • H y) x‖ ≤ 2^k * A * K / r^k := by
  intro k hk
  have hU : IsOpen {y : Pos | y ≠ 0} := isOpen_ne
  have hkN : (k : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hk
  have hL := norm_iteratedFDerivWithin_smul_le (𝕜 := ℝ) (f := g) (g := H)
    (s := {y : Pos | y ≠ 0}) hg.contDiffOn hHc hU.uniqueDiffOn hx0 hkN
  have eG : ∀ i : ℕ, iteratedFDerivWithin ℝ i (fun y => g y • H y) {y : Pos | y ≠ 0} x =
      iteratedFDeriv ℝ i (fun y => g y • H y) x := fun i => iteratedFDerivWithin_of_isOpen i hU hx0
  have eh : ∀ i : ℕ, iteratedFDerivWithin ℝ i g {y : Pos | y ≠ 0} x = iteratedFDeriv ℝ i g x :=
    fun i => iteratedFDerivWithin_of_isOpen i hU hx0
  have eH : ∀ i : ℕ, iteratedFDerivWithin ℝ i H {y : Pos | y ≠ 0} x = iteratedFDeriv ℝ i H x :=
    fun i => iteratedFDerivWithin_of_isOpen i hU hx0
  simp only [eG, eh, eH] at hL
  have hsplit : ∀ i ∈ Finset.range (k+1), (k.choose i : ℝ) * (A / r^i) * (K / r^(k-i))
      = (k.choose i : ℝ) * (A*K / r^k) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have e : (A / r^i) * (K / r^(k-i)) = A*K / r^k := by
      rw [div_mul_div_comm, ← pow_add, Nat.add_sub_cancel' hik]
    rw [mul_assoc, e]
  calc ‖iteratedFDeriv ℝ k (fun y => g y • H y) x‖
      ≤ ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i g x‖ *
          ‖iteratedFDeriv ℝ (k - i) H x‖ := hL
    _ ≤ ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * (A / r^i) * (K / r^(k-i)) := by
        apply Finset.sum_le_sum
        intro i hi
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h1 := hgb i (le_trans hik hk) x
        have h2 := hHb (k - i) (le_trans (Nat.sub_le k i) hk)
        apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
        exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg hA (pow_nonneg hr.le _))
    _ = ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * (A*K / r^k) := Finset.sum_congr rfl hsplit
    _ = (∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)) * (A*K / r^k) := by rw [Finset.sum_mul]
    _ = 2^k * A * K / r^k := by
        have hc : (∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)) = 2^k := by
          exact_mod_cast Nat.sum_range_choose k
        rw [hc]; ring

/-- Derivatives of a sum of two `C²` functions with bounds `a` and `b` at `x`. -/
theorem iface_sum_bound {f₁ f₂ : Pos → ℝ} {n : ℕ} {a b : ℝ} (h1 : ContDiff ℝ 2 f₁)
    (h2 : ContDiff ℝ 2 f₂) (hn : n ≤ 2) (x : Pos)
    (hb1 : ‖iteratedFDeriv ℝ n f₁ x‖ ≤ a) (hb2 : ‖iteratedFDeriv ℝ n f₂ x‖ ≤ b) :
    ‖iteratedFDeriv ℝ n (fun y => f₁ y + f₂ y) x‖ ≤ a + b := by
  have hnN : (n : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hn
  have c1 : ContDiffAt ℝ n f₁ x := (h1.of_le hnN).contDiffAt
  have c2 : ContDiffAt ℝ n f₂ x := (h2.of_le hnN).contDiffAt
  have e : (fun y => f₁ y + f₂ y) = f₁ + f₂ := rfl
  rw [e, iteratedFDeriv_add_apply c1 c2]
  exact le_trans (norm_add_le _ _) (add_le_add hb1 hb2)

/-- The merged interface cutoff `(pcW m + pcW (m+1)) · χ(|x|/R)` with `m = i+1`. -/
noncomputable abbrev interfaceCut (χ : ℝ → ℝ) (ε R : ℝ) (i : ℕ) (x : Pos) : ℝ :=
  (pcW χ ε (i+1) x + pcW χ ε (i+1+1) x) * χ (‖x‖/R)

theorem iface_pcW_neg (χ : ℝ → ℝ) (ε : ℝ) (j : ℕ) (y : Pos) :
    pcW χ ε j (-y) = pcW χ ε j y := by
  simp [pcW, pcCut, norm_neg]

/-- Properties of the interface cutoff: smoothness, derivative bounds at scale `c/4`, parity,
and vanishing for `|x| < c/4` and `|x| > 4c`, for `2^i ε ≤ c/2`-type dyadic data. -/
theorem iface_g_facts {χ : ℝ → ℝ} (hχ : RadialCutoff χ) {C : ℝ} (hC : 0 < C)
    (hrad : ∀ ρ : ℝ, 0 < ρ → ContDiff ℝ 2 (fun x : Pos => χ (‖x‖/ρ)) ∧
      ∀ n : ℕ, n ≤ 2 → ∀ x : Pos, ‖iteratedFDeriv ℝ n (fun x : Pos => χ (‖x‖/ρ)) x‖ ≤ C/ρ^n)
    {ε R c : ℝ} {i : ℕ} (hε : 0 < ε) (hR : 0 < R) (hc : 0 < c)
    (hc2 : 2*((2:ℝ)^i*ε) ≤ c) (hc4 : c < 4*((2:ℝ)^i*ε)) (hcR : c ≤ R) :
    ContDiff ℝ 2 (interfaceCut χ ε R i) ∧
    (∀ k : ℕ, k ≤ 2 → ∀ x : Pos, ‖iteratedFDeriv ℝ k (interfaceCut χ ε R i) x‖ ≤ 16*C^2/(c/4)^k) ∧
    (∀ x : Pos, interfaceCut χ ε R i (-x) = interfaceCut χ ε R i x) ∧
    (∀ x : Pos, ‖x‖ < c/4 → interfaceCut χ ε R i x = 0) ∧
    (∀ x : Pos, 4*c < ‖x‖ → interfaceCut χ ε R i x = 0) ∧
    (∀ x : Pos, |interfaceCut χ ε R i x| ≤ 2) := by
  have hc4p : 0 < c/4 := by linarith
  have hp : 0 < (2:ℝ)^i*ε := by positivity
  have e1 : (2:ℝ)^(i+1)*ε = 2*((2:ℝ)^i*ε) := by ring
  obtain ⟨hcd1, hb1, hz1, hab1⟩ := pcW_facts hχ hC.le hrad hε (j := i+1) (by omega)
  obtain ⟨hcd2, hb2, hz2, hab2⟩ := pcW_facts hχ hC.le hrad hε (j := i+1+1) (by omega)
  have ex1 : i+1-1 = i := by omega
  have ex2 : i+1+1-1 = i+1 := by omega
  rw [ex1] at hb1 hz1
  rw [ex2] at hb2 hz2
  have hz1' : ∀ x : Pos, ‖x‖ < (2:ℝ)^i*ε → pcW χ ε (i+1) x = 0 := fun x h => hz1 x (Or.inl h)
  have hz1'' : ∀ x : Pos, 4*((2:ℝ)^i*ε) ≤ ‖x‖ → pcW χ ε (i+1) x = 0 := fun x h => hz1 x (Or.inr h)
  have hz2' : ∀ x : Pos, ‖x‖ < (2:ℝ)^(i+1)*ε → pcW χ ε (i+1+1) x = 0 := fun x h => hz2 x (Or.inl h)
  have hz2'' : ∀ x : Pos, 4*((2:ℝ)^(i+1)*ε) ≤ ‖x‖ → pcW χ ε (i+1+1) x = 0 :=
    fun x h => hz2 x (Or.inr h)
  have hbA : ∀ k : ℕ, k ≤ 2 → ∀ x : Pos,
      ‖iteratedFDeriv ℝ k (fun x : Pos => pcW χ ε (i+1) x) x‖ ≤ 2*C/(c/4)^k := by
    intro k hk x
    refine le_trans (hb1 k hk x) ?_
    exact div_le_div_of_nonneg_left (by linarith) (pow_pos hc4p k)
      (pow_le_pow_left₀ hc4p.le (by linarith) k)
  have hbB : ∀ k : ℕ, k ≤ 2 → ∀ x : Pos,
      ‖iteratedFDeriv ℝ k (fun x : Pos => pcW χ ε (i+1+1) x) x‖ ≤ 2*C/(c/4)^k := by
    intro k hk x
    refine le_trans (hb2 k hk x) ?_
    exact div_le_div_of_nonneg_left (by linarith) (pow_pos hc4p k)
      (pow_le_pow_left₀ hc4p.le (by linarith) k)
  have hsum : ∀ k : ℕ, k ≤ 2 → ∀ x : Pos,
      ‖iteratedFDeriv ℝ k (fun x : Pos => pcW χ ε (i+1) x + pcW χ ε (i+1+1) x) x‖ ≤ 4*C/(c/4)^k := by
    intro k hk x
    have h := iface_sum_bound hcd1 hcd2 hk x (hbA k hk x) (hbB k hk x)
    calc _ ≤ _ := h
      _ = 4*C/(c/4)^k := by ring
  have hχR := hrad R hR
  have hχRb : ∀ k : ℕ, k ≤ 2 → ∀ x : Pos,
      ‖iteratedFDeriv ℝ k (fun x : Pos => χ (‖x‖/R)) x‖ ≤ C/(c/4)^k := by
    intro k hk x
    refine le_trans (hχR.2 k hk x) ?_
    exact div_le_div_of_nonneg_left hC.le (pow_pos hc4p k)
      (pow_le_pow_left₀ hc4p.le (by linarith) k)
  have hprod := real_prod_bounds (f := fun x : Pos => pcW χ ε (i+1) x + pcW χ ε (i+1+1) x)
    (g := fun x : Pos => χ (‖x‖/R)) (r := c/4) (A := 4*C) (B := C) hc4p (by linarith) hC.le
    (hcd1.add hcd2) hχR.1 (fun k hk x => hsum k hk x) hχRb
  have hderiv : ∀ k : ℕ, k ≤ 2 → ∀ x : Pos,
      ‖iteratedFDeriv ℝ k (interfaceCut χ ε R i) x‖ ≤ 16*C^2/(c/4)^k := by
    intro k hk x
    refine le_trans (hprod k hk x) ?_
    have h4 : (2:ℝ)^k ≤ 4 := by
      calc (2:ℝ)^k ≤ 2^2 := pow_le_pow_right₀ (by norm_num) hk
        _ = 4 := by norm_num
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg hc4p.le k)
    nlinarith [mul_nonneg (sub_nonneg.2 h4) (sq_nonneg C), hC]
  have hz0 : ∀ x : Pos, ‖x‖ < c/4 → interfaceCut χ ε R i x = 0 := fun x hx => by
    have h1 := hz1' x (by linarith)
    have h2 := hz2' x (by linarith)
    simp only [interfaceCut, h1, h2, zero_add, zero_mul]
  have hz4 : ∀ x : Pos, 4*c < ‖x‖ → interfaceCut χ ε R i x = 0 := fun x hx => by
    have h1 := hz1'' x (by linarith)
    have h2 := hz2'' x (by linarith)
    simp only [interfaceCut, h1, h2, zero_add, zero_mul]
  have heven : ∀ x : Pos, interfaceCut χ ε R i (-x) = interfaceCut χ ε R i x := fun x => by
    simp only [interfaceCut, iface_pcW_neg, norm_neg]
  have hab : ∀ x : Pos, |interfaceCut χ ε R i x| ≤ 2 := fun x => by
    have hψ : |pcW χ ε (i+1) x + pcW χ ε (i+1+1) x| ≤ 2 := by
      have h1 := hab1 x
      have h2 := hab2 x
      calc _ ≤ |pcW χ ε (i+1) x| + |pcW χ ε (i+1+1) x| := abs_add_le _ _
        _ ≤ 2 := by linarith
    have hχ' : |χ (‖x‖/R)| ≤ 1 := by
      have := hχ.range (‖x‖/R)
      rw [abs_le]; constructor <;> linarith [this.1, this.2]
    calc |interfaceCut χ ε R i x|
        = |pcW χ ε (i+1) x + pcW χ ε (i+1+1) x| * |χ (‖x‖/R)| := by
          simp only [interfaceCut, abs_mul]
      _ ≤ 2*1 := mul_le_mul hψ hχ' (abs_nonneg _) (by norm_num)
      _ = 2 := by norm_num
  exact ⟨(hcd1.add hcd2).mul hχR.1, hderiv, heven, hz0, hz4, hab⟩

theorem iface_coreForce_neg {c σ : ℝ} (hc : 0 < c) (x : Pos) :
    coreForce c σ (-x) = -coreForce c σ x := by
  by_cases hx : ‖x‖ < c
  · have hx' : ‖-x‖ < c := by rwa [norm_neg]
    rw [coreForce_inner_eq hc (-x) hx', coreForce_inner_eq hc x hx]
    simp [unitInnerForce, norm_neg, smul_neg]
  · have hx2 : c ≤ ‖x‖ := le_of_not_gt hx
    have hx' : c ≤ ‖-x‖ := by rwa [norm_neg]
    rw [coreForce_outer_eq (-x) hx', coreForce_outer_eq x hx2]
    simp [unitOuterForce, norm_neg, smul_neg]

/-- On the sphere the two branches of `coreForce` agree. -/
theorem iface_sphere_identity {c σ : ℝ} (hc : 0 < c) (y : Pos) (hy : ‖y‖ = c) :
    c^(σ-3:ℝ) • unitInnerForce σ y = unitOuterForce y := by
  unfold unitInnerForce unitOuterForce
  rw [hy, smul_smul]
  congr 1
  rw [← Real.rpow_add hc, show (σ-3) + -σ = -(3:ℝ) by ring, Real.rpow_neg hc.le,
    show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]

/-- `coreForce c σ` is continuous at every point of the sphere `‖x‖ = c`. -/
theorem iface_coreForce_contAt {c σ : ℝ} (hc : 0 < c) {x : Pos} (hx : ‖x‖ = c) :
    ContinuousAt (coreForce c σ) x := by
  have hx0 : x ≠ 0 := by
    intro h; rw [h, norm_zero] at hx; linarith
  have hI : ContinuousAt (fun y : Pos => c^(σ-3:ℝ) • unitInnerForce σ y) x :=
    (((unitInner_contDiffOn σ).contDiffAt (isOpen_ne.mem_nhds hx0)).continuousAt).const_smul
      (c^(σ-3:ℝ))
  have hO : ContinuousAt unitOuterForce x :=
    (unitOuter_contDiffOn.contDiffAt (isOpen_ne.mem_nhds hx0)).continuousAt
  have hA : ContinuousWithinAt (coreForce c σ) {y : Pos | ‖y‖ ≤ c} x := by
    refine ContinuousWithinAt.congr (f := fun y : Pos => c^(σ-3:ℝ) • unitInnerForce σ y)
      hI.continuousWithinAt ?_ ?_
    · intro y hy
      rcases lt_or_eq_of_le (show ‖y‖ ≤ c from hy) with h | h
      · exact coreForce_inner_eq hc y h
      · rw [coreForce_outer_eq y (le_of_eq h.symm), iface_sphere_identity hc y h]
    · rw [coreForce_outer_eq x (le_of_eq hx.symm), iface_sphere_identity hc x hx]
  have hB : ContinuousWithinAt (coreForce c σ) {y : Pos | c ≤ ‖y‖} x := by
    refine ContinuousWithinAt.congr (f := unitOuterForce) hO.continuousWithinAt ?_ ?_
    · intro y hy
      exact coreForce_outer_eq y hy
    · exact coreForce_outer_eq x (le_of_eq hx.symm)
  rw [← continuousWithinAt_univ]
  have hU : ({y : Pos | ‖y‖ ≤ c} ∪ {y : Pos | c ≤ ‖y‖}) = univ :=
    Set.eq_univ_of_forall (fun y => (le_total ‖y‖ c).elim (fun h => Or.inl h) (fun h => Or.inr h))
  rw [← hU]
  exact hA.union hB

/-- Norm bound of the core force: `‖coreForce c σ x‖ ≤ (C_F + C_G) c^{-2}`. -/
theorem iface_coreForce_norm {c σ CF CG : ℝ} (hc : 0 < c) (hσ : 0 < σ) (hσ1 : σ < 1)
    (hCF : 0 < CF) (hCG : 0 < CG)
    (hbF : ∀ k : ℕ, k ≤ 2 → ∀ x : Pos, x ≠ 0 →
      ‖iteratedFDeriv ℝ k (unitInnerForce σ) x‖ ≤ CF * ‖x‖^((1-σ) - (k:ℝ)))
    (hbG : ∀ k : ℕ, k ≤ 2 → ∀ x : Pos, x ≠ 0 →
      ‖iteratedFDeriv ℝ k unitOuterForce x‖ ≤ CG * ‖x‖^((-2:ℝ) - (k:ℝ)))
    (x : Pos) : ‖coreForce c σ x‖ ≤ (CF+CG)*((c^2)⁻¹) := by
  have hinv : 0 ≤ (c^2)⁻¹ := inv_nonneg.mpr (sq_nonneg c)
  rcases lt_or_ge ‖x‖ c with hxc | hxc
  · rw [coreForce_inner_eq hc x hxc]
    have hH := H_in_facts (σ := σ) (c := c) (r := c/4) (CF := CF) hσ hσ1 hc (by linarith)
      (by linarith) hCF hbF
    have h := hH.2.2 x hxc.le
    rw [shell_rpow_neg_two hc] at h
    calc _ ≤ CF*((c^2)⁻¹) := h
      _ ≤ (CF+CG)*((c^2)⁻¹) := mul_le_mul_of_nonneg_right (by linarith) hinv
  · have hx0 : x ≠ 0 := by
      intro h; rw [h, norm_zero] at hxc; linarith
    rw [coreForce_outer_eq x hxc]
    have h0 := hbG 0 (by norm_num) x hx0
    simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero] at h0
    have hpow : ‖x‖^(-2:ℝ) ≤ c^(-2:ℝ) := Real.rpow_le_rpow_of_nonpos hc hxc (by norm_num)
    rw [shell_rpow_neg_two hc] at hpow
    calc ‖unitOuterForce x‖ ≤ CG*‖x‖^(-2:ℝ) := h0
      _ ≤ CG*((c^2)⁻¹) := mul_le_mul_of_nonneg_left hpow hCG.le
      _ ≤ (CF+CG)*((c^2)⁻¹) := mul_le_mul_of_nonneg_right (by linarith) hinv

/-- Outer derivative bound at scale `c/4` for `x` with `c/4 ≤ |x|`. -/
theorem iface_outer_aux {CG c : ℝ} (hc : 0 < c) (hCG : 0 ≤ CG)
    (hbG : ∀ k : ℕ, k ≤ 2 → ∀ x : Pos, x ≠ 0 →
      ‖iteratedFDeriv ℝ k unitOuterForce x‖ ≤ CG * ‖x‖^((-2:ℝ) - (k:ℝ)))
    {k : ℕ} (hk : k ≤ 2) {x : Pos} (hx0 : x ≠ 0) (hxc : c/4 ≤ ‖x‖) :
    ‖iteratedFDeriv ℝ k unitOuterForce x‖ ≤ 16*CG*((c^2)⁻¹)/(c/4)^k := by
  have hc4 : 0 < c/4 := by linarith
  refine le_trans (hbG k hk x hx0) ?_
  have hpow : ‖x‖^((-2:ℝ) - (k:ℝ)) ≤ (c/4)^((-2:ℝ) - (k:ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hc4 hxc (by have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith)
  have hrk : (c/4)^((-2:ℝ) - (k:ℝ)) = (c/4)^(-2:ℝ) / (c/4)^k := by
    rw [Real.rpow_sub hc4, Real.rpow_natCast]
  have h2 : (c/4)^(-2:ℝ) = 16*((c^2)⁻¹) := by
    rw [shell_rpow_neg_two hc4]; field_simp; ring
  calc CG * ‖x‖^((-2:ℝ) - (k:ℝ)) ≤ CG * (c/4)^((-2:ℝ) - (k:ℝ)) :=
        mul_le_mul_of_nonneg_left hpow hCG
    _ = CG*(16*((c^2)⁻¹))/(c/4)^k := by rw [hrk, h2]; ring
    _ = 16*CG*((c^2)⁻¹)/(c/4)^k := by ring

/-- Derivative bounds of the interface kernel `g • coreForce` off the sphere `‖x‖ = c`. -/
theorem iface_kernel_deriv {g : Pos → ℝ} {σ c CF CG A : ℝ} (hc : 0 < c) (hσ : 0 < σ)
    (hσ1 : σ < 1) (hCF : 0 < CF) (hCG : 0 < CG) (hA : 0 ≤ A)
    (hbF : ∀ k : ℕ, k ≤ 2 → ∀ x : Pos, x ≠ 0 →
      ‖iteratedFDeriv ℝ k (unitInnerForce σ) x‖ ≤ CF * ‖x‖^((1-σ) - (k:ℝ)))
    (hbG : ∀ k : ℕ, k ≤ 2 → ∀ x : Pos, x ≠ 0 →
      ‖iteratedFDeriv ℝ k unitOuterForce x‖ ≤ CG * ‖x‖^((-2:ℝ) - (k:ℝ)))
    (hg : ContDiff ℝ 2 g) (hgb : ∀ k : ℕ, k ≤ 2 → ∀ x : Pos, ‖iteratedFDeriv ℝ k g x‖ ≤ A/(c/4)^k)
    (hg0 : ∀ x : Pos, ‖x‖ < c/4 → g x = 0) (x : Pos) (hx : ‖x‖ ≠ c) (k : ℕ) (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (fun y => g y • coreForce c σ y) x‖ ≤
      2^k * A * ((4*CF+16*CG) * (c^2)⁻¹) / (c/4)^k := by
  have hc4 : 0 < c/4 := by linarith
  have hK0 : 0 ≤ (4*CF+16*CG) * (c^2)⁻¹ :=
    mul_nonneg (by linarith) (inv_nonneg.mpr (sq_nonneg c))
  have hKb : 0 ≤ 2^k * A * ((4*CF+16*CG) * (c^2)⁻¹) / (c/4)^k :=
    div_nonneg (mul_nonneg (mul_nonneg (by positivity) hA) hK0) (pow_nonneg hc4.le k)
  rcases lt_or_gt_of_ne hx with hxc | hxc
  · by_cases hxs : ‖x‖ < c/4
    · have hev : (fun y => g y • coreForce c σ y) =ᶠ[nhds x] (fun _ => (0:Pos)) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hxs] with y hy
        simp [hg0 y hy]
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev k).self_of_nhds]
      have h0 : iteratedFDeriv ℝ k (fun _ => (0:Pos)) x = 0 := by simp
      rw [h0, norm_zero]; exact hKb
    · have hxs' : c/4 ≤ ‖x‖ := not_lt.mp hxs
      have hx0 : x ≠ 0 := by
        intro h; rw [h, norm_zero] at hxs'; linarith
      have hagree := iteratedFDeriv_eq_of_agree (f := fun y => g y • coreForce c σ y)
        (g := fun y => g y • (c^(σ-3:ℝ) • unitInnerForce σ y)) (U := {y : Pos | ‖y‖ < c})
        (isOpen_lt continuous_norm continuous_const)
        (fun y hy => by simp only [coreForce_inner_eq hc y hy]) hxc k
      rw [hagree]
      have hH := H_in_facts (σ := σ) (c := c) (r := c/4) (CF := CF) hσ hσ1 hc hc4
        (by linarith) hCF hbF
      have hHb : ∀ k' : ℕ, k' ≤ 2 →
          ‖iteratedFDeriv ℝ k' (fun z : Pos => c^(σ-3:ℝ) • unitInnerForce σ z) x‖ ≤
            4*CF*c^(-2:ℝ) / (c/4)^k' :=
        fun k' hk' => hH.2.1 k' hk' x hx0 hxs' (by linarith)
      have hK4 : 0 ≤ 4*CF*c^(-2:ℝ) := mul_nonneg (by linarith) (Real.rpow_nonneg hc.le _)
      refine le_trans (iface_smul_pt hc4 hA hK4 hg hgb hH.1 hx0 hHb k hk) ?_
      rw [shell_rpow_neg_two hc]
      refine div_le_div_of_nonneg_right ?_ (pow_nonneg hc4.le k)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (sq_nonneg c)))
        (mul_nonneg (by positivity) hA)
  · have hx0 : x ≠ 0 := by
      intro h; rw [h, norm_zero] at hxc; linarith
    have hagree := iteratedFDeriv_eq_of_agree (f := fun y => g y • coreForce c σ y)
      (g := fun y => g y • unitOuterForce y) (U := {y : Pos | c < ‖y‖})
      (isOpen_lt continuous_const continuous_norm)
      (fun y hy => by simp only [coreForce_outer_eq y (le_of_lt (show c < ‖y‖ from hy))]) hxc k
    rw [hagree]
    have hHb : ∀ k' : ℕ, k' ≤ 2 →
        ‖iteratedFDeriv ℝ k' unitOuterForce x‖ ≤ (4*CF+16*CG) * (c^2)⁻¹ / (c/4)^k' := by
      intro k' hk'
      refine le_trans (iface_outer_aux hc hCG.le hbG hk' hx0 (by linarith)) ?_
      refine div_le_div_of_nonneg_right ?_ (pow_nonneg hc4.le k')
      exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (sq_nonneg c))
    exact iface_smul_pt hc4 hA hK0 hg hgb unitOuter_contDiffOn hx0 hHb k hk

/-- The interface kernel is `C^2` at every point off the sphere `‖x‖ = c`. -/
theorem iface_kernel_contDiffAt {g : Pos → ℝ} {σ c CF : ℝ} (hc : 0 < c) (hσ : 0 < σ)
    (hσ1 : σ < 1) (hCF : 0 < CF)
    (hbF : ∀ k : ℕ, k ≤ 2 → ∀ x : Pos, x ≠ 0 →
      ‖iteratedFDeriv ℝ k (unitInnerForce σ) x‖ ≤ CF * ‖x‖^((1-σ) - (k:ℝ)))
    (hg : ContDiff ℝ 2 g) (hg0 : ∀ x : Pos, ‖x‖ < c/4 → g x = 0) (x : Pos) (hx : ‖x‖ ≠ c) :
    ContDiffAt ℝ 2 (fun y => g y • coreForce c σ y) x := by
  have hc4 : 0 < c/4 := by linarith
  rcases lt_or_gt_of_ne hx with hxc | hxc
  · by_cases hxs : ‖x‖ < c/4
    · have hev : (fun y => g y • coreForce c σ y) =ᶠ[nhds x] (fun _ => (0:Pos)) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hxs] with y hy
        simp [hg0 y hy]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hxs' : c/4 ≤ ‖x‖ := not_lt.mp hxs
      have hx0 : x ≠ 0 := by
        intro h; rw [h, norm_zero] at hxs'; linarith
      have hH := H_in_facts (σ := σ) (c := c) (r := c/4) (CF := CF) hσ hσ1 hc hc4
        (by linarith) hCF hbF
      have hev : (fun y => g y • coreForce c σ y) =ᶠ[nhds x]
          (fun y => g y • (c^(σ-3:ℝ) • unitInnerForce σ y)) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hxc] with y hy
        simp only [coreForce_inner_eq hc y hy]
      exact ((hg.contDiffOn.smul hH.1).contDiffAt (isOpen_ne.mem_nhds hx0)).congr_of_eventuallyEq hev
  · have hx0 : x ≠ 0 := by
      intro h; rw [h, norm_zero] at hxc; linarith
    have hev : (fun y => g y • coreForce c σ y) =ᶠ[nhds x] (fun y => g y • unitOuterForce y) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hxc] with y hy
      simp only [coreForce_outer_eq y (le_of_lt (show c < ‖y‖ from hy))]
    exact ((hg.contDiffOn.smul unitOuter_contDiffOn).contDiffAt (isOpen_ne.mem_nhds hx0)).congr_of_eventuallyEq hev

/-- Elementary constant comparison for the Leibniz bound. -/
theorem iface_arith {c A P : ℝ} {k : ℕ} (hc : 0 < c) (hA : 0 ≤ A) (hP : 0 ≤ P) (hk : k ≤ 2) :
    2^k * A * (P * (c^2)⁻¹) / (c/4)^k ≤ 64 * A * P / (c^k * c^2) := by
  have hc0 : c ≠ 0 := hc.ne'
  have e8 : (8:ℝ)^k = 2^k * 4^k := by rw [← mul_pow]; norm_num
  have e : 2^k * A * (P * (c^2)⁻¹) / (c/4)^k = (8:ℝ)^k * (A*P) / (c^k * c^2) := by
    rw [e8, div_pow]
    field_simp
  have h8 : (8:ℝ)^k ≤ 64 := by
    calc (8:ℝ)^k ≤ 8^2 := pow_le_pow_right₀ (by norm_num) hk
      _ = 64 := by norm_num
  rw [e]
  refine div_le_div_of_nonneg_right ?_ (mul_pos (pow_pos hc k) (pow_pos hc 2)).le
  have hAP : 0 ≤ A*P := mul_nonneg hA hP
  calc (8:ℝ)^k * (A*P) ≤ 64 * (A*P) := mul_le_mul_of_nonneg_right h8 hAP
    _ = 64 * A * P := by ring

/-- The constant of the interface shell. -/
noncomputable def interfaceConst (Cχ CF CG : ℝ) : ℝ := 1024*Cχ^2*(4*CF+16*CG) + 2*(CF+CG)

theorem interfaceConst_pos {Cχ CF CG : ℝ} (hCχ : 0 < Cχ) (hCF : 0 < CF) (hCG : 0 < CG) :
    0 < interfaceConst Cχ CF CG := by
  unfold interfaceConst
  have h1 : 0 < 1024*Cχ^2*(4*CF+16*CG) :=
    mul_pos (mul_pos (by norm_num) (pow_pos hCχ 2)) (by linarith)
  linarith


/-- The interface kernel `g • coreForce` is a valid shell with radius `core` (RD9, given the dyadic data). -/
theorem iface_valid {χ : ℝ → ℝ} (hχ : RadialCutoff χ) {Cχ CF CG σ : ℝ} (hCχ : 0 < Cχ)
    (hrad : ∀ ρ : ℝ, 0 < ρ → ContDiff ℝ 2 (fun x : Pos => χ (‖x‖/ρ)) ∧
      ∀ n : ℕ, n ≤ 2 → ∀ x : Pos, ‖iteratedFDeriv ℝ n (fun x : Pos => χ (‖x‖/ρ)) x‖ ≤ Cχ/ρ^n)
    (hσ : 0 < σ) (hσ1 : σ < 1) (hCF : 0 < CF) (hCG : 0 < CG)
    (hbF : ∀ k : ℕ, k ≤ 2 → ∀ x : Pos, x ≠ 0 →
      ‖iteratedFDeriv ℝ k (unitInnerForce σ) x‖ ≤ CF * ‖x‖^((1-σ) - (k:ℝ)))
    (hbG : ∀ k : ℕ, k ≤ 2 → ∀ x : Pos, x ≠ 0 →
      ‖iteratedFDeriv ℝ k unitOuterForce x‖ ≤ CG * ‖x‖^((-2:ℝ) - (k:ℝ)))
    {δ : ℝ} {N : ℕ} {ε : ℝ} {i : ℕ} (hε : 0 < ε)
    (hc : 0 < coreRadius δ N) (hR : 0 < radiusR δ N)
    (hc2 : 2*((2:ℝ)^i*ε) ≤ coreRadius δ N) (hc4 : coreRadius δ N < 4*((2:ℝ)^i*ε))
    (hcR : coreRadius δ N ≤ radiusR δ N) (hN5 : (N:ℝ)^(-5:ℝ) ≤ coreRadius δ N)
    (K : Pos → Pos)
    (hK : ∀ x, K x = interfaceCut χ ε (radiusR δ N) i x • coreForce (coreRadius δ N) σ x) :
    (⟨coreRadius δ N, K, true⟩ : RestartShell).Valid δ σ N (interfaceConst Cχ CF CG) := by
  obtain ⟨hgcd, hgb, hgeven, hg0, hg4, hgabs⟩ :=
    iface_g_facts hχ hCχ hrad hε hR hc hc2 hc4 hcR
  have hfun : K = fun y => interfaceCut χ ε (radiusR δ N) i y • coreForce (coreRadius δ N) σ y :=
    funext hK
  have hdiff : ∀ x : Pos, ‖x‖ ≠ coreRadius δ N → ContDiffAt ℝ 2 K x := fun x hx => by
    rw [hfun]; exact iface_kernel_contDiffAt hc hσ hσ1 hCF hbF hgcd hg0 x hx
  have hbd : ∀ x : Pos, ‖x‖ ≠ coreRadius δ N → ∀ k : ℕ, k ≤ 2 →
      ‖iteratedFDeriv ℝ k K x‖ ≤
        interfaceConst Cχ CF CG / ((coreRadius δ N)^k * (coreRadius δ N)^2) := by
    intro x hx k hk
    rw [hfun]
    refine le_trans (iface_kernel_deriv hc hσ hσ1 hCF hCG (by positivity) hbF hbG hgcd hgb hg0
      x hx k hk) ?_
    refine le_trans (iface_arith (c := coreRadius δ N) (A := 16*Cχ^2) (P := 4*CF+16*CG) (k := k)
      hc (by positivity) (by linarith) hk) ?_
    refine div_le_div_of_nonneg_right ?_ (mul_pos (pow_pos hc k) (pow_pos hc 2)).le
    rw [show 64*(16*Cχ^2)*(4*CF+16*CG) = 1024*Cχ^2*(4*CF+16*CG) by ring]
    unfold interfaceConst
    linarith
  have hcont : Continuous K := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : ‖x‖ = coreRadius δ N
    · rw [hfun]
      exact hgcd.continuous.continuousAt.smul (iface_coreForce_contAt hc hx)
    · exact (hdiff x hx).continuousAt
  have hsup : ∀ x : Pos, ‖K x‖ ≤ interfaceConst Cχ CF CG / (coreRadius δ N)^2 := by
    intro x
    rw [hK, norm_smul, Real.norm_eq_abs]
    have hF := iface_coreForce_norm hc hσ hσ1 hCF hCG hbF hbG x
    have hX : 0 ≤ ((coreRadius δ N)^2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
    calc |interfaceCut χ ε (radiusR δ N) i x| * ‖coreForce (coreRadius δ N) σ x‖
        ≤ 2 * ((CF+CG)*(((coreRadius δ N)^2)⁻¹)) :=
          mul_le_mul (hgabs x) hF (norm_nonneg _) (by norm_num)
      _ ≤ interfaceConst Cχ CF CG / (coreRadius δ N)^2 := by
          rw [div_eq_mul_inv]
          unfold interfaceConst
          nlinarith [mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ 1024*Cχ^2)
            (by linarith : (0:ℝ) ≤ 4*CF+16*CG)) hX]
  have hodd : ∀ x : Pos, K (-x) = -K x := by
    intro x
    rw [hK (-x), hK x, hgeven x, iface_coreForce_neg hc x, smul_neg]
  have hB : ∀ x : Pos, ‖x‖ ≠ coreRadius δ N →
      ‖fderiv ℝ K x‖ ≤ interfaceConst Cχ CF CG / (coreRadius δ N * (coreRadius δ N)^2) := by
    intro x hx
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
    have h := hbd x hx 1 (by norm_num)
    rw [pow_one] at h
    exact h
  have hlip := lipschitz_off_sphere (k := K) (c := coreRadius δ N)
    (B := interfaceConst Cχ CF CG / (coreRadius δ N * (coreRadius δ N)^2)) hcont
    (fun x hx => (hdiff x hx).differentiableAt (by norm_num)) hB
  unfold RestartShell.Valid
  dsimp only
  refine ⟨hc, hcR, hN5, hcont, hodd, ?_, ?_, ⟨fun _ => rfl, fun _ => rfl⟩, ?_, ?_,
    fun h => by simp at h, ?_, ?_⟩
  · intro x hx
    rw [hK, hg4 x hx, zero_smul]
  · intro x
    rw [max_self]
    exact hsup x
  · intro x hx
    rw [hK, hg0 x hx, zero_smul]
  · exact fun x hx => (hdiff x hx).contDiffWithinAt
  · intro x _ hx n hn
    rw [max_self]
    exact hbd x hx n hn
  · intro x y
    rw [max_self]
    calc ‖K x - K y‖ ≤ interfaceConst Cχ CF CG / (coreRadius δ N * (coreRadius δ N)^2) * ‖x - y‖ :=
          hlip x y
      _ = interfaceConst Cχ CF CG * ‖x - y‖ / (coreRadius δ N * (coreRadius δ N)^2) := by ring

/-- (RD9) The merged interface shell `nearPiece m + nearPiece (m+1)` with `r = core`, `crossesCore = true`. -/
theorem interface_shell_valid {χ : ℝ → ℝ} (hχ : RadialCutoff χ) (δ σ : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (M m : ℕ) (ε : ℝ), DyadicData δ N M m ε →
      (⟨coreRadius δ N, fun x => nearPiece χ δ σ N ε m x + nearPiece χ δ σ N ε (m+1) x, true⟩ :
        RestartShell).Valid δ σ N C := by
  obtain ⟨Cχ, hCχ, hrad⟩ := radial_profile_bounds hχ
  obtain ⟨CF, hCF, hbF⟩ := homog_bound_unif (p := 1-σ) (unitInner_contDiffOn σ) (unitInner_homog σ)
  obtain ⟨CG, hCG, hbG⟩ := homog_bound_unif (p := -2) unitOuter_contDiffOn unitOuter_homog
  have hσ1 : σ < 1 := by linarith
  refine ⟨interfaceConst Cχ CF CG, interfaceConst_pos hCχ hCF hCG, 2,
    fun N hN M m ε hd => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, m = i+1 := ⟨m-1, by have := hd.m_pos; omega⟩
  have hNreal : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0:ℝ) < N := by linarith
  have hε := hd.eps_pos
  have hpi : (1:ℝ) ≤ (2:ℝ)^i := one_le_pow₀ (by norm_num)
  have hp : (0:ℝ) < (2:ℝ)^i*ε := by positivity
  have hεp : ε ≤ (2:ℝ)^i*ε := le_mul_of_one_le_left hε.le hpi
  have hc : 0 < coreRadius δ N := Real.rpow_pos_of_pos hNpos _
  have hR : 0 < radiusR δ N := Real.rpow_pos_of_pos hNpos _
  have hc2 : 2*((2:ℝ)^i*ε) ≤ coreRadius δ N := by
    have h := hd.core_low
    have e : (2:ℝ)^(i+1)*ε = 2*((2:ℝ)^i*ε) := by ring
    linarith
  have hc4 : coreRadius δ N < 4*((2:ℝ)^i*ε) := by
    have h := hd.core_high
    have e : (2:ℝ)^(i+1+1)*ε = 4*((2:ℝ)^i*ε) := by ring
    linarith
  have hcR : coreRadius δ N ≤ radiusR δ N := by
    have hM : (2:ℝ)^(i+1+2) ≤ 2^M := pow_le_pow_right₀ (by norm_num) (by have := hd.gap; omega)
    have h1 : (2:ℝ)^(i+1+2)*ε ≤ 2^M*ε := mul_le_mul_of_nonneg_right hM hε.le
    have e : (2:ℝ)^(i+1+2)*ε = 8*((2:ℝ)^i*ε) := by ring
    have htop := hd.top
    linarith
  have hN5 : (N:ℝ)^(-5:ℝ) ≤ coreRadius δ N := by
    have := hd.eps_low
    linarith
  exact iface_valid hχ hCχ hrad hσ hσ1 hCF hCG hbF hbG hε hc hR hc2 hc4 hcR hN5
    (fun x => nearPiece χ δ σ N ε (i+1) x + nearPiece χ δ σ N ε (i+1+1) x)
    (fun x => by simp only [nearPiece, pcPiece, interfaceCut, add_mul, add_smul])

end RepulsiveChaos
